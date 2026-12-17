"""
Tests of `diffprove-check` and of the engines that use it.

  - the protocol, with one request of each kind for each verdict, and malformed requests;
  - random small configurations against an exhaustive enumeration. A universe is conclusive when each
    input has the same decisions, in V1 and in V2, and is in the same regions, as some element of the
    universe. The conditions in play only tell apart the classes of values listed in `FIELDS`, and the
    nginx ones those of `paths` and `NGINX_VALUES`, so these universes are conclusive: the checker
    has to agree with the enumeration on each obligation, in both directions. With files and
    uninterpreted patterns, the universe has every world for a few paths: the checker has to find each
    violation that it shows, and the reference evaluator has to confirm those that it does not show;
  - the fixtures of the generated proofs, whose verdicts are those of the tests that they come from, and
    the shipped examples, verified by each engine;
  - nginx configurations that depend on files, on uninterpreted patterns, on the server or on any method;
  - the command line and the pull-request hook.

Every example that the checker prints is evaluated again with the Python reference evaluators.
"""

from __future__ import annotations

import contextlib
import io
import itertools
import json
import os
import random
import re
import subprocess
import tempfile
import time
import unittest
from collections import Counter, defaultdict
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Any
from unittest import mock

import test_firewall_chains
import test_firewall_model
import test_firewall_stateful
import test_nginx_exact
import test_nginx_model
import test_pr_hook

from lean_diff_proof.runner import capped_lean_command
from lean_diff_proof import cli, product_cert, symbolic
from lean_diff_proof.frontends import firewall, nginx
from lean_diff_proof.frontends.firewall import Condition, FirewallIR, FwRule, Packet
from lean_diff_proof.frontends.nginx import (
    AccessRule,
    ErrorPage,
    LimitExcept,
    NginxIR,
    NginxLocation,
    NginxServer,
    Root,
    TryFiles,
)

EXAMPLES = Path(__file__).resolve().parent.parent / "examples"
# The engine that decides, for each engine name, on an evolution that the compiled checker supports
COMPILED_OR_KERNEL = {symbolic.AUTO: symbolic.COMPILED, symbolic.COMPILED: symbolic.COMPILED, symbolic.KERNEL: symbolic.KERNEL}
NGINX_INTENT = test_nginx_model.INTENT
UPLOAD, WEB, make_server = test_nginx_model.UPLOAD, test_nginx_model.WEB, test_nginx_model.make_server

Json = dict[str, Any]


def ask(request: Json | str, code: int = 0) -> Json:
    """The answer of the program itself."""
    text = request if isinstance(request, str) else json.dumps(request)
    proc = subprocess.run([str(symbolic.find_binary())], input=text, capture_output=True, encoding="utf-8", timeout=60)
    assert proc.returncode == code, (proc.returncode, proc.stdout, proc.stderr)
    return json.loads(proc.stdout)


def rule(target: str, *tests: list[Any]) -> Json:
    return {"conds": [{"test": test} for test in tests], "target": [target]}


def ruleset(*rules: Json, policy: str = "drop", **chains: list[Json]) -> Json:
    everything = {"INPUT": [*rules], **chains}
    return {"policy": policy, "depth": len(chains), "chains": [{"name": n, "rules": r} for n, r in everything.items()]}


TCP = ["proto", 6]
WEB_PORT, SSH_PORT = ["dport", [[443, 443]]], ["dport", [[22, 22]]]


class TestProtocol(unittest.TestCase):
    def firewall(self, old: Json, new: Json, kind: str = "firewall", **extra: Any) -> Json:
        return ask({"kind": kind, "mode": "equiv", "main": "INPUT", "old": old, "new": new, **extra})

    def evolution(self, old: Json, new: Json, kind: str = "firewall", **extra: Any) -> Json:
        values = {"delta": ["and", TCP, WEB_PORT], "safety": [{"region": ["and", TCP, SSH_PORT], "allowed": ["drop"]}]}
        return self.firewall(old, new, kind, mode="evolution", **{**values, **extra})

    def test_firewall_equivalence(self) -> None:
        split = ruleset(rule("accept", ["src", 0, 9]), rule("accept", ["src", 10, 19]))
        for kind in ("firewall", "firewall_stateful"):
            with self.subTest(kind=kind):
                answer = self.firewall(ruleset(rule("accept", ["src", 0, 19])), split, kind)
                self.assertEqual(answer["status"], "certified")
                self.assertGreaterEqual(answer["elapsed_ms"], 0)
                answer = self.firewall(ruleset(rule("accept", ["src", 0, 20])), split, kind)
                self.assertEqual((answer["status"], answer["failure"]), ("counterexample", "regression"))
                self.assertEqual((answer["packet"]["src_ip"], answer["old"], answer["new"]), (20, "accept", "drop"))

    def test_firewall_evolution(self) -> None:
        old, added = ruleset(), rule("accept", TCP, WEB_PORT)
        for kind, extra in (("firewall", []), ("firewall_stateful", [["limit", 0]])):
            counted = {**added, "conds": [*added["conds"], *({"test": test} for test in extra)]}
            # The rule of V2 takes a token in the delta: a change of the persistent state
            allowed = {"state_changes": True} if extra else {}
            with self.subTest(kind=kind):
                if extra:
                    answer = self.evolution(old, ruleset(counted), kind)
                    self.assertEqual((answer["status"], answer["failure"]), ("counterexample", "regression"))
                    self.assertEqual(answer["state_differs"], ["tokens 0"])
                    self.assertEqual(answer["old_state"]["tokens"][0][1], answer["new_state"]["tokens"][0][1] + 1)
                answer = self.evolution(old, ruleset(counted), kind, **allowed)
                self.assertEqual(answer["status"], "certified")
                witness = answer["obligations"]["effectiveness"]
                self.assertEqual((witness["packet"]["dst_port"], witness["old"], witness["new"]), (443, "drop", "accept"))
                if extra:
                    self.assertEqual(witness["packet"]["tokens"], [[0, 1]])

                answer = self.evolution(old, ruleset(counted, rule("accept", TCP, SSH_PORT)), kind, **allowed)
                self.assertEqual((answer["status"], answer["failure"]), ("counterexample", "safety"))
                self.assertEqual((answer["packet"]["dst_port"], answer["new"]), (22, "accept"))
                # The obligations are independent from the first failure
                holds = answer["obligations"]
                self.assertEqual(
                    (holds["safety"][0]["holds"], holds["effectiveness"]["holds"], holds["non_regression"]["holds"]),
                    (False, True, False),
                )

                answer = self.evolution(old, ruleset(rule("drop", TCP), counted), kind, **allowed)
                self.assertEqual((answer["status"], answer["failure"]), ("counterexample", "ineffective"))
                self.assertNotIn("packet", answer)

                answer = self.evolution(old, ruleset(counted, rule("accept", ["proto", 17])), kind, **allowed)
                self.assertEqual((answer["status"], answer["failure"]), ("counterexample", "regression"))
                self.assertEqual((answer["packet"]["proto"], answer["old"], answer["new"]), (17, "drop", "accept"))

    def test_regions(self) -> None:
        old, new = ruleset(), ruleset(rule("accept", TCP, WEB_PORT))
        answer = self.evolution(old, new, witness_region=["src", 5, 5])
        self.assertEqual(answer["obligations"]["effectiveness"]["packet"]["src_ip"], 5)
        answer = self.evolution(old, new, witness_region=["not", TCP])
        self.assertEqual((answer["status"], answer["failure"]), ("counterexample", "ineffective"))
        self.assertIn("witness region", answer["reason"])
        # Only the packets of `valid` count
        answer = self.evolution(old, new, delta=["and", ["src", 0, 9], TCP], safety=[])
        self.assertEqual(answer["failure"], "regression")
        answer = self.evolution(old, new, delta=["and", ["src", 0, 9], TCP], safety=[], valid=["src", 0, 9])
        self.assertEqual(answer["status"], "certified")

    def test_interface_wildcards(self) -> None:
        """`eth+` is every name that starts with `eth`; a witness names an interface of the right class."""
        def iface(name: str, wildcard: bool, negated: bool = False, out: bool = False) -> Json:
            return {"negated": negated, "test": ["out_iface" if out else "in_iface", name, wildcard]}

        def one(*conds: Json, target: str = "accept") -> Json:
            return {"conds": list(conds), "target": [target]}

        eth, eth0, lo = iface("eth", True), iface("eth0", False), iface("lo", False)
        for kind in ("firewall", "firewall_stateful"):
            for old, new, status, field_, check in (
                # `eth+` covers `eth0`, and the name `eth` itself
                (ruleset(one(eth)), ruleset(one(eth0), one(eth)), "certified", "", None),
                (ruleset(one(eth)), ruleset(one(eth0)), "counterexample", "in_iface", lambda n: n.startswith("eth") and n != "eth0"),
                (ruleset(one(eth0)), ruleset(one(eth)), "counterexample", "in_iface", lambda n: n.startswith("eth") and n != "eth0"),
                (ruleset(one(eth), one(lo)), ruleset(one(lo), one(eth)), "certified", "", None),
                # Two prefixes: `eth1+` is inside `eth+`
                (ruleset(one(eth)), ruleset(one(iface("eth1", True)), one(eth)), "certified", "", None),
                (ruleset(one(eth)), ruleset(one(iface("eth1", True))), "counterexample", "in_iface",
                 lambda n: n.startswith("eth") and not n.startswith("eth1")),
                # `! -i eth+`, and `eth+` and `lo` together cover nothing else
                (ruleset(one(iface("eth", True, negated=True))), ruleset(one(eth, target="drop"), one()), "certified", "", None),
                (ruleset(one(eth), one(lo)), ruleset(), "counterexample", "in_iface", lambda n: n == "lo" or n.startswith("eth")),
                (ruleset(one(iface("eth", True, negated=True)), one(lo, target="drop")), ruleset(one(iface("eth", True, negated=True))),
                 "certified", "", None),
                (ruleset(one(iface("tun", True, out=True))), ruleset(one(iface("tun0", False, out=True))), "counterexample",
                 "out_iface", lambda n: n.startswith("tun") and n != "tun0"),
                # Linux IFNAMSIZ - 1 = 15: a 16-char name never matches, and a 15-char wildcard equals exact
                (ruleset(one(iface("abcdefghijklmnop", False))), ruleset(), "certified", "", None),
                (ruleset(one(iface("abcdefghijklmno", True))), ruleset(one(iface("abcdefghijklmno", False))),
                 "certified", "", None),
            ):  # fmt: skip
                with self.subTest(kind=kind, old=old, new=new):
                    answer = self.firewall(old, new, kind)
                    self.assertEqual(answer["status"], status, answer)
                    if check is not None:
                        name = answer["packet"][field_]
                        self.assertTrue(check(name), name)
                        self.assertLessEqual(len(name), 15)

    def test_uninterpreted_tests(self) -> None:
        """`opaque` tests are unknown Booleans, one for each number, shared by V1 and V2."""
        policy, other = ["opaque", 0], ["opaque", 1]
        for kind in ("firewall", "firewall_stateful"):
            with self.subTest(kind=kind):
                same = ruleset(rule("accept", policy, TCP))
                self.assertEqual(self.firewall(same, ruleset(rule("accept", TCP, policy)), kind)["status"], "certified")
                answer = self.firewall(same, ruleset(rule("accept", other, TCP)), kind)
                self.assertEqual(answer["status"], "counterexample")
                results = dict(answer["packet"]["opaque"])
                self.assertNotEqual(results[0], results[1])
                self.assertEqual(answer["old"] == "accept", results[0])
                # A test and its negation cover every packet
                both = ruleset(rule("accept", policy), {"conds": [{"negated": True, "test": policy}], "target": ["accept"]})
                self.assertEqual(self.firewall(ruleset(policy="accept"), both, kind)["status"], "certified")

    def test_unsupported_firewall(self) -> None:
        each, plain = ruleset(rule("accept", ["opaque_each", 0])), ruleset()
        for kind, old, new, reason in (
            ("firewall", plain, ruleset(rule("drop"), rule("accept", ["limit", 0])), "V2, chain INPUT, rule 2"),
            ("firewall", each, each, "isStatelessChains"),
            ("firewall_stateful", each, plain, "V1, chain INPUT, rule 1"),
            ("firewall_stateful", plain, ruleset(rule("accept", ["opaque_at", 0, 1])), "isStatefulChains"),
            # Two keys for one `recent` list: no key map fits both
            (
                "firewall_stateful", plain,
                ruleset(
                    rule("accept", ["recent", "check", 0, False, 4294967295, None, 1, False]),
                    rule("accept", ["recent", "check", 0, True, 4294967295, None, 1, False]),
                ),
                "rule 2",
            ),
            ("firewall", plain, ruleset({"conds": [], "target": ["jump", "missing"]}), "missing"),
            ("firewall", plain, {**ruleset({"conds": [], "target": ["jump", "a"]}, a=[]), "depth": 0}, "depth"),
        ):  # fmt: skip
            with self.subTest(reason=reason):
                answer = self.firewall(old, new, kind)
                self.assertEqual(answer["status"], "unsupported")
                self.assertIn(reason, answer["reason"])

    def nginx(self, old: list[Json], new: list[Json], **extra: Any) -> Json:
        """An answer about configurations of one server."""
        return ask({"kind": "nginx", "mode": "equiv", "old": [old], "new": [new], **extra})

    def test_nginx(self) -> None:
        def site(limit: int, admin: int = 403, other: str = "http://web.example.com") -> list[Json]:
            return [
                {"path": "/up", "kind": ["exact"], "max_body_bytes": limit, "upstream": "http://up.example.com"},
                {"path": "/admin", "kind": ["plain"], "return_status": admin},
                {"path": "/", "kind": ["plain"], "upstream": other},
            ]

        self.assertEqual(self.nginx(site(5), list(reversed(site(5))))["status"], "certified")
        answer = self.nginx(site(5), site(6))
        self.assertEqual((answer["status"], answer["failure"]), ("counterexample", "regression"))
        self.assertEqual((answer["request"]["path"], answer["request"]["body_size"]), ("/up", 6))
        self.assertEqual((answer["old"]["kind"], answer["old"]["value"]), ("status", 413))
        self.assertNotIn("scope", answer)
        self.assertEqual(answer["request"]["server"], 0)

        delta = ["and", ["path", "/up"], ["body_size", 6, 9]]
        on_admin = ["and", ["server", 0], ["path_prefix", "/admin"]]
        safety = [{"region": on_admin, "allowed": [["status", 403, 0], ["status", 413, 0]]}]
        for new, status, failure in (
            (site(9), "certified", None),
            (site(9, admin=200), "counterexample", "safety"),
            (site(5), "counterexample", "ineffective"),
            (site(9, other="http://other.example.com"), "counterexample", "regression"),
        ):
            with self.subTest(failure=failure):
                answer = self.nginx(site(5), new, mode="evolution", delta=delta, safety=safety)
                self.assertEqual((answer["status"], answer.get("failure")), (status, failure))

        # A change of context id counts for the theorem, but is no witness in a region
        relabeled = [{**site(5)[0], "ctx": 7}, *site(5)[1:]]
        request = {"mode": "evolution", "delta": ["path", "/up"], "safety": []}
        self.assertEqual(self.nginx(site(5), relabeled, **request)["status"], "certified")
        answer = self.nginx(site(5), relabeled, **request, witness_region=["all"])
        self.assertEqual(answer["failure"], "ineffective")

    def test_nginx_world(self) -> None:
        """Differences that show only in one world, which the answer gives."""
        empty = {"files": [], "directories": [], "matching": [], "matching_at": []}
        plain = {"path": "/", "kind": ["plain"], "max_body_bytes": None}
        test = {"program": [["branch", False, ["file", [["lit", "/srv/lock"]]], 1], ["ret", 503, 0, False]]}
        moved = {"error_pages": [[[404], ["uri", "/lost"]]]}
        oracle = {"path": "q", "kind": ["regex", 3], "return_status": 403, "max_body_bytes": None}

        def only(*methods: str) -> Json:
            return {"limit_except": [methods, [[False, None]], False]}

        for old, new, world, outcomes in (
            ([plain], [{**plain, **test}], {"files": ["/srv/lock"]}, (404, 503)),
            ([plain, oracle], [plain], {"matching": [3]}, (403, 404)),
            ([{**plain, **only("GET")}], [{**plain, **only("GET", "PROPFIND")}], {"method": "PROPFIND"}, (403, 405)),
        ):
            with self.subTest(world=world):
                answer = self.nginx(old, new)
                self.assertEqual(answer["status"], "counterexample", answer)
                self.assertEqual({key: answer["request"][key] for key in world}, world)
                self.assertEqual({key: answer["request"][key] for key in {*empty} - {*world}}, {
                    key: [] for key in {*empty} - {*world}
                })  # fmt: skip
                self.assertEqual((answer["old"]["value"], answer["new"]["value"]), outcomes)

        # After a redirect, the pattern is asked about the new URI
        answer = self.nginx([{**plain, **moved}], [{**plain, **moved}, {**oracle, "internal": True}])
        self.assertEqual(answer["status"], "counterexample")
        rooted = {**plain, "root": ["/srv", 0]}
        answer = self.nginx([rooted], [{**plain, "root": ["/data", 0]}])
        self.assertEqual(answer["status"], "counterexample")
        self.assertTrue(answer["request"]["files"] + answer["request"]["directories"])
        self.assertEqual(self.nginx([rooted], [{**plain, "root": ["/srv", 0], "index": ["index.html"]}])["status"], "certified")

    def test_nginx_servers(self) -> None:
        one, two = ([{"path": "/", "kind": ["plain"], "return_status": code}] for code in (200, 403))
        answer = ask({"kind": "nginx", "mode": "equiv", "old": [one, one], "new": [one, two]})
        self.assertEqual((answer["status"], answer["request"]["server"]), ("counterexample", 1))
        # An index out of range selects no server
        answer = ask({"kind": "nginx", "mode": "equiv", "old": [one], "new": [one, two]})
        self.assertEqual((answer["request"]["server"], answer["old"]["kind"]), (1, "unmodeled"))
        request = {"kind": "nginx", "mode": "evolution", "old": [one, one], "new": [one, two], "safety": []}
        self.assertEqual(ask({**request, "delta": ["server", 1]})["status"], "certified")
        self.assertEqual(ask({**request, "delta": ["server", 0]})["failure"], "ineffective")

    def test_unsupported_nginx(self) -> None:
        plain = {"path": "/", "kind": ["plain"]}
        inside = ["seq", ["lit", "a"], ["seq", ["bol"], ["lit", "b"]]]
        everything = ["rep", ["cls", True, []], 0, None, True]

        def rewrite(*replacement: list[Any]) -> Json:
            return {"program": [["rewrite", ["group", 1, everything], replacement, ["last"]]]}

        for extra, reason in (
            (rewrite(["lit", "/new"], ["capture", 1]), "a `rewrite` that uses a capture"),
            ({"program": [["set", "x", [["requestUri"]]]]}, "`$request_uri` in a text"),
            ({"program": [["set", "x", [["method"]]]]}, "`$request_method` in a text"),
            (rewrite(["uri"], ["uri"]), "a text that can contain the path twice"),
            ({"kind": ["pattern", inside, False]}, "an anchor inside"),
            ({"try_files": [[], ["uri", [["uri"]]]]}, "a `try_files` fallback with the path"),
        ):
            with self.subTest(reason=reason):
                answer = self.nginx([plain], [{**plain, **extra}])
                self.assertEqual(answer["status"], "unsupported", answer)
                self.assertIn(reason, answer["reason"])
                self.assertIn("(V2, server 0, location `/`)", answer["reason"])
                evolution = {"mode": "evolution", "delta": ["all"], "safety": []}
                self.assertEqual(self.nginx([plain], [{**plain, **extra}], **evolution)["reason"], answer["reason"])
                # It does not matter in a location that no request reaches. The pattern of a location
                # always counts, since it takes part in the selection.
                hidden = {**plain, "kind": ["named"], **extra, "path": "x"}
                status = "unsupported" if "kind" in extra else "certified"
                self.assertEqual(self.nginx([plain], [plain, hidden])["status"], status)

    def test_requests_that_no_client_sends(self) -> None:
        """The model has more methods and addresses than HTTP: they never make a counterexample."""
        plain = {"path": "/", "kind": ["plain"]}
        for old, new in (
            # `Method.other "GET"` is named GET, and the static module refuses it
            ({"limit_except": [["GET"], [[False, None]], False]}, {"error_pages": [[[405], ["uri", "/x"]]]}),
            ({"rules": [[False, [0, 2**32 - 1]]]}, {"rules": [[False, None]]}),
        ):
            with self.subTest(old=old):
                answer = self.nginx([{**plain, **old}], [{**plain, **old, **new}])
                self.assertEqual(answer["status"], "certified", answer)
                evolution = {"mode": "evolution", "delta": ["path", "/up"], "safety": []}
                up = [{"path": "/up", "kind": ["exact"], "return_status": code} for code in (403, 404)]
                answer = self.nginx([{**plain, **old}, up[0]], [{**plain, **old, **new}, up[1]], **evolution)
                self.assertEqual(answer["status"], "certified", answer)
        # One address less is an address that a client can have
        answer = self.nginx([{**plain, "rules": [[False, [0, 2**32 - 2]]]}], [{**plain, "rules": [[False, None]]}])
        self.assertEqual(answer["status"], "counterexample")
        self.assertEqual(answer["request"]["client_address"], 2**32 - 1)

    def test_captured_rewrites(self) -> None:
        any_text = ["rep", ["cls", True, [[10, 10]]], 0, None, True]
        end = ["seq", ["group", 1, any_text], ["eol"]]

        def site(text: str, *rest: list[Any]) -> list[Json]:
            rewrite = ["rewrite", ["seq", ["bol"], ["seq", ["lit", "/old/"], end]], [["lit", text], *rest], ["stop"]]
            return [{"path": "/", "kind": ["plain"], "root": ["/srv", 0], "program": [rewrite]}]

        self.assertEqual(self.nginx(site("/new/", ["capture", 1]), site("/new/", ["capture", 1]))["status"], "certified")
        answer = self.nginx(site("/new/", ["capture", 1]), site("/new/a", ["capture", 1]))
        self.assertEqual(answer["status"], "counterexample")
        self.assertTrue(answer["request"]["path"].startswith("/old/"), answer)
        twice = site("", ["uri"], ["capture", 1])
        answer = self.nginx(twice, twice)
        self.assertEqual(answer["status"], "unsupported")
        self.assertIn("a `rewrite` that uses a capture and `$uri`", answer["reason"])

    def test_documented_examples(self) -> None:
        text = (EXAMPLES.parent / "docs" / "diffprove-check.md").read_text(encoding="utf-8")
        requests = [json.loads(block.partition("```")[0]) for block in text.split("```json\n")[1:]]
        self.assertEqual(
            [(request["kind"], ask(request)["status"]) for request in requests],
            [("firewall", "certified"), ("firewall_stateful", "counterexample"), ("nginx", "certified")],
        )

    def test_malformed_requests(self) -> None:
        good = {"kind": "firewall", "mode": "equiv", "main": "INPUT", "old": ruleset(), "new": ruleset()}
        evolution = {**good, "mode": "evolution", "delta": ["all"], "safety": []}
        self.assertEqual(ask(good)["status"], "certified")
        cases: list[tuple[Json | str, str]] = [
            ("", ""),
            ("{", ""),
            ("[]", "kind"),
            ({**good, "kind": "apache"}, "unknown kind"),
            ({**good, "mode": "prove"}, "unknown mode"),
            ({**good, "main": "OUTPUT"}, "no chain `OUTPUT`"),
            ({**good, "saftey": []}, "unknown key `saftey`"),
            ({**good, "safety": []}, "unknown key `safety`"),
            ({key: value for key, value in evolution.items() if key != "safety"}, "missing key `safety`"),
            ({key: value for key, value in evolution.items() if key != "delta"}, "missing key `delta`"),
            ({**evolution, "delta": ["mark", 1, 1]}, "header fields"),
            ({**evolution, "delta": ["planet", 1]}, "unknown match `planet`"),
            ({**evolution, "safety": [{"region": ["all"], "allowed": ["pass"]}]}, "unknown action `pass`"),
            ({**good, "new": ruleset(rule("accept", ["src", 1]))}, "number of arguments"),
            ({**good, "new": ruleset(rule("accept", ["src", -1, 2]))}, "new"),
            ({**good, "new": ruleset(rule("explode"))}, "unknown target"),
            ({**good, "new": {**ruleset(), "chains": ruleset()["chains"] * 2}}, "same name"),
            ({"kind": "nginx", "mode": "equiv", "old": [], "new": [[{"path": "/"}]]}, "missing key `kind`"),
            ({"kind": "nginx", "mode": "equiv", "old": [], "new": [{"path": "/"}]}, "array expected"),
            ({"kind": "nginx", "mode": "equiv", "old": [], "new": [], "valid": ["all"]}, "unknown key `valid`"),
        ]
        for request, reason in cases:
            with self.subTest(reason=reason):
                answer = ask(request, code=2)
                self.assertEqual(answer["status"], "error")
                self.assertIn(reason, answer["reason"])


# --- Exhaustive enumeration, firewall ---------------------------------------------------------

class TestServe(unittest.TestCase):
    """`diffprove-check --serve` answers each line as the program does for one request."""

    def requests(self) -> list[Json]:
        old, new = ruleset(), ruleset(rule("accept", TCP, WEB_PORT), rule("accept", TCP, SSH_PORT))
        common = {"mode": "evolution", "main": "INPUT", "old": old, "new": new}
        obligation = {"region": ["and", TCP, SSH_PORT], "allowed": ["drop"]}
        return [
            {"kind": kind, **common, "delta": delta, "safety": safety}
            for kind in ("firewall", "firewall_stateful")
            for delta, safety in ((["all"], []), (["all"], [obligation]), (["and", TCP, WEB_PORT], [obligation]))
        ] + [{"kind": "firewall", "mode": "equiv", "main": "INPUT", "old": old, "new": new}]

    @staticmethod
    def untimed(answer: Json) -> Json:
        return {key: value for key, value in answer.items() if key != "elapsed_ms"}

    def test_same_answers_as_one_request(self) -> None:
        requests = self.requests()
        malformed = ["{", json.dumps({"kind": "firewall", "mode": "equiv"}), json.dumps({"kind": "other"})]
        # The same rulesets several times, a malformed line between two requests, and an empty line
        lines = [json.dumps(r) for r in requests]
        lines = [*lines[:2], malformed[0], *lines[2:], "", malformed[1], *lines, malformed[2], lines[0]]
        proc = subprocess.run(
            [str(symbolic.find_binary()), "--serve"],
            input="".join(line + "\n" for line in lines), capture_output=True, encoding="utf-8", timeout=60,
        )  # fmt: skip
        self.assertEqual((proc.returncode, proc.stderr), (0, ""))
        answers = [json.loads(line) for line in proc.stdout.splitlines()]
        asked = [line for line in lines if line]
        self.assertEqual(len(answers), len(asked))
        for line, answer in zip(asked, answers, strict=True):
            with self.subTest(line=line[:60]):
                self.assertGreaterEqual(answer["elapsed_ms"], 0)
                self.assertEqual(self.untimed(answer), self.untimed(ask(line + "\n", 2 if line in malformed else 0)))
                self.assertEqual(answer["status"] == "error", line in malformed)

    def test_kept_checker(self) -> None:
        self.addCleanup(symbolic.close_checkers)
        symbolic.close_checkers()
        requests = self.requests()
        for request in [*requests, *requests]:
            with self.subTest(kind=request["kind"], mode=request["mode"]):
                kept = symbolic.run_checker(request, keep=True)
                self.assertEqual(self.untimed(kept), self.untimed(symbolic.run_checker(request)))
        # One live checker for each kind, since the rulesets are the same: the last one used is `firewall`
        servers = list(symbolic._POOL._servers.values())
        self.assertEqual(len(servers), 2)
        procs = [server.proc for server in servers]
        self.assertTrue(all(proc is not None and proc.poll() is None for proc in procs))
        with self.assertRaisesRegex(symbolic.SymbolicEngineError, "missing key `old`"):
            symbolic.run_checker({key: value for key, value in requests[0].items() if key != "old"}, keep=True)

        # Out of time: the checker is stopped, and the next request starts another one
        late = symbolic.run_checker(requests[0], timeout_s=1e-6, keep=True)
        self.assertEqual(
            late, {"status": "unsupported", "reason": "no answer from the checker in 1e-06 s", "no_answer": True}
        )
        self.assertIsNotNone(procs[1].poll())
        again = symbolic.run_checker(requests[0], keep=True)
        self.assertEqual(self.untimed(again), self.untimed(symbolic.run_checker(requests[0])))

        symbolic.close_checkers()
        self.assertEqual(symbolic._POOL._servers, {})
        self.assertTrue(all(server.proc is None for server in servers))
        self.assertIsNotNone(procs[0].poll())

    def test_lanes_send_every_input(self) -> None:
        self.addCleanup(symbolic.close_checkers)
        symbolic.close_checkers()
        request = self.requests()[1]
        expected = self.untimed(symbolic.run_checker(request))
        for lane in (0, 1, 0, 1):
            self.assertEqual(self.untimed(symbolic.run_checker(request, keep=True, lane=lane)), expected)
        # One checker for each lane; each defined the two rulesets once, and gets their names since
        servers = list(symbolic._POOL._servers.values())
        self.assertEqual(len(servers), 2)
        for server in servers:
            self.assertEqual(sorted(server.defined), sorted(json.dumps(request[key]) for key in ("old", "new")))
        sent: list[Json] = []
        pipe = servers[0].proc.stdin
        write = pipe.write
        with mock.patch.object(pipe, "write", lambda line: sent.append(json.loads(line)) or write(line)):
            self.assertEqual(self.untimed(symbolic.run_checker(request, keep=True, lane=0)), expected)
        names = {key: servers[0].defined[json.dumps(request[key])] for key in ("old", "new")}
        self.assertEqual(sent, [{**request, **names}])

    def test_session_defines_rulesets(self) -> None:
        """A ruleset defined once in a session stands for its value under its name; the answers are those
        of the requests with the rulesets in full."""
        requests = self.requests()
        first = requests[1]
        old, new = first["old"], first["new"]
        bad = {"policy": "drop", "depth": 0, "chains": [{"name": "INPUT", "rules": [{"conds": [], "target": ["x"]}]}]}
        lines = [
            {"kind": "define", "name": "a", "ruleset": old},
            {"kind": "define", "name": "b", "ruleset": new},
            *({**request, "old": "a", "new": "b"} for request in requests),
            # The names swapped, a name for one ruleset only, and a name that the session does not define
            {**first, "old": "b", "new": "a"},
            {**first, "old": "a"},
            {**first, "old": "c"},
            # A definition that does not decode keeps no name, and a new definition replaces the old one
            {"kind": "define", "name": "c", "ruleset": bad},
            {**first, "old": "c"},
            {"kind": "define", "name": "a", "ruleset": new},
            {**first, "old": "a", "new": "a"},
            {"kind": "define", "name": "d", "ruleset": old, "extra": 1},
        ]
        proc = subprocess.run(
            [str(symbolic.find_binary()), "--serve"],
            input="".join(json.dumps(line) + "\n" for line in lines), capture_output=True, encoding="utf-8", timeout=60,
        )  # fmt: skip
        answers = [self.untimed(json.loads(line)) for line in proc.stdout.splitlines()]
        self.assertEqual(len(answers), len(lines))
        self.assertEqual(answers[:2], [{"status": "defined", "name": "a"}, {"status": "defined", "name": "b"}])
        n = len(requests)
        for request, answer in zip(requests, answers[2 : 2 + n], strict=True):
            self.assertEqual(answer, self.untimed(ask(request)))
        swapped, one, unknown, bad_define, after_bad, redefined, same, extra = answers[2 + n :]
        self.assertEqual(swapped, self.untimed(ask({**first, "old": new, "new": old})))
        self.assertEqual(one, self.untimed(ask(first)))
        self.assertEqual(unknown["status"], "error")
        self.assertIn("old", unknown["reason"])
        self.assertEqual(bad_define["status"], "error")
        self.assertEqual(after_bad["status"], "error")
        self.assertEqual(redefined, {"status": "defined", "name": "a"})
        self.assertEqual(same, self.untimed(ask({**first, "old": new, "new": new})))
        self.assertEqual(extra["status"], "error")
        self.assertIn("extra", extra["reason"])

    def test_json_text(self) -> None:
        """A ruleset written once to text is sent as it is; its value is a new copy at each call."""
        self.addCleanup(symbolic.close_checkers)
        symbolic.close_checkers()
        request = self.requests()[1]
        written = {**request, "old": symbolic.JsonText.of(request["old"]), "new": symbolic.JsonText.of(request["new"])}
        self.assertEqual(symbolic.request_line(written), json.dumps(request))
        expected = self.untimed(symbolic.run_checker(request))
        self.assertEqual(self.untimed(symbolic.run_checker(written)), expected)
        self.assertEqual(self.untimed(symbolic.run_checker(written, keep=True)), expected)
        value = written["new"].value()
        value["chains"][0]["rules"].clear()
        self.assertEqual(written["new"].value(), request["new"])
        self.assertEqual(self.untimed(symbolic.run_checker(written, keep=True)), expected)

    def test_request_changed_in_place(self) -> None:
        """A request whose rulesets are changed in place after a first answer is answered for its new rulesets."""
        self.addCleanup(symbolic.close_checkers)
        symbolic.close_checkers()
        request = self.requests()[0]
        self.assertEqual(symbolic.run_checker(request, keep=True)["status"], "certified")
        request["new"]["chains"][0]["rules"].clear()
        self.assertEqual(self.untimed(symbolic.run_checker(request, keep=True)), self.untimed(symbolic.run_checker(request)))
        self.assertEqual(symbolic.run_checker(request, keep=True)["failure"], "ineffective")

    def test_cache_compares_decoded_inputs(self) -> None:
        """One live checker, several inputs: each answer is that of the inputs of its own request."""
        requests = self.requests()
        first, other = requests[0], requests[2]
        swapped = {**other, "old": first["new"], "new": first["old"]}
        empty = {**first, "new": {**first["new"], "chains": [{"name": "INPUT", "rules": []}]}}
        lines = [first, swapped, first, empty, first, {**first, "rulesets": "a"}]
        proc = subprocess.run(
            [str(symbolic.find_binary()), "--serve"],
            input="".join(json.dumps(line) + "\n" for line in lines), capture_output=True, encoding="utf-8", timeout=60,
        )  # fmt: skip
        answers = [self.untimed(json.loads(line)) for line in proc.stdout.splitlines()]
        for line, answer in zip(lines[:5], answers, strict=False):
            self.assertEqual(answer, self.untimed(ask(json.dumps(line) + "\n")))
        self.assertNotEqual(answers[0], answers[3])
        # A name for the rulesets is no longer part of the protocol
        self.assertEqual(answers[5]["status"], "error")
        self.assertIn("rulesets", answers[5]["reason"])

    def test_no_more_checkers_than_the_limit(self) -> None:
        self.addCleanup(symbolic.close_checkers)
        symbolic.close_checkers()
        size = symbolic._ServerPool.SIZE
        kept = []
        for port in range(size + 2):
            new = ruleset(rule("accept", TCP, ["dport", [[port, port]]]))
            request = {"kind": "firewall", "mode": "equiv", "main": "INPUT", "old": ruleset(), "new": new}
            self.assertEqual(symbolic.run_checker(request, keep=True)["status"], "counterexample")
            kept += [server for server in symbolic._POOL._servers.values() if server not in kept]
        self.assertEqual(len(kept), size + 2)
        self.assertEqual([server.proc is None for server in kept], [True, True] + [False] * size)


class TestRandomServe(unittest.TestCase):
    """Random sequences of requests on a few inputs: `--serve` gives the answers of single runs."""

    def requests(self) -> list[Json]:
        old, new = ruleset(), ruleset(rule("accept", TCP, WEB_PORT), rule("accept", TCP, SSH_PORT))
        common = {"mode": "evolution", "main": "INPUT", "old": old, "new": new}
        obligation = {"region": ["and", TCP, SSH_PORT], "allowed": ["drop"]}
        firewall = [
            {"kind": kind, **common, "delta": delta, "safety": safety, **extra}
            for kind in ("firewall", "firewall_stateful")
            # Two texts for the same region, and a witness region equal to the delta
            for delta in (["and", TCP, WEB_PORT], ["and", ["and", TCP, WEB_PORT]], ["all"])
            for safety in ([], [obligation])
            for extra in ({}, {"witness_region": ["and", TCP, SSH_PORT]}, {"valid": TCP})
        ] + [{"kind": "firewall", "mode": "equiv", "main": "INPUT", "old": a, "new": b} for a, b in ((old, new), (new, new))]
        one, two = ([{"path": "/", "kind": ["plain"], "return_status": code}] for code in (200, 403))
        nginx = [
            {"kind": "nginx", "mode": "evolution", "old": [one, one], "new": [one, two], "safety": [], "delta": delta, **extra}
            for delta in (["server", 1], ["server", 0], ["all"])
            for extra in ({}, {"witness_region": ["server", 1]})
        ] + [{"kind": "nginx", "mode": "equiv", "old": [a], "new": [b]} for a, b in ((one, two), (two, two))]
        # Intents about the same servers, between the requests that keep their evaluation
        change = {"server": [1], "from": [{"status": 200}], "to": [{"status": 403}]}
        intents = [
            {"kind": "nginx_intent", "old": [one, one], "new": [one, two], "intent": {"changes": [{**change, **extra}]}}
            for extra in ({}, {"server": [0]}, {"partial": True})
        ]  # fmt: skip
        return firewall + nginx + intents

    def test_random_sequences(self) -> None:
        requests = self.requests()
        alone = {json.dumps(r): TestServe.untimed(ask(r)) for r in requests}
        rng = random.Random(29)
        for _ in range(3):
            lines = [json.dumps(rng.choice(requests)) for _ in range(60)]
            proc = subprocess.run(
                [str(symbolic.find_binary()), "--serve"],
                input="".join(line + "\n" for line in lines), capture_output=True, encoding="utf-8", timeout=120,
            )  # fmt: skip
            self.assertEqual((proc.returncode, proc.stderr), (0, ""))
            answers = [TestServe.untimed(json.loads(line)) for line in proc.stdout.splitlines()]
            self.assertEqual(len(answers), len(lines))
            for line, answer in zip(lines, answers, strict=True):
                self.assertEqual(answer, alone[line], line[:80])
        self.assertGreater(len({a["status"] for a in alone.values()}), 1)


CLI_THEOREMS = [
    "DiffProve.Cli.run_sound",
    "DiffProve.Cli.run_refutes",
    "DiffProve.Cli.run_complete",
    "DiffProve.Cli.answer_sound",
    "DiffProve.Cli.answer_refutes",
    "DiffProve.Cli.answer_complete",
    "DiffProve.Cli.firewall_complete",
    "DiffProve.Cli.nginx_complete",
    "DiffProve.Cli.python_complete",
    "DiffProve.Cli.prepareFirewall_sound",
    "DiffProve.Cli.prepareFirewall_answerSound",
    "DiffProve.Cli.answerSound_stateful",
    "DiffProve.Cli.answerSound_complete",
    "DiffProve.Cli.evolutionVerdict_full",
    "DiffProve.Cli.answerDecisions_complete",
    "DiffProve.Cli.stateFindings_all",
    "DiffProve.Cli.firewallIntent_complete",
    "DiffProve.Cli.memoised_spec",
    "DiffProve.Cli.answerFirewall_spec",
    "DiffProve.Cli.answerCached_fst",
    "DiffProve.Cli.answerCached_valid",
    "DiffProve.Cli.runCached_fst",
    "DiffProve.Cli.runCached_valid",
    "DiffProve.Cli.firewall_counterexample_witness",
    "DiffProve.Cli.firewall_difference_witness",
    # The static fragments
    "DiffProve.Cli.prepareFirewall_reason_eq_none",
    "DiffProve.Cli.referencePrepared_reason_eq_none",
    "DiffProve.Cli.firewall_supported",
    "DiffProve.Cli.firewall_complete_static",
    "DiffProve.Cli.firewallIntent_supported",
    "DiffProve.Cli.firewallIntent_complete_static",
    "DiffProve.Cli.nginx_supported",
    "DiffProve.Cli.nginx_complete_static",
    "DiffProve.Cli.intentChecks_settled",
    "DiffProve.Cli.nginxIntent_supported",
    "DiffProve.Cli.nginxIntent_complete_static",
    "DiffProve.Cli.answer_supported_of_fragment",
    "DiffProve.Cli.answer_complete_fragment",
    "DiffProve.Cli.run_complete_fragment",
    "DiffProve.NginxSym.Tree.explore_some_of_static",
    "DiffProve.NginxSym.Tree.find_ne_of_static",
]


class TestCliSpecAxioms(unittest.TestCase):
    """The theorems on what `diffprove-check` prints use no axiom beyond the three of Lean."""

    def test_axiom_audit(self) -> None:
        source = "import DiffProve.CliSpec\n" + "".join(f"#print axioms {t}\n" for t in CLI_THEOREMS)
        env = os.environ.copy()
        env["PATH"] = os.pathsep.join([str(Path.home() / ".elan" / "bin"), env.get("PATH", "")])
        proc = subprocess.run(
            capped_lean_command(["--stdin"]), cwd=Path(__file__).resolve().parent.parent / "lean_core", env=env,
            input=source, text=True, capture_output=True, timeout=300,
        )  # fmt: skip
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        text = " ".join(proc.stdout.split())
        for theorem in CLI_THEOREMS:
            match = re.search(rf"'{re.escape(theorem)}' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
            self.assertIsNotNone(match, f"no axiom line for {theorem} in:\n{proc.stdout}")
            assert match is not None
            used = {a.strip() for a in (match.group(2) or "").split(",") if a.strip()}
            self.assertEqual(used - {"propext", "Classical.choice", "Quot.sound"}, set(), theorem)

    def test_no_sorry(self) -> None:
        root = Path(__file__).resolve().parent.parent / "lean_core" / "DiffProve"
        for name in ("Cli", "CliSpec"):
            text = (root / f"{name}.lean").read_text(encoding="utf-8")
            for word in ("sorry", "native_decide", "axiom "):
                self.assertNotIn(word, text, f"{name}.lean")


def ask_fragment(request: Json) -> Json:
    """The answer of the program with `--fragment`: the key `fragment` is `Request.fragment`."""
    proc = subprocess.run(
        [str(symbolic.find_binary()), "--fragment"], input=json.dumps(request), capture_output=True,
        encoding="utf-8", timeout=120,
    )  # fmt: skip
    return json.loads(proc.stdout)


class TestStaticFragment(unittest.TestCase):
    """
    The static fragment (`Request.fragment`, `CliSpec.run_complete_fragment`) implies that the answer is
    not `unsupported`, on random rulesets and sites; the requests that are `unsupported` are outside it,
    and it is the run-time condition exactly for the firewall (`prepareFirewall_reason_eq_none`).
    """

    def check(self, request: Json, expected: bool | None = None) -> Json:
        answer = ask_fragment(request)
        if answer["fragment"]:
            self.assertNotEqual(answer["status"], "unsupported", answer)
        if expected is not None:
            self.assertEqual(answer["fragment"], expected, answer)
        return answer

    def test_firewall_is_the_run_time_condition(self) -> None:
        for kind, seeds in (("firewall", range(60)), ("firewall_stateful", range(1000, 1060))):
            for seed in seeds:
                case = RandomRulesets(seed, kind == "firewall_stateful")
                ir1, ir2 = case.pair()
                ids = firewall.environment_table(ir1, ir2)
                models = {name: firewall.ruleset_to_json(ir, 1, ids) for name, ir in (("old", ir1), ("new", ir2))}
                with self.subTest(kind=kind, seed=seed):
                    answer = self.check({"kind": kind, "mode": "equiv", "main": "INPUT", **models})
                    self.assertEqual(answer["fragment"], answer["status"] != "unsupported")
        each, plain = ruleset(rule("accept", ["opaque_each", 0])), ruleset()
        for kind, old, new in (
            ("firewall", plain, ruleset(rule("accept", ["limit", 0]))),
            ("firewall_stateful", each, plain),
            ("firewall", plain, ruleset({"conds": [], "target": ["jump", "missing"]})),
            ("firewall", plain, {**ruleset({"conds": [], "target": ["jump", "a"]}, a=[]), "depth": 0}),
        ):  # fmt: skip
            with self.subTest(kind=kind, old=old, new=new):
                answer = self.check({"kind": kind, "mode": "equiv", "main": "INPUT", "old": old, "new": new}, False)
                self.assertEqual(answer["status"], "unsupported")

    def test_nginx_random_sites(self) -> None:
        inside = 0
        for case_class, seeds in ((RandomSites, range(2000, 2040)), (RandomCaptureSites, range(4000, 4020))):
            for seed in seeds:
                case = case_class(seed)
                ir1, ir2 = case.pair()
                ids = nginx._IdTable()
                models = {
                    name: [[nginx.location_to_json(loc, ids) for loc in server.routes] for server in ir.servers]
                    for name, ir in (("old", ir1), ("new", ir2))
                }
                with self.subTest(sites=case_class.__name__, seed=seed):
                    inside += self.check({"kind": "nginx", "mode": "equiv", **models})["fragment"]
                    self.check({**models, "kind": "nginx", "mode": "evolution", "delta": case.region(), "safety": []})
        # Sites without file nor uninterpreted pattern are all in the fragment
        self.assertGreaterEqual(inside, 40)

    def test_unsupported_nginx_is_outside(self) -> None:
        plain = {"path": "/", "kind": ["plain"]}
        inside = ["seq", ["lit", "a"], ["seq", ["bol"], ["lit", "b"]]]
        everything = ["rep", ["cls", True, []], 0, None, True]
        rewrite = {"program": [["rewrite", ["group", 1, everything], [["lit", "/new"], ["capture", 1]], ["last"]]]}
        for extra in (
            rewrite, {"program": [["set", "x", [["requestUri"]]]]}, {"kind": ["pattern", inside, False]},
            {"try_files": [[], ["uri", [["uri"]]]]},
        ):  # fmt: skip
            with self.subTest(extra=extra):
                models = {"kind": "nginx", "old": [[plain]], "new": [[{**plain, **extra}]]}
                for mode in ({"mode": "equiv"}, {"mode": "evolution", "delta": ["all"], "safety": []}):
                    answer = self.check({**models, **mode}, False)
                    self.assertEqual(answer["status"], "unsupported")


BUCKET, LIST = ("limit --limit 5/min", 1), ("recent --name A", 1)
LOW_BITS = 0xFFFFFFFC               # keeps all the bits of a mark but the two that the rules test

Change = Callable[[Packet], Packet]


def having(**fields: Any) -> Change:
    return lambda p: replace(p, **fields)


def attribute(name: str, value: int) -> Change:
    return lambda p: p.with_attribute(name, value)


def hits(inside: int, outside: int, same_ttl: bool) -> Change:
    """Hits in the window of 10 seconds of the conditions below, and before it."""
    return lambda p: p.with_recent(LIST, p.src_ip, [10] * inside + [11] * outside, same_ttl)


OPAQUE = (("policy --dir in --pol ipsec", 1), ("policy --dir in --pol none", 1))

# Name -> conditions, and one packet change for each class of values that they can tell apart
FIELDS: dict[str, tuple[list[Condition], list[Change]]] = {
    "src": ([Condition("src", (1, 2)), Condition("src", (2, 3))], [having(src_ip=n) for n in range(5)]),
    "dst": ([Condition("dst", (5, 7))], [having(dst_ip=n) for n in (4, 5)]),
    "dport": (
        [Condition("dport", (((80, 81),),)), Condition("dport", (((81, 81), (443, 443)),))],
        [having(dst_port=n) for n in (0, 80, 81, 443)],
    ),
    "sport": ([Condition("sport", (((53, 53),),))], [having(src_port=n) for n in (52, 53)]),
    "proto": ([Condition("proto", (6,)), Condition("proto", (17,))], [having(proto=n) for n in (1, 6, 17)]),
    # `eth+` is every name that starts with `eth`, and `eth1+` is inside it
    "interface": (
        [Condition("in_iface", ("lan", False)), Condition("out_iface", ("wan", False)),
         Condition("in_iface", ("eth", True)), Condition("in_iface", ("eth0", False)),
         Condition("in_iface", ("eth1", True)), Condition("out_iface", ("tun", True))],
        [having(in_iface=i, out_iface=o) for i in ("", "lan", "eth", "eth0", "eth1", "et") for o in ("", "wan", "tun0")],
    ),
    "state": (
        [Condition("state", (("new",),)), Condition("state", (("established", "related"),))],
        [having(conn_state=s) for s in ("new", "related", "invalid")],
    ),
    "flags": ([Condition("tcp_flags", (3, 1)), Condition("tcp_flags", (2, 2))], [having(tcp_flags=n) for n in range(4)]),
    "icmp": (
        [Condition("icmp", (8, None)), Condition("icmp", (8, 1))],
        [having(icmp_type=t, icmp_code=c) for t, c in ((0, 0), (8, 0), (8, 1))],
    ),
    "mac": ([Condition("has_src_mac"), Condition("src_mac", (1,))], [having(src_mac=m) for m in (None, 1, 2)]),
    # Uninterpreted tests: each holds or not, the same in V1 and V2
    "opaque": (
        [Condition("opaque", OPAQUE[0]), Condition("opaque", OPAQUE[1])],
        [having(true_opaque=frozenset((key, ()) for key in keys)) for keys in ((), OPAQUE[:1], OPAQUE[1:], OPAQUE)],
    ),
}  # fmt: skip
SETS = (("ip set s", 1), ("ip set t", 1))


def members(p: Packet, in_s: bool, in_t: bool, short: bool = False) -> Packet:
    """
    Whether the sets hold the elements that the conditions below read. `short`: each set has one
    dimension more than the flags of the rules, so that the kernel never matches nor changes it.
    """
    ports = ((SETS[0], (False, False)), (SETS[1], (False, True, False))) if short else ((SETS[1], (False, True)),)
    p = replace(p, set_ports=ports)
    p = p.with_set_member(SETS[0], p.set_key(SETS[0], (True,)), in_s)
    return p.with_set_member(SETS[1], p.set_key(SETS[1], (False, True)), in_t)


STATEFUL_FIELDS: dict[str, tuple[list[Condition], list[Change]]] = {
    "marks": (
        [Condition("mark", (3, 1)), Condition("mark", (2, 2)), Condition("connmark", (3, 1)), Condition("connmark", (1, 1))],
        # The state of the connection tells whether it has a mark
        [having(mark=m, connmark=c, conn_state=s) for m in range(4) for c in range(4) for s in ("new", "invalid")],
    ),
    # One token more than the rules below can take
    "tokens": ([Condition("limit", BUCKET)], [lambda p, n=n: p.with_tokens(BUCKET, n) for n in range(8)]),
    "recent": (
        [
            Condition("recent", ("check", LIST, False, firewall.MAX_U32, 10, 1, False)),
            Condition("recent", ("check", LIST, False, firewall.MAX_U32, None, 2, False)),
            Condition("recent", ("check", LIST, False, firewall.MAX_U32, 10, 2, True)),
            Condition("recent", ("update", LIST, False, firewall.MAX_U32, 10, 1, False)),
            Condition("recent", ("set", LIST, False, firewall.MAX_U32, None, 1, False)),
            Condition("recent", ("remove", LIST, False, firewall.MAX_U32, None, 1, False)),
        ],
        [hits(i, o, ttl) for i in range(3) for o in range(3) for ttl in (False, True)],
    ),
    "owner": (
        [Condition("attr_in", ("uid", ((1000, 1000),))), Condition("attr_in", ("socket", ((1, 1),)))],
        [attribute("socket", 0), attribute("socket", 1), attribute("uid", 1000), attribute("uid", 1001)],
    ),
    # The set `s` of addresses and the set `t` of (address, port) elements, read and changed by rules
    "sets": (
        [Condition("in_set", (SETS[0], (True,))), Condition("in_set", (SETS[1], (False, True)))],
        [lambda p, a=a, b=b: members(p, a, b) for a in (False, True) for b in (False, True)]
        + [lambda p: members(p, False, False, short=True)],
    ),
    "header": (
        [Condition("attr_in", ("ttl", ((0, 5),))), Condition("attr_bits", ("tos", 3, 1)), Condition("attr_any_bit", ("tos", 2))],
        [lambda p, t=t, b=b: p.with_attribute("ttl", t).with_attribute("tos", b) for t in (5, 6) for b in range(4)],
    ),
}  # fmt: skip
SET_EFFECTS = [
    ("set_member", SETS[0], (True,), True), ("set_member", SETS[0], (True,), False),
    ("set_member", SETS[1], (False, True), True),
]  # fmt: skip
EFFECTS = [
    ("mark", 0, 1), ("mark", LOW_BITS, 2), ("mark", firewall.MAX_U32, 3), ("connmark", 0, 1), ("save_mark", 0, 3),
    ("save_mark", LOW_BITS, 1), ("restore_mark", 0, 3), ("restore_mark", LOW_BITS, 2),
]  # fmt: skip


class RandomRulesets:
    def __init__(self, seed: int, stateful: bool) -> None:
        self.random = random.Random(seed)
        names = self.random.sample(sorted(FIELDS), 2)
        if stateful:
            names.append(self.random.choice(sorted(STATEFUL_FIELDS)))
        self.effects = EFFECTS if "marks" in names else SET_EFFECTS if "sets" in names else []
        fields = [{**FIELDS, **STATEFUL_FIELDS}[name] for name in names]
        # The conditions on the state come first, so that they are frequent
        self.conditions = [cond for conditions, _ in reversed(fields) for cond in conditions]
        # Regions only test the header; an opaque test has another form in a region
        self.headers = [cond for conditions, _ in fields[:2] for cond in conditions if cond.kind != "opaque"]
        base = Packet(1, 80, 6)
        self.universe = []
        for changes in itertools.product(*(changes for _, changes in fields)):
            packet = base
            for change in changes:
                packet = change(packet)
            if packet.is_valid():
                self.universe.append(packet)
        self.universe = list(dict.fromkeys(self.universe))

    def condition(self) -> Condition:
        cond = self.random.choice(self.conditions)
        return replace(cond, negated=self.random.random() < 0.25)

    def rule(self, calls: bool) -> FwRule:
        conditions = tuple(self.condition() for _ in range(self.random.choice((0, 1, 1, 2))))
        if self.effects and self.random.random() < 0.5:
            return FwRule(conditions, "continue", effect=self.random.choice(self.effects))
        action = self.random.choice(("accept", "drop", "reject", "return", "continue", *(("jump", "goto") if calls else ())))
        return FwRule(conditions, action, callee="a" if action in ("jump", "goto") else "")

    def pair(self) -> tuple[FirewallIR, FirewallIR]:
        """A ruleset, and the same one with at most two edits."""
        chains = {
            "INPUT": [self.rule(calls=True) for _ in range(self.random.randint(1, 3))],
            "a": [self.rule(calls=False) for _ in range(self.random.randint(0, 2))],
        }
        edited = {name: list(rules) for name, rules in chains.items()}
        for _ in range(self.random.choice((0, 1, 2, 2))):
            name = self.random.choice(("INPUT", "a"))
            rules = edited[name]
            position = self.random.randint(0, len(rules))
            rules[position : position + self.random.randint(0, 1)] = [self.rule(name == "INPUT")] * self.random.randint(0, 1)
        policy = self.random.choice(firewall.ACTIONS)
        return tuple(FirewallIR("INPUT", {"INPUT": policy}, c, ("a",), 1) for c in (chains, edited))

    def region(self) -> list[Any]:
        leaves = [[cond.kind, *cond.args] for cond in self.random.sample(self.headers, min(2, len(self.headers)))]
        leaves = [["not", leaf] if self.random.random() < 0.3 else leaf for leaf in leaves]
        return self.random.choice((["all"], leaves[0], ["and", *leaves], ["or", *leaves]))


# `--ctstate SNAT` (16) and `DNAT` (32): the status bits of a tracked connection, or the state. The
# statuses have other bits too, so that the checker cannot rely on the low ones only.
NAT_FIELD = (
    [Condition("state_or_nat", (("established",), 32)), Condition("state_or_nat", ((), 16)),
     Condition("state_or_nat", (("new", "related"), 48))],
    [lambda p, s=s, v=v: replace(p, conn_state=s).with_attribute("ctStatus", v)
     for s in ("new", "established", "invalid") for v in (0, 16, 32, 48, 2**31 + 32, 2**20 + 65)],
)  # fmt: skip


class NatRulesets(RandomRulesets):
    """Random rulesets whose conditions on the state are `--ctstate` with SNAT and DNAT."""

    def __init__(self, seed: int, stateful: bool) -> None:
        with mock.patch.dict(STATEFUL_FIELDS, {"nat": NAT_FIELD}, clear=True):
            super().__init__(seed, stateful)


class SetRulesets(RandomRulesets):
    """Random rulesets that read and change two ip sets."""

    def __init__(self, seed: int, stateful: bool) -> None:
        with mock.patch.dict(STATEFUL_FIELDS, {"sets": STATEFUL_FIELDS["sets"]}, clear=True):
            super().__init__(seed, stateful)


class TestAgainstEnumeration(unittest.TestCase):
    def compare(self, answer: Json, found: dict[str, Any], inputs: int) -> Counter:
        """Check the obligations of an answer against the sets of inputs found by the enumeration."""
        obligations = answer["obligations"]
        for entry, violations in zip(obligations["safety"], found["safety"], strict=True):
            self.assertEqual(entry["holds"], not violations)
        self.assertEqual(obligations["effectiveness"]["holds"], bool(found["effects"]))
        self.assertEqual(obligations["non_regression"]["holds"], not found["regressions"])
        failure = None
        if any(found["safety"]):
            failure = "safety"
        elif not found["effects"]:
            failure = "ineffective"
        elif found["regressions"]:
            failure = "regression"
        self.assertEqual(answer.get("failure"), failure)
        self.assertEqual(answer["status"], "counterexample" if failure else "certified")
        return Counter({failure or "certified": 1, "inputs": inputs})

    def check_firewall(self, kind: str, seeds: range, case_class: type[RandomRulesets] = RandomRulesets) -> None:
        verdicts: Counter = Counter()
        for seed in seeds:
            case = case_class(seed, kind == "firewall_stateful")
            ir1, ir2 = case.pair()
            ids = firewall.environment_table(ir1, ir2)
            decisions = [(p, ir1.evaluate(p)[0], ir2.evaluate(p)[0]) for p in case.universe]
            # The stateful checker compares the decision and the persistent state that each version leaves
            full = kind == "firewall_stateful"
            results = [(p, ir1.evaluate_full(p), ir2.evaluate_full(p)) for p in case.universe] if full else decisions
            models = {"kind": kind, "main": "INPUT"}
            models |= {name: firewall.ruleset_to_json(ir, 1, ids) for name, ir in (("old", ir1), ("new", ir2))}

            def confirm(entry: Json) -> Packet:
                packet = symbolic.decode_packet(entry["packet"], ids)
                self.assertTrue(packet.is_valid())
                self.assertEqual((ir1.evaluate(packet)[0], ir2.evaluate(packet)[0]), (entry["old"], entry["new"]))
                return packet

            with self.subTest(kind=kind, seed=seed):
                answer = ask({**models, "mode": "equiv"})
                differing = [p for p, before, after in results if before != after]
                self.assertEqual(answer["status"], "counterexample" if differing else "certified")
                if differing:
                    packet = confirm(answer)
                    if full:
                        self.assertNotEqual(ir1.evaluate_full(packet), ir2.evaluate_full(packet))
                    else:
                        self.assertNotEqual(answer["old"], answer["new"])

                delta, inside = case.region(), symbolic.is_packet_in_region
                count = case.random.choice((0, 0, 1, 2))
                safety = [(case.region(), case.random.sample(firewall.ACTIONS, 2)) for _ in range(count)]
                answer = ask({
                    **models, "mode": "evolution", "delta": delta,
                    "safety": [{"region": region, "allowed": allowed} for region, allowed in safety],
                })  # fmt: skip
                verdicts += self.compare(answer, {
                    "safety": [
                        [p for p, _, after in decisions if inside(region, p) and after not in allowed]
                        for region, allowed in safety
                    ],
                    "effects": [p for p in differing if inside(delta, p)],
                    # Without `state_changes`, the persistent state must not change in the delta either
                    "regressions": [p for p, before, after in results if before != after and not inside(delta, p)]
                    + [p for p, before, after in results if full and inside(delta, p) and before[1] != after[1]],
                }, len(decisions))  # fmt: skip
                obligations = answer["obligations"]
                for (region, allowed), entry in zip(safety, obligations["safety"], strict=True):
                    if not entry["holds"]:
                        self.assertTrue(inside(region, confirm(entry)))
                        self.assertNotIn(entry["new"], allowed)
                if obligations["effectiveness"]["holds"]:
                    self.assertTrue(inside(delta, confirm(obligations["effectiveness"])))
                if not obligations["non_regression"]["holds"]:
                    packet = confirm(obligations["non_regression"])
                    if full and inside(delta, packet):
                        self.assertNotEqual(ir1.evaluate_full(packet)[1], ir2.evaluate_full(packet)[1])
                    else:
                        self.assertFalse(inside(delta, packet))
        print(f"\n{kind}: {len(seeds)} random evolutions, {dict(verdicts)}")
        for verdict in ("certified", "safety", "ineffective", "regression"):
            self.assertGreater(verdicts[verdict], 0)

    def test_stateless_firewall(self) -> None:
        self.check_firewall("firewall", range(200))

    def test_stateful_firewall(self) -> None:
        self.check_firewall("firewall_stateful", range(1000, 1200))

    def test_stateful_firewall_nat_states(self) -> None:
        """`--ctstate SNAT` and `DNAT` (`statesOrStatus`), which only the stateful checker decides."""
        self.check_firewall("firewall_stateful", range(5000, 5100), NatRulesets)

    def test_stateful_firewall_ip_sets(self) -> None:
        """`-m set` and SET targets, whose changes the stateful checker compares."""
        self.check_firewall("firewall_stateful", range(6000, 6100), SetRulesets)

    def check_nginx(self, seeds: range, case_class: type[RandomSites]) -> Counter:
        verdicts: Counter = Counter()
        for seed in seeds:
            case = case_class(seed)
            ir1, ir2 = case.pair()
            ids = nginx._IdTable()
            models = {"kind": "nginx"}
            models |= {
                name: [[nginx.location_to_json(loc, ids) for loc in server.routes] for server in ir.servers]
                for name, ir in (("old", ir1), ("new", ir2))
            }

            def evaluate(raw: Json) -> tuple[Json, Json]:
                return tuple(symbolic.outcome_to_json(symbolic.evaluate_request(ir, raw, ids), ids) for ir in (ir1, ir2))

            def confirm(entry: Json, violations: list[Json]) -> Json:
                """Evaluate an example again. It joins those of a universe that is not conclusive."""
                self.assertEqual(evaluate(entry["request"]), (entry["old"], entry["new"]))
                if not violations and not case.conclusive:
                    verdicts["outside the universe"] += 1
                    violations.append(entry["request"])
                return entry["request"]

            def accepted(outcome: Json, allowed: list[Any]) -> bool:
                return not outcome["via"] and [outcome["kind"], outcome["value"], outcome["ctx"]] in allowed

            with self.subTest(sites=case_class.__name__, seed=seed):
                outcomes = [(raw, *evaluate(raw)) for raw in case.worlds((ir1, ir2), ids)]
                differing = [raw for raw, before, after in outcomes if before != after]
                answer = ask({**models, "mode": "equiv"})
                self.assertNotEqual(answer["status"], "unsupported", answer)
                if answer["status"] == "counterexample":
                    confirm(answer, [*differing])
                    self.assertNotEqual(answer["old"], answer["new"])
                if case.conclusive or differing:
                    self.assertEqual(answer["status"], "counterexample" if differing else "certified", answer)

                delta, inside = case.region(), symbolic.is_in_request_region
                safety = [(case.safety_region(), case.allowed()) for _ in range(case.random.choice((0, 0, 1, 2)))]
                answer = ask({
                    **models, "mode": "evolution", "delta": delta,
                    "safety": [{"region": region, "allowed": allowed} for region, allowed in safety],
                })  # fmt: skip
                self.assertNotEqual(answer["status"], "unsupported", answer)
                found = {
                    "safety": [
                        [raw for raw, _, after in outcomes if inside(region, raw) and not accepted(after, allowed)]
                        for region, allowed in safety
                    ],
                    "effects": [raw for raw in differing if inside(delta, raw)],
                    "regressions": [raw for raw in differing if not inside(delta, raw)],
                }
                obligations = answer["obligations"]
                for (region, allowed), entry, violations in zip(safety, obligations["safety"], found["safety"], strict=True):
                    if not entry["holds"]:
                        self.assertTrue(inside(region, confirm(entry, violations)))
                        self.assertFalse(accepted(entry["new"], allowed))
                if obligations["effectiveness"]["holds"]:
                    self.assertTrue(inside(delta, confirm(obligations["effectiveness"], found["effects"])))
                if not obligations["non_regression"]["holds"]:
                    self.assertFalse(inside(delta, confirm(obligations["non_regression"], found["regressions"])))
                verdicts += self.compare(answer, found, len(outcomes))
        print(f"\n{case_class.__name__}: {len(seeds)} random evolutions, {dict(verdicts)}")
        for verdict in ("certified", "safety", "ineffective", "regression"):
            self.assertGreater(verdicts[verdict], 0)
        return verdicts

    def test_nginx(self) -> None:
        self.check_nginx(range(2000, 2150), RandomSites)

    def test_nginx_worlds(self) -> None:
        """Files, uninterpreted patterns and other methods, in every world that the paths can tell apart."""
        verdicts = self.check_nginx(range(3000, 3150), RandomWorldSites)
        # The paths of the universe show nearly every difference, so a missed one would be seen
        self.assertLess(verdicts["outside the universe"], 15)

    def test_nginx_captures(self) -> None:
        """Replacements that contain the end of the path, for paths with `?`, newlines and double slashes."""
        self.check_nginx(range(4000, 4060), RandomCaptureSites)


# --- Exhaustive enumeration, nginx ------------------------------------------------------------

PREFIXES = ("/", "/a", "/ab")


def paths() -> list[str]:
    """
    One path for each combination of the tests below: the prefixes and exact paths of the locations,
    and the patterns `^/a`, `b$` and, ignoring case, `B$`, among the paths that a client can send
    (`Cli.sendable`: no empty segment but the last one, since nginx merges the slashes). A path of more
    than three characters is like its first three, then `a`, then its last one, so five characters are
    enough, among `/`, `a`, `b` and `B`. Any other character is like `a`, or like `/` where `a` would
    continue a prefix.
    """
    found: dict[tuple[bool, ...], str] = {}
    for length in range(6):
        for letters in itertools.product("/abB", repeat=length):
            path = "".join(letters)
            if "//" in path:
                continue
            tests = [path.startswith(p) for p in PREFIXES] + [path == p for p in PREFIXES]
            tests += [path.endswith("b"), path.endswith("B")]
            found.setdefault(tuple(tests), path)
    return list(found.values())


# The limits are 10 bytes, the access rules are about the addresses 5 to 9, and `limit_except` names
# GET, which includes HEAD, or PROPFIND. POST is accepted by the static module and PUT is not.
NGINX_VALUES: dict[str, list[Any]] = {
    "path": paths(), "method": ["GET", "HEAD", "POST", "PUT", "PROPFIND"], "body_size": [10, 11],
    "has_auth": [False, True], "has_content_length": [False, True], "client_address": [4, 5],
}  # fmt: skip
UPSTREAMS = ("http://one.example.com", "http://two.example.com")
EMPTY_WORLD: Json = {"files": [], "directories": [], "matching": [], "matching_at": []}


class Unanswered(Exception):
    """A question to the environment that a world does not answer yet."""


@dataclass(frozen=True)
class Probe(nginx.Request):
    """A request whose environment answers only the questions of `answers`."""

    answers: dict[tuple[Any, ...], bool] = field(default_factory=dict)

    def ask(self, *question: Any) -> bool:
        if question not in self.answers:
            raise Unanswered(question)
        return self.answers[question]

    def is_file(self, path: str) -> bool:
        return not path.endswith("/") and self.ask("files", path)

    def is_dir(self, path: str) -> bool:
        return self.ask("directories", path.rstrip("/"))

    def oracle(self, state: nginx._State) -> Any:
        return Matches(self, state)


@dataclass(frozen=True)
class Matches:
    probe: Probe
    state: nginx._State

    def __contains__(self, key: nginx.RegexKey) -> bool:
        if self.state.internal:
            return self.probe.ask("matching_at", key, self.state.uri)
        return self.probe.ask("matching", key)


def worlds_of(raw: Json, irs: tuple[NginxIR, ...], ids: nginx._IdTable) -> Iterator[Json]:
    """The request in each world that its evaluations tell apart: one for each sequence of answers."""
    base = vars(symbolic.decode_request({**raw, **EMPTY_WORLD}, ids))
    pending: list[dict[tuple[Any, ...], bool]] = [{}]
    while pending:
        answers = pending.pop()
        probe = Probe(**base, answers=answers)
        try:
            for ir in irs:
                if raw["server"] < len(ir.servers):
                    ir.servers[raw["server"]].evaluate(probe, uri=raw["path"])
        except Unanswered as missing:
            pending += [{**answers, missing.args[0]: value} for value in (False, True)]
            continue
        world: Json = {name: [] for name in EMPTY_WORLD}
        for (name, *rest), value in answers.items():
            if value and name in ("files", "directories"):
                world[name].append(rest[0])
            elif value:
                number = ids.regex(rest[0])
                world[name].append([number, rest[1]] if name == "matching_at" else number)
        yield {**raw, **world}


class RandomSites:
    """One or two servers without file nor uninterpreted pattern."""

    values = NGINX_VALUES
    conclusive = True       # each request is like some element of the universe
    edits = ("max_body_bytes", "upstream", "require_auth", "rules", "context", "error_pages")

    def __init__(self, seed: int) -> None:
        self.random = random.Random(seed)

    def universe(self, servers: int) -> Iterator[Json]:
        for server, *values in itertools.product(range(servers + 1), *self.values.values()):
            yield {**dict(zip(self.values, values, strict=True)), "server": server}

    def worlds(self, irs: tuple[NginxIR, NginxIR], ids: nginx._IdTable) -> Iterator[Json]:
        for raw in self.universe(max(len(ir.servers) for ir in irs)):
            yield {**raw, **EMPTY_WORLD}

    def maybe(self, value: Any, default: Any, probability: float = 0.25) -> Any:
        return value if self.random.random() < probability else default

    def location(self, kind: str, path: str) -> NginxLocation:
        choose, maybe = self.random.choice, self.maybe
        rules = (AccessRule(choose((True, False)), (5, 9)), AccessRule(choose((True, False))))
        target = choose((("uri", choose(PREFIXES)), ("named", "x"), ("redirect", 302, "page")))
        rewrite = (
            "rewrite", nginx.parse_regex(choose(("^/a", "b$"))), (("lit", choose(PREFIXES)),),
            choose(("next", "last", "stop", "redirect")), 301, "moved",
        )  # fmt: skip
        return NginxLocation(
            path, kind,
            max_body_bytes=maybe(10, None, 0.4),
            require_auth=maybe(True, False),
            upstream=maybe(choose(UPSTREAMS), None, 0.6),
            return_status=maybe(choose((200, 403)), None, 0.15),
            opaque=maybe(True, False, 0.05),
            context=maybe("text", ""),
            internal=maybe(True, False, 0.15),
            rules=maybe(rules, ()),
            satisfy_any=maybe(True, False),
            limit_except=maybe(
                LimitExcept(choose((("GET", "HEAD"), ("PROPFIND",))), rules[:1], choose((True, False))), None, 0.15
            ),
            program=maybe((rewrite,), maybe((("ret", 403, "refused", True),), (), 0.1), 0.2),
            error_pages=maybe((ErrorPage((401, 403, 404, 413), target),), (), 0.3),
            hop_context=maybe("hop", ""),
        )  # fmt: skip

    def places(self) -> list[tuple[str, str]]:
        places = [(nginx.EXACT, path) for path in PREFIXES]
        places += [(self.random.choice((nginx.PREFIX, nginx.NO_REGEX)), path) for path in PREFIXES]
        return [*places, (nginx.REGEX, "^/a"), (nginx.REGEX_NOCASE, "B$"), (nginx.NAMED, "x")]

    def server_pair(self) -> tuple[NginxServer, NginxServer]:
        locations = [self.location(*place) for place in self.random.sample(self.places(), self.random.randint(1, 4))]
        edited = list(locations)
        for _ in range(self.random.choice((0, 1, 2, 2))):
            index = self.random.randrange(len(edited))
            old = edited[index]
            new = self.location(old.kind, old.path_prefix)
            name = self.random.choice(self.edits)
            edited[index] = replace(old, **{name: getattr(new, name)})
        return NginxServer(locations), NginxServer(edited)

    def pair(self) -> tuple[NginxIR, NginxIR]:
        pairs = [self.server_pair() for _ in range(self.random.choice((1, 1, 2)))]
        before, after = (NginxIR([pair[side] for pair in pairs]) for side in (0, 1))
        if len(pairs) > 1 and self.random.random() < 0.2:
            after.servers.pop()
        return before, after

    def region(self) -> list[Any]:
        leaves = [
            ["path", self.random.choice(PREFIXES)], ["path_prefix", self.random.choice(PREFIXES)],
            ["has_auth", False], ["has_content_length", True], ["body_size", 11, None], ["body_size", 0, 10],
            ["method", ["GET", "HEAD"]], ["method", ["PROPFIND"]], ["server", 0], ["client_address", 5, 9],
        ]  # fmt: skip
        first, second = self.random.sample(leaves, 2)
        return self.random.choice((["all"], first, ["not", first], ["and", first, second], ["or", first, ["not", second]]))

    def safety_region(self) -> list[Any]:
        """Nearly always about a server that exists: the other indices have no acceptable outcome."""
        region = self.region()
        return region if self.random.random() < 0.1 else ["and", ["server", 0], region]

    def allowed(self) -> list[Any]:
        outcomes = [["status", code, 0] for code in (200, 401, 403, 404, 405, 413)]
        outcomes += [["proxy_pass", upstream, 0] for upstream in UPSTREAMS]
        return outcomes if self.random.random() < 0.6 else self.random.sample(outcomes, 4)


class RandomWorldSites(RandomSites):
    """
    Locations whose outcome depends on the files, on an uninterpreted pattern or on any method. Two names
    of files are equal for a few paths only, so the universe is not proved to be conclusive: what the
    enumeration finds has to be found by the checker, and what the checker finds has to be confirmed.
    """

    values = {
        "path": ["/", "/a", "/ab", "/a/", "/b", "/a/b", "/a/index.html", "/index.html", "/b.html", "/b/", "/ab/", "b"],
        "method": ["GET", "HEAD", "POST", "PROPFIND", "LOCK"], "body_size": [10, 11], "has_auth": [False, True],
        "has_content_length": [True], "client_address": [4, 5],
    }  # fmt: skip
    conclusive = False
    edits = ("root", "index", "try_files", "program", "limit_except", "error_pages", "upstream")

    def worlds(self, irs: tuple[NginxIR, NginxIR], ids: nginx._IdTable) -> Iterator[Json]:
        for raw in self.universe(max(len(ir.servers) for ir in irs)):
            yield from worlds_of(raw, irs, ids)

    def places(self) -> list[tuple[str, str]]:
        places = [(self.random.choice((nginx.EXACT, nginx.PREFIX, nginx.NO_REGEX)), path) for path in (*PREFIXES, "/a/")]
        return [*places, (nginx.PREFIX, "/"), (nginx.REGEX, "\\bq"), (nginx.REGEX, "b$"), (nginx.NAMED, "x")]

    def location(self, kind: str, path: str) -> NginxLocation:
        choose, maybe = self.random.choice, self.maybe
        uri, page = ("uri",), (("lit", "/index.html"),)
        texts = ((uri,), (("lit", "/srv"), uri), (("lit", "/srv/a"),), (uri, ("lit", ".html")))
        tests = (
            *((what, choose(texts)) for what in ("file", "dir", "entry")),
            ("equal", (("method",),), (("lit", choose(("GET", "PROPFIND"))),)),
        )
        condition = (("branch", choose((True, False)), choose(tests), 1), ("ret", 403, "", choose((True, False))))
        rewrite = ("rewrite", nginx.parse_regex("b$"), page, choose(("last", "stop")), 0, "")
        candidates = ((choose(texts), choose((True, False))), ((uri,), False))
        fallback = choose((("code", 404), ("uri", page), ("named", "x")))
        target = choose((("uri", "/index.html"), ("named", "x"), ("redirect", 302, "page")))
        return NginxLocation(
            path, kind,
            max_body_bytes=None,
            upstream=maybe(choose(UPSTREAMS), None, 0.2),
            root=maybe(choose((Root("/srv"), Root("/alias/", len(path)))), None, 0.7),
            index=choose((("index.html",), ("b", "index.html"), ("/b",))),
            try_files=maybe(TryFiles(candidates[choose((0, 1)) :], fallback), None, 0.3),
            program=maybe(choose((condition, (rewrite,))), (), 0.3),
            limit_except=maybe(LimitExcept(choose((("GET",), ("GET", "PROPFIND"))), (AccessRule(False),), False), None, 0.2),
            error_pages=maybe((ErrorPage((403, 404), target),), (), 0.2),
        )  # fmt: skip


# --- Every condition of the firewall frontend -------------------------------------------------


class RandomCaptureSites(RandomWorldSites):
    """Locations with a file whose name comes from a capture."""

    values = {
        **RandomWorldSites.values,
        "path": ["/", "/a", "/a/", "/a/b", "/a//b", "/a/b/a", "/a/b?a", "/a/b\n", "/a/b\na", "/a\nb", "/ab/b", "/b/b", "/index.html"],
        "method": ["GET", "POST"], "body_size": [10], "has_auth": [False], "client_address": [4],
    }  # fmt: skip
    rewrites = (
        ("^/a/(.*)$", (("lit", "/b/"), ("capture", 1))),
        ("^/a/(.*)", (("lit", "/ab/"), ("capture", 1))),
        ("^/a(/.*)$", (("lit", "/b"), ("capture", 1))),
        ("^(/a.*)$", (("capture", 1), ("lit", ".html"))),
        ("^/([^/]+)/(.*)$", (("lit", "/b/"), ("capture", 1), ("lit", "/"), ("capture", 2))),
        ("^/a/([a-z]+)$", (("lit", "/b/"), ("capture", 1), ("lit", "/"))),
    )

    def location(self, kind: str, path: str) -> NginxLocation:
        pattern, text = self.random.choice(self.rewrites)
        rewrite = ("rewrite", nginx.parse_regex(pattern), text, self.random.choice(("last", "stop")), 0, "")
        return replace(super().location(kind, path), program=self.maybe((rewrite,), (), 0.6))


class TestEveryCondition(test_firewall_stateful.StatefulTestCase):
    """The terms that the program decodes are those of the frontend, for each kind of condition."""

    STATELESS = (
        "INPUT -s 10.0.0.0/8 -j ACCEPT", "INPUT ! -d 10.0.0.0/8 -j ACCEPT", "INPUT -p tcp -j ACCEPT",
        "INPUT -p udp --sport 53 -j ACCEPT", "INPUT -p tcp -m multiport --dports 22,80:90 -j ACCEPT",
        "INPUT -p tcp -m multiport --ports 22,80:90 -j ACCEPT", "INPUT -i eth0 -j ACCEPT", "INPUT ! -o lo -j ACCEPT",
        "INPUT -m state --state NEW,INVALID -j ACCEPT", "INPUT -p tcp --syn -j ACCEPT",
        "INPUT -p icmp --icmp-type 3/1 -j ACCEPT", "INPUT -p icmp --icmp-type 8 -j ACCEPT",
        "INPUT -m mac --mac-source 02:00:00:00:00:01 -j ACCEPT",
    )  # fmt: skip
    # Outside of `isStatefulMatch`: a test of any bit of the status, which has 32 bits, one `recent`
    # list used with the source and with the destination address, and one ip set read with two kinds of
    # flags. `--ctstate` with SNAT and DNAT, which reads two bits of the status, is decided.
    UNSUPPORTED = ("--ctstatus", "--rdest; ", "--add-set s dst; INPUT -m set --match-set s src ")

    def test_against_a_constant_decision(self) -> None:
        """No rule below always matches, so each ruleset differs from each constant one it can differ from."""
        module = test_firewall_stateful
        rules = [*self.STATELESS, *(
            case[0] for cases in (
                module.MARK_CASES, module.BUCKET_CASES, module.RECENT_CASES, module.ATTRIBUTE_CASES, module.SET_CASES,
            )
            for case in cases
        )]  # fmt: skip
        kinds: set[str] = set()
        statuses: Counter = Counter()
        for text in dict.fromkeys(rules):
            ir = self.ruleset(text)
            ids = firewall.environment_table(ir)
            for policy in ("accept", "drop"):
                constant = FirewallIR("INPUT", {"INPUT": policy})
                with self.subTest(rules=text, policy=policy):
                    answer = ask({
                        "kind": "firewall_stateful", "mode": "equiv", "main": "INPUT",
                        "old": firewall.ruleset_to_json(ir, ir.depth, ids),
                        "new": firewall.ruleset_to_json(constant, 0, ids),
                    })  # fmt: skip
                    statuses[answer["status"]] += 1
                    expected_unsupported = any(option in text for option in self.UNSUPPORTED)
                    self.assertEqual(answer["status"] == "unsupported", expected_unsupported)
                    if answer["status"] == "counterexample":
                        packet = symbolic.decode_packet(answer["packet"], ids)
                        self.assertTrue(packet.is_valid())
                        self.assertEqual((ir.evaluate(packet)[0], policy), (answer["old"], answer["new"]))
                        kinds |= {cond.kind for r in ir.modeled_rules for cond in r.conditions}
        print(f"\nconditions against a constant decision: {dict(statuses)}")
        self.assertEqual(kinds, {*firewall.CONDITION_KINDS} - {"has_src_mac", "opaque"} - self.unseen(kinds))

    def unseen(self, kinds: set[str]) -> set[str]:
        """`attr_any_bit` is only used for the status of a connection."""
        return {"attr_any_bit"} - kinds


# --- Agreement with the proof engine ----------------------------------------------------------


def recorder(case_class: type, compare: Callable[[tuple[Path, Path, Path], set[str]], None]) -> type:
    """
    A test class whose proofs are replaced by `compare`, which gets the three files and the names of
    the obligations that the proof engine rejects for them.
    """

    class Recorder(case_class):
        source = ""

        def assert_proved(self, *args: Any, **kwargs: Any) -> None:
            compare(self._files(*args, **kwargs), set())

        def _rejected(self, files: tuple[Path, Path, Path], names: set[str]) -> dict[str, str]:
            compare(files, names)
            return defaultdict(str)

        if issubclass(case_class, test_firewall_model.EvolutionTestCase):

            def _files(self, *files: Path, **_: Any) -> tuple[Path, Path, Path]:
                return files

            def assert_fails(self, files: tuple[Path, Path, Path], *names: str) -> dict[str, str]:
                return self._rejected(files, {f"firewall_{name}" for name in names})

        else:

            def _files(self, v1: str, v2: str | None = None, intent: str = NGINX_INTENT) -> tuple[Path, Path, Path]:
                v2 = v1.replace("4g", "16g") if v2 is None else v2
                return tuple(self.write(*item) for item in (("v1.conf", v1), ("v2.conf", v2), ("intent.yaml", intent)))

            def assert_failed(self, names: set[str], *args: Any, **kwargs: Any) -> dict[str, str]:
                self.descriptions = defaultdict(str)
                return self._rejected(self._files(*args, **kwargs), names)

        def verify(self, *_: Any, **__: Any) -> None:
            self.skipTest("only the fixtures with a stated verdict are used")

        # What the proof engine writes is tested elsewhere
        def assertIn(self, *_: Any) -> None: ...
        def assertRegex(self, *_: Any) -> None: ...

    return Recorder


class TestAgainstProofEngine(unittest.TestCase):
    def check_fixtures(self, domain: str, classes: list[type], expected: dict[str, int]) -> None:
        counts: Counter = Counter()
        reasons: Counter = Counter()
        slowest = (0.0, "")
        state_changes: Counter = Counter()      # fixtures where only the symbolic engine sees the state

        def compare(files: tuple[Path, Path, Path], rejected: set[str]) -> None:
            nonlocal slowest
            start = time.perf_counter()
            report = symbolic.check(symbolic.load(domain, *files))
            slowest = max(slowest, (time.perf_counter() - start, name))
            if report.unsupported:
                counts["unsupported"] += 1
                reasons[report.unsupported] += 1
                return

            def state_regression(report: symbolic.SymbolicReport) -> bool:
                return any(
                    o.name == "firewall_non_regression" and not o.passed and "persistent state" in o.counterexample
                    for o in report.obligations
                )  # fmt: skip

            if "firewall_non_regression" not in rejected and state_regression(report):
                # The proof engine compares decisions only, the symbolic one also the persistent state.
                # With `state_changes: allowed`, the claims are the same, unless the state changes outside
                # the delta: only the symbolic engine then rejects the absence of regression
                allowed = files[2].with_name("intent_allowed.yaml")
                text = files[2].read_text(encoding="utf-8")
                allowed.write_text(text + "\nstate_changes: allowed\n", encoding="utf-8")
                report = symbolic.check(symbolic.load(domain, files[0], files[1], allowed))
                outside = state_regression(report)
                state_changes["outside the delta" if outside else "in the delta"] += 1
            failed = {o.name for o in report.obligations if not o.passed}
            for obligation in report.obligations:
                if not obligation.passed and "effectiveness" not in obligation.name:
                    self.assertTrue(obligation.counterexample, obligation)
            if "firewall_non_regression" not in rejected and state_regression(report):
                failed.discard("firewall_non_regression")
            counts["certified" if not failed else "rejected"] += 1
            problems.append((failed, rejected)) if failed != rejected else None

        run_checker = symbolic.run_checker
        outside: Counter = Counter()

        def with_fragment(request: Json, *args: Any, **kwargs: Any) -> Json:
            """The answer, after a check that the static fragment implies one other than `unsupported`."""
            answer = run_checker(request, *args, **kwargs)
            fragment = ask_fragment(request)["fragment"]
            outside[fragment] += 1
            if fragment:
                self.assertNotEqual(answer["status"], "unsupported", request)
            return answer

        for case_class in classes:
            names = unittest.TestLoader().getTestCaseNames(case_class)
            for name in names:
                problems: list[tuple[set[str], set[str]]] = []
                with mock.patch.object(symbolic, "run_checker", with_fragment):
                    result = recorder(case_class, compare)(name).run()
                with self.subTest(fixture=f"{case_class.__name__}.{name}"):
                    self.assertEqual(result.failures + result.errors, [])
                    self.assertEqual(problems, [], "obligations rejected by the symbolic engine, by the proof engine")
        print(f"\n{domain} fixtures: {dict(counts)}; slowest {slowest[0]:.2f} s ({slowest[1]})")
        if outside:
            print(f"  requests in the static fragment: {outside[True]}, outside: {outside[False]}")
        if state_changes:
            print(f"  where the state changes, which the proof engine does not compare: {dict(state_changes)}")
        print("".join(f"  unsupported {count} times: {reason}\n" for reason, count in reasons.most_common()), end="")
        # The papers give these counts (section Evaluation, Fixtures)
        self.assertEqual(dict(counts), expected)
        if domain == "nginx":
            # The intents of the fixtures are in the static fragment, but those whose trees ask the
            # environment about names that `Tree.static` cannot combine, in the search of a difference
            self.assertGreaterEqual(outside[True], 54)

    def test_firewall_fixtures(self) -> None:
        self.check_fixtures("firewall", self.FIREWALL_FIXTURES, {"certified": 40, "rejected": 35})

    FIREWALL_FIXTURES = [
        test_firewall_model.TestEvolutions, test_firewall_stateful.TestLimitEvolutions,
        test_firewall_stateful.TestStateEvolutions, test_firewall_chains.TestChainEvolutions,
        test_firewall_chains.TestEarlierRules, test_firewall_chains.TestChainScale,
    ]  # fmt: skip

    def test_kernel_agrees_with_compiled_on_firewall_fixtures(self) -> None:
        """
        On each firewall fixture, the kernel engine (generated proofs, and the stateful checker evaluated by
        the kernel for the persistent state) gives the verdict of the compiled checker on each obligation.
        """
        compiled: dict[str, dict[str, bool]] = {}
        jobs: dict[str, Any] = {}
        started = time.perf_counter()
        with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(max_workers=4) as pool:
            for case_class in self.FIREWALL_FIXTURES:
                for name in unittest.TestLoader().getTestCaseNames(case_class):
                    fixture = f"{case_class.__name__}.{name}"

                    def compare(files: tuple[Path, Path, Path], _: set[str], fixture: str = fixture) -> None:
                        # The files of a fixture are removed after it: the kernel engine reads copies
                        key = f"{fixture}#{sum(k.startswith(fixture + '#') for k in compiled)}"
                        directory = Path(tmp, f"case{len(compiled)}")
                        directory.mkdir()
                        copies = []
                        for path in files:
                            copy = directory / path.name
                            copy.write_bytes(path.read_bytes())
                            copies.append(copy)
                        report = symbolic.check(symbolic.load("firewall", *copies))
                        compiled[key] = {o.name: o.passed for o in report.obligations}
                        jobs[key] = pool.submit(cli._verify, "firewall", *copies, {}, None, symbolic.KERNEL)

                    result = recorder(case_class, compare)(name).run()
                    self.assertEqual(result.failures + result.errors, [], fixture)
            kernel = {key: job.result() for key, job in jobs.items()}
        counts: Counter = Counter()
        for key, report in kernel.items():
            with self.subTest(fixture=key):
                self.assertEqual(report.unsupported, "")
                self.assertEqual(report.engine, symbolic.KERNEL)
                self.assertEqual({o.name: o.passed for o in report.obligations}, compiled[key])
            counts["certified" if report.passed else "rejected"] += 1
            if report.decider == symbolic.PROOFS and any("StateClaim" in name for name in report.axioms):
                counts["with the state claim"] += 1
        print(f"\nfirewall fixtures, kernel engine: {dict(counts)} in {time.perf_counter() - started:.0f} s")
        self.assertEqual(len(kernel), 75)
        # 40 and 35 in `test_firewall_fixtures`, which does not count the 8 fixtures whose persistent state
        # changes where their intent keeps it: decisions alone certified them
        self.assertEqual((counts["certified"], counts["rejected"]), (32, 43))
        self.assertEqual(counts["with the state claim"], 37)

    def test_nginx_fixtures(self) -> None:
        self.check_fixtures("nginx", [
            test_nginx_model.TestProvability, test_nginx_model.TestContext, test_nginx_model.TestOpaqueLocations,
            test_nginx_model.TestInclude, test_nginx_model.TestSeveralServers, test_nginx_exact.TestAccessProofs,
            test_nginx_exact.TestRedirectProofs,
        ], {"certified": 30, "rejected": 36})  # fmt: skip

    def test_shipped_examples(self) -> None:
        """The same obligations pass with each engine. Prints the time that each one takes."""
        lines = []
        for domain, v1, versions in (
            ("firewall", "rules_v1.iptables", ("good", "leak", "shadowed")),
            ("nginx", "nginx_v1.conf", ("good", "broken_auth")),
        ):
            base = EXAMPLES / domain
            for version in versions:
                v2 = base / v1.replace("v1", f"v2_{version}")
                results, times = {}, []
                for engine in (symbolic.KERNEL, symbolic.COMPILED, symbolic.AUTO):
                    start = time.perf_counter()
                    report = cli._verify(domain, base / v1, v2, base / "intent.yaml", {}, engine=engine)
                    times.append(f"{engine} {(time.perf_counter() - start) * 1000:.0f} ms")
                    results[engine] = {o.name: o.passed for o in report.obligations}
                    with self.subTest(v2=v2.name, engine=engine):
                        self.assertEqual(report.passed, version == "good", report.raw_output)
                        self.assertEqual(results[engine], results[symbolic.KERNEL])
                        if engine == symbolic.KERNEL and report.passed:
                            self.assertIn("evolution_certified", report.axioms)
                lines.append(f"  {domain} {version}: {', '.join(times)}")
        print("\nLatency of the engines, process start included:\n" + "\n".join(lines))


# --- The environment of an nginx request ------------------------------------------------------


class FilesTestCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def write(self, name: str, content: str) -> Path:
        path = self.dir / name
        path.write_text(content, encoding="utf-8")
        return path

    def files(self, v1: str, v2: str, intent: str) -> tuple[Path, Path, Path]:
        return self.write("v1.conf", v1), self.write("v2.conf", v2), self.write("intent.yaml", intent)


class TestNginxEnvironment(FilesTestCase):
    def test_normalized_paths_only(self) -> None:
        """
        nginx removes the segments `.` and `..` and merges the slashes before it selects a location
        (`Cli.normalizedPath`): a location that only other paths reach changes nothing that a client can
        send. The real-server replay of discourse d7a46e17..c7081661 found `POST /uploads/.`, where the
        model answered 405 in V1 and 413 in V2, and nginx 413 in both.
        """
        base = make_server(UPLOAD, WEB)
        for location in (
            "location = /uploads/. { return 405; }", "location = /a/../b { return 405; }",
            "location = /a//b { return 405; }", "location = /. { return 405; }",
        ):  # fmt: skip
            with self.subTest(location=location):
                files = self.files(base, make_server(UPLOAD, location, WEB).replace("4g", "16g"), NGINX_INTENT)
                report = symbolic.check(symbolic.load("nginx", *files))
                self.assertTrue(report.passed, [o.counterexample for o in report.obligations])
        # A segment that only starts with a dot is an ordinary one
        for path in ("/uploads/.a", "/uploads/..."):
            with self.subTest(path=path):
                v2 = make_server(UPLOAD, f"location = {path} {{ return 405; }}", WEB).replace("4g", "16g")
                report = symbolic.check(symbolic.load("nginx", *self.files(base, v2, NGINX_INTENT)))
                failed = {o.name: o.counterexample for o in report.obligations if not o.passed}
                self.assertEqual(list(failed), ["nginx_non_regression"])
                self.assertIn(f'path="{path}"', failed["nginx_non_regression"])


    def check(self, *locations: str, intent: str = NGINX_INTENT, servers: str = "") -> symbolic.SymbolicReport:
        conf = make_server(UPLOAD, *locations, WEB) + servers
        return symbolic.check(symbolic.load("nginx", *self.files(conf, conf.replace("4g", "16g"), intent)))

    def counterexample(self, old: str, new: str, intent: str = NGINX_INTENT, servers: str = "{}") -> str:
        """The unintended change when the location `old` becomes `new`, next to the expected change."""
        v1 = make_server(UPLOAD, old, WEB) if servers == "{}" else make_server(UPLOAD, WEB) + servers.format(old)
        v2 = v1.replace("4g", "16g").replace(old, new)
        report = symbolic.check(symbolic.load("nginx", *self.files(v1, v2, intent)))
        self.assertEqual(report.unsupported, "")
        self.assertEqual([o.name for o in report.obligations if not o.passed], ["nginx_non_regression"])
        return report.obligations[-1].counterexample

    def test_decided(self) -> None:
        """Each edit of a location that depends on its environment is seen, and the location alone is accepted."""
        limited = "location /f {{ limit_except {} {{ deny all; }} proxy_pass http://docs.example.com; }}"
        every = "GET POST PUT DELETE OPTIONS PATCH"
        for old, new, shown in (
            ("location /f { root /srv; }", "location /f { root /data; }", "existing "),
            ("location /f/ { alias /srv/; }", "location /f/ { alias /data/; }", "existing "),
            ("location /f { root /s; index a; }", "location /f { root /s; index b; }", "existing "),
            ("location /f { try_files $uri =404; }", "location /f { try_files $uri =403; }", "V1=HTTP 404, V2=HTTP 403"),
            *(
                (f"location /f {{ if ({test} $uri) {{ return 403; }} }}", "location /f { }", "existing ")
                for test in ("-f", "-d", "-e")
            ),
            ("location ~ \\.php\\b { return 403; }", "location ~ \\.php\\b { return 404; }", "php"),
            (limited.format("GET PROPFIND"), limited.format("GET"), "PROPFIND"),
            (limited.format(every), limited.format(f"{every} LOCK"), "LOCK"),
            *(
                (f"location /f {{ root /srv; rewrite {old} break; }}", f"location /f {{ root /srv; rewrite {new} break; }}", "/f")
                for old, new in (
                    ("^/f/(.*)$ /g/$1", "^/f/(.*)$ /h/$1"),
                    ("^/f/([^/]+)/(.*)$ /g/$1/$2", "^/f/([^/]+)/(.*)$ /g/$1-$2"),
                    ("^/f/(.*)\\.htm$ /g/$1.htm", "^/f/(.*)\\.htm$ /g/$1.html"),
                )
                if "-" not in new and not new.endswith("html")
            ),
        ):
            with self.subTest(old=old, new=new):
                report = self.check(old)
                self.assertEqual((report.unsupported, report.passed), ("", True), report.obligations)
                self.assertIn(shown, self.counterexample(old, new))

    def test_file_that_exists(self) -> None:
        """The two versions agree as long as the file of the test does not exist."""
        plain = "location /f { return 404; }"
        text = self.counterexample(plain, "location /f { if (-f /srv/lock) { return 503; } return 404; }")
        self.assertIn("existing files: /srv/lock", text)
        self.assertIn("V2=HTTP 503", text)

    def test_anchor_inside_a_pattern(self) -> None:
        """`$` in an alternation is interpreted, as in `\\.php(?:$|/)`; inside a repetition it is not."""
        for old, matching in (("location ~ \\.php(?:$|/) { return 403; }", ".php"), ("location ~ ^/(?:a|b)(?:$|/) { return 403; }", "/")):
            with self.subTest(old=old):
                self.assertEqual(self.check(old).unsupported, "")
                text = self.counterexample(old, old.replace("403", "404"))
                self.assertIn("V1=HTTP 403, V2=HTTP 404", text)
                self.assertNotIn("matching", text)
                path = re.search(r'path="([^"]*)"', text)[1]
                self.assertIsNotNone(re.search(old.split()[2], path), path)
        self.assertIn("an anchor inside", self.check("location ~ ^/x(?:a$)+ { return 403; }").unsupported)

    def test_several_servers(self) -> None:
        intent = NGINX_INTENT + "server: 0\n"
        second = "server {{ listen 80; {} }}\n"
        old, new = "return 301 https://example.com/;", "return 302 https://example.com/;"
        self.assertTrue(self.check(intent=intent, servers=second.format(old)).passed)
        self.assertIn("server=1", self.counterexample(old, new, intent, second))

    def test_path_of_bytes(self) -> None:
        """A path has one character per byte for the checker, and is printed as text."""
        old = "location = /é { root /srv/ü; }"
        self.assertTrue(self.check(old).passed)
        text = self.counterexample(old, old.replace("ü", "ö"))
        self.assertIn("/é", text)
        self.assertRegex(text, "/srv/[üö]/é")

    def test_supported_configurations(self) -> None:
        for location in (
            "location /f { deny 192.0.2.0/24; return 403; }",
            "location ~ \\.php$ { deny all; }",
            "location /old { rewrite ^ /new last; }",
            "location /f/ { rewrite ^/f/(.*)$ /g/$1 last; }",
            "location /f/ { root /srv; rewrite ^/f/([^/]+)/(.*)$ /g/$1/$2 break; }",
            "location /f { error_page 403 /f/why; deny all; }",
            "location /f { deny unix:; }",               # opaque, with one outcome
        ):
            with self.subTest(location=location):
                report = self.check(location)
                self.assertEqual((report.unsupported, report.passed), ("", True), report.obligations)


# --- Engines, command line and hook -----------------------------------------------------------


class TestScaling(FilesTestCase):
    """The cost of the checker grows about linearly with the number of locations, when V1 and V2 share
    most of them: each question that both ask at the same point is asked once."""

    BOUND_S = 3.0   # generous: the checker takes about a quarter of a second on 300 exact locations

    def timed(self, v1: str, v2: str) -> tuple[symbolic.SymbolicReport, float]:
        problem = symbolic.load("nginx", *self.files(v1, v2, NGINX_INTENT))
        symbolic.find_binary()   # built before the clock starts
        started = time.perf_counter()
        report = symbolic.check(problem, timeout_s=60)
        return report, time.perf_counter() - started

    def test_exact_locations(self) -> None:
        routes = [f"location = /svc/route_{i} {{ proxy_pass http://svc_{i}; }}" for i in range(300)]
        v1 = make_server(UPLOAD, *routes, WEB)
        report, elapsed = self.timed(v1, v1.replace("4g", "16g"))
        self.assertTrue(report.passed, report)
        self.assertLess(elapsed, self.BOUND_S)
        # A change in the middle is still found, and so is a location inserted there
        for v2 in (
            v1.replace("4g", "16g").replace("http://svc_150;", "http://other;"),
            v1.replace("4g", "16g").replace(routes[150], routes[150] + " location = /new { return 403; }"),
        ):
            report, elapsed = self.timed(v1, v2)
            self.assertEqual([o.name for o in report.obligations if not o.passed], ["nginx_non_regression"])
            self.assertLess(elapsed, self.BOUND_S)

    def test_mixed_locations(self) -> None:
        """Exact, prefix, `^~` and regular-expression locations: 200 of them take seconds, not minutes."""
        kinds = (
            "location = /svc/route_{0} {{ proxy_pass http://svc_{0}; }}",
            "location /pre/p_{0}/ {{ proxy_pass http://pre_{0}; }}",
            "location ^~ /fix/f_{0}/ {{ proxy_pass http://fix_{0}; }}",
            "location ~ ^/re/r_{0}/[0-9]+$ {{ proxy_pass http://re_{0}; }}",
        )
        v1 = make_server(UPLOAD, *(kinds[i % len(kinds)].format(i) for i in range(200)), WEB)
        report, elapsed = self.timed(v1, v1.replace("4g", "16g"))
        self.assertTrue(report.passed, report)
        self.assertLess(elapsed, 2 * self.BOUND_S)
        report, _ = self.timed(v1, v1.replace("4g", "16g").replace("http://re_3;", "http://other;"))
        self.assertEqual([o.name for o in report.obligations if not o.passed], ["nginx_non_regression"])


class TestEngines(FilesTestCase):
    FIREWALL = EXAMPLES / "firewall"
    STATEFUL = "-P INPUT DROP\n-A INPUT -p tcp --dport 22 -m limit --limit 5/min -j ACCEPT\n"
    IP_SET = "-P INPUT DROP\n-A INPUT -m set --match-set blocked src -j REJECT\n"
    # A set read by its source address, then by its destination address
    TWO_SIDES = IP_SET + "-A INPUT -m set --match-set blocked dst -j REJECT\n"
    NEW_RULE = "-A INPUT -p tcp -s 10.20.0.0/16 --dport 443 -j ACCEPT\n"
    INTENT = "delta: {source_cidr: 10.20.0.0/16, dst_port: 443, proto: tcp, expected_action: accept}\n"

    def run_cli(self, *args: str | Path, code: int) -> tuple[str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            self.assertEqual(cli.main([str(arg) for arg in args]), code, out.getvalue() + err.getvalue())
        return out.getvalue(), err.getvalue()

    def verify(self, engine: str, files: tuple[Path, Path, Path], code: int, *options: str | Path) -> str:
        return self.run_cli("verify", "firewall", *files, "--engine", engine, *options, code=code)[0]

    def example(self, version: str) -> tuple[Path, Path, Path]:
        return self.FIREWALL / "rules_v1.iptables", self.FIREWALL / f"rules_v2_{version}.iptables", self.FIREWALL / "intent.yaml"

    def test_compiled(self) -> None:
        out = self.verify("compiled", self.example("good"), 0)
        self.assertIn("CERTIFIED (verified checker, compiled)", out)
        self.assertIn("Engine: compiled (", out)
        # No kernel is involved, and the report does not suggest it
        self.assertNotIn("kernel certified", out)
        self.assertNotIn("Axioms used", out)
        out = self.verify("compiled", self.example("leak"), 1)
        self.assertIn("FAILED", out)
        self.assertRegex(out, r"Counterexample: Packet\(.*\) -> V1=DROP, V2=ACCEPT \(unintended change\)")
        out = self.verify("compiled", self.example("shadowed"), 1)
        self.assertIn("by rule `", out)
        self.assertIn("(unchanged: the rule is shadowed)", out)

    def test_kernel(self) -> None:
        files = self.files(self.STATEFUL, self.STATEFUL + self.NEW_RULE, self.INTENT)
        lean = self.dir / "proof.lean"
        never = mock.patch.object(symbolic, "run_checker", side_effect=AssertionError("the compiled checker was started"))
        with never:
            out = self.verify("kernel", files, 0, "--keep-lean", lean)
        self.assertIn("PROVED (Lean 4 kernel certified)", out)
        self.assertIn("Axioms used: ", out)
        self.assertIn("Engine: kernel (decided by generated proofs", out)
        # The token bucket is persistent state: the stateful checker decides it in a second file
        state = lean.with_suffix(".state.lean").read_text(encoding="utf-8")
        self.assertIn("checkStatefulRulesetFullEvolution_none_iff", state)
        self.assertNotIn("native_decide", state)
        # The checker evaluated by the kernel, when no proof is generated: the stateless checker first
        with never:
            report = symbolic.check_in_kernel(symbolic.load("firewall", *files), lean)
        self.assertTrue(report.passed, report.raw_output)
        self.assertIn("Engine: kernel (decided by the verified checker, evaluated by the Lean kernel", symbolic.format_symbolic_report(report))
        source = lean.read_text(encoding="utf-8")
        self.assertIn("checkStatefulRulesetEvolution_none_iff", source)
        self.assertNotIn("native_decide", source)
        self.assertNotIn("sorry", source)
        with never:
            report = symbolic.check_in_kernel(symbolic.load("firewall", *self.example("leak")))
        self.assertFalse(report.passed)
        self.assertEqual(report.unsupported, "")
        self.assertIn("a rejection gives no counterexample", report.note)
        # A V2 that no longer writes a `recent` list keeps every decision: decisions alone do not certify it
        write = "-P INPUT DROP\n-A INPUT -p udp -m recent --set --name DNS\n"
        # The files of the case above are rewritten
        dropped = self.files(write, "-P INPUT DROP\n" + self.NEW_RULE, self.INTENT)
        with never:
            out = self.verify("kernel", dropped, 1)
        self.assertIn("✅ Stage 1b", out)
        self.assertIn("❌ Stage 2 (Non-Regression)", out)
        self.assertIn("finds a packet that changes the persistent state", out)
        self.assertIn("unintended change of the persistent state", self.verify("compiled", dropped, 1))

    def test_nginx_in_the_kernel(self) -> None:
        """One short location, certified by the certificate checker in the kernel."""
        conf = make_server("location = /a { client_max_body_size 4; proxy_pass http://a.example.com; }")
        intent = "delta: {path: /a, old_max_body: 4, new_max_body: 9, expected_upstream: 'http://a.example.com'}\n"
        files = self.files(conf, conf.replace("size 4", "size 9"), intent)
        lean = self.dir / "proof.lean"
        report = symbolic.check_in_kernel(symbolic.load("nginx", *files), lean)
        self.assertIn("PROVED (Lean 4 kernel certified)", symbolic.format_symbolic_report(report))
        self.assertIn("ngCertified_of_verdicts", lean.read_text(encoding="utf-8"))
        self.assertNotIn("native_decide", lean.read_text(encoding="utf-8"))

    def test_nginx_delta_counterexamples_in_the_kernel(self) -> None:
        """The requests of a rejected `delta` are checked by the kernel (`ngDeltaCounterexample_of`)."""
        conf = make_server(
            "location = /a { client_max_body_size 4; proxy_pass http://a.example.com; }\n"
            "location = /b { proxy_pass http://b.example.com; }"
        )
        new = conf.replace("size 4; proxy_pass http://a", "size 9; proxy_pass http://c").replace("//b.", "//d.")
        intent = "delta: {path: /a, old_max_body: 4, new_max_body: 9, expected_upstream: 'http://a.example.com'}\n"
        lean = self.dir / "proof.lean"
        report = symbolic.check_in_kernel(symbolic.load("nginx", *self.files(conf, new, intent)), lean)
        failed = {o.name: o.counterexample for o in report.obligations if not o.passed}
        self.assertEqual(sorted(failed), ["nginx_delta_safety", "nginx_non_regression"])
        for name, text in failed.items():
            self.assertIn(f"({symbolic.KERNEL_CHECKED}: {name}_counterexample)", text)
        source = lean.read_text(encoding="utf-8")
        self.assertIn("NgDeltaCounterexample req (.part 0)", source)
        self.assertIn("NgDeltaCounterexample req .regression", source)
        self.assertEqual(report.note, "")

    def test_too_large_for_the_kernel(self) -> None:
        """The kernel is not started on a proof when it would fill the memory: here a certificate above a
        lowered bound, and a configuration above the size limit of the checker evaluated as a whole."""
        base = EXAMPLES / "nginx"
        files = [base / name for name in ("nginx_v1.conf", "nginx_v2_good.conf", "intent.yaml")]
        with mock.patch.object(symbolic, "run_lean_verification", side_effect=AssertionError("Lean was started")), \
                mock.patch.object(product_cert, "MAX_KERNEL_CERT_ENTRIES", 0):
            out = symbolic.format_symbolic_report(symbolic.check_in_kernel(symbolic.load("nginx", *files)))
        self.assertIn("NOT VERIFIED (unsupported by the kernel engine)", out)
        self.assertIn("too large for an evaluation in the kernel", out)

    def test_unsupported_and_fallback(self) -> None:
        # An ip set is in the fragment of the symbolic engine, when each rule reads the same element
        files = self.files(self.IP_SET, self.IP_SET + self.NEW_RULE, self.PRESERVING)
        self.assertIn("CERTIFIED (verified checker, compiled)", self.verify("compiled", files, 0))
        files = self.files(self.TWO_SIDES, self.TWO_SIDES + self.NEW_RULE, self.PRESERVING)
        out = self.verify("compiled", files, 1)
        self.assertIn("NOT VERIFIED (unsupported by the compiled engine)", out)
        self.assertIn("isStatefulChains", out)
        out = self.verify("auto", files, 0)
        self.assertIn("PROVED (Lean 4 kernel certified)", out)
        self.assertRegex(out, "Engine: kernel .*the compiled checker gives no verdict .*isStatefulChains")
        self.assertIn("Engine: compiled (", self.verify("auto", self.example("good"), 0))

    EARLIER = "-P INPUT DROP\n-A INPUT -s 10.20.5.0/24 -j DROP\n"
    PRESERVING = INTENT.replace("accept}", "accept, preserve_earlier_rules: true}")
    LIMITED = "-A INPUT -p tcp -s 10.20.0.0/16 --dport 443 -m limit --limit 10/min -j ACCEPT\n"
    LIMIT_INTENT = INTENT.replace("accept}", "accept, limit: 10/min, over_limit_action: OVER}")

    def test_preserve_earlier_rules(self) -> None:
        """The packets that an earlier rule decides are left out of the delta, and only those."""
        files = self.files(self.EARLIER, self.EARLIER + self.NEW_RULE, self.PRESERVING)
        out = self.verify("symbolic", files, 0)
        self.assertIn("CERTIFIED (verified checker, compiled)", out)
        self.assertIn("that reaches the change in INPUT gets ACCEPT", out)
        # Without the field, the earlier rule breaks the claim
        files = self.files(self.EARLIER, self.EARLIER + self.NEW_RULE, self.INTENT)
        self.assertRegex(self.verify("symbolic", files, 1), r"Packet\(10\.20\.5\.\d+:443/tcp.* -> V2=DROP \(expected ACCEPT\)")
        # A packet that reaches the change and gets another decision
        rejecting = "-A INPUT -p tcp -s 10.20.7.0/24 --dport 443 -j REJECT\n" + self.NEW_RULE
        files = self.files(self.EARLIER, self.EARLIER + rejecting, self.PRESERVING)
        out = self.verify("symbolic", files, 1)
        self.assertRegex(out, r"Packet\(10\.20\.7\.\d+:443/tcp.* -> V2=REJECT \(expected ACCEPT\), by rule `.* 10\.20\.7")
        # The kernel engine gives the same verdicts
        self.assertIn("FAILED", self.verify("kernel", files, 1))
        report = symbolic.check(symbolic.load("firewall", *files))
        self.assertEqual([o.name for o in report.obligations if not o.passed], ["firewall_delta_safety"])

    def test_rate_limit(self) -> None:
        """The decision of the delta depends on the tokens of the bucket that the intent names."""
        # The rule of V2 takes a token for the packets of the delta: the intent has to allow it
        intent = self.LIMIT_INTENT.replace("OVER", "drop")
        files = self.files(self.STATEFUL, self.STATEFUL + self.LIMITED, intent)
        out = self.verify("symbolic", files, 1)
        self.assertIn("now updates token bucket `limit --limit 10/min` (unintended change of the persistent state", out)
        files = self.files(self.STATEFUL, self.STATEFUL + self.LIMITED, intent + "state_changes: allowed\n")
        out = self.verify("symbolic", files, 0)
        self.assertIn("CERTIFIED (verified checker, compiled)", out)
        self.assertIn("gets ACCEPT while `limit --limit 10/min` has a token, else DROP", out)
        intent = self.LIMIT_INTENT.replace("OVER", "reject") + "state_changes: allowed\n"
        files = self.files(self.STATEFUL, self.STATEFUL + self.LIMITED, intent)
        out = self.verify("symbolic", files, 1)
        self.assertRegex(out, r"tokens.* -> V2=DROP \(expected REJECT\), by the INPUT policy")
        self.assertIn("FAILED", self.verify("kernel", files, 1))

    def test_reference_not_in_the_kernel(self) -> None:
        files = self.files(self.EARLIER, self.EARLIER + self.NEW_RULE, self.PRESERVING)
        with mock.patch.object(symbolic, "run_lean_verification", side_effect=AssertionError("Lean was started")):
            report = symbolic.check_in_kernel(symbolic.load("firewall", *files))
        self.assertIn("NOT VERIFIED (unsupported by the kernel engine)", symbolic.format_symbolic_report(report))
        self.assertIn("not evaluated by the kernel for `preserve_earlier_rules`", report.unsupported)

    def test_python_checker(self) -> None:
        base = EXAMPLES / "python_api"
        files = [base / name for name in ("api_v1.py", "api_v2_good.py", "intent.yaml")]
        out, _ = self.run_cli("verify", "python_api", *files, "--engine", "compiled", code=0)
        self.assertIn("CERTIFIED (verified checker, compiled)", out)
        out, _ = self.run_cli("verify", "python_api", *files, "--engine", "auto", code=0)
        self.assertIn("Engine: compiled", out)
        out, _ = self.run_cli("verify", "python_api", *files, "--engine", "kernel", code=0)
        self.assertIn("Engine: kernel (decided by generated proofs", out)
        report = symbolic.check_in_kernel(symbolic.load("python_api", *files))
        self.assertIn("the Python checker is not evaluated by the kernel yet", report.unsupported)

    def test_default_engine(self) -> None:
        out = self.run_cli("verify", "firewall", *self.example("good"), code=0)[0]
        self.assertIn("Engine: compiled (", out)
        # The kernel engine never runs the compiled checker
        with mock.patch.object(symbolic, "run_checker", side_effect=AssertionError):
            out = self.run_cli("verify", "firewall", *self.example("good"), "--engine", "kernel", code=0)[0]
        self.assertIn("Engine: kernel (decided by generated proofs, checked by the Lean kernel; relies on the Lean", out)

    def test_deprecated_names(self) -> None:
        for name, engine in symbolic.ALIASES.items():
            with self.subTest(name=name):
                out, err = self.run_cli("verify", "firewall", *self.example("good"), "--engine", name, code=0)
                self.assertEqual(err, f"warning: --engine {name} is deprecated: it now means --engine {engine}\n")
                self.assertIn(f"Engine: {COMPILED_OR_KERNEL[engine]} (", out)

    def test_keep_lean_needs_a_lean_file(self) -> None:
        with self.assertRaises(SystemExit) as caught, contextlib.redirect_stderr(io.StringIO()):
            cli.main(["verify", "firewall", *map(str, self.example("good")), "--engine", "compiled", "--keep-lean", "x.lean"])
        self.assertEqual(caught.exception.code, 2)

    def test_witness_address(self) -> None:
        """As for the generated proofs, the change has to show for the address that the intent names."""
        narrow = self.NEW_RULE.replace("10.20.0.0/16", "10.20.1.0/24")
        rest = "-A INPUT -p tcp -s 10.20.0.0/16 --dport 443 -j ACCEPT\n"
        intent = self.INTENT.replace("accept}", "accept, witness_ip: {}}")
        for address, code in (("10.20.2.1", 0), ("10.20.1.1", 1)):
            with self.subTest(address=address):
                files = self.files(
                    f"-P INPUT DROP\n{narrow}", f"-P INPUT DROP\n{narrow}{rest}", intent.replace("{}", address)
                )
                self.verify("compiled", files, code)
                self.verify("kernel", files, code)

    def test_disagreement_is_an_internal_error(self) -> None:
        """An example that the reference evaluator does not confirm gives no verdict."""
        genuine = symbolic.run_checker

        def tampered(entry: str, change: Json) -> Callable[..., Json]:
            def run(request: Json, timeout_s: float | None = None) -> Json:
                answer = genuine(request, timeout_s)
                # The request `firewall_intent` has a list of named obligations
                found = answer["obligations"]
                found = next(e for e in found if e["name"] == entry) if isinstance(found, list) else found[entry]
                if "packet" in change:
                    found["packet"] |= change["packet"]
                else:
                    found |= change
                return answer

            return run

        for version, entry, change in (
            ("leak", "non_regression", {"old": "accept", "new": "drop"}),
            ("leak", "non_regression", {"packet": {"dst_port": 1}}),
            ("leak", "effectiveness", {"old": "reject"}),
            # A genuine change of decision, but outside the delta
            ("leak", "effectiveness", {"packet": {"src_ip": 1}}),
            ("leak", "effectiveness", {"packet": {"in_iface": ""}}),
            ("leak", "effectiveness", {"packet": {"attributes": [["uid", 5]]}}),
            # The verdict and the obligations contradict each other
            ("good", "non_regression", {"holds": False, "old": "drop", "new": "accept"}),
        ):
            with self.subTest(entry=entry, change=change):
                with mock.patch.object(symbolic, "run_checker", tampered(entry, change)):
                    if version == "good":
                        with self.assertRaises((symbolic.SymbolicEngineError, KeyError)):
                            symbolic.check(symbolic.load("firewall", *self.example(version)))
                        continue
                    for engine in ("compiled", "auto"):
                        out, err = self.run_cli("verify", "firewall", *self.example(version), "--engine", engine, code=2)
                        self.assertEqual(out, "")
                        self.assertRegex(err, r"\Aerror: internal error: [^\n]+\n\Z")

    def test_disagreement_about_a_world(self) -> None:
        conf = make_server(UPLOAD, "location /f { root /srv; }", WEB)
        files = self.files(conf, conf.replace("4g", "16g").replace("root /srv", "root /data"), NGINX_INTENT)
        self.assertFalse(symbolic.check(symbolic.load("nginx", *files)).unsupported)
        genuine = symbolic.run_checker
        for change in ({"files": [], "directories": []}, {"server": 1}, {"path": "/"}):

            def tampered(request: Json, timeout_s: float | None = None, change: Json = change) -> Json:
                answer = genuine(request, timeout_s)
                found = next(entry for entry in answer["obligations"] if entry["name"] == "non_regression")
                found["request"] |= change
                return answer

            with self.subTest(change=change), mock.patch.object(symbolic, "run_checker", tampered):
                _, err = self.run_cli("verify", "nginx", *files, "--engine", "compiled", code=2)
                self.assertRegex(err, r"\Aerror: internal error: [^\n]+\n\Z")

    def test_binary_is_built_once_after_a_checkout(self) -> None:
        """Sources with a new date and the same content, as Git leaves them."""
        binary = symbolic.find_binary()
        os.utime(binary, (0, 0))
        symbolic.find_binary()
        with mock.patch.object(symbolic.subprocess, "run", side_effect=AssertionError("built again")):
            self.assertEqual(symbolic.find_binary(), binary)

    def test_checker_without_answer(self) -> None:
        """Running out of time is not a verdict either."""
        problem = symbolic.load("firewall", *self.example("good"))
        symbolic.find_binary()      # built before `subprocess.run` is replaced
        with mock.patch.object(symbolic.subprocess, "run", side_effect=subprocess.TimeoutExpired("x", 1)):
            report = symbolic.check(problem, timeout_s=1)
        self.assertEqual((report.passed, report.unsupported), (False, "no answer from the checker in 1 s"))
        crashed = subprocess.CompletedProcess([], 134, "", "Stack overflow detected. Aborting.")
        with mock.patch.object(symbolic.subprocess, "run", return_value=crashed):
            report = symbolic.check(problem)
        self.assertEqual((report.passed, report.unsupported), (False, "the checker stopped with the code 134"))
        refused = subprocess.CompletedProcess([], 2, '{"status": "error", "reason": "missing key `old`"}', "")
        with mock.patch.object(symbolic.subprocess, "run", return_value=refused):
            with self.assertRaisesRegex(symbolic.SymbolicEngineError, "missing key `old`"):
                symbolic.check(problem)


class TestHook(test_pr_hook.HookTestCase):
    def test_compiled_engine(self) -> None:
        firewall_ex = EXAMPLES / "firewall"
        base = self.commit({
            ".diffprove.yml": test_pr_hook.FIREWALL_MANIFEST + test_pr_hook.NGINX_MANIFEST.replace("intent.yaml", "nginx.yaml"),
            "rules": firewall_ex / "rules_v1.iptables", "intent.yaml": firewall_ex / "intent.yaml",
            "nginx.conf": EXAMPLES / "nginx" / "nginx_v1.conf", "nginx.yaml": EXAMPLES / "nginx" / "intent.yaml",
        })  # fmt: skip
        good_site = EXAMPLES / "nginx" / "nginx_v2_good.conf"
        self.commit({"rules": firewall_ex / "rules_v2_good.iptables", "nginx.conf": good_site})
        out = self.run_hook("--base", base, "--engine", "compiled", code=0).stdout
        self.assertEqual(out.count("Engine: compiled ("), 2)
        self.assertNotIn("Axioms used", out)
        self.assertIn("Summary: accepted (2 proved, 0 rejected, 0 skipped)", out)

        self.commit({"rules": firewall_ex / "rules_v2_leak.iptables"})
        out = self.run_hook("--base", base, "--engine", "compiled", code=1).stdout
        self.assertIn("FAILED | Stage 2", out)
        self.assertIn("Counterexample: Packet(", out)

        served = good_site.read_text(encoding="utf-8").replace("location / {", "location /f { root /srv; }\n    location / {")
        self.commit({"rules": firewall_ex / "rules_v2_good.iptables", "nginx.conf": served})
        out = self.run_hook("--base", base, "--engine", "compiled", code=1).stdout
        self.assertRegex(out, r"Counterexample: .*/f.*\(unintended change\)")
        self.assertIn("1 proved, 1 rejected", out)

        moved = served.replace("root /srv;", "rewrite ^/f(.*)$ /g$1 last;")
        self.commit({"nginx.conf": moved})
        out = self.run_hook("--base", base, "--engine", "compiled", code=1).stdout
        self.assertRegex(out, r"Counterexample: .*/f.*\(unintended change\)")

        # The replacement leaves out a part of the match
        self.commit({"nginx.conf": moved.replace("^/f(.*)$ /g$1", "^/f(.*)x$ /g$1")})
        out = self.run_hook("--base", base, "--engine", "compiled", code=1).stdout
        self.assertIn("Reason: unsupported by the compiled engine: a request reaches a construct", out)
        self.assertIn("a `rewrite` that uses a capture", out)
        self.assertIn("1 proved, 1 rejected", out)

    def test_fallback(self) -> None:
        # The product of two parameters is outside what the Python checker decides
        area = "\n\n@api_endpoint\ndef area(w: int, h: int) -> int:\n    return w * h\n"
        self.commit_python_base()
        base = self.commit({"app/api.py": (test_pr_hook.PYTHON_EX / "api_v1.py").read_text(encoding="utf-8") + area})
        self.commit({"app/api.py": (test_pr_hook.PYTHON_EX / "api_v2_good.py").read_text(encoding="utf-8") + area})
        out = self.run_hook("--base", base, "--engine", "auto", code=0).stdout
        self.assertIn("Engine: kernel (decided by generated proofs", out)
        self.assertIn("the compiled checker gives no verdict", out)
        self.assertIn("Axioms used: ", out)


if __name__ == "__main__":
    unittest.main()
