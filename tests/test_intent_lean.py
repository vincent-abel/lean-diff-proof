"""
Tests of the intents translated in Lean (`Intent.lean`, requests `firewall_intent` and `nginx_intent`).

  - the axioms of the theorems on intents, and the protocol of the request;
  - every firewall fixture of the proof engine (`delta` intents), verified through the request
    `firewall_intent` and through the former requests: an evolution, plus a second request for the
    agreement with a reference ruleset under `preserve_earlier_rules` or `delta.limit`. Both give the
    same result for each obligation;
  - every `changes` intent that the tests of `test_infer_firewall` verify, through the request
    `firewall_intent` and through the former questions of the inference (`Evolution.find` and the
    searches for a change): the same result for each obligation, and the same overlaps refused;
  - the same for Nginx: every fixture of the proof engine (`delta` intents) through the request
    `nginx_intent` and through the former evolution, and every `changes` intent that the tests of
    `test_infer_nginx` verify, through `nginx_intent` and through the former questions of the inference
    (`Evolution.find`, which compares a copy with the outcomes altered, and the searches for a change,
    for other directives and for a replacement). A claim that the former path did not decide is decided
    now: these are counted apart.
"""

from __future__ import annotations

import itertools
import os
import re
import subprocess
import unittest
from collections import Counter
from pathlib import Path
from typing import Any
from unittest import mock

import test_firewall_chains
import test_firewall_model
import test_firewall_stateful
import test_infer_firewall
import test_infer_nginx
import test_nginx_exact
import test_nginx_model
from test_symbolic_cli import TCP, WEB_PORT, ask, recorder, rule, ruleset

from lean_diff_proof.runner import capped_lean_command
from lean_diff_proof import firewall_changes, nginx_changes, symbolic
from lean_diff_proof.firewall_changes import ChangesProblem, Query
from lean_diff_proof.frontends import firewall

INTENT_THEOREMS = [
    "DiffProve.Intent.preserve_iff_agrees", "DiffProve.Intent.limit_iff_agrees",
    "DiffProve.Intent.limitVersion_eval", "DiffProve.Intent.expectedHolds_iff",
    "DiffProve.Intent.chainsAfter_patches", "DiffProve.Intent.mem_unionAll",
    "DiffProve.Cli.FirewallSound.decides_iff", "DiffProve.Cli.changeFindings_all",
    "DiffProve.Cli.changesFindings_all", "DiffProve.Cli.deltaFindings_all",
    "DiffProve.Cli.referencePrepared_sound", "DiffProve.Cli.firewallIntent_complete",
    "DiffProve.Cli.fileNamesOf_spec", "DiffProve.Cli.relabelSym_denote", "DiffProve.Cli.all_iff_settled",
    "DiffProve.Cli.lookIn_none_iff", "DiffProve.Cli.decidesTree_holds", "DiffProve.Cli.decides_iff",
    "DiffProve.Cli.change_iff'", "DiffProve.Cli.change_none_iff", "DiffProve.Cli.relabelTree_computes",
    "DiffProve.Cli.replaceTree_holds", "DiffProve.Cli.partial_iff", "DiffProve.Cli.directives_iff",
    "DiffProve.Cli.changeChecks_iff", "DiffProve.Cli.invariant_iff", "DiffProve.Cli.intentChecks_iff",
    "DiffProve.Cli.nginxIntent_complete",
    "DiffProve.Cli.answer_complete", "DiffProve.Cli.run_sound", "DiffProve.Cli.run_refutes",
    "DiffProve.Cli.run_complete", "DiffProve.Cli.runCached_fst", "DiffProve.Cli.runCached_valid",
]  # fmt: skip


class TestAxioms(unittest.TestCase):
    def test_axiom_audit(self) -> None:
        source = "import DiffProve.CliSpec\n" + "".join(f"#print axioms {t}\n" for t in INTENT_THEOREMS)
        env = os.environ.copy()
        env["PATH"] = os.pathsep.join([str(Path.home() / ".elan" / "bin"), env.get("PATH", "")])
        proc = subprocess.run(
            capped_lean_command(["--stdin"]), cwd=Path(__file__).resolve().parent.parent / "lean_core", env=env,
            input=source, text=True, capture_output=True, timeout=300,
        )  # fmt: skip
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        text = " ".join(proc.stdout.split())
        for theorem in INTENT_THEOREMS:
            match = re.search(rf"'{re.escape(theorem)}' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
            self.assertIsNotNone(match, f"no axiom line for {theorem} in:\n{proc.stdout}")
            assert match is not None
            used = {a.strip() for a in (match.group(2) or "").split(",") if a.strip()}
            self.assertEqual(used - {"propext", "Classical.choice", "Quot.sound"}, set(), theorem)

    def test_no_sorry(self) -> None:
        text = (Path(__file__).resolve().parent.parent / "lean_core" / "DiffProve" / "Intent.lean").read_text("utf-8")
        for word in ("sorry", "native_decide", "axiom ", "partial def"):
            self.assertNotIn(word, text)


# --- The protocol -----------------------------------------------------------------------------


def intent_request(old: dict[str, Any], new: dict[str, Any], intent: dict[str, Any], **extra: Any) -> dict[str, Any]:
    return {"kind": "firewall_intent", "main": "INPUT", "old": old, "new": new, "intent": intent, **extra}


WEB_CHANGE = {"proto": 6, "dst_port": [[443, 443]], "from": ["drop"], "to": ["accept"]}
INPUT_HOOK = {"in_interface": "eth0"}


class TestProtocol(unittest.TestCase):
    OLD = ruleset()
    NEW = ruleset(rule("accept", TCP, WEB_PORT))

    def names(self, answer: dict[str, Any]) -> list[tuple[str, bool]]:
        return [(entry["name"], entry["holds"]) for entry in answer["obligations"]]

    def test_changes(self) -> None:
        answer = ask(intent_request(self.OLD, self.NEW, {"changes": [WEB_CHANGE]}))
        self.assertEqual(answer["status"], "certified")
        self.assertEqual(self.names(answer), [
            ("overlap", True), ("baseline", True), ("safety", True), ("effectiveness", True),
            ("non_regression", True),
        ])  # fmt: skip
        self.assertEqual(answer["obligations"][1]["allowed"], ["drop"])
        # A wider region: V2 does not accept the other ports
        wide = {**WEB_CHANGE, "dst_port": [[400, 500]]}
        answer = ask(intent_request(self.OLD, self.NEW, {"changes": [wide]}))
        self.assertEqual(answer["status"], "counterexample")
        safety = answer["obligations"][2]
        self.assertFalse(safety["holds"])
        self.assertNotEqual(safety["packet"]["dst_port"], 443)
        self.assertEqual((safety["old"], safety["new"]), ("drop", "drop"))
        # Nothing about the change: the regression is found
        answer = ask(intent_request(self.OLD, self.NEW, {"changes": [{**WEB_CHANGE, "dst_port": [[80, 80]]}]}))
        self.assertEqual(answer["obligations"][-1]["packet"]["dst_port"], 443)

    def test_overlap(self) -> None:
        other = {**WEB_CHANGE, "from": ["reject"]}
        answer = ask(intent_request(self.OLD, self.NEW, {"changes": [WEB_CHANGE, other]}))
        self.assertEqual(answer["obligations"][0]["name"], "overlap")
        self.assertFalse(answer["obligations"][0]["holds"])
        # Two changes that share their decisions may overlap
        answer = ask(intent_request(self.OLD, self.NEW, {"changes": [WEB_CHANGE, WEB_CHANGE]}))
        self.assertTrue(answer["obligations"][0]["holds"])

    def test_partial(self) -> None:
        # V2 accepts the web traffic of one source only
        new = ruleset(rule("accept", TCP, WEB_PORT, ["src", 1, 1]))
        whole = ask(intent_request(self.OLD, new, {"changes": [WEB_CHANGE]}))
        self.assertEqual(whole["status"], "counterexample")
        answer = ask(intent_request(self.OLD, new, {"changes": [{**WEB_CHANGE, "partial": True}]}))
        self.assertEqual(answer["status"], "certified")
        self.assertEqual(answer["obligations"][2]["allowed"], ["drop", "accept"])

    def test_delta(self) -> None:
        delta = {"source_cidr": [0, 0xFFFFFFFF], "dst_port": 443, "proto": 6, "expected_action": "accept"}
        invariant = {"dst_port": 22, "proto": 6, "must_be": "drop"}
        answer = ask(intent_request(self.OLD, self.NEW, {"delta": delta, "security_invariants": [invariant]}))
        self.assertEqual(answer["status"], "certified")
        self.assertEqual(
            [name for name, _ in self.names(answer)], ["delta_safety", "invariant", "effectiveness", "non_regression"]
        )
        # The effect has to concern a given source address
        answer = ask(intent_request(self.OLD, self.NEW, {"delta": {**delta, "witness_ip": 7}}))
        self.assertEqual(answer["status"], "certified")
        answer = ask(intent_request(self.OLD, self.NEW, {"delta": {**delta, "expected_action": "reject"}}))
        self.assertEqual(answer["status"], "counterexample")

    def test_limit(self) -> None:
        delta = {
            "source_cidr": [0, 0xFFFFFFFF], "dst_port": 443, "proto": 6, "expected_action": "accept",
            "limit": 1, "over_limit_action": "drop",
        }  # fmt: skip
        new = ruleset(rule("accept", TCP, WEB_PORT, ["limit", 1]))
        # The packets of the delta take a token in V2: the persistent state changes there
        answer = ask(intent_request(self.OLD, new, {"delta": delta}, stateful=True))
        self.assertEqual(answer["status"], "counterexample")
        state = answer["obligations"][-1]
        self.assertEqual((state["name"], state["holds"], state["state_differs"]), ("state", False, ["tokens 1"]))
        intent = {"delta": delta, "state_changes": "allowed"}
        for kind_new, expected in ((new, "certified"), (self.NEW, "counterexample")):
            answer = ask(intent_request(self.OLD, kind_new, intent, stateful=True))
            self.assertEqual(answer["status"], expected)
            entry = answer["obligations"][0]
            self.assertEqual(entry["holds"], expected == "certified")
            if not entry["holds"]:
                self.assertTrue(entry["reference"])
                self.assertEqual((entry["old"], entry["new"]), ("drop", "accept"))
        # The stateless fragment has no `limit`: the reference is evaluated by the stateful checker
        answer = ask(intent_request(self.OLD, new, {"delta": delta}))
        self.assertEqual(answer["status"], "unsupported")
        answer = ask(intent_request(self.OLD, self.NEW, {"delta": delta}))
        self.assertEqual(answer["status"], "counterexample")

    def test_preserve_earlier_rules(self) -> None:
        delta = {
            "source_cidr": [0, 0xFFFFFFFF], "dst_port": 443, "proto": 6, "expected_action": "accept",
            "preserve_earlier_rules": True,
        }  # fmt: skip
        # An earlier rule drops the web traffic of one source: it keeps its decision
        old = ruleset(rule("drop", ["src", 1, 1]))
        new = ruleset(rule("drop", ["src", 1, 1]), rule("accept", TCP, WEB_PORT))
        self.assertEqual(ask(intent_request(old, new, {"delta": delta}))["status"], "certified")
        without = {key: value for key, value in delta.items() if key != "preserve_earlier_rules"}
        self.assertEqual(ask(intent_request(old, new, {"delta": without}))["status"], "counterexample")
        # Two changed chains
        two = ruleset(rule("accept", TCP, WEB_PORT), OTHER=[rule("drop")])
        answer = ask(intent_request(ruleset(OTHER=[]), two, {"delta": delta}), code=2)
        self.assertIn("single chain", answer["reason"])

    def test_malformed(self) -> None:
        for intent, reason in (
            ({"changes": [{**WEB_CHANGE, "dport": 1}]}, "unknown key `dport`"),
            ({"changes": [WEB_CHANGE], "chain": "OUTPUT"}, "chain `OUTPUT`"),
            ({"changes": [WEB_CHANGE], "delta": {}}, "either `delta` or `changes`"),
            ({"changes": [{**WEB_CHANGE, "icmp_type": [3]}]}, "type, code"),
        ):
            with self.subTest(reason=reason):
                answer = ask(intent_request(self.OLD, self.NEW, intent), code=2)
                self.assertIn(reason, answer["reason"])


# --- The fixtures of the proof engine ---------------------------------------------------------


def former_results(problem: symbolic.FirewallProblem) -> dict[str, bool] | str:
    """
    The result of each obligation through the former requests: one evolution, and for an agreement
    with a reference ruleset, a second evolution with this ruleset as V1. Or the reason of `unsupported`.
    """
    for kind in problem.kinds:
        answer = symbolic.run_checker(problem.request(kind), None)
        if answer["status"] != "unsupported":
            break
    if answer["status"] == "unsupported":
        return answer["reason"]
    found = answer["obligations"]
    results = {claim.name: entry["holds"] for claim, entry in zip(problem.claims, found["safety"], strict=True)}
    results["firewall_effectiveness"] = found["effectiveness"]["holds"]
    results["firewall_non_regression"] = found["non_regression"]["holds"]
    if problem.has_reference:
        evo = problem.evo
        if evo.preserved_chain:
            reference = firewall.ruleset_to_json(evo._probes[evo.expected], evo.depth, problem.ids)
        else:
            test = firewall.Condition("limit", evo.bucket).to_json(problem.ids)
            limited = {"conds": [test], "target": [evo.expected]}
            reference = {"policy": evo.over_limit, "depth": 0, "chains": [{"name": evo.chain, "rules": [limited]}]}
        # The claim about the delta is about decisions: the reference version may leave another state
        request = {
            "mode": "evolution", "main": evo.chain, "old": reference, "new": problem.models["new"],
            "valid": problem.delta, "delta": ["none"], "safety": [], "compare": "decisions",
        }  # fmt: skip
        for other in problem.kinds[problem.kinds.index(kind) :]:
            agreement = symbolic.run_checker({"kind": other, **request}, None)
            if agreement["status"] != "unsupported":
                break
        if agreement["status"] == "unsupported":
            return agreement["reason"]
        results[problem.agreement.name] = agreement["obligations"]["non_regression"]["holds"]
    return results


class TestFixtures(unittest.TestCase):
    def test_firewall_fixtures(self) -> None:
        counts: Counter = Counter()

        def compare(files: tuple[Path, Path, Path], rejected: set[str]) -> None:
            problem = symbolic.load("firewall", *files)
            report = symbolic.check(problem)
            if not isinstance(problem, symbolic.FirewallProblem):
                return
            former = former_results(problem)
            if report.unsupported:
                counts["unsupported"] += 1
                problems.append(("unsupported", former)) if not isinstance(former, str) else None
                return
            counts["references" if problem.has_reference else "evolutions"] += 1
            now = {o.name: o.passed for o in report.obligations}
            problems.append((now, former)) if now != former else None

        for case_class in (
            test_firewall_model.TestEvolutions, test_firewall_stateful.TestLimitEvolutions,
            test_firewall_stateful.TestStateEvolutions, test_firewall_chains.TestChainEvolutions,
            test_firewall_chains.TestEarlierRules, test_firewall_chains.TestChainScale,
        ):  # fmt: skip
            for name in unittest.TestLoader().getTestCaseNames(case_class):
                problems: list[Any] = []
                result = recorder(case_class, compare)(name).run()
                with self.subTest(fixture=f"{case_class.__name__}.{name}"):
                    self.assertEqual(result.failures + result.errors, [])
                    self.assertEqual(problems, [])
        print(f"\nfirewall fixtures through both paths: {dict(counts)}")
        self.assertEqual(sum(counts.values()), 75)
        self.assertGreater(counts["references"], 0)


# --- Intents with `changes` -------------------------------------------------------------------


def former_changes_results(problem: ChangesProblem) -> dict[str, bool]:
    """
    The result of each obligation of an intent with `changes` through the former questions to the
    checker. Raises `ValueError` for two changes that overlap and give other decisions.
    """
    evo, changes = problem.evo, problem.intent.changes
    regions = [change.region() for change in changes]
    pairs = [
        (i, j) for (i, a), (j, b) in itertools.combinations(enumerate(changes), 2) if firewall_changes._exclusive(a, b)
    ]
    for (i, j), packet in zip(pairs, evo.find([Query(["and", regions[i], regions[j]], ()) for i, j in pairs])):
        if packet is not None:
            raise ValueError(f"Changes {i + 1} and {j + 1} of the intent overlap and give other decisions")
    results: dict[str, bool] = {}
    for index, (change, region) in enumerate(zip(changes, regions), start=1):
        both = (change.before, change.after)
        old, new, old_both, new_both = evo.find([
            Query(region, change.allowed1, of_v1=True), Query(region, change.allowed2),
            Query(region, both, of_v1=True), Query(region, both),
        ])  # fmt: skip
        if change.partial:
            if old is None or new is not None:
                new = new_both
            else:
                old = old_both
        results[f"firewall_change_{index}_baseline"] = old is None
        results[f"firewall_change_{index}_safety"] = new is None
        results[f"firewall_change_{index}_effectiveness"] = evo.find_change(region, inside=True) is not None
    invariants = evo.find([
        Query(firewall._invariant_region(inv).to_json(), (inv["must_be"],)) for inv in problem.intent.invariants
    ])  # fmt: skip
    for index, packet in enumerate(invariants, start=1):
        results[f"firewall_invariant_{index}"] = packet is None
    # With the stateful checker, the persistent state is kept outside the changes, and also inside
    # them unless the intent allows its changes there
    allowed = problem.intent.state_changes == "allowed"
    kept = evo.find_state_change(list(changes), inside=not allowed) is None
    results["firewall_non_regression"] = evo.find_change_outside(list(changes)) is None and kept
    return results


class TestChanges(unittest.TestCase):
    def test_intents_of_the_inference_tests(self) -> None:
        """Every intent with `changes` that `test_infer_firewall` verifies, through both paths."""
        compared: Counter = Counter()
        mismatches: list[Any] = []
        verify = ChangesProblem._obligations

        def both(problem: ChangesProblem, timeout_s: float | None) -> Any:
            try:
                former: dict[str, bool] | str = former_changes_results(problem)
            except firewall_changes.OutsideFragment:
                former = "unsupported"
            except ValueError:
                former = "overlap"
            try:
                results = verify(problem, timeout_s)
            except firewall_changes.OutsideFragment:
                now: dict[str, bool] | str = "unsupported"
                # A checker without an answer (a test that mocks a timeout) says nothing to compare
                if now != former and problem.no_answer is None:
                    mismatches.append((problem.intent, now, former))
                raise
            except ValueError:
                if former != "overlap":
                    mismatches.append((problem.intent, "overlap", former))
                compared["overlap"] += 1
                raise
            now = {result.name: result.passed for result in results}
            if now != former:
                mismatches.append((problem.intent, now, former))
            compared["certified" if all(now.values()) else "rejected"] += 1
            return results

        with mock.patch.object(ChangesProblem, "_obligations", both):
            for case_class in (test_infer_firewall.TestVerification, test_infer_firewall.TestInference):
                suite = unittest.TestLoader().loadTestsFromTestCase(case_class)
                result = unittest.TestResult()
                suite.run(result)
                self.assertEqual([*result.failures, *result.errors], [])
        print(f"\nintents with `changes` through both paths: {dict(compared)}")
        self.assertEqual(mismatches, [])
        self.assertGreater(compared["certified"], 10)
        self.assertGreater(compared["rejected"], 3)


# --- Nginx: the protocol ----------------------------------------------------------------------


def location(path: str = "/", **fields: Any) -> dict[str, Any]:
    """A prefix location without body limit."""
    return {"path": path, "kind": ["plain"], "max_body_bytes": None, **fields}


def nginx_request(old: list[Any], new: list[Any], intent: dict[str, Any]) -> dict[str, Any]:
    return {"kind": "nginx_intent", "old": [old], "new": [new], "intent": intent}


SWITCH = {"path_prefix": ["/"], "from": [{"proxy": "http://a"}], "to": [{"proxy": "http://b"}]}


class TestNginxProtocol(unittest.TestCase):
    OLD = [location(upstream="http://a")]
    NEW = [location(upstream="http://b")]

    def names(self, answer: dict[str, Any]) -> list[tuple[str, bool]]:
        return [(entry["name"], entry["holds"]) for entry in answer["obligations"]]

    def test_changes(self) -> None:
        answer = ask(nginx_request(self.OLD, self.NEW, {"changes": [SWITCH]}))
        self.assertEqual(answer["status"], "certified")
        self.assertEqual(self.names(answer), [
            ("baseline", True), ("safety", True), ("effectiveness", True), ("non_regression", True),
        ])  # fmt: skip
        # Another upstream in V2: the request is shown with both outcomes
        answer = ask(nginx_request(self.OLD, self.NEW, {"changes": [{**SWITCH, "to": [{"proxy": "http://c"}]}]}))
        self.assertEqual(answer["status"], "counterexample")
        safety = answer["obligations"][1]
        self.assertFalse(safety["holds"])
        self.assertEqual((safety["old"]["value"], safety["new"]["value"]), ("http://a", "http://b"))
        # A region that does not hold the change: the regression is found
        answer = ask(nginx_request(self.OLD, self.NEW, {"changes": [{**SWITCH, "path_prefix": ["/x"]}]}))
        self.assertFalse(answer["obligations"][-1]["holds"])
        self.assertFalse(answer["obligations"][-1]["request"]["path"].startswith("/x"))

    def test_redirected_and_files(self) -> None:
        # Without an internal redirect, `redirected: true` is not the outcome
        to = [{"proxy": "http://b", "redirected": True}]
        answer = ask(nginx_request(self.OLD, self.NEW, {"changes": [{**SWITCH, "to": to}]}))
        self.assertEqual(answer["status"], "counterexample")
        static = [location(root=["/srv/www", 0])]
        files = [{"file": "/srv/www"}, *({"status": code} for code in (301, 403, 404, 405))]
        answer = ask(nginx_request(self.OLD, static, {"changes": [{**SWITCH, "to": files}]}))
        self.assertEqual(answer["status"], "certified")
        answer = ask(nginx_request(self.OLD, static, {"changes": [{**SWITCH, "to": [{"file": "/srv/other"}, *files[1:]]}]}))
        self.assertEqual(answer["status"], "counterexample")

    def test_partial(self) -> None:
        two = [location(upstream="http://a"), location("/b", upstream="http://b")]
        change = {**SWITCH, "partial": True}
        answer = ask(nginx_request(self.OLD, two, {"changes": [change]}))
        self.assertEqual(answer["status"], "certified")
        (name, holds), *_ = self.names(answer)
        self.assertEqual((name, holds), ("partial", True))
        self.assertEqual(answer["obligations"][0]["safety"]["allowed"], "both")
        # Nothing keeps its outcome, and nothing goes to the expected upstream
        answer = ask(nginx_request(self.OLD, two, {"changes": [{**change, "to": [{"proxy": "http://c"}]}]}))
        self.assertEqual(answer["status"], "counterexample")
        # A replacement: some requests go from 403 to 404, the others keep their outcome
        old = [location(upstream="http://a"), location("/s", return_status=403), location("/t", return_status=403)]
        new = [location(upstream="http://a"), location("/s", return_status=404), location("/t", return_status=403)]
        change = {"path_prefix": ["/"], "from": [{"status": 403}], "to": [{"status": 404}], "partial": True}
        answer = ask(nginx_request(old, new, {"changes": [change]}))
        self.assertEqual(answer["status"], "certified")
        self.assertTrue(answer["obligations"][0]["replacement"])

    def test_directives(self) -> None:
        old, new = [location(upstream="http://a", ctx=1)], [location(upstream="http://a", ctx=2)]
        same = {"old_contexts": [[1, 5]], "new_contexts": [[2, 5]]}
        answer = ask(nginx_request(old, new, {"changes": [{"directives": same}]}))
        self.assertEqual(self.names(answer), [("directives", True), ("effectiveness", True), ("non_regression", True)])
        other = {"old_contexts": [[1, 5]], "new_contexts": [[2, 6]]}
        answer = ask(nginx_request(old, new, {"changes": [{"directives": other}]}))
        self.assertEqual(answer["obligations"][0]["holds"], False)

    def test_delta(self) -> None:
        old = [location(upstream="http://a", max_body_bytes=10)]
        new = [location(upstream="http://a", max_body_bytes=20)]
        delta = {
            "server": 0, "path": "/", "prefix": True, "old_max_body": 10, "new_max_body": 20,
            "expected_upstream": "http://a", "context": 0,
        }  # fmt: skip
        answer = ask(nginx_request(old, new, {"delta": delta}))
        self.assertEqual(answer["status"], "certified")
        self.assertEqual(
            [name for name, _ in self.names(answer)], ["delta_safety", "delta_safety", "effectiveness", "non_regression"]
        )
        answer = ask(nginx_request(old, new, {"delta": {**delta, "new_max_body": 30}}))
        self.assertEqual(answer["status"], "counterexample")
        invariant = {"server": 0, "path": "/", "unauthenticated_status": 401, "max_body_bytes": 20, "context": 0}
        answer = ask(nginx_request(old, new, {"delta": delta, "security_invariants": [invariant]}))
        self.assertEqual([name for name, holds in self.names(answer) if not holds], ["invariant"])

    def test_malformed(self) -> None:
        for intent, reason in (
            ({"changes": [{**SWITCH, "port": 1}]}, "unknown key `port`"),
            ({"changes": [SWITCH], "delta": {}}, "either `delta` or `changes`"),
            ({"changes": [{**SWITCH, "to": [{"proxy": "x", "status": 1}]}]}, "one of `proxy`"),
        ):
            with self.subTest(reason=reason):
                answer = ask(nginx_request(self.OLD, self.NEW, intent), code=2)
                self.assertIn(reason, answer["reason"])
        answer = ask({**nginx_request(self.OLD, self.NEW, {"changes": [SWITCH]}), "new": [self.NEW, self.NEW]}, code=2)
        self.assertIn("number of servers", answer["reason"])


# --- Nginx: the fixtures of the proof engine --------------------------------------------------


def former_nginx_results(problem: symbolic.NginxProblem) -> dict[str, bool] | str:
    """The result of each obligation through the former request: one evolution with the claims as regions."""
    answer = symbolic.run_checker(problem.request("nginx"), None)
    if answer["status"] == "unsupported":
        return answer["reason"]
    found = answer["obligations"]
    entries = iter(found["safety"])
    results = {claim.name: all([next(entries)["holds"] for _ in claim.parts]) for claim in problem.claims}
    results["nginx_effectiveness"] = found["effectiveness"]["holds"]
    results["nginx_non_regression"] = found["non_regression"]["holds"]
    return results


class TestNginxFixtures(unittest.TestCase):
    def test_nginx_fixtures(self) -> None:
        counts: Counter = Counter()

        def compare(files: tuple[Path, Path, Path], rejected: set[str]) -> None:
            problem = symbolic.load("nginx", *files)
            report = symbolic.check(problem)
            former = former_nginx_results(problem)
            if report.unsupported:
                counts["unsupported"] += 1
                problems.append(("unsupported", former)) if not isinstance(former, str) else None
                return
            counts["certified" if report.passed else "rejected"] += 1
            now = {o.name: o.passed for o in report.obligations}
            problems.append((now, former)) if now != former else None

        for case_class in (
            test_nginx_model.TestProvability, test_nginx_model.TestContext, test_nginx_model.TestOpaqueLocations,
            test_nginx_model.TestInclude, test_nginx_model.TestSeveralServers, test_nginx_exact.TestAccessProofs,
            test_nginx_exact.TestRedirectProofs,
        ):  # fmt: skip
            for name in unittest.TestLoader().getTestCaseNames(case_class):
                problems: list[Any] = []
                result = recorder(case_class, compare)(name).run()
                with self.subTest(fixture=f"{case_class.__name__}.{name}"):
                    self.assertEqual(result.failures + result.errors, [])
                    self.assertEqual(problems, [])
        print(f"\nnginx fixtures through both paths: {dict(counts)}")
        self.assertEqual(dict(counts), {"certified": 30, "rejected": 36})


# --- Nginx: intents with `changes` ------------------------------------------------------------

UNDECIDED = "not decided"


def former_nginx_changes_results(problem: nginx_changes.ChangesProblem) -> dict[str, bool | str]:
    """
    The result of each obligation of an intent with `changes` through the former questions to the checker,
    as `ChangesProblem` asked them before the request `nginx_intent`: `UNDECIDED` for a claim that they did
    not decide.
    """
    evo, changes = problem.evo, problem.intent.changes
    regions = [change.region(evo.count) for change in changes]
    queries = []
    for change, region in zip(changes, regions, strict=True):
        both = tuple(dict.fromkeys((*change.before, *change.after)))
        if change.directives is None:
            queries += [nginx_changes.Query(region, change.before, True), nginx_changes.Query(region, change.after)]
            if change.partial:
                queries += [nginx_changes.Query(region, both, True), nginx_changes.Query(region, both)]
    invariants = [problem._invariant(*invariant)[1] for invariant in problem.intent.invariants]
    found = iter(evo.find([*queries, *(query for parts in invariants for query in parts)]))
    effects = evo.find_changes(regions)

    def verdict(result: Any) -> bool | str:
        return UNDECIDED if isinstance(result, nginx_changes.Undecided) else result is None

    results: dict[str, bool | str] = {}
    for index, (change, region, effect) in enumerate(zip(changes, regions, effects, strict=True), start=1):
        name = f"nginx_change_{index}"
        if change.directives is not None:
            results[f"{name}_directives"] = evo.check_directives(change, region) is None
        else:
            old, new = next(found), next(found)
            replaced = False
            if change.partial:
                old_both, new_both = next(found), next(found)
                if old is None and new is not None:
                    new = new_both
                elif new is None and old is not None:
                    old = old_both
                elif old is not None:
                    replaced = evo.check_replacement(change, region)
            if replaced:
                results[f"{name}_replacement"] = True
            else:
                results[f"{name}_baseline"], results[f"{name}_safety"] = verdict(old), verdict(new)
        results[f"{name}_effectiveness"] = effect is not None
    for index, parts in enumerate(invariants, start=1):
        verdicts = [verdict(next(found)) for _ in parts]
        results[f"nginx_security_invariant_{index}"] = (
            False if False in verdicts else UNDECIDED if UNDECIDED in verdicts else True
        )
    outside = evo.find_change(["and", evo.possible, *(["not", region] for region in regions)])
    results["nginx_non_regression"] = outside is None
    return results


class TestNginxChanges(unittest.TestCase):
    def test_intents_of_the_inference_tests(self) -> None:
        """Every intent with `changes` that `test_infer_nginx` verifies, through both paths."""
        compared: Counter = Counter()
        mismatches: list[Any] = []
        decided: list[Any] = []
        verify = nginx_changes.ChangesProblem._obligations

        def both(problem: nginx_changes.ChangesProblem, timeout_s: float | None) -> Any:
            try:
                former: dict[str, bool | str] | str = former_nginx_changes_results(problem)
            except nginx_changes.OutsideFragment:
                former = "unsupported"
            try:
                results = verify(problem, timeout_s)
            except nginx_changes.OutsideFragment as exc:
                # The kernel engine refuses some configurations by their size, during the obligations
                if former != "unsupported" and "too large for an evaluation in the kernel" not in str(exc):
                    mismatches.append((problem.intent, "unsupported", former))
                compared["unsupported"] += 1
                raise
            now = {result.name: result.passed for result in results}
            if isinstance(former, str) or UNDECIDED in former.values():
                # The former path gave no answer for some claims, which are decided now
                decided.append((problem.intent, now, former))
                compared["decided now"] += 1
            elif now != former:
                mismatches.append((problem.intent, now, former))
            else:
                compared["certified" if all(now.values()) else "rejected"] += 1
            return results

        with mock.patch.object(nginx_changes.ChangesProblem, "_obligations", both):
            for case_class in (test_infer_nginx.TestVerification, test_infer_nginx.TestInference):
                suite = unittest.TestLoader().loadTestsFromTestCase(case_class)
                result = unittest.TestResult()
                suite.run(result)
                self.assertEqual([*result.failures, *result.errors], [])
        print(f"\nnginx intents with `changes` through both paths: {dict(compared)}")
        for intent, now, former in decided:
            print(f"  decided now: {now}, former: {former}")
        self.assertEqual(mismatches, [])
        self.assertGreater(compared["certified"], 10)
        self.assertGreater(compared["rejected"], 3)


if __name__ == "__main__":
    unittest.main()
