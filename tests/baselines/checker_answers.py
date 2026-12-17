#!/usr/bin/env python3
"""
How often the firewall and nginx checkers answer `unsupported`, and why (`docs/coverage.md`, section
"Answers of the checkers").

    python3 tests/baselines/checker_answers.py [--parts corpus,fixtures,history,random] [--jobs N]

Inputs:
  - corpus: the parsed files of the public firewall corpus (`scripts/fetch_corpus.py`, directory
    `$LEAN_DIFF_PROOF_CORPUS`): each pair of consecutive parsed versions of one directory, and each file
    against itself without the middle rule of its analysed chain, for both checkers (equivalence);
  - fixtures: the firewall and nginx fixtures of the proof engine, through the symbolic engine;
  - history: the pairs of consecutive versions of `nginx_history.py` that both parse (equivalence);
  - random: the random generators of `test_symbolic_cli.py` (equivalence).
A part whose input is missing says so and is skipped. Each request has a limit of 300 s; the static
fragment (`diffprove-check --fragment`) is computed apart, with a limit of 30 s. `--binary`
runs a copy of the checker, for example one built from an earlier commit.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path[:0] = [str(ROOT / "src"), str(ROOT / "tests"), str(HERE)]

from lean_diff_proof import symbolic  # noqa: E402
from lean_diff_proof.frontends import firewall, nginx  # noqa: E402

TIMEOUT_S = 300.0
FRAGMENT_TIMEOUT_S = 30.0
Row = tuple[str, Counter, Counter]
BINARY: list[Path] = []     # the checker, once it is found or given


def run(request: dict[str, Any], args: list[str], timeout_s: float) -> dict[str, Any] | None:
    if not BINARY:
        BINARY.append(symbolic.find_binary())
    try:
        proc = subprocess.run(
            [str(BINARY[0]), *args], input=json.dumps(request), capture_output=True, encoding="utf-8",
            timeout=timeout_s,
        )  # fmt: skip
    except subprocess.TimeoutExpired:
        return None
    return json.loads(proc.stdout)


def ask(request: dict[str, Any], *_: Any, **__: Any) -> dict[str, Any]:
    """
    The answer of the checker, and whether the request is in its static fragment (`Request.fragment`),
    which a second run computes. That predicate follows every branch of the trees, so it can take much
    longer than the answer: after `FRAGMENT_TIMEOUT_S`, it is `None`.
    """
    answer = run(request, [], TIMEOUT_S) or {"status": "unsupported", "reason": f"no answer in {TIMEOUT_S:g} s"}
    found = run(request, ["--fragment"], FRAGMENT_TIMEOUT_S)
    return {**answer, "fragment": None if found is None else found.get("fragment")}


def reason_class(answer: dict[str, Any]) -> str:
    """The reason of an `unsupported` answer, without the places that it names."""
    text = str(answer.get("reason", ""))
    text = re.sub(r": V[12], chain .*$", "", text)
    text = re.sub(r"\d+", "N", text)
    return " ".join(text.split())[:160]


def tally(answers: list[dict[str, Any]]) -> tuple[Counter, Counter]:
    statuses: Counter = Counter(a.get("status", "error") for a in answers)
    statuses["answers"] = len(answers)
    statuses["fragment"] = sum(a.get("fragment") is True for a in answers)
    statuses["fragment not computed"] = sum(a.get("fragment", False) is None for a in answers)
    # The static fragment implies an answer other than `unsupported` (`CliSpec.run_complete_fragment`)
    statuses["fragment but unsupported"] = sum(
        a.get("fragment") is True and a.get("status") == "unsupported" for a in answers
    )
    reasons: Counter = Counter(reason_class(a) for a in answers if a.get("status") == "unsupported")
    return statuses, reasons


def ask_all(requests: list[dict[str, Any]], jobs: int) -> list[dict[str, Any]]:
    with ThreadPoolExecutor(jobs) as pool:
        return list(pool.map(ask, requests))


def firewall_request(kind: str, ir1: firewall.FirewallIR, ir2: firewall.FirewallIR) -> dict[str, Any]:
    ids = firewall.environment_table(ir1, ir2)
    depth = max(ir1.depth, ir2.depth)
    return {
        "kind": kind, "mode": "equiv", "main": ir1.chain,
        "old": firewall.ruleset_to_json(ir1, depth, ids), "new": firewall.ruleset_to_json(ir2, depth, ids),
    }  # fmt: skip


def without_middle_rule(ir: firewall.FirewallIR) -> firewall.FirewallIR | None:
    rules = ir.chains.get(ir.chain, [])
    if not rules:
        return None
    chains = {**ir.chains, ir.chain: rules[: len(rules) // 2] + rules[len(rules) // 2 + 1 :]}
    return firewall.FirewallIR(ir.chain, dict(ir.policies), chains, ir.called, ir.depth)


def part_corpus(jobs: int) -> list[Row]:
    from corpus import CORPUS
    from test_corpus_counts import candidates

    if not CORPUS.is_dir():
        print("corpus: skipped, the firewall corpus is not installed", file=sys.stderr)
        return []
    parsed: list[tuple[Path, firewall.FirewallIR]] = []
    for path in candidates(CORPUS):
        try:
            parsed.append((path, firewall.parse_iptables(path)))
        except firewall.UnsupportedFirewallRuleError:
            continue
    pairs = [(a[1], b[1]) for a, b in zip(parsed, parsed[1:]) if a[0].parent == b[0].parent]
    removed = [(ir, cut) for _, ir in parsed if (cut := without_middle_rule(ir)) is not None]
    rows = []
    for kind in ("firewall", "firewall_stateful"):
        for name, items in (("consecutive versions", pairs), ("one rule removed", removed)):
            answers = ask_all([firewall_request(kind, a, b) for a, b in items], jobs)
            rows.append((f"corpus ({len(parsed)} files), {name}, `{kind}`", *tally(answers)))
    return rows


def part_fixtures(_: int) -> list[Row]:
    import unittest
    from unittest import mock

    import test_firewall_chains
    import test_firewall_model
    import test_firewall_stateful
    import test_nginx_exact
    import test_nginx_model
    import test_symbolic_cli

    domains = {
        "firewall": [
            test_firewall_model.TestEvolutions, test_firewall_stateful.TestLimitEvolutions,
            test_firewall_stateful.TestStateEvolutions, test_firewall_chains.TestChainEvolutions,
            test_firewall_chains.TestEarlierRules, test_firewall_chains.TestChainScale,
        ],
        "nginx": [
            test_nginx_model.TestProvability, test_nginx_model.TestContext, test_nginx_model.TestOpaqueLocations,
            test_nginx_model.TestInclude, test_nginx_model.TestSeveralServers, test_nginx_exact.TestAccessProofs,
            test_nginx_exact.TestRedirectProofs,
        ],
    }  # fmt: skip
    rows = []
    for domain, classes in domains.items():
        answers: list[dict[str, Any]] = []

        def recorded(request: dict[str, Any], *_: Any, **__: Any) -> dict[str, Any]:
            answer = ask(request)
            answers.append(answer)
            return answer

        def compare(files: tuple[Path, Path, Path], _: set[str], domain: str = domain) -> None:
            symbolic.check(symbolic.load(domain, *files))

        with mock.patch.object(symbolic, "run_checker", recorded):
            for case_class in classes:
                for name in unittest.TestLoader().getTestCaseNames(case_class):
                    test_symbolic_cli.recorder(case_class, compare)(name).run()
        rows.append((f"{domain} fixtures, requests of the symbolic engine", *tally(answers)))
    return rows


def part_history(jobs: int) -> list[Row]:
    import nginx_history

    if not nginx_history.cache_dir().is_dir():
        print("history: skipped, no downloaded versions", file=sys.stderr)
        return []
    manifest = nginx_history.load_manifest()
    rows = []
    for series in manifest["series"]:
        stock = series["name"] == "nextcloud"
        requests = []
        for (_, v1), (_, v2) in zip(*(lambda vs: (vs, vs[1:]))(nginx_history.versions(series, stock))):
            try:
                ir1, ir2 = nginx._load_versions(v1, v2)
            except Exception:  # noqa: BLE001 - a version that does not parse is not a pair of the table
                continue
            ids = nginx._IdTable()
            models = {
                name: [[nginx.location_to_json(loc, ids) for loc in server.routes] for server in ir.servers]
                for name, ir in (("old", ir1), ("new", ir2))
            }
            requests.append({"kind": "nginx", "mode": "equiv", **models})
        answers = ask_all(requests, jobs)
        suffix = ", `--stock`" if stock else ""
        rows.append((f"nginx history, {series['name']}{suffix} ({len(requests)} pairs)", *tally(answers)))
    return rows


def part_random(jobs: int) -> list[Row]:
    import test_symbolic_cli as t

    rows = []
    for kind, seeds in (("firewall", range(200)), ("firewall_stateful", range(1000, 1200))):
        requests = []
        for seed in seeds:
            ir1, ir2 = t.RandomRulesets(seed, kind == "firewall_stateful").pair()
            ids = firewall.environment_table(ir1, ir2)
            models = {name: firewall.ruleset_to_json(ir, 1, ids) for name, ir in (("old", ir1), ("new", ir2))}
            requests.append({"kind": kind, "mode": "equiv", "main": "INPUT", **models})
        rows.append((f"random rulesets, `{kind}` ({len(requests)})", *tally(ask_all(requests, jobs))))
    for case_class, seeds in (
        (t.RandomSites, range(2000, 2150)), (t.RandomWorldSites, range(3000, 3150)),
        (t.RandomCaptureSites, range(4000, 4060)),
    ):  # fmt: skip
        requests = []
        for seed in seeds:
            ir1, ir2 = case_class(seed).pair()
            ids = nginx._IdTable()
            models = {
                name: [[nginx.location_to_json(loc, ids) for loc in server.routes] for server in ir.servers]
                for name, ir in (("old", ir1), ("new", ir2))
            }
            requests.append({"kind": "nginx", "mode": "equiv", **models})
        rows.append((f"random sites, `{case_class.__name__}` ({len(requests)})", *tally(ask_all(requests, jobs))))
    return rows


PARTS = {"corpus": part_corpus, "fixtures": part_fixtures, "history": part_history, "random": part_random}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--parts", default=",".join(PARTS))
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--binary", type=Path, help="a copy of `diffprove-check` to use, instead of building it")
    args = parser.parse_args(argv)
    if args.binary is not None:
        BINARY.append(args.binary)
    print("| input | answers | certified | counterexample | unsupported | static fragment (not computed) | causes of `unsupported` |")
    print("|---|---|---|---|---|---|---|")
    failed = False
    try:
        for part in args.parts.split(","):
            for name, statuses, reasons in PARTS[part](args.jobs):
                causes = "; ".join(f"{reason} ({count})" for reason, count in reasons.most_common()) or "none"
                print(
                    f"| {name} | {statuses['answers']} | {statuses['certified']} | {statuses['counterexample']} "
                    f"| {statuses['unsupported']} | {statuses['fragment']} ({statuses['fragment not computed']}) | {causes} |",
                    flush=True,
                )  # fmt: skip
                if statuses["fragment but unsupported"]:
                    print(f"{name}: unsupported in the static fragment", file=sys.stderr)
                    failed = True
    finally:
        symbolic.close_checkers()
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
