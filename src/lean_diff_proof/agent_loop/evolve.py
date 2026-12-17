"""
Evolution tasks: a change request in words, with a hidden oracle intent.

The agent sees the original function and the request. Its answer is checked against the original and
the oracle intent (`check.check_evolution`): the new version must stay in the output range of the
intent, return the requested value in the delta region when the intent says which (`delta_output`),
differ from the original somewhere in that region, and return what the original returns everywhere
else (`unchanged_when`), on every valid input. The oracle is never shown to the agent; a counterexample
is, after the round in which it was found.

The first specs reuse the intents of the fixtures of the repository (read from their files when
they are constants there, copied otherwise, with the test named); the others are new, on the
functions of the `corpus` source and of the fixtures. Each spec has a reference answer, which the
tests check: it is certified, and the original itself is not.
"""

from __future__ import annotations

import ast
from collections.abc import Iterator
from dataclasses import dataclass, field
from functools import cache
from pathlib import Path
from typing import Any

import yaml

from lean_diff_proof.agent_loop.check import FunctionCase

REPO_ROOT = Path(__file__).resolve().parents[3]


@dataclass(frozen=True)
class EvolveSpec:
    """`request` is what the agent reads; `intent` (one entry of `changed_endpoints`) is the hidden oracle."""

    case_id: str
    slug: str
    request: str
    intent: dict[str, Any]
    reference: str
    origin: str = "new"
    reference_helpers: tuple[str, ...] = field(default=())


def _constant(path: str, name: str) -> str:
    """The string constant `name` of a file of the repository."""
    tree = ast.parse((REPO_ROOT / path).read_text(encoding="utf-8"))
    for node in tree.body:
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == name for t in node.targets):
            value = ast.literal_eval(node.value)
            assert isinstance(value, str)
            return value
    raise KeyError(f"{name} not in {path}")


def _intent_of(text: str, endpoint: str) -> dict[str, Any]:
    entry = yaml.safe_load(text)["changed_endpoints"][endpoint]
    return {k: v for k, v in entry.items() if k != "witness_input"}


def _exact(unchanged: str, delta: str, valid: str | None = None) -> dict[str, Any]:
    """An intent that fixes the new version everywhere (on the valid inputs): `delta` where not `unchanged`."""
    intent: dict[str, Any] = {"output_range": None, "unchanged_when": unchanged, "delta_output": delta}
    if valid is not None:
        intent = {"valid_input": valid, **intent}
    return intent


# --- Functions of the specs that no task source gives: copied from the tests named in `origin` -------

REPAIR_QUOTA = FunctionCase(
    "test_agent_repair_scenarios:compute_quota", "compute_quota",
    "def compute_quota(req: int, tier: str) -> int:\n"
    "    raw = clamp_int(req, 0, 1000000000) if tier == 'free' else clamp_int(req, 0, 4000000000)\n"
    "    return legacy_u32(raw)",
    ("def clamp_int(x: int, lo: int, hi: int) -> int:\n    return max(lo, min(x, hi))",
     "def legacy_u32(x: int) -> int:\n    return x % 4294967296"),
    "test_agent_repair_scenarios",
)  # fmt: skip
CHECKER_CAP = FunctionCase(
    "test_python_checker:f", "f", "def f(x: int) -> int:\n    return min(x, 10)", (), "test_python_checker",
)
INLINE_CASES = (REPAIR_QUOTA, CHECKER_CAP)


@cache
def specs() -> tuple[EvolveSpec, ...]:
    realistic = "tests/test_python_realistic.py"
    reused = [
        EvolveSpec(
            "api_v1:compute_quota", "widen_paid_tier",
            "Raise the storage quota of the paying tiers (every tier other than 0) from 4,000,000,000 to "
            "16,000,000,000 bytes. The free tier (tier 0) and every request of at most 4,000,000,000 bytes "
            "keep their current result. Only requests >= 0 and tiers >= 0 matter.",
            _intent_of((REPO_ROOT / "examples/python_api/intent.yaml").read_text(encoding="utf-8"), "compute_quota"),
            "def compute_quota(requested_bytes: int, tier: int) -> int:\n    if tier == 0:\n"
            "        return clamp_int(requested_bytes, 0, 1000000000)\n"
            "    return clamp_int(requested_bytes, 0, 16000000000)",
            "examples/python_api/intent.yaml",
        ),
        EvolveSpec(
            "test_python_realistic:compute_bill_cents", "volume_pricing",
            "Plans other than 'free' and 'pro' get volume pricing: when usage_gb is above 1000, the amount "
            "before the annual discount becomes 5000 cents plus 3 cents for each GB above 1000, instead of "
            "5 cents per GB. The annual discount is applied to it as it is now. Nothing else changes. "
            "Only usage_gb >= 0 matters.",
            _intent_of(_constant(realistic, "BILLING_INTENT"), "compute_bill_cents"),
            "def compute_bill_cents(usage_gb: int, plan: str, annual: bool) -> int:\n"
            "    if plan == 'free':\n        return 0\n"
            "    if plan == 'pro':\n        raw = usage_gb * 10\n"
            "    elif usage_gb > 1000:\n        raw = 5000 + (usage_gb - 1000) * 3\n"
            "    else:\n        raw = usage_gb * 5\n"
            "    if annual:\n        return raw - raw // 10\n    return raw",
            f"{realistic} (BILLING_INTENT)",
        ),
        EvolveSpec(
            "test_python_realistic:page_limit", "admin_500",
            "Raise the maximum page size of the role 'admin' from 100 to 500. Other roles, and admin "
            "requests of at most 100, keep their current result. Only requested >= 1 matters.",
            _intent_of(_constant(realistic, "WINDOW_INTENT"), "page_limit"),
            "def page_limit(role: str, requested: int) -> int:\n    if role == 'admin':\n"
            "        return max(1, min(requested, 500))\n    return max(1, min(requested, 50))",
            f"{realistic} (WINDOW_INTENT)",
        ),
        EvolveSpec(
            REPAIR_QUOTA.case_id, "enterprise_16gb",
            "Enterprise customers (every tier other than 'free' and 'pro') may now get up to 16,000,000,000 "
            "bytes: for them the quota is the request capped at 16,000,000,000 instead of 4,000,000,000. "
            "The tiers 'free' and 'pro', and requests of at most 4,000,000,000, keep their current result. "
            "Only req >= 0 matters.",
            {"valid_input": "req >= 0", "changed_from": [0, 4000000000], "output_range": [0, 16000000000],
             "unchanged_when": "tier == 'free' or tier == 'pro' or req <= 4000000000",
             "delta_output": "min(req, 16000000000)"},
            "def compute_quota(req: int, tier: str) -> int:\n"
            "    if tier == 'free':\n        return legacy_u32(clamp_int(req, 0, 1000000000))\n"
            "    if tier == 'pro':\n        return legacy_u32(clamp_int(req, 0, 4000000000))\n"
            "    return clamp_int(req, 0, 16000000000)",
            "tests/test_agent_repair_scenarios.py",
        ),  # fmt: skip
        EvolveSpec(
            "stdlib.calendar:leapdays", "empty_range",
            "Return 0 when y2 < y1 (an empty range of years) instead of a negative count. Every call with "
            "y1 <= y2 keeps its current result. Only years >= 1 matter.",
            {"valid_input": "y1 >= 1 and y2 >= 1", "unchanged_when": "y1 <= y2", "delta_output": "0"},
            "def leapdays(y1: int, y2: int) -> int:\n    if y2 < y1:\n        return 0\n    y1 -= 1\n    y2 -= 1\n"
            "    return y2 // 4 - y1 // 4 - (y2 // 100 - y1 // 100) + (y2 // 400 - y1 // 400)",
            "tests/test_python_stdlib_corpus.py (test_calendar_leapdays_and_isleap)",
        ),
        EvolveSpec(
            "stdlib._pydatetime:_days_before_year", "nonpositive_years",
            "Return 0 for every year below 1. Years from 1 on keep their current result. Only years >= -10000 matter.",
            {"valid_input": "year >= -10000", "unchanged_when": "year >= 1", "delta_output": "0"},
            "def _days_before_year(year: int) -> int:\n    if year < 1:\n        return 0\n    y = year - 1\n"
            "    return y * 365 + y // 4 - y // 100 + y // 400",
            "tests/test_python_stdlib_corpus.py (test_pydatetime_days_before_year_and_cmp)",
        ),
        EvolveSpec(
            "stdlib.token:ISTERMINAL", "offset_512",
            "Token numbers below 512, instead of below 256, are now terminals. Only x >= 0 matters.",
            {"valid_input": "x >= 0", "unchanged_when": "x < 256 or x >= 512", "delta_output": "True"},
            "def ISTERMINAL(x: int) -> bool:\n    return x < 512",
            "tests/test_python_stdlib_corpus.py (test_token_predicates_evolution)",
        ),
        EvolveSpec(
            CHECKER_CAP.case_id, "cap_20",
            "Raise the cap from 10 to 20: inputs up to 10 keep their result, larger ones are capped at 20 "
            "instead of 10. Only x >= 0 matters.",
            {"valid_input": "x >= 0", "unchanged_when": "x <= 10", "output_range": [0, 20]},
            "def f(x: int) -> int:\n    return min(x, 20)",
            "tests/test_python_checker.py (TestVerdicts)",
        ),
        EvolveSpec(
            "test_e2e:quota", "pro_16gb",
            "Raise the cap of pro users from 4,000,000,000 to 16,000,000,000 bytes. Non-pro users, and "
            "requests of at most 4,000,000,000, keep their current result. Only req >= 0 matters.",
            {"valid_input": "req >= 0", "changed_from": [0, 4000000000], "output_range": [0, 16000000000],
             "unchanged_when": "not is_pro or req <= 4000000000"},
            "def quota(req: int, is_pro: bool) -> int:\n    if is_pro:\n        cap = 16000000000\n"
            "    else:\n        cap = 1000000000\n    return clamp_int(req, 0, cap)",
            "tests/test_e2e.py",
        ),  # fmt: skip
    ]
    ta = "ta.boolean_algebra"
    new = [
        EvolveSpec(f"{ta}.not_gate:not_gate", "negative_invalid",
                   "Negative inputs are invalid: return -1 for them. Every other input keeps its result.",
                   _exact("input_1 >= 0", "-1"),
                   "def not_gate(input_1: int) -> int:\n    if input_1 < 0:\n        return -1\n"
                   "    return 1 if input_1 == 0 else 0"),
        EvolveSpec(f"{ta}.xnor_gate:xnor_gate", "nonzero_is_one",
                   "Treat every non-zero input as a logical 1: return 1 when both inputs are zero or both are "
                   "non-zero, else 0.",
                   _exact("input_1 == input_2 or input_1 == 0 or input_2 == 0", "1"),
                   "def xnor_gate(input_1: int, input_2: int) -> int:\n"
                   "    return 1 if (input_1 == 0) == (input_2 == 0) else 0"),
        EvolveSpec(f"{ta}.imply_gate:imply_gate", "nonzero_is_true",
                   "Treat every non-zero input_2 as true, like 1. Nothing else changes.",
                   _exact("input_1 == 0 or input_2 == 0 or input_2 == 1", "1"),
                   "def imply_gate(input_1: int, input_2: int) -> int:\n    return int(input_1 == 0 or input_2 != 0)"),
        EvolveSpec(f"{ta}.nimply_gate:nimply_gate", "above_one_is_true",
                   "Treat every input_1 greater than 1 like 1. Nothing else changes.",
                   _exact("input_1 <= 1 or input_2 != 0", "1"),
                   "def nimply_gate(input_1: int, input_2: int) -> int:\n    return int(input_1 >= 1 and input_2 == 0)"),
        EvolveSpec(f"{ta}.nor_gate:nor_gate", "negative_is_zero",
                   "Treat negative inputs like 0. Nothing else changes.",
                   _exact("input_1 > 0 or input_2 > 0 or (input_1 == 0 and input_2 == 0)", "1"),
                   "def nor_gate(input_1: int, input_2: int) -> int:\n    return int(input_1 <= 0 and input_2 <= 0)"),
        EvolveSpec("ta.data_structures.binary_tree.avl_tree:my_max", "cap_1000",
                   "Cap the result at 1000. Nothing else changes.",
                   _exact("a <= 1000 and b <= 1000", "1000"),
                   "def my_max(a: int, b: int) -> int:\n    return min(max(a, b), 1000)"),
        EvolveSpec("ta.graphs.minimum_spanning_tree_prims2:get_parent_position", "round_up",
                   "Round up instead of down: return (position - 1) / 2 rounded up to an integer (the ceiling) "
                   "instead of rounded down.",
                   _exact("position % 2 == 1", "position // 2"),
                   "def get_parent_position(position: int) -> int:\n    return position // 2"),
        EvolveSpec("ta.graphs.minimum_spanning_tree_prims2:get_child_left_position", "heap_bound",
                   "The heap holds at most 1000 nodes (indexes 0 to 999): return -1 when the index of the left "
                   "child would be 1000 or more. Nothing else changes.",
                   _exact("position <= 499", "-1"),
                   "def get_child_left_position(position: int) -> int:\n"
                   "    return -1 if 2 * position + 1 >= 1000 else 2 * position + 1"),
        EvolveSpec("ta.graphs.minimum_spanning_tree_prims2:get_child_right_position", "heap_bound",
                   "The heap holds at most 1000 nodes (indexes 0 to 999): return -1 when the index of the right "
                   "child would be 1000 or more. Nothing else changes.",
                   _exact("position <= 498", "-1"),
                   "def get_child_right_position(position: int) -> int:\n"
                   "    return -1 if 2 * position + 2 >= 1000 else 2 * position + 2"),
        EvolveSpec("ta.hashes.md5:sum_32", "saturate",
                   "Saturate instead of wrapping around: when a + b is negative return 0, when it is 2**32 or "
                   "more return 2**32 - 1. Nothing else changes.",
                   _exact("0 <= a + b and a + b < 4294967296", "min(max(a + b, 0), 4294967295)"),
                   "def sum_32(a: int, b: int) -> int:\n    return min(max(a + b, 0), 4294967295)"),
        EvolveSpec("ta.bit_manipulation.is_even:is_even", "zero_not_even",
                   "0 no longer counts as even: return False for 0. Nothing else changes.",
                   _exact("number != 0", "False"),
                   "def is_even(number: int) -> bool:\n    return number != 0 and number % 2 == 0"),
        EvolveSpec("ta.maths.primelib:is_odd", "negative_not_odd",
                   "Negative numbers are never odd: return False for them. Nothing else changes.",
                   _exact("number >= 0", "False"),
                   "def is_odd(number: int) -> bool:\n    return number >= 0 and number % 2 != 0"),
        EvolveSpec("ta.maths.primelib:is_even", "multiples_of_4",
                   "Only multiples of 4 count as even from now on. Nothing else changes.",
                   _exact("number % 4 == 0 or number % 2 != 0", "False"),
                   "def is_even(number: int) -> bool:\n    return number % 4 == 0"),
        EvolveSpec("ta.matrix.max_area_of_island:is_safe", "no_border",
                   "Cells on the outer border of the grid (the first or last row, the first or last column) are "
                   "no longer safe. Nothing else changes.",
                   _exact("not (0 <= row < rows and 0 <= col < cols) or (1 <= row < rows - 1 and 1 <= col < cols - 1)",
                          "False"),
                   "def is_safe(row: int, col: int, rows: int, cols: int) -> bool:\n"
                   "    return 1 <= row < rows - 1 and 1 <= col < cols - 1"),
        EvolveSpec("stdlib.calendar:isleap", "julian_before_1583",
                   "Years before 1583 follow the Julian calendar: they are leap years exactly when they are "
                   "divisible by 4. Later years keep the Gregorian rule.",
                   _exact("year >= 1583", "year % 4 == 0"),
                   "def isleap(year: int) -> bool:\n    if year < 1583:\n        return year % 4 == 0\n"
                   "    return year % 4 == 0 and (year % 100 != 0 or year % 400 == 0)"),
        EvolveSpec("stdlib._pydatetime:_cmp", "tolerance_1",
                   "Values that differ by exactly 1 now compare as equal (return 0). Nothing else changes.",
                   _exact("x - y > 1 or y - x > 1 or x == y", "0"),
                   "def _cmp(x: int, y: int) -> int:\n    if x - y > 1:\n        return 1\n    if y - x > 1:\n"
                   "        return -1\n    return 0"),
        EvolveSpec("stdlib.token:ISNONTERMINAL", "below_1000",
                   "Token numbers of 1000 and more are no longer nonterminals. Nothing else changes.",
                   _exact("x < 1000", "False"),
                   "def ISNONTERMINAL(x: int) -> bool:\n    return 256 <= x < 1000"),
        EvolveSpec("stdlib.token:ISEOF", "negative_is_eof",
                   "Negative token numbers also mean the end of the file. Nothing else changes.",
                   _exact("x >= 0", "True"),
                   "def ISEOF(x: int) -> bool:\n    return x <= 0"),
        EvolveSpec("stdlib.operator:sub", "floor_minus_1000",
                   "Never return less than -1000: return -1000 instead. Nothing else changes.",
                   _exact("a - b >= -1000", "-1000"),
                   "def sub(a: int, b: int) -> int:\n    return max(a - b, -1000)"),
        EvolveSpec("stdlib.operator:add", "int32_wrap",
                   "Emulate 32-bit signed overflow: when a + b is outside [-2**31, 2**31 - 1], wrap it around "
                   "into that range as two's complement arithmetic does. Nothing else changes.",
                   _exact("-2147483648 <= a + b and a + b <= 2147483647",
                          "(a + b + 2147483648) % 4294967296 - 2147483648"),
                   "def add(a: int, b: int) -> int:\n    return (a + b + 2147483648) % 4294967296 - 2147483648"),
        EvolveSpec("api_v1:base_rate_for_tier", "tier_2",
                   "Tier 2 now gets a rate of 5000. Nothing else changes.",
                   _exact("tier != 2", "5000"),
                   "def base_rate_for_tier(tier: int) -> int:\n    if tier == 0:\n        return 100\n"
                   "    if tier == 2:\n        return 5000\n    return 1000"),
        EvolveSpec("api_v1:clamp_int", "swap_bounds",
                   "When lo > hi, swap the two bounds before clamping. Nothing else changes.",
                   _exact("lo <= hi", "max(hi, min(x, lo))"),
                   "def clamp_int(x: int, lo: int, hi: int) -> int:\n    if lo > hi:\n        return max(hi, min(x, lo))\n"
                   "    return max(lo, min(x, hi))"),
        EvolveSpec("api_v1:u32_wrap", "negative_zero",
                   "Negative inputs now return 0 instead of wrapping around. Nothing else changes.",
                   _exact("x >= 0", "0"),
                   "def u32_wrap(x: int) -> int:\n    return 0 if x < 0 else x % 4294967296"),
        EvolveSpec("test_e2e:bucket", "negative_round_down",
                   "bucket(x) is x / 2 rounded up. For negative x, round down instead (away from zero); x >= 0 "
                   "keeps rounding up.",
                   _exact("x >= 0 or x % 2 == 0", "x // 2"),
                   "def bucket(x: int) -> int:\n    if x < 0:\n        return x // 2\n    return x // 2 + x % 2"),
        EvolveSpec("test_python_realistic:align_slot", "nearest_slot",
                   "Round to the nearest multiple of 15 instead of always down: a remainder of 8 or more rounds up.",
                   _exact("minute % 15 <= 7", "(minute + 7) // 15 * 15"),
                   "def align_slot(minute: int) -> int:\n    return (minute + 7) // 15 * 15"),
        EvolveSpec("test_python_realistic:compute_bill_cents", "pro_annual_20",
                   "The annual discount of the plan 'pro' becomes 20% instead of 10% (the discount rounded down, "
                   "as now). Other plans, and bills that are not annual, do not change.",
                   _exact("plan != 'pro' or not annual", "usage_gb * 10 - usage_gb * 10 // 5"),
                   "def compute_bill_cents(usage_gb: int, plan: str, annual: bool) -> int:\n"
                   "    if plan == 'free':\n        return 0\n"
                   "    if plan == 'pro':\n        raw = usage_gb * 10\n"
                   "        return raw - raw // 5 if annual else raw\n"
                   "    raw = usage_gb * 5\n    return raw - raw // 10 if annual else raw"),
        EvolveSpec("test_python_realistic:tier_cap", "enterprise",
                   "A new plan 'enterprise' gets a cap of 50000. Nothing else changes.",
                   _exact("plan != 'enterprise'", "50000"),
                   "def tier_cap(plan: str) -> int:\n    if plan == 'free':\n        return 100\n"
                   "    if plan == 'pro':\n        return 1000\n    if plan == 'enterprise':\n        return 50000\n"
                   "    return 10000"),
        EvolveSpec("test_python_realistic:page_limit", "admin_min_10",
                   "Admins get at least 10 items per page: their lower bound becomes 10 instead of 1. Nothing "
                   "else changes.",
                   _exact("role != 'admin' or requested >= 10", "10"),
                   "def page_limit(role: str, requested: int) -> int:\n    if role == 'admin':\n"
                   "        return max(10, min(requested, 100))\n    return max(1, min(requested, 50))"),
    ]
    return tuple(reused + new)


def specs_for(case: FunctionCase) -> list[EvolveSpec]:
    return [s for s in specs() if s.case_id == case.case_id]


def validate(spec: EvolveSpec, case: FunctionCase, workdir: Path, timeout_s: float | None = 60.0) -> tuple[str, str]:
    """The verdicts of the reference answer (expected `certified`) and of the original (expected `ineffective`)."""
    from lean_diff_proof.agent_loop import check

    reference = check.check_evolution(case, [*spec.reference_helpers, spec.reference], spec.intent,
                                      workdir / "reference", timeout_s)  # fmt: skip
    original = check.check_evolution(case, [case.source], spec.intent, workdir / "original", timeout_s)
    return reference.verdict, original.verdict


class EvolveSource:
    """The functions of the specs: from the fixtures, the corpus, and the ones copied above."""

    def __iter__(self) -> Iterator[FunctionCase]:
        from lean_diff_proof.agent_loop.corpus import CorpusSource
        from lean_diff_proof.agent_loop.tasks import fixture_source

        wanted = {s.case_id for s in specs()}
        seen: set[str] = set()
        for source in (fixture_source(), CorpusSource(), INLINE_CASES):
            for case in source:
                if case.case_id in wanted and case.case_id not in seen:
                    seen.add(case.case_id)
                    yield case
