"""Realistic Python API scenarios in the linear integer fragment F,
verified by both engines (`symbolic` / PyCheck and `proof` / Lean kernel)."""

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from lean_diff_proof import symbolic
from lean_diff_proof.frontends import python_api
from lean_diff_proof.runner import run_lean_verification


BILLING_V1 = """\
def api_endpoint(fn):
    return fn

def tier_cap(plan: str) -> int:
    if plan == "free":
        return 100
    if plan == "pro":
        return 1000
    return 10000

@api_endpoint
def compute_bill_cents(usage_gb: int, plan: str, annual: bool) -> int:
    if plan == "free":
        return 0
    if plan == "pro":
        raw = usage_gb * 10
    else:
        raw = usage_gb * 5
    if annual:
        return raw - raw // 10
    return raw

@api_endpoint
def compute_overage_cap(plan: str) -> int:
    return tier_cap(plan)
"""

BILLING_V2_GOOD = """\
def api_endpoint(fn):
    return fn

def tier_cap(plan: str) -> int:
    if plan == "free":
        return 100
    if plan == "pro":
        return 1000
    return 10000

@api_endpoint
def compute_bill_cents(usage_gb: int, plan: str, annual: bool) -> int:
    if plan == "free":
        return 0
    if plan == "pro":
        raw = usage_gb * 10
    else:
        raw = (5000 + (usage_gb - 1000) * 3) if usage_gb > 1000 else (usage_gb * 5)
    if annual:
        return raw - raw // 10
    return raw

@api_endpoint
def compute_overage_cap(plan: str) -> int:
    return tier_cap(plan)
"""

BILLING_V2_BAD_FORMULA = """\
def api_endpoint(fn):
    return fn

def tier_cap(plan: str) -> int:
    if plan == "free":
        return 100
    if plan == "pro":
        return 1000
    return 10000

@api_endpoint
def compute_bill_cents(usage_gb: int, plan: str, annual: bool) -> int:
    if plan == "free":
        return 0
    if plan == "pro":
        raw = usage_gb * 10
        return raw - raw // 10 if annual else raw
    if usage_gb > 1000:
        return 5000 + (usage_gb - 1000) * 3
    raw = usage_gb * 5
    return raw - raw // 10 if annual else raw

@api_endpoint
def compute_overage_cap(plan: str) -> int:
    return tier_cap(plan)
"""

BILLING_V2_REGRESSION = """\
def api_endpoint(fn):
    return fn

def tier_cap(plan: str) -> int:
    if plan == "free":
        return 100
    if plan == "pro":
        return 1000
    return 10000

@api_endpoint
def compute_bill_cents(usage_gb: int, plan: str, annual: bool) -> int:
    if plan == "free":
        return 0
    if plan == "pro":
        raw = usage_gb * 12
    else:
        raw = (5000 + (usage_gb - 1000) * 3) if usage_gb > 1000 else (usage_gb * 5)
    if annual:
        return raw - raw // 10
    return raw

@api_endpoint
def compute_overage_cap(plan: str) -> int:
    return tier_cap(plan)
"""

BILLING_INTENT = """\
changed_endpoints:
  compute_bill_cents:
    valid_input: "usage_gb >= 0"
    output_range: null
    unchanged_when: "plan == 'free' or plan == 'pro' or usage_gb <= 1000"
    delta_output: "(5000 + (usage_gb - 1000) * 3) - (5000 + (usage_gb - 1000) * 3) // 10 if annual else (5000 + (usage_gb - 1000) * 3)"
"""


WINDOW_V1 = """\
def api_endpoint(fn):
    return fn

def align_slot(minute: int) -> int:
    return (minute // 15) * 15

@api_endpoint
def bucket_start(offset_min: int, tz_shift_min: int) -> int:
    return align_slot(offset_min + tz_shift_min)

@api_endpoint
def page_limit(role: str, requested: int) -> int:
    if role == "admin":
        return max(1, min(requested, 100))
    return max(1, min(requested, 50))
"""

WINDOW_V2_GOOD = """\
def api_endpoint(fn):
    return fn

def align_slot(minute: int) -> int:
    return (minute // 15) * 15

@api_endpoint
def bucket_start(offset_min: int, tz_shift_min: int) -> int:
    return align_slot(offset_min + tz_shift_min)

@api_endpoint
def page_limit(role: str, requested: int) -> int:
    if role == "admin":
        return max(1, min(requested, 500))
    return max(1, min(requested, 50))
"""

WINDOW_V2_REGRESSION = """\
def api_endpoint(fn):
    return fn

def align_slot(minute: int) -> int:
    return ((minute // 15) + 1) * 15

@api_endpoint
def bucket_start(offset_min: int, tz_shift_min: int) -> int:
    return align_slot(offset_min + tz_shift_min)

@api_endpoint
def page_limit(role: str, requested: int) -> int:
    if role == "admin":
        return max(1, min(requested, 500))
    return max(1, min(requested, 50))
"""

WINDOW_INTENT = """\
changed_endpoints:
  page_limit:
    valid_input: "requested >= 1"
    changed_from: [1, 100]
    output_range: [1, 500]
    unchanged_when: "role != 'admin' or requested <= 100"
"""


class TestPythonRealistic(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def _run_both(self, v1_src: str, v2_src: str, intent_src: str) -> tuple[bool, bool]:
        v1 = self.dir / "v1.py"
        v2 = self.dir / "v2.py"
        intent = self.dir / "intent.yaml"
        v1.write_text(v1_src, encoding="utf-8")
        v2.write_text(v2_src, encoding="utf-8")
        intent.write_text(intent_src, encoding="utf-8")

        sym_report = symbolic.check(symbolic.load("python_api", v1, v2, intent))
        self.assertFalse(sym_report.unsupported, sym_report.unsupported)

        lean_src, obligations = python_api.generate_lean_proof(v1, v2, intent)
        proof_report = run_lean_verification("python_api", lean_src, obligations)
        return sym_report.passed, proof_report.passed

    def test_tiered_billing_with_delta_output(self) -> None:
        self.assertEqual(self._run_both(BILLING_V1, BILLING_V2_GOOD, BILLING_INTENT), (True, True))
        self.assertEqual(self._run_both(BILLING_V1, BILLING_V2_BAD_FORMULA, BILLING_INTENT), (False, False))
        self.assertEqual(self._run_both(BILLING_V1, BILLING_V2_REGRESSION, BILLING_INTENT), (False, False))

    def test_signed_window_and_pagination(self) -> None:
        self.assertEqual(self._run_both(WINDOW_V1, WINDOW_V2_GOOD, WINDOW_INTENT), (True, True))
        self.assertEqual(self._run_both(WINDOW_V1, WINDOW_V2_REGRESSION, WINDOW_INTENT), (False, False))


if __name__ == "__main__":
    unittest.main()
