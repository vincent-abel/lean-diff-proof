"""
The counts of the public firewall corpus that the papers give (section Evaluation, Coverage).

A candidate is a file of the corpus with a `*filter` line. Each one is parsed by the fail-closed
frontend; a refused file is classified by the reason that the frontend gives. The test is skipped when
the corpus is not installed (`scripts/fetch_corpus.py`).
"""

from __future__ import annotations

import re
import unittest
from collections import Counter
from pathlib import Path

from corpus import CORPUS
from lean_diff_proof.frontends.firewall import UnsupportedFirewallRuleError, parse_iptables

FILTER_RE = re.compile(r"^\*filter\s*$", re.M)
PORT_RANGE_RE = re.compile(r"--[ds]ports? (\d+):(\d+)")
REASONS = (
    ("anonymized addresses", "anonymized"),
    ("IPv6", "IPv6 address"),
    ("no INPUT policy", "No explicit INPUT policy"),
    ("not a dump", "statement outside any chain"),
)


def reason(error: Exception) -> str:
    """The class of a refusal, from the message of the frontend."""
    return next((name for name, text in REASONS if text in str(error)), "other")


def candidates(root: Path) -> list[Path]:
    """The files of the corpus that hold a filter table, outside the Git metadata."""
    found = []
    for path in sorted(root.rglob("*")):
        if path.is_file() and not path.relative_to(root).parts[0].startswith("."):
            if FILTER_RE.search(path.read_text(encoding="utf-8", errors="replace")):
                found.append(path)
    return found


class TestCorpusCounts(unittest.TestCase):
    def test_counts(self) -> None:
        if not CORPUS.is_dir():
            self.skipTest("firewall corpus not installed: run scripts/fetch_corpus.py")
        files = candidates(CORPUS)
        refused: Counter[str] = Counter()
        inverted = 0
        for path in files:
            try:
                parse_iptables(path)
            except UnsupportedFirewallRuleError as error:
                refused[reason(error)] += 1
                continue
            text = path.read_text(encoding="utf-8", errors="replace")
            inverted += any(int(lo) > int(hi) for lo, hi in PORT_RANGE_RE.findall(text))
        self.assertEqual(len(files), 90)
        self.assertEqual(len(files) - sum(refused.values()), 72)
        self.assertEqual(
            dict(refused),
            {"not a dump": 8, "IPv6": 4, "no INPUT policy": 3, "anonymized addresses": 1, "other": 2},
        )
        # Parsed files with a port range whose minimum exceeds its maximum (`60000:29`)
        self.assertEqual(inverted, 2)


if __name__ == "__main__":
    unittest.main()
