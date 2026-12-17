"""
The probe of the kernel costs of a certificate checker (`scripts/kernel_probe.py`): its pure parts, without
Lean. The measurements themselves take minutes and are in `docs/diffprove-check.md`.
"""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import kernel_probe  # noqa: E402


class TestKernelProbe(unittest.TestCase):
    def test_pack(self) -> None:
        """The values are the digits of one `Nat`, the first one lowest, as `Probe.rowsOf` reads them."""
        packed = kernel_probe.pack([3, 0, 5, 1], 3)
        self.assertEqual([(packed >> (3 * i)) % 8 for i in range(4)], [3, 0, 5, 1])
        with self.assertRaises(ValueError):
            kernel_probe.pack([8], 3)

    def test_is_direct(self) -> None:
        """`Http.LocationBlock.isDirect`: opaque, or none of the directives that redirect or serve files."""
        plain = {"path": "/", "kind": ["plain"], "program": [], "try_files": None, "root": None, "error_pages": []}
        self.assertTrue(kernel_probe.is_direct(plain))
        self.assertFalse(kernel_probe.is_direct({**plain, "root": ["/srv", 0]}))
        self.assertFalse(kernel_probe.is_direct({**plain, "try_files": [[], ["code", 404]]}))
        self.assertTrue(kernel_probe.is_direct({**plain, "root": ["/srv", 0], "opaque": True}))

    def test_static_row(self) -> None:
        """The shares of a request: the locations that are not direct, by directive, and the oracles."""
        loc = {"path": "/", "kind": ["plain"], "program": [], "try_files": None, "root": None, "error_pages": []}
        request = {
            "old": [[loc, {**loc, "root": ["/srv", 0]}]],
            "new": [[{**loc, "kind": ["regex", 0]}]],
            "intent": {"changes": [], "security_invariants": []},
        }
        row = kernel_probe.static_row("fixture0", request)
        self.assertEqual((row["locations"], row["all_direct"], row["not_direct"], row["oracles"]),
                         (3, False, {"root": 1}, 1))
        self.assertEqual(row["intent"], "changes")

    def test_regex_term(self) -> None:
        """The Lean term of a pattern in the JSON form of `Cli.regex`."""
        term = kernel_probe.regex_term(["seq", ["bol"], ["rep", ["cls", True, [[10, 10]]], 0, None, True]])
        self.assertEqual(term, "(Regex.seq Regex.bol (Regex.rep (Regex.cls true [(10, 10)]) 0 none true))")


if __name__ == "__main__":
    unittest.main()
