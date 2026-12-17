"""
The budget of the engine `kernel` on Nginx (`scripts/kernel_budget.py`): what it costs, and what it
decides. One small configuration is measured here, so that a change that makes the kernel engine far
slower, or that makes it disagree with the compiled checker, fails the suite.
"""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BUDGET = ROOT / "scripts" / "kernel_budget.py"
NGINX_EX = ROOT / "examples" / "nginx"

# A configuration the kernel decides in a few seconds: one location, changed
V1 = "server { location / { proxy_pass http://a; } }\n"
V2 = "server { location / { proxy_pass http://b; } }\n"
INTENT = "changes:\n- {path_prefix: /, from: proxy http://a, to: status 404}\n"
# The bounds of the run, as in `tests/test_kernel_changes.py`: the configuration takes 6 s here
TIMEOUT_S = "180"
MEMORY_MB = "4096"


def run(*arguments: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(  # noqa: S603
        [sys.executable, str(BUDGET), *arguments], capture_output=True, text=True, timeout=900, cwd=str(ROOT)
    )


class TestKernelBudget(unittest.TestCase):
    def test_example_targets(self) -> None:
        """The two modified configurations of `examples/nginx`, with the intent of its `delta`."""
        sys.path.insert(0, str(ROOT / "scripts"))
        import kernel_budget

        targets = kernel_budget.example_targets()
        self.assertEqual([name for name, _, _, _ in targets],
                         ["examples/nginx_v2_good.conf", "examples/nginx_v2_broken_auth.conf"])
        for _, v1, v2, intent in targets:
            for path in (v1, v2, intent):
                self.assertTrue(path.is_file(), path)
                self.assertEqual(path.parent, NGINX_EX)

    def test_one_target_is_measured(self) -> None:
        """The kernel engine decides a small configuration, as the compiled checker does, and says
        what it cost."""
        with tempfile.TemporaryDirectory() as tmp:
            files = Path(tmp)
            (files / "v1.conf").write_text(V1, encoding="utf-8")
            (files / "v2.conf").write_text(V2, encoding="utf-8")
            (files / "intent.yaml").write_text(INTENT, encoding="utf-8")
            done = run("tiny", str(files / "v1.conf"), str(files / "v2.conf"), str(files / "intent.yaml"),
                       "--timeout", TIMEOUT_S, "--memory", MEMORY_MB, "--child")
        self.assertEqual(done.returncode, 0, done.stderr[-2000:])
        row = json.loads(done.stdout.strip().splitlines()[-1])
        self.assertEqual(row["name"], "tiny")
        self.assertEqual(row["kernel"]["unsupported"], "")
        self.assertNotIn("error", row["kernel"])
        self.assertTrue(row["agreed"], row)
        self.assertEqual(row["compiled"]["verdicts"], row["kernel"]["verdicts"])
        self.assertGreater(row["seconds"], 0.0)
        self.assertLessEqual(row["seconds"], float(TIMEOUT_S))
        self.assertGreater(row["peak_mb"], 0.0)
        self.assertLess(row["peak_mb"], float(MEMORY_MB))

    def test_summary_counts(self) -> None:
        """The summary says how many targets the kernel decided, within the bounds, and where the
        others are."""
        sys.path.insert(0, str(ROOT / "scripts"))
        import kernel_budget

        rows = [
            {"name": "a", "seconds": 3.0, "peak_mb": 100.0, "kernel": {"unsupported": "", "passed": True},
             "compiled": {"verdicts": {}}, "agreed": True},
            {"name": "b", "seconds": 90.0, "peak_mb": 900.0, "kernel": {"unsupported": "", "passed": False},
             "compiled": {"verdicts": {}}, "agreed": True},
            {"name": "c", "seconds": 0.0, "peak_mb": 0.0,
             "kernel": {"unsupported": "the configuration is too large for an evaluation in the kernel "
                                       "(size 29, limit 7)", "passed": False},
             "compiled": {"verdicts": {}}, "agreed": None},
        ]
        text = kernel_budget.summary(rows, 60.0, 4096)
        self.assertIn("2 of 3 targets decided by the kernel, 1 of them within 60 s and 4096 MB", text)
        self.assertIn("time: median 46.5 s, at most 90.0 s; memory: median 500 MB, at most 900 MB", text)
        self.assertIn("verdicts: decided 2, size limit 1", text)
        self.assertIn("same verdict as the compiled checker on every obligation: 2", text)


if __name__ == "__main__":
    unittest.main()