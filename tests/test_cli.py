"""Tests of the command line: exit codes and one-line error messages."""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXAMPLES = ROOT / "examples"

# domain -> (V1, proved V2, rejected V2), relative to `examples/<domain>`
EXAMPLE_FILES = {
    "python_api": ("api_v1.py", "api_v2_good.py", "api_v2_noop.py"),
    "firewall": ("rules_v1.iptables", "rules_v2_good.iptables", "rules_v2_leak.iptables"),
    "nginx": ("nginx_v1.conf", "nginx_v2_good.conf", "nginx_v2_broken_auth.conf"),
}
UNSUPPORTED = {
    "python_api": ("def f(x: int) -> int:\n    while True:\n        pass\n", "Unsupported statement: While"),
    "firewall": ("-P INPUT DROP\n-A INPUT -p icmp -j ACCEPT -m recent\n", "recent"),
    "nginx": ("server { location /a { return 200; } location /a { return 404; } }\n", "Duplicate `location /a`"),
}


class TestExitCodes(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def write(self, name: str, text: str) -> Path:
        path = self.dir / name
        path.write_text(text, encoding="utf-8")
        return path

    def run_cli(self, *args: str | Path) -> subprocess.CompletedProcess[str]:
        env = {**os.environ, "PYTHONPATH": str(ROOT / "src"), "PYTHONIOENCODING": "utf-8"}
        return subprocess.run(
            [sys.executable, "-m", "lean_diff_proof.cli", *map(str, args)],
            capture_output=True,
            encoding="utf-8",
            env=env,
        )

    def assert_error(self, proc: subprocess.CompletedProcess[str], message: str) -> None:
        self.assertEqual(proc.returncode, 2, proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)
        self.assertRegex(proc.stderr, r"\Aerror: [^\n]+\n\Z")
        self.assertIn(message, proc.stderr)
        self.assertEqual(proc.stdout, "")

    def test_verify_examples(self) -> None:
        for domain, (v1, good, bad) in EXAMPLE_FILES.items():
            base = EXAMPLES / domain
            for v2, code in ((good, 0), (bad, 1)):
                with self.subTest(domain=domain, v2=v2):
                    proc = self.run_cli("verify", domain, base / v1, base / v2, base / "intent.yaml")
                    self.assertEqual(proc.returncode, code, proc.stdout + proc.stderr)
                    # With the default engine, the compiled checker gives the verdict
                    self.assertIn("CERTIFIED" if code == 0 else "FAILED", proc.stdout)
                    self.assertIn("Engine: compiled (", proc.stdout)
                    self.assertEqual(proc.stderr, "")

    def test_extract_examples(self) -> None:
        for domain, (v1, _, _) in EXAMPLE_FILES.items():
            with self.subTest(domain=domain):
                proc = self.run_cli("extract", domain, EXAMPLES / domain / v1)
                self.assertEqual(proc.returncode, 0, proc.stderr)
                self.assertEqual(proc.stderr, "")

    def test_unsupported_input(self) -> None:
        for domain, (text, message) in UNSUPPORTED.items():
            base = EXAMPLES / domain
            source = self.write(f"{domain}.txt", text)
            with self.subTest(domain=domain, command="extract"):
                self.assert_error(self.run_cli("extract", domain, source), message)
            with self.subTest(domain=domain, command="verify"):
                v1 = base / EXAMPLE_FILES[domain][0]
                self.assert_error(self.run_cli("verify", domain, v1, source, base / "intent.yaml"), message)

    def test_missing_file(self) -> None:
        for domain in EXAMPLE_FILES:
            with self.subTest(domain=domain):
                self.assert_error(self.run_cli("extract", domain, self.dir / "absent.txt"), "absent.txt")

    def verify_quota(self, intent: str) -> subprocess.CompletedProcess[str]:
        base = EXAMPLES / "python_api"
        return self.run_cli(
            "verify", "python_api", base / "api_v1.py", base / "api_v2_good.py", self.write("intent.yaml", intent)
        )

    def test_missing_intent_key(self) -> None:
        proc = self.verify_quota("changed_endpoints:\n  compute_quota:\n    unchanged_when: 'tier == 0'\n")
        self.assert_error(proc, "missing intent key 'output_range'")

    def test_invalid_intent_value(self) -> None:
        proc = self.verify_quota("changed_endpoints:\n  absent_endpoint: {}\n")
        self.assert_error(proc, "absent_endpoint")

    def test_malformed_files(self) -> None:
        self.assert_error(self.verify_quota("changed_endpoints: [\n"), "while parsing")
        source = self.write("broken.py", "def f(:\n")
        self.assert_error(self.run_cli("extract", "python_api", source), "broken.py")


if __name__ == "__main__":
    unittest.main()
