"""Tests for the scalability benchmark script and its Z3 encoding."""

from __future__ import annotations

import contextlib
import csv
import importlib.util
import io
import sys
import tempfile
import unittest
from pathlib import Path

from lean_diff_proof.frontends import firewall

SCRIPT = Path(__file__).resolve().parent.parent / "benchmarks" / "run_benchmarks.py"

_spec = importlib.util.spec_from_file_location("run_benchmarks", SCRIPT)
bench = importlib.util.module_from_spec(_spec)
sys.modules[_spec.name] = bench     # dataclasses look their module up by name
_spec.loader.exec_module(bench)

needs_z3 = unittest.skipIf(bench.z3 is None, "the z3 module is not installed")


def _read_csv(path: Path) -> list[dict[str, str]]:
    with open(path, encoding="utf-8", newline="") as handle:
        return list(csv.DictReader(handle))


class TestBenchmarkRun(unittest.TestCase):
    """One in-process run of the script, shared by the tests of this class."""

    @classmethod
    def setUpClass(cls) -> None:
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.out = Path(tmp.name) / "out"
        with contextlib.redirect_stdout(io.StringIO()) as stdout:
            cls.exit_code = bench.main(
                ["--sizes", "10", "--repeats", "1", "--domain", "firewall", "--out", str(cls.out)]
            )
        cls.stdout = stdout.getvalue()

    def _outcomes(self, mode: str) -> dict[str, str]:
        rows = _read_csv(self.out / "summary.csv")
        return {r["family"]: r["outcome"] for r in rows if r["mode"] == mode}

    def test_writes_the_four_output_files(self) -> None:
        self.assertEqual(self.exit_code, 0)
        self.assertEqual(
            {p.name for p in self.out.iterdir()},
            {"results.csv", "summary.csv", "table.tex", "environment.txt"},
        )

    def test_one_result_row_per_run(self) -> None:
        rows = _read_csv(self.out / "results.csv")
        modes = {"naive", "compositional", "compiled"} | ({"z3"} if bench.z3 is not None else set())
        self.assertEqual(
            sorted((r["family"], r["size"], r["mode"], r["run"]) for r in rows),
            sorted((family, "10", mode, "1") for family in ("disjoint", "overlap") for mode in modes),
        )
        for row in rows:
            self.assertGreater(float(row["wall_ms"]), 0)
            self.assertIn(row["outcome"], bench.OUTCOMES)

    def test_compositional_mode_is_proved(self) -> None:
        self.assertEqual(self._outcomes("compositional"), {"disjoint": "proved", "overlap": "proved"})

    def test_compiled_mode_is_proved(self) -> None:
        self.assertEqual(self._outcomes("compiled"), {"disjoint": "proved", "overlap": "proved"})

    @needs_z3
    def test_z3_mode_is_proved(self) -> None:
        self.assertEqual(self._outcomes("z3"), {"disjoint": "proved", "overlap": "proved"})

    def test_missing_z3_is_announced(self) -> None:
        self.assertEqual("Notice: the `z3` module" in self.stdout, bench.z3 is None)

    def test_table_is_a_booktabs_tabular(self) -> None:
        table = (self.out / "table.tex").read_text(encoding="utf-8")
        for token in (r"\begin{tabular}", r"\toprule", r"\midrule", r"\bottomrule", r"\end{tabular}"):
            self.assertIn(token, table)
        self.assertIn("Firewall & overlap & 10 & ", table)

    def test_environment_lists_versions_and_cpu(self) -> None:
        text = (self.out / "environment.txt").read_text(encoding="utf-8")
        for label in ("Lean: Lean (version", "Python: ", "Z3: ", "CPU model: ", "CPU cores (logical): "):
            self.assertIn(label, text)


class TestNginxRun(unittest.TestCase):
    def test_nginx_domain_runs_the_lean_modes_only(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            bench.main(["--sizes", "10", "--repeats", "2", "--domain", "nginx", "--out", tmp])
            rows = _read_csv(Path(tmp) / "summary.csv")
            table = (Path(tmp) / "table.tex").read_text(encoding="utf-8")
        self.assertEqual([(r["mode"], r["runs"]) for r in rows], [("naive", "2"), ("compositional", "2"), ("compiled", "2")])
        self.assertEqual((rows[1]["outcome"], rows[2]["outcome"]), ("proved", "proved"))
        self.assertNotIn("Z3", table)


@needs_z3
class TestZ3Encoding(unittest.TestCase):
    def _verify(self, v1: str, v2: str, timeout_s: float = 60.0) -> tuple[str, list[str]]:
        with tempfile.TemporaryDirectory() as tmp:
            case = bench.write_case(Path(tmp), v1, v2, bench.FIREWALL_INTENT)
            return bench.verify_z3(case, timeout_s)

    def test_accepts_the_valid_evolution(self) -> None:
        for generate in (bench.disjoint_firewall, bench.overlap_firewall):
            with self.subTest(generate.__name__):
                self.assertEqual(self._verify(*generate(10)), ("proved", []))

    def test_rejects_a_leaking_rule(self) -> None:
        leaking_rule = bench.FIREWALL_NEW_RULE.replace(" -s 10.200.0.0/16", "")
        for generate in (bench.disjoint_firewall, bench.overlap_firewall):
            with self.subTest(generate.__name__):
                v1, v2 = generate(10)
                leak = v2.replace(bench.FIREWALL_NEW_RULE, leaking_rule)
                self.assertNotEqual(leak, v2)
                self.assertEqual(self._verify(v1, leak), ("failed", ["non_regression"]))

    def test_rejects_an_unchanged_ruleset(self) -> None:
        v1, _ = bench.disjoint_firewall(10)
        self.assertEqual(self._verify(v1, v1), ("failed", ["safety", "effectiveness"]))

    def test_rejects_a_rule_limited_to_one_connection_state(self) -> None:
        v1, v2 = bench.disjoint_firewall(10)
        limited = v2.replace(bench.FIREWALL_NEW_RULE, bench.FIREWALL_NEW_RULE + " -m state --state NEW")
        self.assertEqual(self._verify(v1, limited), ("failed", ["safety"]))

    def test_unencoded_rules_raise(self) -> None:
        v1, v2 = bench.disjoint_firewall(10)
        for rule in ("-A INPUT -i eth0 -j ACCEPT", "-A INPUT -m limit -j DROP", "-A INPUT -j LOG"):
            with self.subTest(rule), self.assertRaisesRegex(NotImplementedError, "does not encode"):
                self._verify(v1, f"{v2}{rule}\n")

    def test_exhausted_time_budget_is_a_timeout(self) -> None:
        outcome, _ = self._verify(*bench.disjoint_firewall(10), timeout_s=1e-6)
        self.assertEqual(outcome, "timeout")


class TestGenerators(unittest.TestCase):
    def test_overlap_family_structure(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            case = bench.write_case(Path(tmp), *bench.overlap_firewall(50), bench.FIREWALL_INTENT)
            r1, r2 = firewall.parse_iptables(case.v1).rules, firewall.parse_iptables(case.v2).rules
        self.assertEqual((len(r1), len(r2)), (50, 51))
        index = next(i for i, (a, b) in enumerate(zip(r1, r2)) if a != b)
        self.assertEqual(r1, r2[:index] + r2[index + 1 :])
        self.assertTrue(15 <= index <= 35, index)

        lo, hi = firewall.cidr_to_range("10.200.0.0/16")
        for rule in r2[:index]:
            self.assertTrue(rule.src_hi < lo or rule.src_lo > hi)
        self.assertTrue(any(r.src_lo == lo and r.src_hi == hi for r in r2[index + 1 :]))

        self.assertEqual({r.action for r in r2[:index]}, {"accept", "drop"})
        self.assertTrue(
            any(
                a.dst_port == b.dst_port and b.src_lo <= a.src_lo and a.src_hi <= b.src_hi
                for i, a in enumerate(r2[:index])
                for b in r2[i + 1 : index]
            )
        )


class TestReports(unittest.TestCase):
    def _summary(self, *runs: tuple[float, str]) -> object:
        return bench.summarize(
            [bench.Run("nginx", "routes", 10, "naive", i, ms, o, "") for i, (ms, o) in enumerate(runs, 1)]
        )

    def test_summary_reports_median_min_and_max(self) -> None:
        s = self._summary((30.0, "proved"), (10.0, "proved"), (11.0, "proved"))
        self.assertEqual((s.median_ms, s.min_ms, s.max_ms, s.outcome), (11.0, 10.0, 30.0, "proved"))
        self.assertIn("11 [10--30] (proved)", bench.render_table([s], 60.0))

    def test_timeouts_and_mixed_outcomes_stay_visible(self) -> None:
        timeouts = self._summary((60001.0, "timeout"), (60002.0, "timeout"))
        self.assertIn(r"$>$60\,s (timeout)", bench.render_table([timeouts], 60.0))
        mixed = self._summary((100.0, "proved"), (60002.0, "timeout"))
        self.assertEqual(mixed.outcome, "mixed")
        self.assertIn("(1 proved, 1 timeout)", bench.render_table([mixed], 60.0))

    def test_invalid_arguments_are_rejected(self) -> None:
        for argv in (["--sizes", "10,x"], ["--sizes", "2"], ["--repeats", "0"], ["--timeout", "nan"]):
            with self.subTest(argv), contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit):
                    bench.parse_args(argv)


if __name__ == "__main__":
    unittest.main()
