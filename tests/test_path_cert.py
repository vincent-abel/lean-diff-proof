"""
Tests for `DiffProve.PathCert`, the product layer of the certificate of the `kernel` engine on Nginx
intents: the raw matchers of the locations (`PathCert.comp`), each on its own partition, in one
product over V1's and V2's servers (`PathCert.layout`), and the winner of the location selection
read from the acceptances at the product state (`selectLocation_layout`).

- the generated file on a small configuration (an exact, a prefix, a `^~` and a pattern location,
  two servers) and on `examples/nginx` (V1 and V2 in one product): the request is decoded by the
  kernel, the matchers are built by the kernel, the certificate of the untrusted producer
  (`product_cert.path_product`) is checked by the kernel, and the winners read from the product
  state are decided by the kernel and give the winners of `Http.selectLocation`;
- a certificate with a wrong successor is rejected by the kernel;
- the axiom audit of the theorems of `PathCert.lean`, `NginxRead.lean` and `NginxProj.lean`.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

from lean_diff_proof import product_cert, symbolic
from lean_diff_proof.runner import ALLOWED_AXIOMS, capped_lean_command, lean_env, run_lean_verification

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_CORE = REPO_ROOT / "lean_core"
sys.path.insert(0, str(REPO_ROOT / "scripts"))

AUDITED_THEOREMS = [
    "DiffProve.PathCert.check_sound",
    "DiffProve.PathCert.accAt_read",
    "DiffProve.PathCert.comp_accepts",
    "DiffProve.PathCert.selectFromAccs_eq",
    "DiffProve.PathCert.selectLocation_readAt",
    "DiffProve.PathCert.sliceAt_layout",
    "DiffProve.PathCert.selectLocation_layout",
    "DiffProve.NginxRead.pathBit_read",
    "DiffProve.NginxRead.headerRead_eq",
    "DiffProve.NginxRead.changeRead_iff",
    "DiffProve.NginxRead.sendableRead_iff",
    "DiffProve.NginxRead.winnerAt_read",
    "DiffProve.NginxRead.outcomeAt_read",
    "DiffProve.NginxProj.agree_proj",
    "DiffProve.NginxProj.projReq_mem",
    "DiffProve.NginxProj.changeAt_agree",
    "DiffProve.NginxProj.sendableAt_agree",
    "DiffProve.NginxProj.outcomeAt_agree",
    "DiffProve.NginxAbs.coversA_sound",
    "DiffProve.NginxAbs.search_of_matchesAll",
    "DiffProve.NginxAbs.aStep_sound",
    "DiffProve.NginxAbs.aEval_sound",
    "DiffProve.NginxAbs.aSame_sound",
    "DiffProve.NginxAbs.evalNginx_of_direct",
    "DiffProve.NginxCheck.forallReads_sound",
    "DiffProve.NginxCheck.outR_proj",
    "DiffProve.NginxCheck.absOut_sound",
    "DiffProve.NginxCheck.outOk_sound",
    "DiffProve.NginxCheck.lockR_sound",
    "DiffProve.NginxCheck.invBoxes_matches",
    "DiffProve.NginxCheck.deltaParts_matches",
    "DiffProve.NginxCheck.deltaBox_for",
    "DiffProve.NginxCheck.outsideR_read",
    "DiffProve.NginxCheck.obCheck_sound",
    "DiffProve.NginxCheck.ngVerdicts_sound",
    "DiffProve.NginxCheck.ngVerdicts_get",
    "DiffProve.NginxCheck.holds_of_plan",
    "DiffProve.NginxCheck.ngCertified_of",
    "DiffProve.NginxCheck.ngCertified_of_verdicts",
    "DiffProve.Cli.ngCounterexample_of",
    "DiffProve.Cli.ngDeltaCounterexample_of",
]

SMALL_V1 = """
server {
  listen 80;
  location = /health { return 200; }
  location / { proxy_pass http://app; }
  location ^~ /static/ { return 403; }
  location ~ \\.php$ { return 404; }
}
server {
  listen 81;
  location /api/ { proxy_pass http://api; }
}
"""

SMALL_V2 = SMALL_V1.replace("location ^~ /static/ { return 403; }", "location /static/ { return 410; }")

SMALL_INTENT = "changes:\n- {path_prefix: /static/, from: status 403, to: status 410, partial: true}\n"


def request_of(v1: Path, v2: Path, intent: Path) -> dict:
    import kernel_probe

    return kernel_probe.request_of(v1, v2, intent)


def _run_lean_file(source: str, timeout_s: float, memory_mb: int) -> tuple[float, int, str]:
    """A generated file in the kernel under the hard limit, with its time and peak memory (MB)."""
    with tempfile.TemporaryDirectory(prefix="diffprove_") as tmp:
        path = Path(tmp) / "path_cert.lean"
        path.write_text(source, encoding="utf-8")
        command = ["/usr/bin/time", "-f", "MEASURED %e %M", *capped_lean_command([str(path)], memory_mb)]
        proc = subprocess.run(command, cwd=LEAN_CORE, env=lean_env(), capture_output=True, text=True,  # noqa: S603
                              timeout=timeout_s)
    seconds, peak = 0.0, 0
    for line in proc.stderr.splitlines():
        if line.startswith("MEASURED "):
            seconds, peak = float(line.split()[1]), int(line.split()[2]) // 1024
    return seconds, peak, proc.stdout + proc.stderr if proc.returncode else proc.stdout


def build(request: dict, samples: list[str]) -> tuple[str, list[str], int, int]:
    """The generated file of the request (the producer is untrusted), its theorems, the number of
    product states and of components."""
    with tempfile.TemporaryDirectory(prefix="diffprove_") as tmp:
        request_file = Path(tmp) / "request.json"
        request_file.write_text(symbolic.request_line(request), encoding="utf-8")
        script = Path(tmp) / "extract.lean"
        script.write_text(product_cert.path_extraction_script(str(request_file), samples), encoding="utf-8")
        proc = subprocess.run(capped_lean_command([str(script)]), cwd=LEAN_CORE, env=lean_env(),  # noqa: S603
                              capture_output=True, text=True, timeout=600)
    if proc.returncode != 0:
        raise AssertionError(proc.stdout + proc.stderr)
    tables = [d for _, d in product_cert.parse_extraction(proc.stdout)]
    if "uncompiled" in proc.stdout:
        raise AssertionError("a pattern does not compile")
    merged, states, trans = product_cert.path_product(tables)
    source, names = product_cert.generated_path_file(
        symbolic.lean_json(json.loads(symbolic.request_line(request))), merged, states, trans,
        product_cert.parse_samples(proc.stdout))
    return source, names, len(states), len(tables)


class TestPathCert(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def small_request(self) -> dict:
        files = []
        for name, text in (("v1.conf", SMALL_V1), ("v2.conf", SMALL_V2), ("intent.yaml", SMALL_INTENT)):
            (self.dir / name).write_text(text, encoding="utf-8")
            files.append(self.dir / name)
        return request_of(*files)

    def test_small_configuration(self) -> None:
        """Two versions of two servers in one product: the kernel checks the certificate and reads
        the winners, `^~` and the pattern included."""
        samples = ["/health", "/healthz", "/static/a.php", "/x.php", "/api/v", "/", "/static/"]
        source, names, n_states, n_comps = build(self.small_request(), samples)
        report = run_lean_verification("path_cert", source, [(n, "PathCert", n) for n in names])
        failed = {o.name: o.error_detail for o in report.obligations if not o.passed}
        self.assertEqual(failed, {}, report.raw_output)
        # V1 keeps `/static/a.php` in `^~ /static/`, V2 gives it to the pattern
        self.assertIn('"/static/a.php"', source)
        self.assertGreater(n_states, 1)
        # per version: 4 + 1 written locations, the implicit `= /api` redirect and `/` of the second
        # server, and the empty `^~` location of each server
        self.assertEqual(n_comps, 2 * 9)

    def test_wrong_successor_is_rejected(self) -> None:
        source, _, _, _ = build(self.small_request(), ["/"])
        match = re.search(r"def certTrans : List \(List Nat\) := \[\[(\d+)", source)
        assert match is not None
        wrong = source[: match.start(1)] + str(int(match.group(1)) + 1) + source[match.end(1):]
        report = run_lean_verification("path_cert", wrong, [("cert_checked", "PathCert", "")])
        self.assertFalse(report.passed)

    def test_examples_nginx(self) -> None:
        """`examples/nginx`, V1 and V2 in one product, decided by the kernel within 60 s and 4 GB."""
        base = REPO_ROOT / "examples" / "nginx"
        request = request_of(base / "nginx_v1.conf", base / "nginx_v2_good.conf", base / "intent.yaml")
        samples = ["/api/health", "/api/upload", "/admin", "/", "/api/other"]
        started = time.perf_counter()
        source, names, n_states, n_comps = build(request, samples)
        prepared = time.perf_counter() - started
        seconds, peak, output = _run_lean_file(source, 120, 4096)
        self.assertNotIn("error", output, output)
        print(f"\n  examples/nginx: {n_comps} components, {n_states} product states; producer {prepared:.1f} s; "
              f"kernel {seconds:.1f} s and {peak} MB")
        self.assertLess(seconds, 60)
        self.assertLess(peak, 4096)

    def test_nginx_check_examples(self) -> None:
        """The certificate checker `NginxCheck.ngVerdicts` on `examples/nginx` (`nginx_v2_good.conf`, a
        `delta` intent): the kernel decodes the request, checks the certificate of the untrusted
        producer and decides the six obligations of the plan, and proves `Holds req` (`ngCertified_of_verdicts`),
        within 60 s and 4 GB."""
        from lean_diff_proof import nginx_changes

        base = REPO_ROOT / "examples" / "nginx"
        request = request_of(base / "nginx_v1.conf", base / "nginx_v2_good.conf", base / "intent.yaml")
        with tempfile.TemporaryDirectory(prefix="diffprove_") as tmp:
            request_file = Path(tmp) / "request.json"
            request_file.write_text(symbolic.request_line(request), encoding="utf-8")
            script = Path(tmp) / "extract.lean"
            script.write_text(product_cert.ng_extraction_script(str(request_file)), encoding="utf-8")
            proc = subprocess.run(capped_lean_command([str(script)]), cwd=LEAN_CORE, env=lean_env(),  # noqa: S603
                                  capture_output=True, text=True, timeout=600)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        ex = product_cert.parse_ng_extraction(proc.stdout)
        self.assertTrue(ex.direct and ex.compiled)
        merged, states, trans = product_cert.path_product(ex.tables)
        witness = nginx_changes._request_to_lean({
            "path": "/api/upload", "method": "POST", "body_size": 4294967297, "has_content_length": True,
            "has_auth": True, "client_address": 0, "server": 0, "files": [], "directories": [], "matching": [],
            "matching_at": []})
        good = product_cert.generated_ng_file(symbolic.lean_json(json.loads(symbolic.request_line(request))), ex,
                                              merged, states, trans, [], [witness],
                                              [(ob, True) for ob in ex.obligations([], [True])])
        seconds, peak, output = _run_lean_file(good, 120, 4096)
        self.assertNotIn("error", output, output)
        print(f"\n  NginxCheck on examples/nginx: {len(states)} product states; kernel {seconds:.1f} s and {peak} MB")
        self.assertLess(seconds, 60)
        self.assertLess(peak, 4096)
        # a wrong verdict is rejected by the kernel
        self.assertIn("theorem req_holds : Holds req", good)
        wrong = good.replace("(NgOb.deltaRegression, true)", "(NgOb.deltaRegression, false)")
        self.assertNotEqual(wrong, good)
        _, _, output = _run_lean_file(wrong, 120, 4096)
        self.assertIn("error", output)

    def test_kernel_engine_examples(self) -> None:
        """`--engine kernel` on both configurations of `examples/nginx` (a `delta` intent): the certificate
        checker gives the verdict of the compiled checker on every obligation, and proves `Holds req` for
        the good one."""
        base = REPO_ROOT / "examples" / "nginx"
        with tempfile.TemporaryDirectory(prefix="diffprove_") as tmp:
            for name, passed in (("nginx_v2_good.conf", True), ("nginx_v2_broken_auth.conf", False)):
                lean = Path(tmp) / f"{name}.lean"
                files = (base / "nginx_v1.conf", base / name, base / "intent.yaml")
                kernel = symbolic.check_in_kernel(symbolic.load("nginx", *files), lean, 120)
                compiled = symbolic.check(symbolic.load("nginx", *files))
                self.assertEqual(kernel.unsupported, "")
                self.assertEqual(kernel.engine, symbolic.KERNEL)
                self.assertEqual(kernel.passed, passed)
                self.assertEqual({o.name: o.passed for o in kernel.obligations},
                                 {o.name: o.passed for o in compiled.obligations})
                text = lean.read_text(encoding="utf-8")
                self.assertIn("ngVerdicts req cert = some", text)
                self.assertEqual("theorem req_holds : Holds req" in text, passed)
                self.assertNotIn("native_decide", text)

    def test_axiom_audit(self) -> None:
        source = "import DiffProve.NginxCheckSound\n" + "".join(f"#print axioms {t}\n" for t in AUDITED_THEOREMS)
        with tempfile.TemporaryDirectory(prefix="diffprove_") as tmp:
            path = Path(tmp) / "audit.lean"
            path.write_text(source, encoding="utf-8")
            proc = subprocess.run(capped_lean_command([str(path)]), cwd=LEAN_CORE, env=lean_env(),  # noqa: S603
                                  capture_output=True, text=True, timeout=300)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        found = {}
        for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", proc.stdout):
            found[m.group(1)] = {a.strip() for a in m.group(2).split(",") if a.strip()}
        for name in AUDITED_THEOREMS:
            self.assertIn(name, found, proc.stdout)
            self.assertEqual(found[name] - ALLOWED_AXIOMS, set(), name)


if __name__ == "__main__":
    unittest.main()
