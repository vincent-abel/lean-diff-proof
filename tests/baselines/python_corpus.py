"""Reproducible public-corpus evaluation of Frontend A on TheAlgorithms/Python
at pinned commit 9059f70e80e3be3c987b9e7c20d63f5053b0d440.

Usage:
  PYTHONPATH=src python3 tests/baselines/python_corpus.py fetch
  PYTHONPATH=src python3 tests/baselines/python_corpus.py run
"""

from __future__ import annotations

import argparse
import ast
import os
import tarfile
import tempfile
import urllib.request
from collections import Counter
from pathlib import Path
from typing import Any

from lean_diff_proof import symbolic
from lean_diff_proof.frontends import python_api, python_fragment
from lean_diff_proof.runner import run_lean_verification

REPO_URL = "https://github.com/TheAlgorithms/Python"
PINNED_SHA = "9059f70e80e3be3c987b9e7c20d63f5053b0d440"


def corpus_dir() -> Path:
    base = Path(os.environ.get("PYTHON_CORPUS_DIR", Path.home() / ".cache" / "python-corpus"))
    return base / f"Python-{PINNED_SHA}"


def fetch() -> Path:
    dest = corpus_dir()
    if dest.exists():
        return dest
    dest.parent.mkdir(parents=True, exist_ok=True)
    archive = dest.parent / f"{PINNED_SHA}.tar.gz"
    url = f"{REPO_URL}/archive/{PINNED_SHA}.tar.gz"
    urllib.request.urlretrieve(url, archive)
    with tarfile.open(archive, "r:gz") as tf:
        tf.extractall(dest.parent, filter="data")
    archive.unlink(missing_ok=True)
    return dest


def category(message: str) -> str:
    """The row of `docs/python-corpus.md` for a rejection message."""
    head = message.split(":")[0]
    if head.startswith("Missing type annotation"):
        return "Missing type annotation"
    if head.startswith("Unsupported type annotation"):
        return "Non-primitive type annotation"
    if head.startswith("Unsupported signature"):
        return "Unsupported signature (defaults/varargs/0-arg)"
    return head


def refactoring(fn: ast.FunctionDef) -> str:
    """`fn` moved into a helper `<name>_impl`, called by keyword from an endpoint with the same signature."""
    impl = ast.parse(ast.unparse(fn)).body[0]
    assert isinstance(impl, ast.FunctionDef)
    impl.name = f"{fn.name}_impl"
    impl.decorator_list = []
    endpoint = ast.parse(ast.unparse(fn)).body[0]
    assert isinstance(endpoint, ast.FunctionDef)
    endpoint.decorator_list = [ast.Name(id="api_endpoint", ctx=ast.Load())]
    keywords = [ast.keyword(arg=a.arg, value=ast.Name(id=a.arg, ctx=ast.Load())) for a in fn.args.args]
    call = ast.Call(func=ast.Name(id=impl.name, ctx=ast.Load()), args=[], keywords=keywords)
    endpoint.body = [ast.Return(value=call)]
    ast.fix_missing_locations(endpoint)
    return ast.unparse(impl) + "\n\n" + ast.unparse(endpoint) + "\n"


def evaluate_corpus(root: Path) -> dict[str, Any]:
    files = sorted(root.rglob("*.py"))
    parsed_files = 0
    total_fns = 0
    reasons: Counter[str] = Counter()
    in_f: list[str] = []
    out_f: list[tuple[str, str]] = []
    pycheck_certified = 0
    pycheck_unsupported = 0
    proof_certified = 0
    refactor_pycheck = 0
    unsupported_proof_certified = 0
    refactor_proof = 0

    with tempfile.TemporaryDirectory() as td:
        d = Path(td)
        pi = d / "intent.yaml"
        pi.write_text("changed_endpoints: {}\n", encoding="utf-8")
        pm = d / "m.py"
        pr = d / "r.py"

        for p in files:
            try:
                tree = ast.parse(p.read_text(encoding="utf-8"))
            except Exception:
                continue
            parsed_files += 1
            fns = [n for n in tree.body if isinstance(n, ast.FunctionDef)]
            for fn in fns:
                total_fns += 1
                fn_copy = ast.parse(ast.unparse(fn)).body[0]
                assert isinstance(fn_copy, ast.FunctionDef)
                fn_copy.decorator_list = [ast.Name(id="api_endpoint", ctx=ast.Load())]
                ast.fix_missing_locations(fn_copy)
                pm.write_text("def api_endpoint(fn):\n    return fn\n\n" + ast.unparse(fn_copy) + "\n", encoding="utf-8")
                try:
                    ir = python_api.parse_python_module(pm)
                except python_api.UnsupportedPythonError as exc:
                    reasons[category(str(exc))] += 1
                    continue
                tag = f"{p.relative_to(root)}::{fn.name}"
                fmap = {f.name: f.ast_node for f in ir.functions if f.ast_node is not None}
                frag = python_fragment.in_complete_fragment(fmap, fn.name)
                if frag.complete:
                    in_f.append(tag)
                    rep = symbolic.check(symbolic.load("python_api", pm, pm, pi))
                    if rep.unsupported:
                        pycheck_unsupported += 1
                        src_lean, obs = python_api.generate_lean_proof(pm, pm, pi)
                        unsupported_proof_certified += run_lean_verification("python_api", src_lean, obs).passed
                    elif rep.passed:
                        pycheck_certified += 1
                else:
                    out_f.append((tag, frag.reason))
                    src_lean, obs = python_api.generate_lean_proof(pm, pm, pi)
                    prf = run_lean_verification("python_api", src_lean, obs)
                    if prf.passed:
                        proof_certified += 1
                # The same function against a refactoring of itself (helper extraction, keyword call).
                pr.write_text("def api_endpoint(fn):\n    return fn\n\n" + refactoring(fn), encoding="utf-8")
                rep = symbolic.check(symbolic.load("python_api", pm, pr, pi))
                if python_api.diff_fragment(pm, pr, pi).complete and not rep.unsupported:
                    refactor_pycheck += rep.passed
                else:
                    src_lean, obs = python_api.generate_lean_proof(pm, pr, pi)
                    refactor_proof += run_lean_verification("python_api", src_lean, obs).passed

    return {
        "files": parsed_files,
        "functions": total_fns,
        "in_f": in_f,
        "out_f": out_f,
        "pycheck_certified": pycheck_certified,
        "pycheck_unsupported": pycheck_unsupported,
        "proof_certified": proof_certified,
        "refactor_pycheck": refactor_pycheck,
        "unsupported_proof_certified": unsupported_proof_certified,
        "refactor_proof": refactor_proof,
        "reasons": reasons,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("action", choices=("fetch", "run"))
    args = parser.parse_args()
    if args.action == "fetch":
        dest = fetch()
        print(f"Fetched {REPO_URL} @ {PINNED_SHA} -> {dest}")
        return
    root = corpus_dir()
    if not root.exists():
        print("skipped (run `fetch` first)")
        return
    res = evaluate_corpus(root)
    print(f"TheAlgorithms/Python @ {PINNED_SHA[:8]}: {res['files']} files, {res['functions']} functions")
    print(f"  Accepted in F: {len(res['in_f'])} ({res['pycheck_certified']} certified, {res['pycheck_unsupported']} unsupported, "
          f"{res['unsupported_proof_certified']} of them certified by the Lean proof fallback)")
    print(f"  Accepted outside F: {len(res['out_f'])} ({res['proof_certified']} certified by Lean proof fallback)")
    print(f"  Against a refactoring of itself: {res['refactor_pycheck']} certified by PyCheck, "
          f"{res['refactor_proof']} by the Lean proof fallback")
    for k, v in res["reasons"].most_common(12):
        print(f"    {v:4d}  {k}")
    for tag in res["in_f"]:
        print(f"  in F: {tag}")
    for tag, reason in res["out_f"]:
        print(f"  outside F: {tag} ({reason})")


if __name__ == "__main__":
    main()
