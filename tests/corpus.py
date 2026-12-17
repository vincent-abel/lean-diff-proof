"""Access to the public firewall corpus, which `scripts/fetch_corpus.py` downloads."""

from __future__ import annotations

import os
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CORPUS = Path(os.environ.get("LEAN_DIFF_PROOF_CORPUS") or ROOT / "benchmarks" / "corpus" / "net-network")


def corpus_file(relative: str) -> Path:
    """Path of a corpus file; skips the calling test when the corpus is not installed."""
    if not CORPUS.is_dir():
        raise unittest.SkipTest("firewall corpus not installed: run scripts/fetch_corpus.py")
    path = CORPUS / relative
    if not path.is_file():
        raise FileNotFoundError(f"{relative} is missing from the firewall corpus: run scripts/fetch_corpus.py")
    return path
