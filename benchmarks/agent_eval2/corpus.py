"""Where the public firewall corpus is, as `tests/corpus.py` says it is."""

from __future__ import annotations

from pathlib import Path

from corpus import CORPUS


def corpus_root() -> Path:
    """The checkout of the pinned corpus commit; `scripts/fetch_corpus.py` downloads it."""
    return CORPUS


def corpus_hint() -> str:
    """What to tell the user when the corpus is not installed."""
    return "the firewall corpus is not installed: run scripts/fetch_corpus.py"