#!/usr/bin/env python3
"""Summarize a results directory of scripts/agent_loop.py: per task, then the totals. See docs/agent-loop.md."""

from __future__ import annotations

import sys
from pathlib import Path

try:
    import lean_diff_proof  # noqa: F401
except ImportError:     # not installed: use the sources next to this script
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "src"))

from lean_diff_proof.agent_loop.cli import report_main  # noqa: E402

if __name__ == "__main__":
    sys.exit(report_main())
