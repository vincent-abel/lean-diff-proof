#!/usr/bin/env python3
"""Run the loop between an agent (an OpenAI-compatible chat endpoint) and the verified Python checker.

See docs/agent-loop.md. The summary is printed at the end; scripts/agent_loop_report.py prints it again.
"""

from __future__ import annotations

import sys
from pathlib import Path

try:
    import lean_diff_proof  # noqa: F401
except ImportError:     # not installed: use the sources next to this script
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "src"))

from lean_diff_proof.agent_loop.cli import run_main  # noqa: E402

if __name__ == "__main__":
    sys.exit(run_main())
