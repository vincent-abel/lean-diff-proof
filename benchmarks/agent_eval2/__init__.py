"""The agent experiment of `docs/agent-eval.md`: tickets mined from real configuration histories,
an execution-based oracle, workspaces per arm, a model driver and a report.

The package is not installed. Importing it puts the repository's `src` and `tests` on `sys.path`, as
`tests/baselines/nginx_history.py` does, so the modules reuse the checker, the frontend, the kernel
runner of `tests/differential` and the replay code of `tests/test_nginx_replay.py`.
"""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "src"), str(ROOT / "tests")]