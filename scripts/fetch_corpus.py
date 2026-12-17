#!/usr/bin/env python3
"""Download the public firewall corpus used by some tests and by the real-world evaluation.

The corpus is https://github.com/diekmann/net-network. Its README lists the licence of each directory,
mostly CC BY-NC-SA 3.0. It is not redistributed with this project: this script fetches one pinned
commit, so every run works on the same files.
"""

from __future__ import annotations

import argparse
import os
import subprocess
import sys
from pathlib import Path

URL = "https://github.com/diekmann/net-network.git"
COMMIT = "0fb55c5258a2966eb2f818471def853b43356ebb"
ENV_VAR = "LEAN_DIFF_PROOF_CORPUS"
DEFAULT_DIR = Path(__file__).resolve().parent.parent / "benchmarks" / "corpus" / "net-network"


def git(directory: Path, *args: str) -> str:
    result = subprocess.run(["git", "-C", str(directory), *args], check=True, stdout=subprocess.PIPE, text=True)
    return result.stdout.strip()


def fetch(directory: Path, url: str = URL) -> None:
    """Check out the pinned commit in `directory`, or raise if it holds anything else."""
    if directory.exists() and any(directory.iterdir()):
        if not (directory / ".git").exists():
            raise RuntimeError(f"{directory} is not empty and is not a Git checkout")
    else:
        directory.mkdir(parents=True, exist_ok=True)
        git(directory, "init", "--quiet")
    present = subprocess.run(
        ["git", "-C", str(directory), "rev-parse", "--quiet", "--verify", "HEAD"], stdout=subprocess.PIPE, text=True
    ).stdout.strip()
    if present != COMMIT:
        if present:
            raise RuntimeError(f"{directory} is at commit {present}, expected {COMMIT}")
        git(directory, "fetch", "--quiet", "--depth", "1", url, COMMIT)
        git(directory, "checkout", "--quiet", "--detach", COMMIT)
    if git(directory, "status", "--porcelain"):
        raise RuntimeError(f"{directory} has local changes")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--dir",
        type=Path,
        default=Path(os.environ.get(ENV_VAR) or DEFAULT_DIR),
        help=f"checkout directory (default: ${ENV_VAR}, else benchmarks/corpus/net-network)",
    )
    args = parser.parse_args()
    try:
        fetch(args.dir)
    except (RuntimeError, OSError, subprocess.CalledProcessError) as error:
        print(f"fetch_corpus: {error}", file=sys.stderr)
        return 1
    print(f"Corpus ready: commit {COMMIT}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
