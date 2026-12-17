"""Lean 4 proof runner and developer-friendly report formatter."""

from __future__ import annotations

import json
import math
import os
import re
import shutil
import signal
import subprocess
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
# Marks certificate theorems (`evolution_certified`, `evolution_certified_with_invariants`, ...).
CERTIFICATE_SUFFIX = "evolution_certified"
TIMEOUT_ENV_VAR = "LEAN_DIFF_PROOF_TIMEOUT"
DEFAULT_TIMEOUT_S = 300.0

_MODIFIERS = (
    r"(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|public|noncomputable|unsafe|partial|nonrec|local|scoped)\s+)*"
)
_THEOREM_RE = re.compile(rf"^\s*{_MODIFIERS}theorem\s+([^\s:(){{}}\[\]⦃]+)")
# Any of these starts a new top-level command, which ends the previous theorem.
_COMMAND_RE = re.compile(
    rf"^\s*(?:{_MODIFIERS}(?:theorem|lemma|def|abbrev|structure|class|inductive|instance|axiom|opaque"
    r"|example|namespace|section|mutual|end)\b|#[a-z])"
)
_SCOPE_OPEN_RE = re.compile(rf"^\s*{_MODIFIERS}(namespace|section|mutual)\b[ \t]*(\S*)")
_SCOPE_END_RE = re.compile(r"^\s*end\b[ \t]*(\S*)\s*$")
_SORRY_RE = re.compile(r"declaration uses\s+\W?sorry\b")
_AXIOMS_RE = re.compile(r"depends on axioms:\s*\[(.*)\]", re.DOTALL)


@dataclass
class ObligationResult:
    name: str
    stage: str          # "Stage 1a (Safety)", "Stage 1b (Effectiveness)", "Stage 2 (Non-Regression)"
    description: str
    passed: bool
    error_detail: str = ""
    counterexample: str = ""


@dataclass
class VerificationReport:
    domain: str
    passed: bool
    elapsed_ms: float
    obligations: list[ObligationResult] = field(default_factory=list)
    lean_file: Path | None = None
    raw_output: str = ""
    # Audited theorem name -> axioms it depends on, as reported by `#print axioms`.
    axioms: dict[str, list[str]] = field(default_factory=dict)
    # Python only: the line that says whether the verification is in the decidable fragment F.
    fragment: str = ""


@dataclass
class _Theorem:
    name: str           # fully qualified
    start: int          # 1-based, inclusive
    end: int


@dataclass
class _Message:
    line: int           # 0 when Lean gives no position
    severity: str
    text: str


def find_lean_core_dir() -> Path:
    """Locate the shared Lean 4 DiffProve lake project."""
    here = Path(__file__).resolve()
    for parent in [here.parent.parent.parent, Path.cwd()]:
        candidate = parent / "lean_core"
        if (candidate / "lakefile.toml").exists():
            return candidate
    raise FileNotFoundError("Could not find lean_core/lakefile.toml")


def _resolve_timeout(timeout_s: float | None) -> float:
    """Explicit argument first, then the environment variable, then the default."""
    raw: float | str = DEFAULT_TIMEOUT_S
    if timeout_s is not None:
        raw = timeout_s
    elif os.environ.get(TIMEOUT_ENV_VAR):
        raw = os.environ[TIMEOUT_ENV_VAR]
    try:
        value = float(raw)
    except ValueError:
        value = math.nan
    if not (math.isfinite(value) and value > 0):
        raise ValueError(f"Invalid Lean timeout {raw!r}: expected a positive number of seconds")
    return value


def _scan_theorems(lean_source: str) -> list[_Theorem]:
    """List the theorems of a Lean source with their qualified names and line ranges."""
    # Lean only counts "\n" as a line break, so str.splitlines() would drift on other separators.
    lines = lean_source.split("\n")
    theorems: list[_Theorem] = []
    scopes: list[str] = []      # one entry per open scope component, "" for sections
    current: _Theorem | None = None
    for idx, line in enumerate(lines, start=1):
        if not _COMMAND_RE.match(line):
            continue
        if current is not None:
            current.end = idx - 1
            current = None
        if m := _THEOREM_RE.match(line):
            name = m.group(1).rstrip(".")   # `foo.{u}` is captured as `foo.`
            qualified = ".".join([s for s in scopes if s] + [name])
            current = _Theorem(qualified, idx, len(lines))
            theorems.append(current)
        elif m := _SCOPE_OPEN_RE.match(line):
            scopes.extend(m.group(2).split(".") if m.group(1) == "namespace" else [""])
        elif m := _SCOPE_END_RE.match(line):
            del scopes[max(0, len(scopes) - len(m.group(1).split("."))):]
    return theorems


MEMORY_ENV_VAR = "LEAN_DIFF_PROOF_MEMORY_MB"
DEFAULT_MEMORY_MB = 8192
# `LEAN_DIFF_PROOF_MEMORY_CAP=prlimit` skips the systemd scope (tests of the fallback)
MEMORY_CAP_ENV_VAR = "LEAN_DIFF_PROOF_MEMORY_CAP"
# The address space Lean reserves before it computes anything (thread stacks, mapped `.olean` files):
# Lean does not start on a trivial file under a limit of 6 GB of address space, and starts under 8 GB
ADDRESS_SPACE_OVERHEAD_MB = 8192


class MemoryCapUnavailable(RuntimeError):
    """No hard limit on the memory of Lean can be set on this machine: Lean is not started."""


class LeanStoppedByMemory(RuntimeError):
    """Lean was stopped by the hard limit on its memory."""


def resolve_memory(memory_mb: int | None) -> int:
    """The hard memory limit of a Lean run, in MB: explicit argument, environment variable, default."""
    raw: int | str = memory_mb if memory_mb is not None else os.environ.get(MEMORY_ENV_VAR) or DEFAULT_MEMORY_MB
    try:
        value = int(raw)
    except ValueError:
        value = 0
    if value <= 0:
        raise ValueError(f"Invalid Lean memory limit {raw!r}: expected a positive number of MB")
    return value


def lean_env() -> dict[str, str]:
    """The environment of a Lean run: `elan` on the path, and the runtime directory of the user's
    systemd (where its bus is), which a non-interactive shell may not set."""
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", "").split(os.pathsep):
        env["PATH"] = f"{elan_bin}{os.pathsep}{env.get('PATH', '')}"
    env.setdefault("XDG_RUNTIME_DIR", f"/run/user/{os.getuid()}")
    return env


_CAP: list[str] = []


def memory_cap() -> str:
    """
    How the memory of Lean is bounded: `systemd` (a transient scope of the user's systemd with
    `MemoryMax` and `MemorySwapMax=0`: the kernel of the system stops Lean at the limit), else
    `prlimit` (a limit on the address space of Lean, `RLIMIT_AS`, which bounds the resident memory
    too, but counts what Lean reserves: `ADDRESS_SPACE_OVERHEAD_MB` is added to it). `lean -M`
    alone is not a hard bound (runs reached 53 GB under `-M 8192`). Raises `MemoryCapUnavailable`
    when neither works.
    """
    forced = os.environ.get(MEMORY_CAP_ENV_VAR, "")
    if forced:
        if forced not in ("systemd", "prlimit"):
            raise MemoryCapUnavailable(f"{MEMORY_CAP_ENV_VAR}={forced!r}: expected systemd or prlimit")
        return forced
    if not _CAP:
        _CAP.append(_probe_cap())
    if _CAP[0] == "none":
        raise MemoryCapUnavailable(
            "no hard limit on the memory of Lean is available (neither `systemd-run --user --scope` "
            "nor `prlimit` works here), and `lean -M` alone is not one: Lean is not started"
        )
    return _CAP[0]


def _probe_cap() -> str:
    env = lean_env()
    for name, command in (
        ("systemd", ["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=64M", "-p", "MemorySwapMax=0", "true"]),
        ("prlimit", ["prlimit", "--as=1073741824", "true"]),
    ):
        try:
            done = subprocess.run(command, env=env, capture_output=True, timeout=30)  # noqa: S603
        except (OSError, subprocess.TimeoutExpired):
            continue
        if done.returncode == 0:
            return name
    return "none"


def capped_lean_command(lean_args: list[str], memory_mb: int | None = None) -> list[str]:
    """
    The command that runs `lake env lean <lean_args>` under a hard limit of `memory_mb` MB
    (`resolve_memory`), with `lean -M` at the same value so that Lean stops first where it can.
    Raises `MemoryCapUnavailable`.
    """
    limit = resolve_memory(memory_mb)
    lean = ["lean", f"--memory={limit}", *lean_args]
    if memory_cap() == "systemd":
        # `systemd-run` finds the bus of the user's systemd through this variable, whatever the caller's environment
        return ["env", f"XDG_RUNTIME_DIR={lean_env()['XDG_RUNTIME_DIR']}", "systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={limit}M", "-p", "MemorySwapMax=0",
                "lake", "env", *lean]
    return ["lake", "env", "prlimit", f"--as={(limit + ADDRESS_SPACE_OVERHEAD_MB) * 1024 * 1024}", *lean]


_ALLOCATION_FAILED = re.compile(r"failed to create thread|out of memory|bad_alloc|Cannot allocate memory")


def stopped_by_cap(code: int | None, output: str) -> bool:
    """Whether a Lean run of `capped_lean_command` that ended with `code` was stopped by its limit:
    killed by the scope (`SIGKILL`, `SIGTERM`), or an allocation refused under `prlimit`."""
    if code is None:
        return False
    if code in (-9, -15, 137, 143):
        return True
    return code != 0 and bool(_ALLOCATION_FAILED.search(output))


def memory_stop_reason(memory_mb: int | None) -> str:
    return (
        f"memory: Lean was stopped at its hard memory limit of {resolve_memory(memory_mb)} MB "
        f"({memory_cap()})"
    )


def _run_lean(
    lean_file: Path, lean_core: Path, timeout_s: float, memory_mb: int | None = None
) -> tuple[int | None, str]:
    """
    Run Lean on a file, under a hard limit of `memory_mb` MB (`capped_lean_command`). Returns
    `(exit_code, output)`, with `None` as exit code on timeout. Raises `LeanStoppedByMemory` when the
    limit stops Lean, and `MemoryCapUnavailable` when no hard limit can be set.
    """
    env = lean_env()
    if shutil.which("lake", path=env.get("PATH")) is None:
        # as `Popen` would say without a hard limit to set first
        raise FileNotFoundError("`lake` is not on the PATH")
    command = capped_lean_command(["--json", str(lean_file)], memory_mb)

    # `lake` may start `lean` as a child process, so a timeout has to kill the whole group.
    proc = subprocess.Popen(
        command,
        cwd=str(lean_core),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        encoding="utf-8",
        errors="replace",
        start_new_session=True,
    )
    code: int | None
    try:
        stdout, stderr = proc.communicate(timeout=timeout_s)
        code = proc.returncode
    except BaseException as exc:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        stdout, stderr = proc.communicate()
        if not isinstance(exc, subprocess.TimeoutExpired):
            raise
        code = None
    output = (stdout + "\n" + stderr).strip()
    if stopped_by_cap(code, output):
        raise LeanStoppedByMemory(memory_stop_reason(memory_mb))
    return code, output


def _parse_messages(output: str) -> tuple[list[_Message], str]:
    """Decode `lean --json` output. Returns the messages and a plain-text rendering of everything."""
    messages: list[_Message] = []
    rendered: list[str] = []
    for line in output.splitlines():
        try:
            data = json.loads(line)
        except ValueError:
            data = None
        if not isinstance(data, dict) or "severity" not in data or "data" not in data:
            rendered.append(line)
            continue
        pos = data.get("pos") or {}
        msg = _Message(int(pos.get("line", 0)), str(data["severity"]), str(data["data"]).strip())
        messages.append(msg)
        if msg.severity in ("error", "warning"):
            rendered.append(f"{msg.line}:{pos.get('column', 0)}: {msg.severity}: {msg.text}")
        else:
            rendered.append(msg.text)
    return messages, "\n".join(rendered).strip()


def _first_lines(text: str, count: int) -> str:
    return "\n".join([line for line in text.splitlines() if line.strip()][:count])


def run_lean_verification(
    domain: str,
    lean_source: str,
    obligation_meta: list[tuple[str, str, str]],
    keep_lean_path: Path | None = None,
    timeout_s: float | None = None,
    memory_mb: int | None = None,
) -> VerificationReport:
    """
    Typecheck `lean_source` using Lean 4's kernel via `lake env lean`.

    `obligation_meta` is a list of `(theorem_name, stage_label, human_description)`.
    Each theorem is checked independently by inspecting Lean's error diagnostics,
    so a single failure still reports which other obligations passed. An obligation
    passes only if Lean also confirms that it depends on no axiom outside `ALLOWED_AXIOMS`.

    `timeout_s` defaults to the `LEAN_DIFF_PROOF_TIMEOUT` environment variable, else 300 seconds.
    """
    timeout_s = _resolve_timeout(timeout_s)
    lean_core = find_lean_core_dir()

    theorems = _scan_theorems(lean_source)
    declared = list(dict.fromkeys(t.name for t in theorems))
    # An obligation may name a theorem by its full name or by its name inside a namespace.
    targets: dict[str, list[str]] = {
        name: [d for d in declared if d == name] or [d for d in declared if d.endswith(f".{name}")]
        for name, _, _ in obligation_meta
    }
    certificates = [d for d in declared if CERTIFICATE_SUFFIX in d.rsplit(".", 1)[-1]]
    audited = list(dict.fromkeys([d for ds in targets.values() for d in ds] + certificates))

    # The audit commands go after the source, so line numbers inside the source do not move.
    checked_source = lean_source if lean_source.endswith("\n") else lean_source + "\n"
    first_audit_line = checked_source.count("\n") + 1
    audit_lines = {first_audit_line + i: name for i, name in enumerate(audited)}
    checked_source += "".join(f"#print axioms _root_.{name}\n" for name in audited)

    if keep_lean_path is not None:
        keep_lean_path.parent.mkdir(parents=True, exist_ok=True)
        lean_file = keep_lean_path.resolve()
        lean_file.write_text(checked_source, encoding="utf-8")
        cleanup = False
    else:
        tmp = tempfile.NamedTemporaryFile(
            mode="w",
            suffix=".lean",
            prefix="diffprove_",
            delete=False,
            encoding="utf-8",
        )
        tmp.write(checked_source)
        tmp.close()
        lean_file = Path(tmp.name)
        cleanup = True

    stopped = ""
    t0 = time.perf_counter()
    try:
        returncode, output = _run_lean(lean_file, lean_core, timeout_s, memory_mb)
    except (LeanStoppedByMemory, MemoryCapUnavailable) as exc:
        returncode, output, stopped = None, str(exc), str(exc)
    finally:
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        if cleanup and lean_file.exists():
            lean_file.unlink()

    messages, raw_output = _parse_messages(output)
    report = VerificationReport(
        domain=domain,
        passed=False,
        elapsed_ms=elapsed_ms,
        lean_file=None if cleanup else lean_file,
        raw_output=raw_output,
    )
    if returncode is None:
        report.obligations = [
            ObligationResult(name, stage, desc, passed=False, error_detail=stopped or "timeout")
            for name, stage, desc in obligation_meta
        ]
        return report

    thm_errors: dict[str, list[str]] = {}
    audit_errors: dict[str, list[str]] = {}
    global_errors: list[str] = []
    audit: dict[str, list[str]] = {}
    for msg in messages:
        audit_target = audit_lines.get(msg.line)
        if msg.severity == "error" or _SORRY_RE.search(msg.text):
            owner = next((t.name for t in theorems if t.start <= msg.line <= t.end), None)
            if audit_target is not None:
                audit_errors.setdefault(audit_target, []).append(msg.text)
            elif owner is not None:
                thm_errors.setdefault(owner, []).append(msg.text)
            else:
                global_errors.append(f"L{msg.line}: {msg.text}")
        elif audit_target is not None:
            if m := _AXIOMS_RE.search(msg.text):
                audit[audit_target] = [a.strip() for a in m.group(1).split(",") if a.strip()]
            elif "does not depend on any axioms" in msg.text:
                audit[audit_target] = []

    raw_detail = _first_lines(raw_output, 6) or f"Lean exited with code {returncode} and no output"
    unattributed_failure = returncode != 0 and not (thm_errors or audit_errors or global_errors)

    def failure_of(theorem: str) -> str:
        """Why an audited theorem is rejected, or an empty string if it is accepted."""
        if theorem in thm_errors:
            return _first_lines("\n".join(thm_errors[theorem]), 8)
        if global_errors:
            return _first_lines("\n".join(global_errors), 6)
        if unattributed_failure:
            return raw_detail
        if theorem not in audit:
            reason = _first_lines("\n".join(audit_errors.get(theorem, [])), 5)
            return "axiom audit gave no result for this theorem" + (f"\n{reason}" if reason else "")
        forbidden = [a for a in audit[theorem] if a not in ALLOWED_AXIOMS]
        return f"depends on disallowed axioms: {', '.join(forbidden)}" if forbidden else ""

    for name, stage, desc in obligation_meta:
        if targets[name]:
            detail = next(filter(None, map(failure_of, targets[name])), "")
        else:
            detail = "theorem not found in generated source"
        report.obligations.append(
            ObligationResult(name, stage, desc, passed=not detail, error_detail=detail)
        )

    for name, names in targets.items():
        found = [audit[d] for d in names if d in audit]
        if found:
            report.axioms[name] = list(dict.fromkeys(a for axioms in found for a in axioms))
    covered = {d for names in targets.values() for d in names}
    for name in certificates:
        if name in audit and name not in covered:
            report.axioms[name] = audit[name]

    # Theorems that are not obligations can still reject the run.
    other_failures = {
        name: detail
        for name in dict.fromkeys([*thm_errors, *certificates])
        if name not in covered and (detail := failure_of(name))
    }
    obligations_passed = all(r.passed for r in report.obligations)
    report.passed = returncode == 0 and obligations_passed and not other_failures and not global_errors

    # Never show a rejected run in which every listed item passed.
    if not report.passed and obligations_passed:
        if other_failures:
            report.obligations += [
                ObligationResult(name, "Supporting theorem", f"`{name}`", passed=False, error_detail=detail)
                for name, detail in other_failures.items()
            ]
        else:
            for result in report.obligations:
                result.passed = False
                result.error_detail = raw_detail
    return report


def format_report(report: VerificationReport) -> str:
    """Render a clean developer/sysadmin-friendly verification report."""
    status = "PROVED (Lean 4 kernel certified)" if report.passed else "FAILED (verification rejected)"
    icon = "✅" if report.passed else "❌"
    out = [
        f"{icon} [{report.domain}] {status}  ({report.elapsed_ms:.0f} ms)",
        "-" * 72,
    ]
    for ob in report.obligations:
        ob_icon = "✅" if ob.passed else "❌"
        out.append(f"  {ob_icon} {ob.stage:<26} | {ob.description}")
        if not ob.passed and ob.counterexample:
            out.append(f"       ↳ Counterexample: {ob.counterexample}")
        elif not ob.passed and ob.error_detail:
            for detail_line in ob.error_detail.splitlines()[:3]:
                out.append(f"       ↳ {detail_line}")
    if report.passed:
        axioms = sorted({a for names in report.axioms.values() for a in names})
        out.append(f"  Axioms used: {', '.join(axioms) or 'none'}")
    if report.fragment:
        out.append(f"  {report.fragment}")
    if report.lean_file:
        out.append(f"  Generated Lean proof file: {report.lean_file}")
    return "\n".join(out)
