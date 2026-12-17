#!/usr/bin/env python3
"""
Pull-request hook: verify the changed files of a manifest against their declared intent.

For every target of the manifest, V1 is the file at the base ref and V2 the file at head (the
working tree unless `--head` is given). The intent and the manifest that count are those of the base
ref: a change of either is a change of the approved scope, which the verification of the patch
cannot approve. The patch is verified against the intent at head, but a target whose intent differs
from the base ref gets the verdict INTENT CHANGED, with the diff of the intent, and so does the
manifest itself when it changed, with its diff; INTENT CHANGED counts as a failure for the exit
code. `--intent-approved` lifts it: CI sets it when a required reviewer approved the change of the
intent (`examples/ci/diffprove-approval.yml`, with a CODEOWNERS rule on the intent files and the
manifest), and the report still shows the diffs.

    file       intent at base, at head   result
    ---------  ------------------------  ------------------------------------------------------
    unchanged  same                      skipped
    changed    same                      V1 -> V2 is verified against the intent, proved or rejected
    changed    differs or added          verified against the head intent: INTENT CHANGED when it
                                         holds (or its verdict with `--intent-approved`), else rejected
    unchanged  differs                   rejected: the declared change has no effect
    added, deleted or absent             rejected: there is no evolution to verify
    any        missing at head           rejected
    changed    not given                 an intent is inferred from the change, certified, and proposed

An nginx file also counts as changed when a file that it includes changes its configuration.

Threat model. The author of the pull request, a developer or an agent, controls everything at head:
the patch, the intent files, the manifest, and the hook and the workflow when they are in the same
repository. The reviewers who own the intents approve the scope of a change; the hook proves that the
patch stays within it. What the hook guarantees:
  - a PROVED target was verified against an intent identical to the one at the base ref, or against
    one whose change was approved (`--intent-approved`), so a patch cannot widen its own scope;
  - a target that the base manifest lists is checked even if the head manifest drops or renames it,
    and every change of the manifest is shown and must be approved like an intent;
  - the intent is read from the files of the commit, never from the network.
What it relies on: that `--intent-approved` is set only by CI after an approval by a required
reviewer (branch protection, CODEOWNERS on the intent files, the manifest, this script and the
workflow, approvals dismissed on new commits), that the base ref is the branch the patch merges into,
and the soundness of the engine (`--engine`). The models, and what they leave out, bound what a
verdict says about the running software.

Manifest (`.diffprove.yml` at the repository root by default), a YAML list of targets:

    - domain: firewall              # python_api, firewall or nginx
      path: config/rules.iptables   # tracked file, relative to the repository root
      intent: config/intent.yaml    # intent file, relative to the repository root; optional
      options:                      # optional, passed to the frontend of the domain
        allow_skip: true            # firewall only: leave unmodeled rules out, and list them

Without `intent`, a changed file gets an intent inferred from the change (`lean-diff-proof infer`),
certified against the change, and printed in the report for the author to review and commit. The
verdict is PROPOSED, and counts as a failure for the exit code: nobody has declared what the change
is meant to do. An unchanged file is skipped, and an inferred intent that cannot be certified, or a
domain that cannot infer one, is rejected.

Only the listed paths are checked: those of the manifest at head, and those of the manifest at the base
ref that head no longer lists, which are checked with their entry at the base ref. A manifest outside
the repository is read as it is, and has no base version.

`--engine` chooses how a change is verified, as for `lean-diff-proof verify`: `kernel` sends every
verdict through the Lean kernel (generated proofs, or the verified checker evaluated by the kernel when
no proof can be generated) and never runs the compiled checker, `compiled` runs the verified checker
compiled to native code, and `auto` (the default) is `compiled`, then `kernel` for what the compiled
checker does not support. The former names `proof`, `symbolic` and `symbolic-kernel` are deprecated
aliases of `auto`, `compiled` and `kernel`. The report says, for each target, which component decided
and what the verdict relies on.

Exit codes: 0 if every checked target is proved or skipped, 1 if any is rejected, proposed or has a
changed intent, 2 on a usage or
environment error (not a git repository, unknown ref, invalid manifest, Lean missing, or an answer
of the symbolic checker that the reference evaluator does not confirm).

The script makes no network access. It prints its report and, with `--report`, writes it to a file.
"""

from __future__ import annotations

import argparse
import difflib
import inspect
import os
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path, PurePosixPath
from typing import Any

try:
    import yaml

    try:
        import lean_diff_proof  # noqa: F401
    except ImportError:     # not installed: use the sources next to this script
        sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "src"))
    from lean_diff_proof import symbolic
    from lean_diff_proof import cli
    from lean_diff_proof.cli import FRONTENDS
    from lean_diff_proof.frontends import firewall, nginx
    from lean_diff_proof.runner import VerificationReport, run_lean_verification
except ImportError as exc:
    print(f"error: {exc}. Install the lean-diff-proof package and PyYAML.", file=sys.stderr)
    sys.exit(2)

DEFAULT_MANIFEST = ".diffprove.yml"
BASE_ENV_VAR = "DIFFPROVE_BASE"
DEFAULT_BASE = "origin/main"

EXIT_PROVED, EXIT_REJECTED, EXIT_ERROR = 0, 1, 2
PROVED, REJECTED, SKIPPED, PROPOSED = "PROVED", "REJECTED", "SKIPPED", "PROPOSED"
INTENT_CHANGED = "INTENT CHANGED"

# Checks that Lean runs and that `lean_core` is built, before blaming a patch for a failure.
_PROBE = (
    "import DiffProve.Core\nimport DiffProve.Network\nimport DiffProve.Http\n"
    "theorem environment_probe : True := trivial\n"
)


class HookError(Exception):
    """Usage or environment error: nothing can be said about the patch."""


@dataclass(frozen=True)
class Target:
    domain: str
    path: str
    intent: str | None          # None: infer one from the change
    options: dict[str, Any]


@dataclass
class Result:
    target: Target
    verdict: str
    reason: str = ""
    report: VerificationReport | None = None
    notes: list[str] = field(default_factory=list)
    proposal: str = ""          # the inferred intent, as the text of a file
    intent_diff: str = ""       # the change of the intent (or of the manifest) since the base ref


@dataclass
class Manifest:
    """The targets to check, and what changed in the manifest since the base ref."""
    targets: list[Target]
    base_intents: dict[str, str | None]     # path of a target -> its intent at the base ref, if listed there
    name: str = ""
    diff: str = ""              # the change of the manifest since the base ref, empty if none


# --- Git --------------------------------------------------------------------------------------


def _git(*args: str, cwd: Path, env: dict[str, str] | None = None) -> str:
    try:
        proc = subprocess.run(
            ["git", *args],
            cwd=cwd,
            env={**os.environ, **(env or {})},
            capture_output=True,
            encoding="utf-8",
            errors="replace",
        )
    except FileNotFoundError:
        raise HookError("git is not installed") from None
    if proc.returncode != 0:
        raise HookError(f"git {args[0]} failed: {proc.stderr.strip() or 'no message'}")
    return proc.stdout


def find_repository(cwd: Path) -> Path:
    try:
        top = _git("rev-parse", "--show-toplevel", cwd=cwd).rstrip("\n")
    except HookError as exc:
        raise HookError(f"not inside the working tree of a git repository ({exc})") from None
    return Path(top)


def resolve_commit(ref: str, root: Path) -> str:
    if ref.startswith("-"):
        raise HookError(f"invalid git ref {ref!r}")
    try:
        return _git("rev-parse", "--verify", "--quiet", f"{ref}^{{commit}}", cwd=root).strip()
    except HookError:
        raise HookError(f"unknown git ref {ref!r} (is the history fetched?)") from None


def export_tree(commit: str, root: Path, dest: Path) -> Path:
    """
    Write the files of a commit under `dest`, as a checkout would.

    The whole tree is needed because an nginx file can include others. A temporary index keeps the
    index and the working tree of the repository untouched.
    """
    env = {"GIT_INDEX_FILE": str(dest.with_suffix(".index"))}
    dest.mkdir()
    _git("-c", "core.sparseCheckout=false", "read-tree", commit, cwd=root, env=env)
    _git("checkout-index", "--all", "--force", f"--prefix={dest}/", cwd=root, env=env)
    return dest


# --- Manifest ---------------------------------------------------------------------------------


def _parse_path(entry: dict[str, Any], key: str, where: str) -> str:
    value = entry.get(key)
    if not isinstance(value, str) or not value:
        raise HookError(f"{where}: `{key}` must be a path relative to the repository root")
    path = PurePosixPath(value)
    # A control character in a file name could otherwise reach the generated Lean source.
    if path.is_absolute() or ".." in path.parts or not path.parts or not value.isprintable():
        raise HookError(f"{where}: `{key}` must stay inside the repository; got {value!r}")
    return str(path)


def _parse_options(entry: dict[str, Any], domain: str, where: str) -> dict[str, Any]:
    options = entry.get("options") or {}
    if not isinstance(options, dict):
        raise HookError(f"{where}: `options` must be a mapping")
    accepted = {
        name: parameter.default
        for name, parameter in inspect.signature(FRONTENDS[domain].generate_lean_proof).parameters.items()
        if parameter.default is not inspect.Parameter.empty
    }
    for name, value in options.items():
        if name not in accepted:
            raise HookError(f"{where}: option {name!r} is not supported by the domain {domain}")
        if type(value) is not type(accepted[name]):
            raise HookError(f"{where}: option `{name}` must be of type {type(accepted[name]).__name__}")
    return options


def parse_manifest(text: str, name: str) -> list[Target]:
    try:
        raw = yaml.safe_load(text)
    except yaml.YAMLError as exc:
        raise HookError(f"invalid YAML in manifest {name}: {exc}") from None
    if not isinstance(raw, list) or not raw:
        raise HookError(f"manifest {name} must be a non-empty list of targets")
    targets = []
    for number, entry in enumerate(raw, start=1):
        where = f"manifest {name}, target {number}"
        if not isinstance(entry, dict):
            raise HookError(f"{where}: expected a mapping with `domain`, `path` and `intent`")
        if unknown := [key for key in entry if key not in ("domain", "path", "intent", "options")]:
            raise HookError(f"{where}: unknown key {unknown[0]!r}")
        domain = entry.get("domain")
        if not isinstance(domain, str) or domain not in FRONTENDS:
            raise HookError(f"{where}: `domain` must be one of {', '.join(FRONTENDS)}; got {domain!r}")
        targets.append(
            Target(
                domain,
                _parse_path(entry, "path", where),
                _parse_path(entry, "intent", where) if "intent" in entry else None,
                _parse_options(entry, domain, where),
            )
        )
    return targets


def _diff(before: bytes | None, after: bytes | None, old_name: str, new_name: str) -> str:
    """A unified diff of two versions of a text file, absent ones empty."""
    texts = [(data or b"").decode("utf-8", errors="replace").splitlines(keepends=True) for data in (before, after)]
    lines = difflib.unified_diff(*texts, f"a/{old_name}" if before is not None else "/dev/null",
                                 f"b/{new_name}" if after is not None else "/dev/null")
    return "".join(line if line.endswith("\n") else line + "\n" for line in lines)


def load_manifest(argument: str | None, root: Path, base: Path, head: Path) -> Manifest:
    """
    The targets of the manifest at head, then those of the manifest at the base ref that head no longer
    lists. A manifest inside the repository has a base version, which counts.
    """
    path = Path(os.path.abspath(argument)) if argument else root / DEFAULT_MANIFEST
    resolved = path.parent.resolve() / path.name
    inside = resolved.relative_to(root.resolve()) if resolved.is_relative_to(root.resolve()) else None
    if inside is None:
        content = _read(path)
        if content is None:
            raise HookError(f"manifest not found: {path.name}")
        targets = _parse_manifest_bytes(content, path.name)
        return Manifest(targets, {t.path: t.intent for t in targets}, path.name)
    name = inside.as_posix()
    at_head, at_base = _read(head / inside), _read(base / inside)
    if at_head is None and at_base is None:
        raise HookError(f"manifest not found: {name}")
    head_targets = _parse_manifest_bytes(at_head, name) if at_head is not None else []
    base_targets = _parse_manifest_bytes(at_base, f"{name} at the base ref") if at_base is not None else []
    listed = {t.path for t in head_targets}
    targets = head_targets + [t for t in base_targets if t.path not in listed]
    diff = _diff(at_base, at_head, name, name) if at_head != at_base else ""
    return Manifest(targets, {t.path: t.intent for t in base_targets}, name, diff)


def _parse_manifest_bytes(content: bytes, name: str) -> list[Target]:
    try:
        return parse_manifest(content.decode("utf-8"), name)
    except UnicodeDecodeError:
        raise HookError(f"manifest {name} is not valid UTF-8") from None


# --- Verification -----------------------------------------------------------------------------


def _read(path: Path) -> bytes | None:
    """Contents of a file, or `None` if there is no such file."""
    try:
        return path.read_bytes() if path.is_file() else None
    except OSError as exc:
        raise HookError(f"cannot read {path.name}: {exc.strerror}") from None


def _describe_error(exc: Exception, base: Path, head: Path) -> str:
    """One-line message, without the temporary and local directories."""
    if isinstance(exc, KeyError):
        message = f"missing intent key {exc}"
    elif isinstance(exc, (ValueError, SyntaxError, OSError, yaml.YAMLError)):
        message = str(exc)
    else:   # typically an intent whose entries have the wrong type
        message = f"cannot interpret the file or its intent ({type(exc).__name__}: {exc})"
    for directory in (base, head):
        message = message.replace(f"{directory}{os.sep}", "")
    return " ".join(message.split())


def _compare_includes(v1: Path, v2: Path) -> tuple[bool, str]:
    """Whether two identical nginx files include different configurations, and a note if unknown."""
    outcomes: list[Any] = []
    for path in (v1, v2):
        try:
            outcomes.append(nginx.parse_nginx_conf(path))
        except (ValueError, OSError) as exc:
            outcomes.append(_describe_error(exc, v1.parent, v2.parent))
    changed = outcomes[0] != outcomes[1]
    if not changed and isinstance(outcomes[0], str):
        return False, f"The file is outside the model, so its included files were not compared: {outcomes[0]}"
    return changed, ""


class Verifier:
    def __init__(
        self, base: Path, head: Path, engine: str = symbolic.AUTO, intent_approved: bool = False
    ) -> None:
        self.base = base
        self.head = head
        self.engine = engine
        self.intent_approved = intent_approved
        self._lean_checked = False

    def _check_lean(self) -> None:
        if self._lean_checked:
            return
        try:
            probe = run_lean_verification("environment", _PROBE, [("environment_probe", "", "")])
        except (OSError, ValueError) as exc:    # `lake` or `lean_core` missing, invalid timeout
            raise HookError(f"cannot run Lean: {exc}") from None
        if not probe.passed:
            detail = " ".join(probe.obligations[0].error_detail.split())
            raise HookError(f"Lean is not usable (is `lean_core` built with `lake build`?): {detail}")
        self._lean_checked = True

    def check(self, target: Target, base_intents: dict[str, str | None] | None = None) -> Result:
        """
        The verdict of a target. `base_intents` gives the intent of each target in the manifest at the
        base ref; by default, the intent path of the target.
        """
        result = self._check(target)
        if target.intent is None:
            return result
        known = base_intents if base_intents is not None else {target.path: target.intent}
        old_path = known.get(target.path)
        before = _read(self.base / old_path) if old_path else None
        after = _read(self.head / target.intent)
        if before == after:
            return result
        result.intent_diff = _diff(before, after, old_path or target.intent, target.intent)
        if self.intent_approved:
            result.notes.append("The intent differs from the base ref; its change was approved (--intent-approved).")
        elif result.verdict == PROVED:
            result.verdict = INTENT_CHANGED
            result.reason = (
                "the change holds against the intent at head, which differs from the base ref: a required reviewer "
                "must approve the change of the intent"
            )
        else:
            result.notes.append("The intent differs from the base ref: the verdict is against the intent at head.")
        return result

    def _check(self, target: Target) -> Result:
        v1, v2 = self.base / target.path, self.head / target.path
        before, after = _read(v1), _read(v2)
        if before is None or after is None:
            if after is not None:
                state = "was added"
            elif before is not None:
                state = "was deleted"
            else:
                state = "exists neither at the base ref nor at head"
            return Result(target, REJECTED, f"unsupported: the file {state}, so there is no evolution to verify")

        if target.intent is None:
            if before == after and not (target.domain == "nginx" and _compare_includes(v1, v2)[0]):
                return Result(target, SKIPPED, "the file is unchanged")
            return self._propose(target, v1, v2)
        intent = self.head / target.intent
        declared = _read(intent)
        if declared is None:
            return Result(target, REJECTED, f"intent file not found: {target.intent}")

        changed, note = before != after, ""
        if not changed and target.domain == "nginx":
            changed, note = _compare_includes(v1, v2)
        if changed:
            return self._verify(target, v1, v2, intent)
        notes = [note] if note else []
        if _read(self.base / target.intent) != declared:
            reason = "intent without change: the intent changed but the file did not, so it has no effect"
            return Result(target, REJECTED, reason, notes=notes)
        return Result(target, SKIPPED, "the file and its intent are unchanged", notes=notes)

    def _propose(self, target: Target, v1: Path, v2: Path) -> Result:
        """Infer the intent of a change that has none, and certify it against the change."""
        frontend = FRONTENDS[target.domain]
        if not hasattr(frontend, "infer_intent"):
            return Result(target, REJECTED, f"no intent is declared, and none can be inferred for {target.domain}")
        accepted = inspect.signature(frontend.infer_intent).parameters
        options = {name: value for name, value in target.options.items() if name in accepted}
        try:
            intent = frontend.infer_intent(v1, v2, **options)
        except Exception as exc:
            return Result(target, REJECTED, f"no intent is declared, and none could be inferred: "
                          f"{_describe_error(exc, self.base, self.head)}")
        if not any(intent.values()):
            return Result(target, REJECTED, "the file changed but the model sees no change of behaviour: "
                          "a reviewer must say why it changed", notes=list(getattr(intent, "notes", [])))
        proposal = cli._render_intent(intent, v1, v2)
        with tempfile.TemporaryDirectory(prefix="diffprove_intent_") as directory:
            path = Path(directory, "intent.yaml")
            path.write_text(proposal, encoding="utf-8")
            # An inferred intent may carry `changes`, which only the compiled checker verifies
            result = self._verify(target, v1, v2, path)
        result.proposal = proposal
        if summary := getattr(intent, "summary", ""):   # no modeled outcome changes: say so next to the verdict
            result.notes.append(summary)
        if result.verdict == PROVED:
            result.verdict = PROPOSED
            result.reason = "no intent is declared: this one was inferred from the change and certified"
        return result

    def _verify(self, target: Target, v1: Path, v2: Path, intent: Path) -> Result:
        try:
            report = cli._verify(
                target.domain, v1, v2, intent, target.options, engine=self.engine, before_kernel=self._check_lean
            )
        except HookError:
            raise
        except symbolic.SymbolicEngineError as exc:
            raise HookError(f"cannot use the compiled checker: {exc}") from None
        except Exception as exc:    # whatever the cause, an input that cannot be modeled is not a pass
            return Result(target, REJECTED, _describe_error(exc, self.base, self.head))
        reason = f"unsupported by the {report.engine} engine: {report.unsupported}" if report.unsupported else ""
        result = Result(target, PROVED if report.passed else REJECTED, reason, report=report)
        if target.options.get("allow_skip"):
            skipped = [(label, rule) for label, path in (("V1", v1), ("V2", v2))
                       for rule in firewall.list_skipped_rules(path)]
            result.notes += [f"Skipped rule ({label}): {rule}" for label, rule in skipped]
            if skipped:
                result.notes.append(f"The verdict holds only for the modeled subset (rules skipped: {len(skipped)}).")
        return result


# --- Report -----------------------------------------------------------------------------------


def _one_line(text: str) -> str:
    return " ".join(text.split())


def _code(text: str) -> str:
    """Markdown code span. The text can come from the patch, so it must not be read as Markdown."""
    text = _one_line(text)
    fence = "`" * (max(map(len, re.findall(r"`+", text)), default=0) + 1)
    return f"{fence} {text} {fence}" if "`" in text else f"`{text}`"


def _axioms(report: VerificationReport) -> str:
    if not report.axioms:
        return "not available"
    return ", ".join(sorted({a for names in report.axioms.values() for a in names})) or "none"


def _proposal(text: str, markdown: bool) -> list[str]:
    """The inferred intent, ready to be copied into a file."""
    lines = ["", "Proposed intent, to review and commit:", ""]
    if markdown:
        fence = "`" * (max(map(len, re.findall(r"`+", text)), default=0) + 3)
        return [*lines, fence + "yaml", text.rstrip("\n"), fence]
    return [*lines, *(f"    {line}" for line in text.rstrip("\n").splitlines())]


def _diff_block(title: str, diff: str, markdown: bool) -> list[str]:
    """A diff, as a block that the patch cannot turn into Markdown."""
    lines = ["", title, ""]
    if markdown:
        fence = "`" * (max(map(len, re.findall(r"`+", diff)), default=0) + 3)
        return [*lines, fence + "diff", diff.rstrip("\n"), fence]
    return [*lines, *(f"    {line}" for line in diff.rstrip("\n").splitlines())]


def summarize(results: list[Result]) -> str:
    verdicts = (PROVED, PROPOSED, INTENT_CHANGED, REJECTED, SKIPPED)
    counts = {verdict: sum(r.verdict == verdict for r in results) for verdict in verdicts}
    counts = {verdict: n for verdict, n in counts.items() if n or verdict not in (PROPOSED, INTENT_CHANGED)}
    outcome = (
        "rejected" if counts[REJECTED] else "intent change to approve" if counts.get(INTENT_CHANGED)
        else "intent to review" if counts.get(PROPOSED) else "accepted" if counts[PROVED] else "nothing to verify"
    )
    return f"Summary: {outcome} ({', '.join(f'{n} {verdict.lower()}' for verdict, n in counts.items())})"


def render(results: list[Result], notes: list[str], markdown: bool) -> str:
    quote = _code if markdown else _one_line
    item, detail = ("- ", "  - ") if markdown else ("  ", "      ")
    out = ["# DiffProve report" if markdown else "DiffProve report", ""]
    for note in notes:
        out += [f"Note: {quote(note)}", ""]
    for result in results:
        target, report = result.target, result.report
        title = f"{target.domain}: {quote(target.path)}"
        out += [f"## {title}", ""] if markdown else [f"[{title}]"]
        out.append(f"{item}Verdict: {f'**{result.verdict}**' if markdown else result.verdict}")
        if target.domain != "manifest":
            out.append(f"{item}Intent: {quote(target.intent) if target.intent else 'none declared'}")
        if result.reason:
            out.append(f"{item}Reason: {quote(result.reason)}")
        for obligation in report.obligations if report else []:
            status = "PROVED" if obligation.passed else "FAILED"
            out.append(f"{item}{status} | {obligation.stage} | {quote(obligation.description)}")
            if obligation.passed:
                continue
            if obligation.counterexample:
                out.append(f"{detail}Counterexample: {quote(obligation.counterexample)}")
            elif obligation.error_detail:
                out.append(f"{detail}Detail: {quote(obligation.error_detail)}")
        if isinstance(report, symbolic.SymbolicReport):
            out.append(f"{item}Engine: {quote(symbolic.engine_text(report))}")
        if report and getattr(report, "engine", "") != symbolic.COMPILED:
            out.append(f"{item}Axioms used: {quote(_axioms(report))}")
        out += [f"{item}Note: {quote(note)}" for note in result.notes]
        if result.intent_diff:
            title = "Manifest change since the base ref:" if result.target.domain == "manifest" else (
                "Intent change since the base ref:"
            )
            out += _diff_block(title, result.intent_diff, markdown)
        if result.proposal:
            out += _proposal(result.proposal, markdown)
        out.append("")
    out.append(summarize(results))
    return "\n".join(out) + "\n"


# --- Command line -----------------------------------------------------------------------------


def run(args: argparse.Namespace) -> tuple[list[Result], list[str]]:
    root = find_repository(Path.cwd())
    with tempfile.TemporaryDirectory(prefix="diffprove_") as tmp:
        base = export_tree(resolve_commit(args.base, root), root, Path(tmp).resolve() / "base")
        head = root
        if args.head:
            head = export_tree(resolve_commit(args.head, root), root, Path(tmp).resolve() / "head")
        manifest = load_manifest(args.manifest, root, base, head)
        verifier = Verifier(base, head, args.engine, args.intent_approved)
        results = [verifier.check(target, manifest.base_intents) for target in manifest.targets]
        notes = []
        if manifest.diff:
            # The manifest decides what is checked: its change is a change of the scope
            entry = Result(Target("manifest", manifest.name, None, {}), INTENT_CHANGED, intent_diff=manifest.diff)
            if args.intent_approved:
                entry.verdict = SKIPPED
                entry.reason = "the manifest differs from the base ref; its change was approved (--intent-approved)"
            else:
                entry.reason = "the manifest differs from the base ref: a required reviewer must approve its change"
            results.insert(0, entry)
            notes.append(f"The manifest {manifest.name} differs from the base ref: review its changes.")
        return results, notes


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify the changed files of a pull request against their intent")
    parser.add_argument(
        "--base",
        default=os.environ.get(BASE_ENV_VAR) or DEFAULT_BASE,
        help=f"git ref of V1 (default: ${BASE_ENV_VAR}, else {DEFAULT_BASE})",
    )
    parser.add_argument("--head", help="git ref of V2 (default: the working tree)")
    parser.add_argument("--manifest", help=f"manifest file (default: {DEFAULT_MANIFEST} at the repository root)")
    parser.add_argument(
        "--engine",
        choices=[*symbolic.ENGINES, *symbolic.ALIASES],
        default=symbolic.AUTO,
        help="how changes are verified, as for `lean-diff-proof verify` (default: auto)",
    )
    parser.add_argument(
        "--intent-approved",
        action="store_true",
        help="a required reviewer approved the changes of the intents and of the manifest since the base ref; "
        "meant to be set by CI only (see examples/ci/diffprove-approval.yml)",
    )
    parser.add_argument("--report", help="also write the report to this file, in Markdown")
    parser.add_argument("--format", choices=("text", "markdown"), default="text", help="format of the printed report")
    args = parser.parse_args(argv)
    for stream in (sys.stdout, sys.stderr):
        stream.reconfigure(errors="backslashreplace")
    args.engine, notice = symbolic.resolve_engine(args.engine)
    if notice:
        print(f"warning: {notice}", file=sys.stderr)

    code = EXIT_ERROR
    try:
        results, notes = run(args)
    except (HookError, OSError) as exc:
        message = _one_line(str(exc))
        print(f"error: {message}", file=sys.stderr)
        # Also in the file, so that the report of an earlier run is not mistaken for this one.
        report = f"# DiffProve report\n\nError: {_code(message)}\n\nSummary: not verified\n"
    else:
        code = EXIT_REJECTED if any(r.verdict in (REJECTED, PROPOSED, INTENT_CHANGED) for r in results) else EXIT_PROVED
        print(render(results, notes, markdown=args.format == "markdown"), end="")
        report = render(results, notes, markdown=True)
    if args.report:
        try:
            Path(args.report).write_text(report, encoding="utf-8")
        except OSError as exc:
            print(f"error: cannot write the report: {exc}", file=sys.stderr)
            return EXIT_ERROR
    return code


if __name__ == "__main__":
    sys.exit(main())
