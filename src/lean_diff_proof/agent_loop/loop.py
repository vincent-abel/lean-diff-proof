"""
The loop: ask the agent, check its answer, give the result back, for at most `max_rounds` rounds.

Every round is one line of `agent_loop.jsonl` in the results directory, with the prompt, the reply, the
extracted code, the verdict, the counterexample and its replay in CPython, and the timings. The
modules that the checker read are kept under `work/`.
"""

from __future__ import annotations

import json
import re
import time
from collections.abc import Iterable
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Protocol, TextIO

from lean_diff_proof.agent_loop import check, tasks
from lean_diff_proof.agent_loop.agent import AgentError, Reply
from lean_diff_proof.agent_loop.tasks import Task, _safe

LOG_NAME = "agent_loop.jsonl"
DEFAULT_MAX_ROUNDS = 3

SYSTEM_PROMPT = """\
You rewrite Python functions. Every answer is checked by a verifier that compares your function with \
a reference on every possible input, so the result must be exactly the same for all inputs \
(unbounded integers, any strings, both booleans).

The verifier reads a small subset of Python. Stay inside it:
- parameters and results are annotated `int`, `bool` or `str`; plain positional parameters, no defaults;
- integers are unbounded; use `+`, `-`, unary `-`, `*` with at least one constant operand, `//` and `%` \
by a non-zero integer literal (floor semantics, as in Python);
- `min` and `max` of two integers, comparisons and chains of comparisons, `and`, `or`, `not`;
- strings only as parameters and literals compared with `==` and `!=`;
- `if`/`else` statements, conditional expressions, assignments to local names, `return`, and calls of \
other functions of the module (no recursion);
- no loops, no imports, no other builtins, no globals, no classes, no exceptions.

Answer with exactly one ```python code block that defines the function with the same name and the \
same signature (parameter names and annotations, return annotation). You may define new helper \
functions in the same block. The helper functions that you were shown stay available.
"""

INSTRUCTION_TEXT = {
    "optimize": "Optimize this function: make it do less work (fewer operations, branches or calls) "
                "while returning exactly the same result on every input.",
    "refactor": "Refactor this function for readability (clearer structure and local names) "
                "without changing its result on any input.",
    "simplify": "Simplify this function as much as you can without changing its result on any input.",
    "fix_bug": "This function has a bug: an integer constant or a comparison is off by one, or a "
               "constant is wrong. Find it and fix it with the smallest change.",
    "branchfree": "Rewrite this function without branching: no `if` statement and no conditional "
                  "expression (`a if c else b`), in the function or in any helper function that it calls "
                  "(replace such helpers by your own). It must return exactly the same result on every input.",
    "closedform": "This function has a loop over a small literal range. Replace the loop by a closed form: "
                  "no loop in the function or in any helper function that it calls. It must return exactly the "
                  "same result on every input.",
    "wide": "Optimize this function: make it do less work (fewer operations, branches or calls) while "
            "returning exactly the same result on every input. Hint: it is also called with negative numbers "
            "and with integers far beyond 64 bits, so keep its exact behaviour there and at the boundary of "
            "every comparison, division and modulo.",
}  # fmt: skip

# The system prompt of `evolve` tasks: the same subset, but the answer is a requested change.
_REWRITE_HEAD = SYSTEM_PROMPT.split("\n\n", 1)[0]
EVOLVE_SYSTEM_PROMPT = SYSTEM_PROMPT.replace(
    _REWRITE_HEAD,
    "You change Python functions as requested. Every answer is checked by a verifier, on every possible input "
    "(unbounded integers, any strings, both booleans), against the original function and the request: the "
    "result must change exactly where the request says and as it says, and stay the same on every other input.",
)

EVOLVE_TEXT = (
    "Change this function as requested below. Apply exactly the requested change: every input that the "
    "request does not cover must keep the result of the current function."
)


class Agent(Protocol):
    def complete(self, messages: list[dict[str, str]]) -> Reply: ...


# --- Prompts ----------------------------------------------------------------------------------


def system_prompt(task: Task) -> str:
    return EVOLVE_SYSTEM_PROMPT if task.instruction == "evolve" else SYSTEM_PROMPT


def task_prompt(task: Task) -> str:
    if task.instruction == "evolve":
        assert task.oracle is not None
        parts = [EVOLVE_TEXT, "", f"Request: {task.oracle['request']}", "", "```python", task.shown, "```"]
    else:
        parts = [INSTRUCTION_TEXT[task.instruction], "", "```python", task.shown, "```"]
    if task.case.helpers:
        parts += ["", "It calls these helper functions, which you may call:", "", "```python",
                  "\n\n".join(task.case.helpers), "```"]  # fmt: skip
    return "\n".join(parts)


def _evolution_finding(cex: dict[str, Any]) -> str:
    call, got, original = cex["call"], cex["got"], cex["original"]
    if cex["obligation"] == "non_regression":
        return (f"`{call}` is not covered by the request, so it must keep its result: the current function "
                f"returns `{original!r}` and yours returns `{got!r}`.")  # fmt: skip
    if cex["obligation"] == "exact":
        return (f"`{call}` is covered by the request and must return `{cex['expected']!r}`; yours returns "
                f"`{got!r}` (the current function returns `{original!r}`).")  # fmt: skip
    return f"`{call}` returns `{got!r}` in yours, but the result must be {cex['expected']}."


def feedback_prompt(task: Task, verdict: check.Verdict) -> str:
    v = verdict.verdict
    if v == check.CONSTRAINT:
        return f"Your answer does not follow the instruction: {verdict.reason}. Send a version without it."
    if v == check.INEFFECTIVE:
        return (f"The verifier found that your function does not make the requested change: {verdict.reason}. "
                f"Send a corrected version.")  # fmt: skip
    if v == check.COUNTEREXAMPLE and task.instruction == "evolve":
        assert verdict.counterexample is not None
        findings = [verdict.counterexample, *verdict.counterexample.get("others", [])]
        return ("The verifier found inputs where your function does not do what was requested (both versions "
                "run in CPython): " + " ".join(_evolution_finding(c) for c in findings) +
                " Send a corrected version.")  # fmt: skip
    if v == check.COUNTEREXAMPLE:
        assert verdict.counterexample is not None
        cex = verdict.counterexample
        reference = "the correct function" if task.instruction == "fix_bug" else "the original function"
        return (
            f"The verifier found an input on which your function differs from {reference}: "
            f"`{cex['call']}` returns `{cex['expected']!r}` in {reference} and `{cex['got']!r}` in yours "
            f"(both run in CPython). Send a corrected version."
        )
    if v == check.OUT_OF_FRAGMENT:
        return (
            f"The verifier could not decide your function, which leaves the decidable subset: {verdict.reason}. "
            f"Send a version inside the subset."
        )
    if v == check.UNSUPPORTED:
        return f"The verifier could not decide your function: {verdict.reason}. Send a version inside the subset."
    return (
        f"I could not check your answer: {verdict.reason}. Answer with exactly one ```python code block "
        f"that defines `{task.case.name}` with the same signature."
    )


# --- Code of a reply --------------------------------------------------------------------------

_THINK = re.compile(r"<think>.*?</think>", re.DOTALL)
_FENCE = re.compile(r"```[ \t]*([A-Za-z0-9_+-]*)[ \t]*\n(.*?)```", re.DOTALL)


def extract_code(reply: str, name: str) -> str:
    """The code of a reply: the last fenced block that defines `name`, else the last Python block."""
    text = _THINK.sub("", reply)
    blocks = [(lang.lower(), body) for lang, body in _FENCE.findall(text)]
    python = [body for lang, body in blocks if lang in ("", "python", "py", "python3")]
    defining = [body for body in python if re.search(rf"^\s*def\s+{re.escape(name)}\s*\(", body, re.MULTILINE)]
    if defining:
        return defining[-1]
    if python:
        return python[-1]
    if re.search(rf"^def\s+{re.escape(name)}\s*\(", text, re.MULTILINE):
        return text
    raise check.RewriteError("the answer has no ```python code block")


def check_reply(task: Task, reply: str, workdir: Path, timeout_s: float | None) -> tuple[str | None, check.Verdict]:
    """The extracted code and its verdict."""
    try:
        code = extract_code(reply, task.case.name)
    except check.RewriteError as exc:
        return None, check.Verdict(check.PARSE_FAILURE, str(exc))
    try:
        definitions = check.rewrite_definitions(task.case, code)
        forbids = tasks.FORBIDS.get(task.instruction)
        if forbids is not None:
            where = check.forbidden_use(task.case.name, [*task.case.helpers, *definitions], forbids)
            if where is not None:
                return code, check.Verdict(check.CONSTRAINT, where)
    except check.RewriteError as exc:
        return code, check.Verdict(check.PARSE_FAILURE, str(exc))
    if task.instruction == "evolve":
        assert task.oracle is not None
        return code, check.check_evolution(task.case, definitions, task.oracle["intent"], workdir, timeout_s)
    return code, check.check(task.case, definitions, workdir, timeout_s)


# --- The loop ---------------------------------------------------------------------------------


def _now() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


class Log:
    """The JSONL log of a run, one object per line, flushed after each one."""

    def __init__(self, handle: TextIO) -> None:
        self.handle = handle

    def write(self, record: dict[str, Any]) -> None:
        self.handle.write(json.dumps(record, ensure_ascii=False, default=repr) + "\n")
        self.handle.flush()


def run_task(task: Task, agent: Agent, log: Log, workdir: Path, max_rounds: int = DEFAULT_MAX_ROUNDS,
             checker_timeout_s: float | None = 60.0) -> dict[str, Any]:  # fmt: skip
    """Run one task; returns its summary, which is also logged."""
    log.write({
        "type": "task", "task_id": task.task_id, "instruction": task.instruction, "function": task.case.name,
        "case_id": task.case.case_id, "origin": task.case.origin, "contract": task.case.source,
        "helpers": list(task.case.helpers), "shown": task.shown, "seeded": task.seeded, "oracle": task.oracle,
        "time": _now(),
    })  # fmt: skip
    messages = [{"role": "system", "content": system_prompt(task)}, {"role": "user", "content": task_prompt(task)}]
    verdicts: list[str] = []
    end = "max_rounds"
    for round_no in range(1, max_rounds + 1):
        prompt = messages[-1]["content"]
        record: dict[str, Any] = {"type": "round", "task_id": task.task_id, "round": round_no, "prompt": prompt,
                                  "time": _now()}  # fmt: skip
        try:
            reply = agent.complete(messages)
        except AgentError as exc:
            record.update(verdict="agent_error", reason=str(exc), reply=None, code=None)
            log.write(record)
            verdicts.append("agent_error")
            end = "agent_error"
            break
        started = time.perf_counter()
        code, verdict = check_reply(task, reply.text, workdir / f"round-{round_no}", checker_timeout_s)
        check_ms = (time.perf_counter() - started) * 1000.0
        record.update(reply=reply.text, code=code, **verdict.as_json())
        record["timings_ms"] = {"agent": round(reply.elapsed_ms, 1), "check_total": round(check_ms, 1),
                                "checker": round(verdict.checker_ms, 1), "replay": round(verdict.replay_ms, 1)}  # fmt: skip
        record["usage"], record["finish_reason"] = reply.usage, reply.finish_reason
        log.write(record)
        verdicts.append(verdict.verdict)
        if verdict.verdict == check.CERTIFIED:
            end = check.CERTIFIED
            break
        if verdict.verdict == check.CHECKER_BUG:
            end = check.CHECKER_BUG     # the counterexample is not real: nothing true to tell the agent
            break
        messages += [{"role": "assistant", "content": reply.text},
                     {"role": "user", "content": feedback_prompt(task, verdict)}]  # fmt: skip
    summary = {
        "type": "task_end", "task_id": task.task_id, "instruction": task.instruction, "rounds": len(verdicts),
        "verdicts": verdicts, "end": end,
        "certified_round": verdicts.index(check.CERTIFIED) + 1 if check.CERTIFIED in verdicts else None,
        "time": _now(),
    }  # fmt: skip
    log.write(summary)
    return summary


def run(tasks: Iterable[Task], agent: Agent, results_dir: Path, config: dict[str, Any],
        max_rounds: int = DEFAULT_MAX_ROUNDS, checker_timeout_s: float | None = 60.0,
        progress: TextIO | None = None) -> Path:  # fmt: skip
    """Run every task; returns the path of the log."""
    results_dir.mkdir(parents=True, exist_ok=True)
    path = results_dir / LOG_NAME
    with path.open("a", encoding="utf-8") as handle:
        log = Log(handle)
        log.write({"type": "run", "time": _now(), "agent": config, "max_rounds": max_rounds,
                   "checker_timeout_s": checker_timeout_s})  # fmt: skip
        for task in tasks:
            summary = run_task(task, agent, log, results_dir / "work" / _safe(task.task_id), max_rounds,
                               checker_timeout_s)  # fmt: skip
            if progress is not None:
                print(f"{task.task_id}: {' -> '.join(summary['verdicts'])}", file=progress, flush=True)
    return path
