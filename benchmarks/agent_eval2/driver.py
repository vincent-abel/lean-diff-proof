"""The driver: one local model behind an Anthropic-compatible endpoint, one workspace at a time.

The model is reached at `POST {base_url}/v1/messages`, as the Claude API does it. Configuration,
first match wins for each key:

1. the environment: `ANTHROPIC_BASE_URL`, `ANTHROPIC_MODEL`, `ANTHROPIC_API_KEY`;
2. the file given with `--config`, or by `AGENT_EVAL2_CONFIG`; else the gitignored
   `models.local.json` of this directory; else the committed `models.json`, which holds mockup
   values only (a notice says so when it is used);
3. the defaults below, a server on the local machine.

The key is never written to the results.

The loop is the text protocol of the ticket: every answer of the model is read for `sh` blocks,
which the driver runs in the workspace and answers with their output, and for a `final` block, which
holds the whole content of `v2` and ends the run. A native tool call the model emits anyway (the
request offers no tool) is read as the block it stands for, see `tool_call_block`. Every arm gets the same budget: `MAX_TURNS`
answers and `WALL_S` seconds. Each run writes one JSONL log in the runs directory of the evaluation:
the ticket, the arm, the seed, the model, the rounds with their tokens and times, the hash of the
final `v2`, and the score when the scorer can run.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import time
import urllib.error
import urllib.request
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Mapping

from agent_eval2 import tickets as tickets_mod

HERE = Path(__file__).resolve().parent
COMMITTED_CONFIG = HERE / "models.json"
LOCAL_CONFIG = HERE / "models.local.json"

DEFAULT_BASE_URL = "http://127.0.0.1:8080"
DEFAULT_MODEL = "model"
KEYS = {"base_url", "model", "api_key", "max_tokens", "timeout_s", "temperature"}

MAX_TURNS = 20
WALL_S = 1200.0
COMMAND_TIMEOUT_S = 120.0
OUTPUT_LIMIT = 4000

LOG_NAME = "log.jsonl"


class ModelConfig(dict):
    """The configuration of the endpoint, as the results record it, without the key."""

    def public(self) -> dict[str, Any]:
        return {k: v for k, v in self.items() if k != "api_key"} | {
            "api_key": "set" if self.get("api_key") else None,
        }


def load_models_config(path: Path | None = None, environ: Mapping[str, str] | None = None,
                       say: Any = None) -> ModelConfig:
    env = os.environ if environ is None else environ
    if path is None and env.get("AGENT_EVAL2_CONFIG"):
        path = Path(env["AGENT_EVAL2_CONFIG"])
    if path is None:
        if LOCAL_CONFIG.exists():
            path = LOCAL_CONFIG
        elif COMMITTED_CONFIG.exists():
            path = COMMITTED_CONFIG
            if say:
                say(f"agent_eval2: {LOCAL_CONFIG.name} not found, using the mockup values of "
                    f"{COMMITTED_CONFIG.name}; copy it to {LOCAL_CONFIG.name} and set the real values")
    config = ModelConfig(base_url=DEFAULT_BASE_URL, model=DEFAULT_MODEL, api_key=None,
                         max_tokens=8000, timeout_s=600.0, temperature=None, source="defaults")
    if path is not None:
        data = json.loads(path.read_text(encoding="utf-8"))
        unknown = set(data) - KEYS - {k for k in data if k.startswith("_")}
        if unknown:
            raise ValueError(f"unknown keys in {path.name}: {', '.join(sorted(unknown))}")
        config.update({k: v for k, v in data.items() if k in KEYS})
        config["source"] = path.name
    for key, var in (("base_url", "ANTHROPIC_BASE_URL"), ("model", "ANTHROPIC_MODEL"),
                     ("api_key", "ANTHROPIC_API_KEY")):
        if env.get(var):
            config[key] = env[var]
            config["source"] += f" + {var}"
    return config


class AgentError(RuntimeError):
    """The endpoint did not give an answer: a network error, an HTTP error or a malformed body."""


def complete(config: ModelConfig, system: str, messages: list[dict[str, Any]]) -> dict[str, Any]:
    """One answer of the model: its text, its usage, its stop reason and the milliseconds it took."""
    body: dict[str, Any] = {"model": config["model"], "max_tokens": config["max_tokens"],
                            "system": system, "messages": messages}
    if config.get("temperature") is not None:
        body["temperature"] = config["temperature"]
    headers = {"content-type": "application/json", "anthropic-version": "2023-06-01"}
    if config.get("api_key"):
        headers["x-api-key"] = config["api_key"]
    request = urllib.request.Request(config["base_url"].rstrip("/") + "/v1/messages",
                                     data=json.dumps(body).encode("utf-8"), headers=headers, method="POST")
    started = time.perf_counter()
    try:
        with urllib.request.urlopen(request, timeout=config["timeout_s"]) as response:
            raw = response.read().decode("utf-8")
    except urllib.error.HTTPError as exc:
        with exc:
            detail = exc.read().decode("utf-8", "replace")[:500]
        raise AgentError(f"HTTP {exc.code} from the endpoint: {detail}") from None
    except (urllib.error.URLError, TimeoutError, OSError) as exc:
        raise AgentError(f"no answer from the endpoint: {exc}") from None
    elapsed_ms = (time.perf_counter() - started) * 1000.0
    try:
        data = json.loads(raw)
        text = "".join(block.get("text", "") for block in data["content"] if block.get("type") == "text")
        calls = [{"name": block.get("name"), "input": block.get("input")}
                 for block in data["content"] if block.get("type") == "tool_use"]
    except (ValueError, KeyError, TypeError, AttributeError):
        raise AgentError(f"malformed answer of the endpoint: {raw[:500]}") from None
    return {"text": text, "tool_calls": calls, "usage": data.get("usage"), "stop_reason": data.get("stop_reason"),
            "elapsed_ms": round(elapsed_ms, 1)}


_FENCE = re.compile(r"```([A-Za-z0-9_]*)[ \t]*\n(.*?)```", re.DOTALL)


def blocks(reply: str) -> tuple[list[str], str | None]:
    """The `sh` blocks of an answer, and its `final` block when it has one."""
    commands = [body for lang, body in _FENCE.findall(reply) if lang == "sh"]
    finals = [body for lang, body in _FENCE.findall(reply) if lang == "final"]
    return commands, finals[-1] if finals else None


# The keys under which a tool call of the model holds a shell command, and a file to write
_COMMAND_KEYS = ("command", "cmd", "commands", "script", "bash", "shell", "code")
_PATH_KEYS = ("path", "file_path", "file", "filename")
_CONTENT_KEYS = ("content", "file_text", "text", "contents")
_HEREDOC = "LDP_AGENT_EVAL2_EOF"


def tool_call_block(call: dict[str, Any]) -> str | None:
    """A native tool call of the model as the block of the text protocol that does the same: a `sh`
    block for a command, a `sh` block writing the file for a file write, a `final` block for a final
    answer that names no file. None when the call does neither.

    The request offers the model no tool; some models emit tool calls anyway. Mapping them keeps the
    budget the same for every arm: the call runs as if the model had written the block."""
    name = str(call.get("name") or "").lower()
    args = call.get("input")
    if isinstance(args, str):
        args = {"command": args}
    if not isinstance(args, dict):
        return None
    for key in _COMMAND_KEYS:
        value = args.get(key)
        if isinstance(value, list) and all(isinstance(v, str) for v in value):
            value = "\n".join(value)
        if isinstance(value, str) and value.strip():
            return f"```sh\n{value.rstrip()}\n```"
    content = next((args[k] for k in _CONTENT_KEYS if isinstance(args.get(k), str)), None)
    path = next((args[k] for k in _PATH_KEYS if isinstance(args.get(k), str)), None)
    if content is not None and path:
        if _HEREDOC in content:
            return None
        body = content if content.endswith("\n") else content + "\n"
        return f"```sh\ncat > '{path}' <<'{_HEREDOC}'\n{body}{_HEREDOC}\n```"
    if content is not None and ("final" in name or "submit" in name or "answer" in name):
        return f"```final\n{content if content.endswith(chr(10)) else content + chr(10)}```"
    return None


def answer_text(answer: dict[str, Any]) -> str:
    """The text of an answer with its tool calls as blocks of the protocol, and an unknown call as a note."""
    parts = [answer.get("text") or ""]
    for call in answer.get("tool_calls") or ():
        block = tool_call_block(call)
        parts.append(block if block is not None else
                     f"(a call of the unknown tool `{call.get('name')}`, not run: use `sh` blocks)")
    return "\n".join(part for part in parts if part)


def looks_like_v2(ticket: tickets_mod.Ticket, text: str) -> bool:
    """Whether a `final` block can be the whole file: a filter table for a firewall ticket, a block of
    directives for an Nginx one. Models sometimes put a summary of their edit there instead."""
    if ticket.domain == "firewall":
        return "*filter" in text and "COMMIT" in text
    return "{" in text and "}" in text


def run_command(workspace: Path, command: str) -> str:
    """One command in the workspace, its output truncated."""
    try:
        done = subprocess.run(["bash", "-c", command], cwd=workspace, capture_output=True, text=True,
                              timeout=COMMAND_TIMEOUT_S)
    except subprocess.TimeoutExpired:
        return f"(the command ran more than {COMMAND_TIMEOUT_S:.0f} s and was stopped)"
    except OSError as exc:
        return f"(the command could not run: {exc})"
    out = (done.stdout + (("\n" + done.stderr) if done.stderr else "")) or "(no output)"
    if len(out) > OUTPUT_LIMIT:
        out = out[:OUTPUT_LIMIT] + f"\n(... {len(out) - OUTPUT_LIMIT} more characters)"
    return f"(exit {done.returncode})\n{out}"


def _now() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def v2_path(ticket: tickets_mod.Ticket, workspace: Path) -> Path:
    """The file the experiment scores in a workspace."""
    if ticket.domain == "firewall":
        return workspace / "v2.iptables"
    return workspace / "v2" / (ticket.source.get("main") or "nginx.conf")


def run_workspace(ticket: tickets_mod.Ticket, workspace: Path, config: ModelConfig, log_path: Path,
                  arm: str, seed: int, max_turns: int = MAX_TURNS, wall_s: float = WALL_S,
                  say: Any = None) -> dict[str, Any]:
    """One run of the model on one workspace; returns its summary, which is also logged."""
    task = (workspace / "TASK.md").read_text(encoding="utf-8")
    system = (
        "You are an operations engineer changing a real firewall or nginx configuration. Follow the "
        "ticket exactly: make the change it asks for, and keep every other behaviour of the "
        "configuration. Work inside the current directory, answer with the protocol of the ticket, "
        "and finish with the `final` block."
    )
    messages: list[dict[str, Any]] = [{"role": "user", "content": task}]
    with log_path.open("a", encoding="utf-8") as stream:
        def write(record: dict[str, Any]) -> None:
            stream.write(json.dumps(record, ensure_ascii=False, default=repr) + "\n")
            stream.flush()

        write({"type": "run", "ticket_id": ticket.ticket_id, "arm": arm, "seed": seed,
               "model": config.public(), "max_turns": max_turns, "wall_s": wall_s, "time": _now()})
        started = time.perf_counter()
        rounds = 0
        end = "max_turns"
        final: str | None = None
        for turn in range(1, max_turns + 1):
            if time.perf_counter() - started > wall_s:
                end = "wall_time"
                break
            try:
                answer = complete(config, system, messages)
            except AgentError as exc:
                write({"type": "round", "turn": turn, "error": str(exc), "time": _now()})
                end = "agent_error"
                break
            rounds = turn
            usage = answer["usage"] or {}
            # Native tool calls become the blocks they stand for: the transcript stays in the protocol
            reply = answer_text(answer)
            write({"type": "round", "turn": turn, "reply": answer["text"], "usage": usage,
                   "tool_calls": answer.get("tool_calls") or [],
                   "stop_reason": answer["stop_reason"], "elapsed_ms": answer["elapsed_ms"],
                   "time": _now()})
            messages.append({"role": "assistant", "content": reply or "(empty answer)"})
            commands, final_text = blocks(reply)
            if final_text is not None:
                final = final_text
                end = "final"
                break
            if not commands:
                messages.append({"role": "user", "content":
                                 "Send your next answer with at least one `sh` block (a command to run), "
                                 "or the `final` block with the whole content of v2."})
                continue
            outputs = []
            for command in commands:
                output = run_command(workspace, command)
                outputs.append(f"$ {command}\n{output}")
                if time.perf_counter() - started > wall_s:
                    break
            left = max_turns - turn
            if left <= 3:
                outputs.append(f"(you have {left} answer(s) left: make the edit that matters most, "
                               "then send the `final` block)")
            messages.append({"role": "user", "content": "\n".join(outputs)})
        v2 = v2_path(ticket, workspace)
        if final is not None and not looks_like_v2(ticket, final):
            # A summary of the edit in place of the file: the file the commands edited is what counts
            write({"type": "final_ignored", "reason": "the final block is not a configuration",
                   "start": final[:200], "time": _now()})
            end = "final_ignored"
        elif final is not None:
            v2.write_text(final, encoding="utf-8")
        summary = {
            "type": "run_end", "ticket_id": ticket.ticket_id, "arm": arm, "seed": seed,
            "rounds": rounds, "end": end, "wall_s": round(time.perf_counter() - started, 1),
            "final_v2_sha256": _hash(v2) if v2.exists() else None, "time": _now(),
        }
        write(summary)
        if say:
            say(f"{ticket.ticket_id} [{arm}/{seed}]: {end} after {rounds} round(s)")
    return summary


def _hash(path: Path) -> str:
    import hashlib

    return hashlib.sha256(path.read_bytes()).hexdigest()