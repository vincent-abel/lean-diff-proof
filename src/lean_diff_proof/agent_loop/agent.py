"""
The agent: an OpenAI-compatible chat endpoint (`POST {base_url}/chat/completions`), called with urllib.

Configuration, first match wins for each key:

1. the environment: `AGENT_LOOP_BASE_URL`, `AGENT_LOOP_MODEL`, `AGENT_LOOP_API_KEY`;
2. the file given with `--config`, or by `AGENT_LOOP_CONFIG`; else the gitignored `agent_loop.local.json`
   of the repository; else the committed `agent_loop.json`, which holds mockup values only (a notice
   says so when it is used);
3. the defaults below, a server on the local machine.

The key is never written to the results.
"""

from __future__ import annotations

import json
import os
import sys
import time
import urllib.error
import urllib.request
from collections.abc import Mapping
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[3]
COMMITTED_CONFIG = "agent_loop.json"
LOCAL_CONFIG = "agent_loop.local.json"

DEFAULT_BASE_URL = "http://127.0.0.1:8080/v1"
DEFAULT_MODEL = "model"

_KEYS = {"base_url", "model", "api_key", "temperature", "max_tokens", "timeout_s",
         "reasoning_effort"}


@dataclass
class AgentConfig:
    base_url: str = DEFAULT_BASE_URL
    model: str = DEFAULT_MODEL
    api_key: str | None = field(default=None, repr=False)
    temperature: float | None = 0.2
    max_tokens: int | None = None
    timeout_s: float = 600.0
    reasoning_effort: str | None = None
    source: str = "defaults"

    def public(self) -> dict[str, Any]:
        """The configuration as the results record it, without the key."""
        return {
            "base_url": self.base_url, "model": self.model, "temperature": self.temperature,
            "max_tokens": self.max_tokens, "timeout_s": self.timeout_s, "reasoning_effort": self.reasoning_effort, "source": self.source,
            "api_key": "set" if self.api_key else None,
        }  # fmt: skip


def load_config(path: Path | None = None, environ: Mapping[str, str] | None = None,
                root: Path = REPO_ROOT) -> AgentConfig:  # fmt: skip
    env = os.environ if environ is None else environ
    if path is None and env.get("AGENT_LOOP_CONFIG"):
        path = Path(env["AGENT_LOOP_CONFIG"])
    if path is None:
        local, committed = root / LOCAL_CONFIG, root / COMMITTED_CONFIG
        if local.exists():
            path = local
        elif committed.exists():
            path = committed
            print(f"agent_loop: {LOCAL_CONFIG} not found, using the mockup values of {COMMITTED_CONFIG}; "
                  f"copy it to {LOCAL_CONFIG} and set the real values", file=sys.stderr)  # fmt: skip
    config = AgentConfig()
    if path is not None:
        data = json.loads(path.read_text(encoding="utf-8"))
        unknown = set(data) - _KEYS - {k for k in data if k.startswith("_")}
        if unknown:
            raise ValueError(f"unknown keys in {path.name}: {', '.join(sorted(unknown))}")
        for key in _KEYS & set(data):
            setattr(config, key, data[key])
        config.source = path.name
    for key, var in (("base_url", "AGENT_LOOP_BASE_URL"), ("model", "AGENT_LOOP_MODEL"), ("api_key", "AGENT_LOOP_API_KEY"),
                     ("reasoning_effort", "AGENT_LOOP_REASONING_EFFORT")):
        if env.get(var):
            setattr(config, key, env[var])
            config.source += f" + {var}"
    return config


class AgentError(RuntimeError):
    """The endpoint did not give an answer: a network error, an HTTP error or a malformed body."""


@dataclass
class Reply:
    text: str
    elapsed_ms: float
    usage: dict[str, Any] | None
    finish_reason: str | None


class ChatClient:
    """One chat completion per call, the whole conversation sent each time."""

    def __init__(self, config: AgentConfig) -> None:
        self.config = config

    def complete(self, messages: list[dict[str, str]]) -> Reply:
        body: dict[str, Any] = {"model": self.config.model, "messages": messages}
        if self.config.temperature is not None:
            body["temperature"] = self.config.temperature
        if self.config.max_tokens is not None:
            body["max_tokens"] = self.config.max_tokens
        if self.config.reasoning_effort:
            body["reasoning_effort"] = self.config.reasoning_effort
        headers = {"Content-Type": "application/json"}
        if self.config.api_key:
            headers["Authorization"] = f"Bearer {self.config.api_key}"
        request = urllib.request.Request(
            self.config.base_url.rstrip("/") + "/chat/completions",
            data=json.dumps(body).encode("utf-8"), headers=headers, method="POST",
        )  # fmt: skip
        started = time.perf_counter()
        try:
            with urllib.request.urlopen(request, timeout=self.config.timeout_s) as response:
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
            choice = data["choices"][0]
            text = choice["message"].get("content") or ""
        except (ValueError, KeyError, IndexError, TypeError, AttributeError):
            raise AgentError(f"malformed answer of the endpoint: {raw[:500]}") from None
        return Reply(str(text), elapsed_ms, data.get("usage"), choice.get("finish_reason"))
