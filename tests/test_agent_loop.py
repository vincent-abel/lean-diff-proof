"""The loop between an agent and the verified Python checker, against a local stub of an OpenAI-compatible endpoint."""

from __future__ import annotations

import contextlib
import io
import json
import os
import tempfile
import threading
import unittest
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any
from unittest import mock

from lean_diff_proof import symbolic
from lean_diff_proof.agent_loop import check, cli, corpus, evolve, loop, report, tasks
from lean_diff_proof.agent_loop.agent import AgentConfig, ChatClient, load_config
from lean_diff_proof.agent_loop.check import FunctionCase

REPO_ROOT = Path(__file__).resolve().parent.parent

CLAMP = FunctionCase(
    "stub:clamp", "clamp", "def clamp(x: int, lo: int) -> int:\n    if x < lo:\n        return lo\n    return min(x, lo + 100)",
)
WINDOW = FunctionCase(
    "stub:window", "window", "def window(x: int) -> int:\n    return align(x) + 15",
    ("def align(m: int) -> int:\n    return m // 15 * 15",),
)

CORRECT = "Here it is.\n```python\ndef clamp(x: int, lo: int) -> int:\n    return max(lo, min(x, lo + 100))\n```\n"
WRONG = "```python\ndef clamp(x: int, lo: int) -> int:\n    return max(lo, min(x, lo + 99))\n```"
GARBAGE = "I am sorry, I cannot help with that."
OUTSIDE = "```python\ndef clamp(x: int, lo: int) -> int:\n    return max(lo, min(x, lo + 100)) + x * x - x * x\n```"

# A case list for the `package.module:name` task source.
CASES = [CLAMP, WINDOW]


def reply_body(text: str) -> dict[str, Any]:
    return {"choices": [{"index": 0, "message": {"role": "assistant", "content": text}, "finish_reason": "stop"}],
            "usage": {"prompt_tokens": 1, "completion_tokens": 1}}  # fmt: skip


class StubServer:
    """An OpenAI-compatible endpoint on an OS-picked local port that answers from a script, in order."""

    def __init__(self, replies: list[str | int]) -> None:
        self.replies = list(replies)
        self.requests: list[dict[str, Any]] = []
        self.headers: list[dict[str, str]] = []
        stub = self

        class Handler(BaseHTTPRequestHandler):
            def do_POST(self) -> None:  # noqa: N802
                length = int(self.headers.get("Content-Length", "0"))
                stub.requests.append({"path": self.path, **json.loads(self.rfile.read(length))})
                stub.headers.append(dict(self.headers))
                reply = stub.replies.pop(0) if stub.replies else 500
                if isinstance(reply, int):
                    self.send_response(reply)
                    self.end_headers()
                    self.wfile.write(b'{"error": "scripted failure"}')
                    return
                data = json.dumps(reply_body(reply)).encode()
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(data)))
                self.end_headers()
                self.wfile.write(data)

            def log_message(self, *args: Any) -> None:
                pass

        self.server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        self.thread = threading.Thread(target=self.server.serve_forever, daemon=True)

    @property
    def base_url(self) -> str:
        return f"http://127.0.0.1:{self.server.server_address[1]}/v1"

    def __enter__(self) -> StubServer:
        self.thread.start()
        return self

    def __exit__(self, *exc: Any) -> None:
        self.server.shutdown()
        self.server.server_close()


class LoopTestCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        patcher = mock.patch.dict(os.environ, {"no_proxy": "127.0.0.1,localhost", "NO_PROXY": "127.0.0.1,localhost"})
        patcher.start()
        self.addCleanup(patcher.stop)

    def run_loop(self, task_list: list[tasks.Task], replies: list[str | int], max_rounds: int = 3,
                 api_key: str | None = None) -> tuple[list[dict[str, Any]], StubServer]:  # fmt: skip
        with StubServer(replies) as stub:
            client = ChatClient(AgentConfig(base_url=stub.base_url, model="stub", api_key=api_key, timeout_s=30))
            path = loop.run(task_list, client, self.dir / "results", {"model": "stub"}, max_rounds)
        self.assertEqual(stub.replies, [], "every scripted reply is used")
        return report.read_log(path), stub

    def rounds(self, records: list[dict[str, Any]]) -> list[dict[str, Any]]:
        return [r for r in records if r["type"] == "round"]

    def task(self, case: FunctionCase, instruction: str = "optimize") -> tasks.Task:
        return tasks.Task(f"{case.case_id}/{instruction}", instruction, case, case.source)


class TestLoop(LoopTestCase):
    def test_correct_rewrite_is_certified_at_round_1(self) -> None:
        records, stub = self.run_loop([self.task(CLAMP)], [CORRECT])
        [r] = self.rounds(records)
        self.assertEqual(r["verdict"], check.CERTIFIED)
        self.assertEqual(r["fragment"], "complete")
        self.assertIn("def clamp", r["code"])
        self.assertEqual(set(r["timings_ms"]), {"agent", "check_total", "checker", "replay"})
        request = stub.requests[0]
        self.assertEqual(request["path"], "/v1/chat/completions")
        self.assertEqual(request["model"], "stub")
        self.assertEqual([m["role"] for m in request["messages"]], ["system", "user"])
        self.assertIn(CLAMP.source, request["messages"][1]["content"])
        self.assertNotIn("Authorization", stub.headers[0])

    def test_wrong_rewrite_gets_a_confirmed_counterexample_then_is_corrected(self) -> None:
        records, stub = self.run_loop([self.task(CLAMP)], [WRONG, CORRECT])
        first, second = self.rounds(records)
        self.assertEqual(first["verdict"], check.COUNTEREXAMPLE)
        cex = first["counterexample"]
        self.assertTrue(cex["confirmed"])
        x, lo = cex["args"]
        self.assertEqual(cex["expected"], max(lo, min(x, lo + 100)))
        self.assertEqual(cex["got"], max(lo, min(x, lo + 99)))
        feedback = stub.requests[1]["messages"][-1]["content"]
        self.assertIn(cex["call"], feedback)
        self.assertIn(f"`{cex['expected']!r}`", feedback)
        self.assertEqual(stub.requests[1]["messages"][-2]["content"], WRONG)
        self.assertEqual(second["verdict"], check.CERTIFIED)
        self.assertEqual(second["prompt"], feedback)
        end = records[-1]
        self.assertEqual((end["type"], end["end"], end["certified_round"]), ("task_end", "certified", 2))

    def test_garbage_reply_is_a_parse_failure(self) -> None:
        records, stub = self.run_loop([self.task(CLAMP)], [GARBAGE, GARBAGE], max_rounds=2)
        verdicts = [r["verdict"] for r in self.rounds(records)]
        self.assertEqual(verdicts, [check.PARSE_FAILURE, check.PARSE_FAILURE])
        self.assertIn("no ```python code block", stub.requests[1]["messages"][-1]["content"])
        self.assertEqual(records[-1]["end"], "max_rounds")

    def test_out_of_fragment_rewrite_is_reported_to_the_agent(self) -> None:
        records, stub = self.run_loop([self.task(CLAMP)], [OUTSIDE, CORRECT])
        first, second = self.rounds(records)
        self.assertEqual(first["verdict"], check.OUT_OF_FRAGMENT)
        self.assertIn("product of two variables", first["reason"])
        self.assertIn("product of two variables", stub.requests[1]["messages"][-1]["content"])
        self.assertEqual(second["verdict"], check.CERTIFIED)

    def test_parse_failures_of_the_code(self) -> None:
        cases = {
            "```python\ndef clamp(x: int, lo: int) -> int\n    return x\n```": "not valid Python",
            "```python\ndef other(x: int) -> int:\n    return x\n```": "does not define `clamp`",
            "```python\ndef clamp(x: int, low: int) -> int:\n    return x\n```": "the signature changed",
        }
        for reply, reason in cases.items():
            _, verdict = loop.check_reply(self.task(CLAMP), reply, self.dir / "w", 30)
            self.assertEqual(verdict.verdict, check.PARSE_FAILURE)
            self.assertIn(reason, verdict.reason)

    def test_outside_the_frontend_subset_is_unsupported(self) -> None:
        reply = "```python\ndef clamp(x: int, lo: int) -> int:\n    while x < lo:\n        x = x + 1\n    return x\n```"
        _, verdict = loop.check_reply(self.task(CLAMP), reply, self.dir / "w", 30)
        self.assertEqual(verdict.verdict, check.UNSUPPORTED)
        self.assertIn("outside the Python subset", verdict.reason)

    def test_extract_code(self) -> None:
        reply = "<think>```python\ndef clamp(): pass\n```</think>Text\n```\nnot it\n```\n```py\ndef clamp(x):\n    return 1\n```"
        self.assertEqual(loop.extract_code(reply, "clamp"), "def clamp(x):\n    return 1\n")
        self.assertEqual(loop.extract_code("def clamp(x):\n    return 1", "clamp"), "def clamp(x):\n    return 1")

    def test_helpers_stay_available_and_may_be_replaced(self) -> None:
        uses_helper = "```python\ndef window(x: int) -> int:\n    return 15 + align(x)\n```"
        inlined = "```python\ndef window(x: int) -> int:\n    return x - x % 15 + 15\n```"
        records, stub = self.run_loop([self.task(WINDOW), self.task(WINDOW, "simplify")], [uses_helper, inlined])
        self.assertEqual([r["verdict"] for r in self.rounds(records)], [check.CERTIFIED, check.CERTIFIED])
        self.assertIn("def align(m: int)", stub.requests[0]["messages"][1]["content"])

    def test_http_error_ends_the_task(self) -> None:
        records, _ = self.run_loop([self.task(CLAMP), self.task(CLAMP, "refactor")], [500, CORRECT])
        self.assertEqual([r["verdict"] for r in self.rounds(records)], ["agent_error", check.CERTIFIED])
        self.assertIn("HTTP 500", self.rounds(records)[0]["reason"])

    def test_api_key_is_sent_and_not_logged(self) -> None:
        records, stub = self.run_loop([self.task(CLAMP)], [CORRECT], api_key="secret-key")
        self.assertEqual(stub.headers[0]["Authorization"], "Bearer secret-key")
        self.assertNotIn("secret-key", json.dumps(records))

    def test_unconfirmed_counterexample_is_a_checker_bug(self) -> None:
        fake = {"status": "counterexample", "obligations": [
            {"endpoint": "clamp", "obligation": "untouched", "result": {"status": "counterexample", "input": [5, 0]}}
        ]}  # fmt: skip
        with mock.patch.object(symbolic, "run_checker", return_value=fake):
            records, _ = self.run_loop([self.task(CLAMP)], [CORRECT])
        [r] = self.rounds(records)
        self.assertEqual(r["verdict"], check.CHECKER_BUG)
        self.assertFalse(r["counterexample"]["confirmed"])
        self.assertIn("both versions return 5", r["reason"])
        self.assertEqual(records[-1]["end"], check.CHECKER_BUG)


class TestSeededBugs(LoopTestCase):
    def test_seeded_bug_is_refuted_and_confirmed(self) -> None:
        seeded = tasks.seed_bug(CLAMP, self.dir / "seed")
        assert seeded is not None
        self.assertTrue(seeded["description"].startswith("off by one"))
        self.assertNotEqual(seeded["source"], CLAMP.source)
        self.assertTrue(seeded["counterexample"]["confirmed"])

    def test_bug_caught_and_fixed(self) -> None:
        [task] = tasks.build_tasks([CLAMP], ["fix_bug"], self.dir / "seed")
        unfixed = f"```python\n{task.shown}\n```"
        records, stub = self.run_loop([task], [unfixed, CORRECT])
        self.assertIn(task.shown, stub.requests[0]["messages"][1]["content"])
        self.assertIn("the correct function", stub.requests[1]["messages"][-1]["content"])
        row = report.summarize(records)["tasks"][0]
        self.assertEqual((row["bug_caught"], row["bug_fixed"], row["certified_round"]), (True, True, 2))

    def test_no_fix_bug_task_without_a_refuted_variant(self) -> None:
        constant = FunctionCase("stub:flag", "flag", "def flag(b: bool) -> bool:\n    return not b")
        self.assertEqual(list(tasks.build_tasks([constant], ["fix_bug", "optimize"], self.dir)),
                         [tasks.Task("stub:flag/optimize", "optimize", constant, constant.source)])  # fmt: skip


class TestReport(LoopTestCase):
    def test_aggregate(self) -> None:
        fix = next(iter(tasks.build_tasks([CLAMP], ["fix_bug"], self.dir / "seed")))
        task_list = [self.task(CLAMP), self.task(CLAMP, "refactor"), self.task(CLAMP, "simplify"), fix]
        replies = [CORRECT, WRONG, CORRECT, GARBAGE, OUTSIDE, WRONG, CORRECT]
        records, _ = self.run_loop(task_list, replies)
        a = report.summarize(records)["aggregate"]
        expected = {
            "tasks": 4, "certified_round_1": 2, "certified_after_feedback": 1, "never_certified": 1,
            "rounds": 7, "checked_rounds": 6, "counterexamples": 2, "counterexamples_confirmed": 2,
            "checker_bugs": 0, "unsupported_rounds": 1, "parse_failures": 1, "agent_errors": 0,
            "seeded_tasks": 1, "seeded_caught": 0, "seeded_fixed": 1,
        }  # fmt: skip
        self.assertEqual({k: a[k] for k in expected}, expected)
        self.assertEqual(a["unsupported_rate"], round(1 / 6, 4))
        self.assertEqual(a["by_instruction"]["simplify"], {"tasks": 1, "round_1": 0, "after_feedback": 0, "never": 1})
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            cli.report_main([str(self.dir / "results")])
        self.assertIn("certified after feedback: 1", out.getvalue())
        self.assertIn("checker unsupported rate: 16.7% (1 of 6 checked rounds)", out.getvalue())


class TestTaskSources(unittest.TestCase):
    def test_fixtures_are_in_the_fragment(self) -> None:
        cases = list(tasks.load_source("fixtures"))
        ids = {c.case_id for c in cases}
        self.assertIn("api_v1:clamp_int", ids)
        self.assertIn("test_python_realistic:compute_bill_cents", ids)
        self.assertEqual(len(ids), len(cases))
        self.assertGreaterEqual(len(cases), 20)

    def test_module_source(self) -> None:
        self.assertEqual(list(tasks.load_source("test_agent_loop:CASES")), CASES)
        with self.assertRaises(ValueError):
            tasks.load_source("nonsense")

    def test_files_source_skips_functions_outside_the_fragment(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "mod.py"
            path.write_text("def api_endpoint(fn):\n    return fn\n\ndef sq(x: int) -> int:\n    return x * x\n\n"
                            "def inc(x: int) -> int:\n    return x + 1\n", encoding="utf-8")  # fmt: skip
            self.assertEqual([c.name for c in tasks.load_source(f"files:{path}")], ["inc"])


class TestConfig(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def write(self, name: str, data: dict[str, Any]) -> Path:
        path = self.root / name
        path.write_text(json.dumps(data), encoding="utf-8")
        return path

    def test_defaults_are_local(self) -> None:
        config = load_config(environ={}, root=self.root)
        self.assertEqual((config.base_url, config.model, config.api_key), ("http://127.0.0.1:8080/v1", "model", None))

    def test_local_file_overrides_the_committed_one(self) -> None:
        self.write("agent_loop.json", {"base_url": "https://example.com:8080/v1", "model": "model"})
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            self.assertEqual(load_config(environ={}, root=self.root).base_url, "https://example.com:8080/v1")
        self.assertIn("mockup values", err.getvalue())
        self.write("agent_loop.local.json", {"base_url": "http://127.0.0.2:9000/v1", "model": "m2", "api_key": "k"})
        config = load_config(environ={}, root=self.root)
        self.assertEqual((config.base_url, config.model, config.api_key), ("http://127.0.0.2:9000/v1", "m2", "k"))
        self.assertEqual(config.public()["api_key"], "set")

    def test_environment_overrides_the_file(self) -> None:
        self.write("agent_loop.local.json", {"base_url": "http://127.0.0.2:9000/v1", "model": "m2"})
        other = self.write("other.json", {"model": "m3"})
        env = {"AGENT_LOOP_MODEL": "m4", "AGENT_LOOP_API_KEY": "k2"}
        config = load_config(environ=env, root=self.root)
        self.assertEqual((config.base_url, config.model, config.api_key), ("http://127.0.0.2:9000/v1", "m4", "k2"))
        self.assertEqual(load_config(environ={"AGENT_LOOP_CONFIG": str(other)}, root=self.root).model, "m3")

    def test_unknown_key_is_an_error(self) -> None:
        path = self.write("agent_loop.local.json", {"base_ur": "x"})
        with self.assertRaises(ValueError):
            load_config(path, environ={})

    def test_committed_config_holds_mockup_values_only(self) -> None:
        data = json.loads((REPO_ROOT / "agent_loop.json").read_text(encoding="utf-8"))
        self.assertEqual((data["base_url"], data["model"]), ("https://example.com:8080/v1", "model"))
        self.assertNotIn("api_key", data)
        self.assertIn("*.local.*", (REPO_ROOT / ".gitignore").read_text(encoding="utf-8").splitlines())


class TestScript(LoopTestCase):
    def test_list_does_not_call_the_agent(self) -> None:
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()), \
                mock.patch.object(ChatClient, "complete", side_effect=AssertionError("the agent was called")):
            cli.run_main(["--list", "--results", str(self.dir / "r"), "--config", str(REPO_ROOT / "agent_loop.json"),
                          "--match", "^api_v1:", "--limit", "3"])  # fmt: skip
        self.assertEqual(out.getvalue().splitlines(),
                         ["api_v1:clamp_int/optimize", "api_v1:clamp_int/refactor", "api_v1:clamp_int/simplify"])

    def test_full_run_against_the_stub(self) -> None:
        with StubServer([CORRECT.replace("clamp", "clamp_int").replace("x: int, lo: int", "x: int, lo: int, hi: int")
                         .replace("lo + 100", "hi")]) as stub:  # fmt: skip
            env = {"AGENT_LOOP_BASE_URL": stub.base_url, "AGENT_LOOP_MODEL": "stub"}
            out = io.StringIO()
            with mock.patch.dict(os.environ, env), contextlib.redirect_stdout(out), \
                    contextlib.redirect_stderr(io.StringIO()):
                cli.run_main(["--results", str(self.dir / "r"), "--config", str(REPO_ROOT / "agent_loop.json"),
                              "--match", "^api_v1:clamp_int/optimize$"])  # fmt: skip
        self.assertIn("certified at round 1: 1", out.getvalue())
        run = report.read_log(self.dir / "r")[0]
        self.assertEqual((run["type"], run["agent"]["model"], run["agent"]["base_url"]), ("run", "stub", stub.base_url))


def code(text: str) -> str:
    return f"```python\n{text}\n```"


class TestEvolve(LoopTestCase):
    def evolve_task(self, case: FunctionCase, slug: str) -> tasks.Task:
        [task] = [t for t in tasks.build_tasks([case], ["evolve"], self.dir / "seed") if t.task_id.endswith(slug)]
        return task

    def test_prompt_does_not_leak_the_oracle(self) -> None:
        cases = {c.case_id: c for c in tasks.load_source("evolve")}
        self.assertGreaterEqual(len(list(tasks.build_tasks(cases.values(), ["evolve"], self.dir))), 25)
        for spec in evolve.specs():
            if spec.case_id not in cases:
                continue
            task = self.evolve_task(cases[spec.case_id], spec.slug)
            prompt = loop.task_prompt(task) + loop.system_prompt(task)
            shown = prompt.replace(task.shown, "")
            for helper in task.case.helpers:
                shown = shown.replace(helper, "")
            self.assertIn(spec.request, prompt)
            for key in ("changed_endpoints", "valid_input", "unchanged_when", "delta_output", "output_range"):
                self.assertNotIn(key, prompt)
            for key in ("unchanged_when", "delta_output"):
                text = str(spec.intent.get(key, ""))
                if any(op in text for op in ("%", "//", " or ", " and ", "min(", "max(")):
                    self.assertNotIn(text, shown, f"{spec.case_id}/{spec.slug}")

    def test_every_spec_is_met_by_its_reference_and_not_by_the_original(self) -> None:
        cases = {c.case_id: c for c in tasks.load_source("evolve")}
        for spec in evolve.specs():
            if spec.case_id.startswith("ta.") and not corpus.corpus_dir().exists():
                continue
            reference, original = evolve.validate(spec, cases[spec.case_id], self.dir / spec.case_id / spec.slug)
            self.assertEqual(reference, check.CERTIFIED, f"{spec.case_id}/{spec.slug}")
            self.assertIn(original, (check.INEFFECTIVE, check.COUNTEREXAMPLE), f"{spec.case_id}/{spec.slug}")

    def test_noop_then_regression_then_correct(self) -> None:
        task = self.evolve_task(evolve.CHECKER_CAP, "cap_20")
        noop = code("def f(x: int) -> int:\n    return min(x, 10)")
        regression = code("def f(x: int) -> int:\n    return x + 1 if x == 3 else min(x, 20)")
        out_of_range = code("def f(x: int) -> int:\n    return min(x, 21)")
        correct = code("def f(x: int) -> int:\n    return min(x, 20)")
        records, stub = self.run_loop([task], [noop, regression, out_of_range, correct], max_rounds=4)
        rounds = self.rounds(records)
        self.assertEqual([r["verdict"] for r in rounds],
                         [check.INEFFECTIVE, check.COUNTEREXAMPLE, check.COUNTEREXAMPLE, check.CERTIFIED])  # fmt: skip
        self.assertIn("does not make the requested change", stub.requests[1]["messages"][-1]["content"])
        cex = rounds[1]["counterexample"]
        self.assertEqual(cex["obligation"], "non_regression")
        self.assertTrue(cex["confirmed"])
        self.assertEqual((cex["args"], cex["expected"], cex["got"]), ([3], 3, 4))
        self.assertIn("must keep its result", stub.requests[2]["messages"][-1]["content"])
        cex = rounds[2]["counterexample"]
        self.assertEqual((cex["obligation"], cex["expected"], cex["got"]), ("range", "a value in [0, 20]", 21))
        self.assertEqual(stub.requests[0]["messages"][0]["content"], loop.EVOLVE_SYSTEM_PROMPT)
        self.assertIn("Request: Raise the cap from 10 to 20", stub.requests[0]["messages"][1]["content"])
        row = report.summarize(records)["tasks"][0]
        self.assertEqual((row["evolve_caught"], row["evolve_fixed"], row["ineffective_rounds"]), (True, True, 1))
        self.assertEqual(records[1]["oracle"]["intent"]["unchanged_when"], "x <= 10")

    def test_wrong_value_in_the_delta(self) -> None:
        case = FunctionCase("api_v1:clamp_int", "clamp_int", "def clamp_int(x: int, lo: int, hi: int) -> int:\n"
                            "    return max(lo, min(x, hi))")  # fmt: skip
        task = self.evolve_task(case, "swap_bounds")
        # Swapping the bounds without the guard on `lo > hi` changes nothing; clamping into [hi, lo] is asked.
        wrong = code("def clamp_int(x: int, lo: int, hi: int) -> int:\n    if lo > hi:\n        return hi\n"
                     "    return max(lo, min(x, hi))")  # fmt: skip
        right = code("def clamp_int(x: int, lo: int, hi: int) -> int:\n"
                     "    return max(min(lo, hi), min(x, max(lo, hi)))")  # fmt: skip
        records, stub = self.run_loop([task], [wrong, right])
        first, second = self.rounds(records)
        cex = first["counterexample"]
        self.assertEqual(cex["obligation"], "exact")
        x, lo, hi = cex["args"]
        self.assertGreater(lo, hi)
        self.assertEqual((cex["expected"], cex["got"]), (max(hi, min(x, lo)), hi))
        self.assertIn(f"must return `{cex['expected']!r}`", stub.requests[1]["messages"][-1]["content"])
        self.assertEqual(second["verdict"], check.CERTIFIED)

    def test_unconfirmed_counterexample_is_a_checker_bug(self) -> None:
        task = self.evolve_task(evolve.CHECKER_CAP, "cap_20")
        results = {k: {"status": "proved"} for k in ("range", "exact", "baseline", "effectiveness")}
        results["non_regression"] = {"status": "counterexample", "input": [3]}
        fake = {"status": "counterexample", "obligations": [
            {"endpoint": "f", "obligation": k, "result": r} for k, r in results.items()]}  # fmt: skip
        with mock.patch.object(symbolic, "run_checker", return_value=fake):
            records, _ = self.run_loop([task], [code("def f(x: int) -> int:\n    return min(x, 20)")])
        [r] = self.rounds(records)
        self.assertEqual(r["verdict"], check.CHECKER_BUG)
        self.assertFalse(r["counterexample"]["confirmed"])
        self.assertEqual(records[-1]["end"], check.CHECKER_BUG)


COUNT_BELOW = next(c for c in corpus.LoopSource() if c.name == "count_below")


class TestConstraints(LoopTestCase):
    def test_branchfree_rejects_a_branch_then_certifies(self) -> None:
        task = self.task(CLAMP, "branchfree")
        self.assertIn("without branching", loop.task_prompt(task))
        branchy = code("def clamp(x: int, lo: int) -> int:\n    return lo if x < lo else min(x, lo + 100)")
        via_helper = code("def pick(x: int, lo: int) -> int:\n    if x < lo:\n        return lo\n    return x\n\n"
                          "def clamp(x: int, lo: int) -> int:\n    return min(pick(x, lo), lo + 100)")  # fmt: skip
        records, stub = self.run_loop([task], [branchy, via_helper, CORRECT])
        rounds = self.rounds(records)
        self.assertEqual([r["verdict"] for r in rounds], [check.CONSTRAINT, check.CONSTRAINT, check.CERTIFIED])
        self.assertIn("`pick` uses an `if` statement", rounds[1]["reason"])
        self.assertIn("does not follow the instruction", stub.requests[1]["messages"][-1]["content"])
        self.assertEqual(report.summarize(records)["aggregate"]["constraint_rounds"], 2)

    def test_closedform_rejects_the_loop_and_finds_the_negative_input(self) -> None:
        task = self.task(COUNT_BELOW, "closedform")
        self.assertIn("for i in range(8)", task.shown)
        records, stub = self.run_loop([task], [code(COUNT_BELOW.source),
                                               code("def count_below(x: int) -> int:\n    return min(x, 8)"),
                                               code("def count_below(x: int) -> int:\n    return max(0, min(x, 8))")])  # fmt: skip
        rounds = self.rounds(records)
        self.assertEqual([r["verdict"] for r in rounds], [check.CONSTRAINT, check.COUNTEREXAMPLE, check.CERTIFIED])
        self.assertLess(rounds[1]["counterexample"]["args"][0], 0)

    def test_wide_states_the_hint_and_checks_equivalence(self) -> None:
        task = self.task(WINDOW, "wide")
        self.assertIn("negative numbers", loop.task_prompt(task))
        records, _ = self.run_loop([task], [code("def window(x: int) -> int:\n    return x - x % 15 + 15")])
        self.assertEqual(self.rounds(records)[0]["verdict"], check.CERTIFIED)

    def test_which_instructions_apply(self) -> None:
        flag = FunctionCase("stub:flag", "flag", "def flag(b: bool) -> bool:\n    return not b")
        self.assertEqual([tasks.applies(i, flag) for i in ("branchfree", "closedform", "wide", "optimize")],
                         [False, False, False, True])  # fmt: skip
        self.assertEqual([tasks.applies(i, CLAMP) for i in ("branchfree", "closedform", "wide")], [True, False, True])
        self.assertEqual([tasks.applies(i, COUNT_BELOW) for i in ("branchfree", "closedform")], [True, True])
        self.assertEqual([t.task_id for t in tasks.build_tasks([flag], ["branchfree", "wide", "evolve"], self.dir)], [])


class TestCorpusSources(unittest.TestCase):
    def test_corpus(self) -> None:
        cases = {c.case_id: c for c in tasks.load_source("corpus")}
        stdlib = [k for k in cases if k.startswith("stdlib.")]
        self.assertEqual(len(stdlib), 20)
        self.assertIn("y1 -= 1", cases["stdlib.calendar:leapdays"].source)     # as written, not desugared
        self.assertIn("year: int", cases["stdlib.calendar:isleap"].source)
        ta = [k for k in cases if k.startswith("ta.")]
        if corpus.corpus_dir().exists():
            self.assertEqual(len(ta), 15)    # the 18 in F, less one_pence (no parameter), nand_gate, score_function
            self.assertIn("ta.matrix.max_area_of_island:is_safe", ta)
        else:
            self.assertEqual(ta, [])

    def test_loops_and_joined_sources(self) -> None:
        loops = list(tasks.load_source("loops"))
        self.assertEqual(len(loops), 12)
        self.assertTrue(all("for i in range(" in c.source for c in loops))
        joined = [c.case_id for c in tasks.load_source("loops+loops+test_agent_loop:CASES")]
        self.assertEqual(joined, [c.case_id for c in loops] + ["stub:clamp", "stub:window"])

    def test_list_evolve_tasks(self) -> None:
        out = io.StringIO()
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(out), \
                contextlib.redirect_stderr(io.StringIO()):
            cli.run_main(["--list", "--results", tmp, "--config", str(REPO_ROOT / "agent_loop.json"),
                          "--source", "evolve", "--instructions", "evolve"])  # fmt: skip
        ids = out.getvalue().splitlines()
        self.assertGreaterEqual(len(ids), 25)
        self.assertIn("api_v1:compute_quota/evolve:widen_paid_tier", ids)


if __name__ == "__main__":
    unittest.main()
