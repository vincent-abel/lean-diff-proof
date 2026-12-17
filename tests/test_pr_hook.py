"""Tests of the pull-request hook, run as a subprocess in temporary git repositories."""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parent.parent
HOOK = ROOT / "scripts" / "pr_verify_hook.py"
PYTHON_EX = ROOT / "examples" / "python_api"
NGINX_EX = ROOT / "examples" / "nginx"

MANIFEST = "- domain: python_api\n  path: app/api.py\n  intent: app/intent.yaml\n"
NGINX_MANIFEST = "- domain: nginx\n  path: nginx.conf\n  intent: intent.yaml\n"
FIREWALL_MANIFEST = "- domain: firewall\n  path: rules\n  intent: intent.yaml\n"


class HookTestCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name).resolve()
        self.repo = self.dir / "repo"
        self.repo.mkdir()
        # Without GIT_* variables of a calling git hook, which could designate the real repository.
        self.env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_") and k != "DIFFPROVE_BASE"}
        self.env |= {
            "PYTHONPATH": str(ROOT / "src"),
            "PYTHONIOENCODING": "utf-8",
            "GIT_AUTHOR_NAME": "Test User",
            "GIT_AUTHOR_EMAIL": "test@example.com",
            "GIT_COMMITTER_NAME": "Test User",
            "GIT_COMMITTER_EMAIL": "test@example.com",
            "GIT_CONFIG_GLOBAL": os.devnull,
            "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_CEILING_DIRECTORIES": str(self.dir),
        }

    def git(self, *args: str) -> str:
        proc = subprocess.run(["git", *args], cwd=self.repo, env=self.env, capture_output=True, encoding="utf-8")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        return proc.stdout

    def commit(self, files: dict[str, str | Path | None]) -> str:
        """Write files (`None` deletes one), commit them and return the commit."""
        if not (self.repo / ".git").exists():
            self.git("init", "--quiet")
        for name, content in files.items():
            path = self.repo / name
            if content is None:
                path.unlink()
                continue
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content.read_text(encoding="utf-8") if isinstance(content, Path) else content,
                            encoding="utf-8")
        self.git("add", "--all")
        self.git("commit", "--quiet", "--message", "Change")
        return self.git("rev-parse", "HEAD").strip()

    def commit_python_base(self) -> str:
        return self.commit({
            ".diffprove.yml": MANIFEST,
            "app/api.py": PYTHON_EX / "api_v1.py",
            "app/intent.yaml": PYTHON_EX / "intent.yaml",
        })

    def run_hook(self, *args: str, code: int, **env: str) -> subprocess.CompletedProcess[str]:
        proc = subprocess.run(
            [sys.executable, str(HOOK), *args],
            cwd=self.repo,
            env={**self.env, **env},
            capture_output=True,
            encoding="utf-8",
        )
        self.assertEqual(proc.returncode, code, proc.stdout + proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)
        return proc


class TestVerdicts(HookTestCase):
    def test_valid_evolution(self) -> None:
        base = self.commit_python_base()
        self.commit({"app/api.py": PYTHON_EX / "api_v2_good.py"})
        report = self.dir / "report.md"
        out = self.run_hook("--base", base, "--report", str(report), code=0).stdout
        self.assertIn("Verdict: PROVED", out)
        self.assertIn("PROVED | Stage 1a", out)
        self.assertIn("PROVED | Stage 1b", out)
        self.assertIn("PROVED | Stage 2", out)
        self.assertNotIn("FAILED", out)
        self.assertIn("Engine: compiled (decided by the verified checker, compiled; relies on", out)
        self.assertNotIn("Axioms used", out)
        self.assertTrue(out.endswith("Summary: accepted (1 proved, 0 rejected, 0 skipped)\n"), out)
        markdown = report.read_text(encoding="utf-8")
        self.assertIn("## python_api: `app/api.py`", markdown)
        self.assertIn("Verdict: **PROVED**", markdown)
        self.assertEqual(self.git("status", "--porcelain"), "")
        out = self.run_hook("--base", base, "--engine", "kernel", code=0).stdout
        self.assertIn("Engine: kernel (decided by generated proofs, checked by the Lean kernel; relies on the Lean", out)
        self.assertRegex(out, r"Axioms used: (none|[a-zA-Z.]+)")
        err = self.run_hook("--base", base, "--engine", "proof", code=0).stderr
        self.assertIn("--engine proof is deprecated: it now means --engine auto", err)

    def test_regression(self) -> None:
        base = self.commit_python_base()
        self.commit({"app/api.py": PYTHON_EX / "api_v2_regression.py"})
        out = self.run_hook("--base", base, "--format", "markdown", code=1).stdout
        self.assertIn("Verdict: **REJECTED**", out)
        self.assertIn("FAILED | Stage 2", out)
        self.assertIn("Counterexample: `compute_rate_limit(tier=1) -> V1=1000, V2=500`", out)
        self.assertIn("PROVED | Stage 1a", out)
        self.assertIn("1 rejected", out)

    def test_intent_without_change(self) -> None:
        base = self.commit_python_base()
        intent = (PYTHON_EX / "intent.yaml").read_text(encoding="utf-8").replace("16000000000", "8000000000")
        self.commit({"app/intent.yaml": intent})
        out = self.run_hook("--base", base, code=1).stdout
        self.assertIn("intent without change", out)

    def test_noop_change_with_intent_change(self) -> None:
        base = self.commit_python_base()
        intent = (PYTHON_EX / "intent.yaml").read_text(encoding="utf-8") + "# approved\n"
        self.commit({"app/api.py": PYTHON_EX / "api_v2_noop.py", "app/intent.yaml": intent})
        out = self.run_hook("--base", base, code=1).stdout
        self.assertIn("FAILED | Stage 1b", out)

    def test_unchanged_file_is_skipped(self) -> None:
        base = self.commit_python_base()
        self.commit({"app/other.py": "x = 1\n"})
        out = self.run_hook("--base", base, code=0).stdout
        self.assertIn("Verdict: SKIPPED", out)
        self.assertIn("nothing to verify (0 proved, 0 rejected, 1 skipped)", out)

    def test_missing_intent(self) -> None:
        base = self.commit_python_base()
        self.commit({"app/api.py": PYTHON_EX / "api_v2_good.py", "app/intent.yaml": None})
        out = self.run_hook("--base", base, code=1).stdout
        self.assertIn("intent file not found: app/intent.yaml", out)

    def test_unsupported_construct(self) -> None:
        base = self.commit_python_base()
        self.commit({"app/api.py": "def f(x: int) -> int:\n    while True:\n        pass\n"})
        out = self.run_hook("--base", base, code=1).stdout
        self.assertIn("Unsupported statement: While", out)

    def test_malformed_inputs_are_rejected(self) -> None:
        base = self.commit_python_base()
        good = PYTHON_EX / "api_v2_good.py"
        cases: list[tuple[str | Path, str | Path, str]] = [
            ("def f(:\n", PYTHON_EX / "intent.yaml", "api.py"),
            (good, "changed_endpoints: [\n", "while parsing"),
            (good, "", ""),
            (good, "changed_endpoints:\n  compute_quota:\n    unchanged_when: 'tier == 0'\n", "'output_range'"),
            ("X = 1\n", "changed_endpoints: {}\n", ""),
        ]
        for source, intent, message in cases:
            with self.subTest(message=message):
                self.commit({"app/api.py": source, "app/intent.yaml": intent})
                out = self.run_hook("--base", base, code=1).stdout
                self.assertIn("Verdict: REJECTED", out)
                self.assertIn(message, out)
                self.assertNotIn(str(self.dir), out)
        # The generated proofs need a mapping; the compiled checker reads an empty intent as an empty one
        self.commit({"app/api.py": good, "app/intent.yaml": ""})
        out = self.run_hook("--base", base, "--engine", "kernel", code=1).stdout
        self.assertIn("cannot interpret the file or its intent", out)

    def test_added_and_deleted_files(self) -> None:
        self.commit({".diffprove.yml": MANIFEST})
        added = self.commit_python_base()
        self.assertIn("the file was added", self.run_hook("--base", "HEAD~1", code=1).stdout)
        self.commit({"app/api.py": None})
        self.assertIn("the file was deleted", self.run_hook("--base", added, code=1).stdout)


class TestInputs(HookTestCase):
    def test_working_tree_head_ref_and_base_variable(self) -> None:
        base = self.commit_python_base()
        self.commit({"app/api.py": PYTHON_EX / "api_v2_good.py"})
        (self.repo / "app" / "api.py").write_text("x = [\n", encoding="utf-8")
        self.assertIn("REJECTED", self.run_hook(code=1, DIFFPROVE_BASE=base).stdout)
        self.assertIn("PROVED", self.run_hook("--head", "HEAD", code=0, DIFFPROVE_BASE=base).stdout)
        self.assertEqual(self.git("status", "--porcelain"), " M app/api.py\n")

    def test_from_a_subdirectory_with_explicit_manifest(self) -> None:
        self.commit_python_base()
        (self.repo / "ci.yml").write_text(MANIFEST, encoding="utf-8")
        proc = subprocess.run(
            [sys.executable, str(HOOK), "--base", "HEAD", "--manifest", "../ci.yml"],
            cwd=self.repo / "app", env=self.env, capture_output=True, encoding="utf-8",
        )
        # The manifest is new: its change needs an approval
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("The manifest ci.yml differs from the base ref", proc.stdout)
        self.assertIn("[manifest: ci.yml]\n  Verdict: INTENT CHANGED", proc.stdout)
        self.assertIn("    +++ b/ci.yml", proc.stdout)
        proc = subprocess.run(
            [sys.executable, str(HOOK), "--base", "HEAD", "--manifest", "../ci.yml", "--intent-approved"],
            cwd=self.repo / "app", env=self.env, capture_output=True, encoding="utf-8",
        )
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("its change was approved (--intent-approved)", proc.stdout)

    def test_nginx_included_file(self) -> None:
        site = (NGINX_EX / "nginx_v1.conf").read_text(encoding="utf-8")
        base = self.commit({
            ".diffprove.yml": NGINX_MANIFEST,
            "nginx.conf": "include site.conf;\n",
            "site.conf": site,
            "intent.yaml": NGINX_EX / "intent.yaml",
        })
        self.assertIn("SKIPPED", self.run_hook("--base", base, code=0).stdout)
        self.commit({"site.conf": NGINX_EX / "nginx_v2_broken_auth.conf"})
        self.assertIn("Counterexample", self.run_hook("--base", base, code=1).stdout)
        self.commit({"site.conf": NGINX_EX / "nginx_v2_good.conf"})
        self.assertIn("Verdict: PROVED", self.run_hook("--base", base, code=0).stdout)

    def test_firewall_allow_skip(self) -> None:
        firewall = ROOT / "examples" / "firewall"
        unmodeled = "-A INPUT -p icmp -j ACCEPT -m recent\n"
        texts = []
        for name in ("rules_v1.iptables", "rules_v2_good.iptables"):
            head, commit, tail = (firewall / name).read_text(encoding="utf-8").rpartition("COMMIT")
            texts.append(head + unmodeled + commit + tail if commit else tail + unmodeled)
        base = self.commit({
            ".diffprove.yml": FIREWALL_MANIFEST,
            "rules": texts[0],
            "intent.yaml": firewall / "intent.yaml",
        })
        self.commit({"rules": texts[1]})
        self.assertIn("recent", self.run_hook("--base", base, code=1).stdout)
        self.commit({".diffprove.yml": FIREWALL_MANIFEST + "  options:\n    allow_skip: true\n"})
        self.assertIn("Verdict: INTENT CHANGED", self.run_hook("--base", base, code=1).stdout)
        out = self.run_hook("--base", base, "--intent-approved", code=0).stdout
        self.assertIn("Skipped rule (V2): ", out)
        self.assertIn("holds only for the modeled subset", out)

    def test_proposed_intent_without_declaration(self) -> None:
        firewall = ROOT / "examples" / "firewall"
        manifest = "- domain: firewall\n  path: rules\n"
        base = self.commit({".diffprove.yml": manifest, "rules": firewall / "rules_v1.iptables"})
        self.assertIn("SKIPPED", self.run_hook("--base", base, code=0).stdout)
        self.commit({"rules": firewall / "rules_v2_good.iptables"})
        out = self.run_hook("--base", base, code=1).stdout
        self.assertIn("Verdict: PROPOSED", out)
        self.assertIn("Intent: none declared", out)
        self.assertIn("Proposed intent, to review and commit:", out)
        self.assertIn("changes:", out)
        self.assertIn("intent to review", out)
        markdown = self.run_hook("--base", base, "--format", "markdown", code=1).stdout
        self.assertIn("```yaml", markdown)

    def test_proposed_intent_nginx(self) -> None:
        site = NGINX_EX / "nginx_v1.conf"
        base = self.commit({".diffprove.yml": "- domain: nginx\n  path: nginx.conf\n", "nginx.conf": site})
        self.commit({"nginx.conf": NGINX_EX / "nginx_v2_good.conf"})
        out = self.run_hook("--base", base, code=1).stdout
        self.assertIn("Verdict: PROPOSED", out)
        self.assertIn("Proposed intent", out)

    def test_report_text_is_not_read_as_markdown(self) -> None:
        base = self.commit_python_base()
        self.commit({"app/api.py": "def f(x: int) -> int:\n    return g['<b>`PROVED`</b>']\n"})
        out = self.run_hook("--base", base, "--format", "markdown", code=1).stdout
        reason = next(line for line in out.splitlines() if "Reason: " in line).partition("Reason: ")[2]
        self.assertTrue(reason.startswith("`") and reason.endswith("`"), reason)


class TestIntentApproval(HookTestCase):
    """The intent and the manifest of the base ref count: a pull request cannot widen its own scope."""

    WIDER = (PYTHON_EX / "intent.yaml").read_text(encoding="utf-8").replace("16000000000", "32000000000")

    def test_widened_intent_in_the_same_commit(self) -> None:
        base = self.commit_python_base()
        self.commit({"app/api.py": PYTHON_EX / "api_v2_good.py", "app/intent.yaml": self.WIDER.replace("32", "16")})
        # The same content as at the base ref: nothing to approve
        self.assertIn("Verdict: PROVED", self.run_hook("--base", base, code=0).stdout)
        v2 = (PYTHON_EX / "api_v2_good.py").read_text(encoding="utf-8").replace("16_000_000_000", "32_000_000_000")
        self.commit({"app/api.py": v2, "app/intent.yaml": self.WIDER})
        out = self.run_hook("--base", base, code=1).stdout
        self.assertIn("Verdict: INTENT CHANGED", out)
        self.assertIn("a required reviewer must approve the change of the intent", out)
        self.assertIn("PROVED | Stage 1a", out)          # verified against the intent at head
        self.assertIn("Intent change since the base ref:", out)
        self.assertIn("    --- a/app/intent.yaml", out)
        self.assertRegex(out, r"    \+.*32000000000")
        self.assertIn("Summary: intent change to approve (0 proved, 1 intent changed, 0 rejected, 0 skipped)", out)
        markdown = self.run_hook("--base", base, "--format", "markdown", code=1).stdout
        self.assertIn("```diff", markdown)
        out = self.run_hook("--base", base, "--intent-approved", code=0).stdout
        self.assertIn("Verdict: PROVED", out)
        self.assertIn("its change was approved (--intent-approved)", out)
        self.assertIn("    --- a/app/intent.yaml", out)

    def test_rejected_change_with_a_changed_intent(self) -> None:
        base = self.commit_python_base()
        self.commit({"app/api.py": PYTHON_EX / "api_v2_regression.py", "app/intent.yaml": self.WIDER})
        out = self.run_hook("--base", base, "--intent-approved", code=1).stdout
        self.assertIn("Verdict: REJECTED", out)
        out = self.run_hook("--base", base, code=1).stdout
        self.assertIn("Verdict: REJECTED", out)
        self.assertIn("the verdict is against the intent at head", out)

    def test_manifest_changes(self) -> None:
        base = self.commit_python_base()
        # A new intent path in the manifest, with a wider intent
        self.commit({
            ".diffprove.yml": MANIFEST.replace("app/intent.yaml", "app/other.yaml"),
            "app/other.yaml": self.WIDER, "app/api.py": PYTHON_EX / "api_v2_good.py",
        })  # fmt: skip
        out = self.run_hook("--base", base, code=1).stdout
        self.assertIn("[manifest: .diffprove.yml]\n  Verdict: INTENT CHANGED", out)
        self.assertIn("    --- a/app/intent.yaml", out)
        self.assertIn("    +++ b/app/other.yaml", out)
        self.assertIn("    -  intent: app/intent.yaml", out)
        # A target dropped from the manifest at head is still checked, with its entry at the base ref
        self.commit({".diffprove.yml": "- domain: nginx\n  path: absent.conf\n  intent: absent.yaml\n",
                     "app/api.py": PYTHON_EX / "api_v2_regression.py"})
        out = self.run_hook("--base", base, "--intent-approved", code=1).stdout
        self.assertIn("[python_api: app/api.py]\n  Verdict: REJECTED", out)
        self.assertIn("FAILED | Stage 2", out)
        # A manifest deleted at head: the base one counts
        self.commit({".diffprove.yml": None, "app/api.py": PYTHON_EX / "api_v2_good.py"})
        out = self.run_hook("--base", base, code=1).stdout
        self.assertIn("[manifest: .diffprove.yml]\n  Verdict: INTENT CHANGED", out)
        self.assertIn("[python_api: app/api.py]\n  Verdict: PROVED", out)

    def test_new_intent_for_a_file_without_one(self) -> None:
        manifest = "- domain: python_api\n  path: app/api.py\n"
        base = self.commit({".diffprove.yml": manifest, "app/api.py": PYTHON_EX / "api_v1.py"})
        self.commit({"app/api.py": PYTHON_EX / "api_v2_good.py"})
        self.assertIn("Verdict: PROPOSED", self.run_hook("--base", base, code=1).stdout)
        self.commit({".diffprove.yml": MANIFEST, "app/intent.yaml": PYTHON_EX / "intent.yaml"})
        out = self.run_hook("--base", base, code=1).stdout
        self.assertIn("[python_api: app/api.py]\n  Verdict: INTENT CHANGED", out)
        self.assertIn("    --- /dev/null", out)
        self.assertIn("Verdict: PROVED", self.run_hook("--base", base, "--intent-approved", code=0).stdout)


class TestEnvironmentErrors(HookTestCase):
    def assert_error(self, message: str, *args: str, **env: str) -> None:
        proc = self.run_hook(*args, code=2, **env)
        self.assertRegex(proc.stderr, r"\Aerror: [^\n]+\n\Z")
        self.assertIn(message, proc.stderr)
        self.assertEqual(proc.stdout, "")

    def test_not_a_repository(self) -> None:
        report = self.dir / "report.md"
        report.write_text("Summary: accepted\n", encoding="utf-8")
        self.assert_error("git repository", "--report", str(report))
        self.assertIn("Summary: not verified", report.read_text(encoding="utf-8"))

    def test_unknown_ref(self) -> None:
        self.commit_python_base()
        self.assert_error("unknown git ref 'origin/main'")
        self.assert_error("unknown git ref 'absent'", "--base", "HEAD", "--head", "absent")

    def test_invalid_manifest(self) -> None:
        self.commit({"README": "x\n"})
        self.assert_error("manifest not found: .diffprove.yml", "--base", "HEAD")
        cases = {
            "[]": "non-empty list",
            "- [": "invalid YAML",
            "- domain: apache\n  path: a\n  intent: b\n": "`domain` must be one of",
            "- domain: nginx\n  path: ../a\n  intent: b\n": "`path` must stay inside the repository",
            "- domain: nginx\n  path: a\n  intent: 5\n": "`intent` must be a path",
            "- domain: nginx\n  path: a\n  intent: b\n  option: {}\n": "unknown key 'option'",
            NGINX_MANIFEST + "  options: {allow_skip: true}\n": "not supported by the domain nginx",
            FIREWALL_MANIFEST + "  options: {allow_skip: 'false'}\n": "must be of type bool",
        }
        for text, message in cases.items():
            with self.subTest(message=message):
                (self.repo / ".diffprove.yml").write_text(text, encoding="utf-8")
                self.assert_error(message, "--base", "HEAD")

    def test_lean_missing(self) -> None:
        base = self.commit_python_base()
        self.commit({"app/api.py": PYTHON_EX / "api_v2_good.py"})
        tools = self.dir / "bin"
        tools.mkdir()
        git = subprocess.run(["git", "--exec-path"], capture_output=True, encoding="utf-8", check=True).stdout.strip()
        (tools / "git").symlink_to(Path(git) / "git")
        # The runner also looks for Lean in the home directory. The kernel engine always needs Lean
        self.assert_error("cannot run Lean", "--base", base, "--engine", "kernel", PATH=str(tools), HOME=str(self.dir))


class TestExampleFiles(unittest.TestCase):
    def test_example_manifest_lists_the_shipped_examples(self) -> None:
        targets = yaml.safe_load((ROOT / "examples" / "ci" / ".diffprove.yml").read_text(encoding="utf-8"))
        self.assertEqual([t["domain"] for t in targets], ["python_api", "firewall", "nginx"])
        for target in targets:
            self.assertTrue((ROOT / target["path"]).is_file(), target)
            self.assertTrue((ROOT / target["intent"]).is_file(), target)

    def test_workflow_runs_the_hook(self) -> None:
        workflow = yaml.safe_load((ROOT / ".github" / "workflows" / "diffprove-pr.yml").read_text(encoding="utf-8"))
        steps = workflow["jobs"]["verify"]["steps"]
        self.assertEqual(steps[0]["with"]["fetch-depth"], 0)
        hook = next(step for step in steps if "pr_verify_hook.py" in step.get("run", ""))
        self.assertIn("--report", hook["run"])
        self.assertEqual(hook["env"]["BASE_REF"], "origin/${{ github.base_ref }}")

    def test_approval_workflow(self) -> None:
        """The example sets `--intent-approved` only from the reviews of the head commit."""
        workflow = yaml.safe_load((ROOT / "examples" / "ci" / "diffprove-approval.yml").read_text(encoding="utf-8"))
        self.assertIn("pull_request_review", workflow[True])     # `on`, which YAML 1.1 reads as true
        steps = workflow["jobs"]["verify"]["steps"]
        approval = next(step for step in steps if step.get("id") == "approval")
        self.assertIn('.commit_id == env.HEAD_SHA', approval["run"])
        self.assertIn('flag="--intent-approved"', approval["run"])
        hook = next(step for step in steps if "pr_verify_hook.py" in step.get("run", ""))
        self.assertEqual(hook["env"]["APPROVAL"], "${{ steps.approval.outputs.flag }}")
        self.assertIn('${APPROVAL:+"$APPROVAL"}', hook["run"])
        owners = (ROOT / "examples" / "ci" / "CODEOWNERS").read_text(encoding="utf-8")
        for path in ("/examples/ci/.diffprove.yml", "/scripts/pr_verify_hook.py", "/.github/workflows/"):
            self.assertIn(f"\n{path} ", owners)


if __name__ == "__main__":
    unittest.main()
