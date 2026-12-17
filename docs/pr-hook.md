# The pull-request hook and the approval of intents

`scripts/pr_verify_hook.py` verifies the files that a manifest lists, from the base ref (V1) to head
(V2), against their intents. [examples/ci/README.md](../examples/ci/README.md) shows how to run it; this
page gives what its verdicts guarantee, and under which assumptions.

## Which intent counts

An intent declares the scope of a change: what may change, and how. The hook proves that the patch
stays within it. If a patch could change its own intent and be certified against it, the hook would
prove nothing about the approved scope. So the intent and the manifest that count are those of the base
ref:

- A target whose intent at head is the one at the base ref (same content, and the same intent path in
  the manifest) gets the verdict of the engine: `PROVED` or `REJECTED`.
- A target whose intent differs, or which had none at the base ref, is verified against the intent at
  head, and the report shows the diff of the intent. If the change holds, the verdict is
  `INTENT CHANGED`, which fails the hook (exit code 1); if it does not, the verdict stays `REJECTED`.
- A change of the manifest is listed first, as `INTENT CHANGED`, with its diff: the manifest decides
  which files are checked and against which intent. A target that the base manifest lists and the head
  manifest drops is still checked, with its entry at the base ref, so a patch cannot leave the scope by
  removing its target.
- A changed file whose target declares no intent at the base ref nor at head follows the `PROPOSED`
  path: an intent is inferred, certified and printed for a reviewer to commit.

`--intent-approved` turns `INTENT CHANGED` back into the verdict of the engine, and the report still
shows the diffs. It means that a required reviewer approved the changes of the intents and of the
manifest since the base ref. It is meant to be set by CI, never by the author of the patch:
[examples/ci/diffprove-approval.yml](../examples/ci/diffprove-approval.yml) sets it when a reviewer
listed in the repository variable `INTENT_APPROVERS` approved the head commit, and
[examples/ci/CODEOWNERS](../examples/ci/CODEOWNERS) makes the owners of the intents the required
reviewers of the intent files.

## Threat model

The author of a pull request, a developer or an agent, controls everything at head: the patch, the
intent files, the manifest, and the hook and the workflows when they live in the same repository. The
owners of the intents are trusted to approve a scope; the base branch is trusted to hold the approved
intents.

What the hook guarantees, when the assumptions below hold:

- a `PROVED` target was verified against the intent of the base ref, or against an intent whose change
  a required reviewer approved: a patch cannot widen its own scope, in the same commit or in an earlier
  commit of the pull request;
- every target of the base manifest is checked, and every change of the manifest is shown and must be
  approved like an intent;
- what was checked is in the report: the obligations, their counterexamples, the engine that decided
  and what its verdict relies on (`Engine:` line), the diffs of the intents and of the manifest.

What it relies on:

- `--intent-approved` is set only by CI after the approval of a required reviewer of the head commit.
  The branch protection of the base branch requires the hook's check and a review from Code Owners,
  and dismisses stale approvals when new commits are pushed. CODEOWNERS covers the intent files, the
  manifest, the hook and the workflows: otherwise a pull request could change the workflow so that it
  passes `--intent-approved` itself, or change the hook.
- The base ref is the branch that the pull request merges into, fetched with its history. If the base
  branch moved since the branch started, the intents of the new base count, which is the intended
  behaviour; rebase to see the same V1 as the merge.
- The soundness of the engine (`docs/diffprove-check.md`, section Engines), and the models, whose limits
  bound what a verdict says about the running software (`docs/model-gap.md`,
  `docs/firewall-model-gap.md`).

What it does not cover: files that the manifest does not list, a reviewer who approves a wrong intent,
and changes outside the repository (the configuration that a deployment actually loads). A manifest
given with `--manifest` outside the repository has no base version: it is read as it is, and its
changes are not detected.
