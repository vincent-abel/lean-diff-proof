# Pull-request hook

`scripts/pr_verify_hook.py` checks that a patch does what its intent declares, and nothing else. It compares each file listed in a manifest at the base ref (V1) with the same file at head (V2).

1. **A human declares the intent.** They review the spec printed by `lean-diff-proof extract` and edit the intent file of the target.
2. **An agent or a developer writes the patch.** They edit the listed file and run the hook locally, using the counterexamples of the report, until it passes:

   ```bash
   python scripts/pr_verify_hook.py --base origin/main --manifest examples/ci/.diffprove.yml
   ```

3. **The reviewer reads two things:** the diff of the intent file, and the report of the pull request. Changes to the manifest, the hook and the workflow need the same review, since they decide what is checked.

The intent and the manifest that count are those of the base ref. A pull request that changes an intent file or the manifest is still verified against the intent at head, but gets the verdict `INTENT CHANGED`, with the diff, until it is run with `--intent-approved`. CI sets that flag when a required reviewer approved the change: [`diffprove-approval.yml`](diffprove-approval.yml) is an example workflow, to use with the CODEOWNERS rules of [`CODEOWNERS`](CODEOWNERS). The threat model is in [docs/pr-hook.md](../../docs/pr-hook.md).

## Setup

- Copy [`.diffprove.yml`](.diffprove.yml) to the root of the repository and list your own files. `--manifest` is then no longer needed.
- Adapt [`diffprove-pr.yml`](../../.github/workflows/diffprove-pr.yml), which runs the hook on every pull request, writes the report to the job summary and uploads it as an artifact.

## Results

| File | Intent, base ref to head | Result |
| --- | --- | --- |
| unchanged | unchanged | skipped |
| changed | unchanged | verified, then proved or rejected |
| changed | added or changed | verified against the head intent: `INTENT CHANGED` if it holds (its verdict with `--intent-approved`), else rejected |
| unchanged | added or changed | rejected: the declared change has no effect |
| added or deleted | any | rejected: not supported |
| any | missing at head | rejected |
| changed | none declared | an intent is inferred, certified and proposed (`PROPOSED`) |

A change of the manifest is listed first in the report, with its diff, as `INTENT CHANGED`; a target that the base manifest lists and head drops is still checked, with its entry at the base ref.

The exit code is 0 if every checked target is proved or skipped, 1 if any is rejected, proposed or has a changed intent, and 2 on a usage or environment error. Input outside the model is rejected with a message. `--report <path>` writes the report in Markdown; the hook itself never posts it anywhere.

V1 is the file at the tip of the base ref. If the base branch has moved since your branch started, rebase first, or pass `--base "$(git merge-base origin/main HEAD)"`.
