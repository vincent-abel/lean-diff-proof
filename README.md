# lean-diff-proof

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25345435.svg)](https://doi.org/10.5281/zenodo.25345435)

Differential verification in Lean 4 for `iptables` firewalls and `nginx.conf` configurations.

## The problem

In a real 2016 corporate firewall change, moving 52 blocklist rules into a user-defined chain after an `ESTABLISHED` accept rule silently flipped established traffic to all 52 blocklisted addresses from `REJECT` to `ACCEPT`. Tests and manual reviews rarely catch regressions like this across all possible packets or HTTP requests, and automated agents can introduce them quickly.

## What it does

`lean-diff-proof` checks configuration changes between a baseline (`V1`) and a candidate (`V2`) for `iptables` (`filter` table) firewalls and `nginx.conf` files, without requiring you to write Lean proofs.

You either declare the intended change and security invariants in a small YAML file (`intent.yaml`), or run `infer` to synthesize a certified summary of what changed from the raw diff. The checker then verifies three properties across all modeled inputs (all IPv4 addresses and ports, or all HTTP paths and body sizes):

- **Safety:** `V2` satisfies every declared security invariant.
- **Effectiveness:** the intended change actually takes effect (catching no-op edits or shadowed rules).
- **Non-regression:** outside the declared change, `V1` and `V2` agree on every modeled input.

When the check succeeds, the change is certified. When it fails, the checker returns a concrete counterexample (a packet or HTTP request) showing how `V2` diverges, so an engineer or agent can fix `V2` and run the check again.

```mermaid
flowchart LR
    V1["V1 config"] --> Checker["Lean 4 checker"]
    V2["V2 config"] --> Checker
    Intent["intent.yaml (written or inferred)"] --> Checker
    Checker --> Certified["Certified"]
    Checker --> Counterexample["Counterexample (packet or HTTP request)"]
    Counterexample --> Fix["Engineer or agent fixes V2"]
    Fix --> V2
```

## Quick start

Requires Python 3.11+ and Lean 4 via [`elan`](https://github.com/leanprover/elan) (toolchain pinned in [lean_core/lean-toolchain](lean_core/lean-toolchain)).

Install the CLI and build the Lean 4 checker binary:

```bash
pip install -e .
(cd lean_core && lake build diffprove-check)
```

Try `infer` and `verify` on the bundled firewall and Nginx examples:

```bash
# Infer a certified summary of a firewall change
lean-diff-proof infer firewall examples/firewall/rules_v1.iptables examples/firewall/rules_v2_good.iptables

# Catch a firewall leak against intent.yaml (returns a counterexample packet)
lean-diff-proof verify firewall examples/firewall/rules_v1.iptables examples/firewall/rules_v2_leak.iptables examples/firewall/intent.yaml

# Verify a valid nginx change against intent.yaml
lean-diff-proof verify nginx examples/nginx/nginx_v1.conf examples/nginx/nginx_v2_good.conf examples/nginx/intent.yaml

# Catch an nginx edit that drops authentication on /admin
lean-diff-proof verify nginx examples/nginx/nginx_v1.conf examples/nginx/nginx_v2_broken_auth.conf examples/nginx/intent.yaml
```

## Engines

Both engines run the same Lean-proved checkers on the same models and agree on every verdict they decide:

- **Compiled (`--engine compiled`, default via `auto`):** runs the standalone native binary `diffprove-check`. Fast enough for daily use, CI, and large configurations; sound up to a bug in the Lean compiler, runtime, and JSON/frontend glue.
- **Kernel (`--engine kernel`):** checks every verdict inside the Lean 4 kernel, removing the Lean compiler from the trusted base. Slower and more memory-hungry by nature, suited to small and medium configurations.

## Limits

- **Models vs. C software:** proofs hold relative to the Lean 4 models of `iptables` and `nginx`, not the C implementations of `netfilter` or `nginx`; differential testing narrows this gap, and canary or shadow traffic is still needed for unmodeled runtime behavior.
- **Firewalls:** models the IPv4 `filter` table (including connection tracking, marks, `limit`, `recent`, and ip sets); IPv6, NAT, and other tables are outside the model.
- **Nginx:** models routing, location precedence, `rewrite`, `if`, `try_files`, `error_page`, and access control; ignored directives such as TLS settings, `add_header`, logging, and `gzip` are not modeled, so non-regression certifies modeled outcomes only.
- **Trusted frontends:** the Python parsers and YAML intent translation sit outside the Lean 4 kernel.

## Where to read more

- Writing intents: [docs/firewall-intent.md](docs/firewall-intent.md), [docs/nginx-intent.md](docs/nginx-intent.md)
- Modeled, opaque, and ignored features: [docs/coverage.md](docs/coverage.md)
- Pull-request hook and intent approval in CI: [docs/pr-hook.md](docs/pr-hook.md), [examples/ci/README.md](examples/ci/README.md)
- Standalone `diffprove-check` binary and JSON protocol: [docs/diffprove-check.md](docs/diffprove-check.md)
- Model gaps and differential testing against the Linux kernel and Nginx: [docs/firewall-model-gap.md](docs/firewall-model-gap.md), [docs/model-gap.md](docs/model-gap.md), [docs/differential-runs.md](docs/differential-runs.md)
- Evaluations on real configuration histories, baselines, and agents: [docs/real-nginx-history.md](docs/real-nginx-history.md), [docs/baselines.md](docs/baselines.md), [docs/agent-eval.md](docs/agent-eval.md)

The repository also includes an experimental module for pure scalar Python functions ([docs/python-corpus.md](docs/python-corpus.md), [docs/agent-loop.md](docs/agent-loop.md)).

## License

Licensed under the GNU General Public License v3.0 (see [LICENSE](LICENSE)).

## Citing

The technical report, *Verified Change Contracts for Firewall and Reverse-Proxy Configurations*, is archived on Zenodo: [doi:10.5281/zenodo.25345435](https://doi.org/10.5281/zenodo.25345435). Citation metadata is in [CITATION.cff](CITATION.cff).
