# Nginx Model Gap and Differential Testing

Formal proofs in `lean-diff-proof` establish properties of the Lean model in `lean_core/DiffProve/Http.lean` and `lean_core/DiffProve/Regex.lean` (mirrored in `src/lean_diff_proof/frontends/nginx.py`). Differential random testing measures and narrows the gap between that model and a real `nginx` server.

## What Is Compared

`tests/test_nginx_differential.py` generates deterministic, seeded configurations and requests across the modeled subset of nginx:

- Location matching: exact (`=`), preferential prefix (`^~`), nested prefix (`/a`, `/a/`, `/a/b`), case-sensitive and case-insensitive regex (`~`, `~*`), named locations (`@name`), and multiple `server` blocks.
- Request phases and directives: `rewrite` (`last`, `break`, `redirect`, `permanent`), `if` on `$request_method` and `$uri`, `set`, `return`, `allow`/`deny`/`satisfy`, `auth_basic` / `auth_basic off`, `limit_except`, `client_max_body_size` (including `0`, with `Content-Length` and chunked transfer encoding), `internal`, `try_files`, `root`/`alias`, `index`, `error_page`, `proxy_pass`, and trailing-slash redirects.

Each `(config, request)` pair is evaluated by three independent evaluators:

1. The Python mirror (`NginxIR.evaluate`).
2. The Lean 4 model (`evalNginx`), executed in batch through `lake env lean` (`#eval` on all requests of a configuration).
3. A real `nginx` instance when available, using ephemeral local HTTP backend servers for `proxy_pass`, temporary directories for document roots, and a generated `htpasswd` file for `auth_basic_user_file`.

## How to Run

Run the full test suite (which includes the differential tests):

```sh
PYTHONPATH=src python3 -m unittest discover -s tests -v
```

Run only the nginx differential suite, optionally scaling the number of random configurations or choosing a seed:

```sh
PYTHONPATH=src DIFFPROVE_DIFF_CASES=40 DIFFPROVE_DIFF_SEED=17 \
  python3 -m unittest tests/test_nginx_differential.py -v
```

Real nginx discovery checks, in order:

1. `DIFFPROVE_NGINX_BIN` (explicit path to an `nginx` binary).
2. `DIFFPROVE_NGINX_IMAGE` (local Docker image; nothing is ever pulled).
3. `nginx` on `PATH` (run unprivileged with temporary paths on `127.0.0.1`).
4. Local Docker image configured in `tests/differential.local.json` (git-ignored) or `tests/differential.json` (`nginx:stable`, `use_docker: true`).

If no binary or local image is available, the real-nginx tests are skipped with an explicit reason while the Python-versus-Lean comparison still runs. On any mismatch, the test writes the seed, configuration, request, and all three outcomes to a temporary JSON file for replay.

## Discrepancies Found and Fixed

1. **HTTP 405 on locations without a handler or `root`:** In nginx, the static module runs even when a location defines neither `proxy_pass`, `return`, nor an explicit `root` (falling back to the default document root), and returns `405 Method Not Allowed` for methods outside `GET`, `HEAD`, and `POST` (for example `PUT`, `DELETE`, `PATCH`, `PURGE`). The initial model returned `404` for all methods when `root` was absent. Fixed in `DiffProve/Http.lean` (`Method.canRead` applied in `LocationBlock.handle` and `LocationBlock.content`), mirrored in `src/lean_diff_proof/frontends/nginx.py`, and covered by the regression suite in `tests/test_nginx_differential.py` (`REGRESSIONS`).
2. **`try_files` URI fallback combined with `alias`:** Differential testing against real nginx uncovered a divergence on `location ^~ /a { alias ...; try_files $uri /a/b.txt?x=$uri; }` (a known nginx quirk, Trac ticket 97, where real nginx returned `404` while the model looped internally to `500`). `_parse_try_files` in `src/lean_diff_proof/frontends/nginx.py` now marks any location combining `alias` with a URI fallback in `try_files` as opaque (while keeping `=code` and `@named` fallbacks modeled), with a regression test in `tests/test_nginx_differential.py`.

## URI Normalization

The model compares location patterns against `$uri`, which is the path produced by nginx after normalizing the raw request target sent by the client. The test `test_normalization_of_the_request_target` measures nginx on `location / { return 200 $uri; }` and `location /a/b { return 200 in:$uri; }`:

| Raw request target | Observed nginx result |
| :--- | :--- |
| `/a/b`, `/a//b`, `//a///b` | `in:/a/b` (repeated slashes merged) |
| `/a/./b`, `/a/x/../b`, `/a/b/.` | `in:/a/b`, `in:/a/b`, `in:/a/b/` (dot segments resolved) |
| `/a/b/..` | `/a/` (parent segment exits `/a/b`) |
| `/a%2fb`, `/a%2F%2Fb`, `/%61/b`, `/x/%2e%2e/a/b` | `in:/a/b` (percent-decoded before merging and matching) |
| `/a%20b`, `/a+b`, `/a%3Fb`, `/a%252Fb` | `/a b`, `/a+b`, `/a?b`, `/a%2Fb` |
| `/a/b?x=//y%2f` | `in:/a/b` (query string excluded from `$uri`) |
| `http://s0.example.com/a//b` | `in:/a/b` (absolute-form target normalized) |
| `/../a`, `/%2e%2e/a`, `/a%00`, `/a%zz` | `HTTP 400` (malformed target rejected before routing) |
| `/a%00b`, `/%00`, `/a/%00/b` | `HTTP 400` (a null byte in the decoded path, rejected before routing) |
| `/a%2500` | `/a%00` (an encoded `%`, not a null byte) |
| `/a%01b`, `/a%09b`, `/a%0ab`, `/a%0db`, `/a%1fb`, `/a%7fb` | the decoded character (every other control character passes) |

**Null bytes:** nginx answers 400 to a request whose decoded path holds a null byte, before it selects a server block or a location. The model does the same: `Http.evalServers` answers `.status 400` when `Http.hasNullByte req.path`, and the symbolic tree (`NginxSym.serversTree`) first splits the requests on the null byte (`DFA.containsChar`), so `symEvalNginx_correct` and the theorems of `CliSpec.lean` keep their statements. Since both versions answer 400 to such a request in every configuration, no change can be seen there, and the checkers leave these paths out of the requests that they range over (`Cli.Sendable`, below): an intent need not list them as exceptions of a change. The Python model (`frontends/nginx.py`, `has_null_byte`) and the reference evaluator that confirms each example of the checker (`symbolic.evaluate_request`) answer `HTTP 400` in the same case. The differential test `test_nginx_differential.py` checks this against nginx, together with the control characters that pass (rows above, and the null-byte case of `REGRESSIONS`).

**How the tool treats normalization:** `extract_human_spec` emits a top-level `request_paths` note stating that paths in the specification, intent, and Lean theorems refer to the normalized `$uri`. In addition, any static location whose pattern contains `//`, `/./`, `/..`, or `%XX` receives a per-route `path_note` warning that no normalized client request matches it as written (or that `%` must be sent as `%25`).

**What the checkers range over:** every contract of the nginx checkers quantifies over the requests that a client can send (`Cli.Sendable`, the `validInput` of the contracts), whose path is a normalized `$uri`: no segment `.` or `..`, no empty segment but the last one (`Cli.normalizedPath`, with the default `merge_slashes on`), and no null byte. Before, the checkers also ranged over paths that no client can produce. The real-server replay of the nginx histories found one: discourse d7a46e17..c7081661, `POST /uploads/.` of 10,485,761 B, where the model answered 405 in V1 and 413 in V2 and nginx 413 in both, since nginx resolves the trailing dot segment to `/uploads/`. That request is no longer a counterexample (`test_normalized_paths_only` in `tests/test_symbolic_cli.py`). On the 147 discourse pairs of the history, the verdicts and classes are unchanged; a path with a null byte is no longer a counterexample either (null bytes above). The theorems of `CliSpec.lean` are unchanged, since only the definition of `Sendable` changed. A segment that only starts with a dot, such as `/.well-known` or `/...`, is an ordinary one. Paths that do not start with `/` stay in the set: the model answers them 400, as nginx does.

## Known Unmodeled Limits

The following behaviors are outside the current Lean model:

- **URI normalization directives (`merge_slashes off`):** The model assumes nginx's default normalization (`merge_slashes on`); with `merge_slashes off`, `/a//b` is not collapsed to `/a/b`, and the checkers, which leave out paths with an empty segment (`Cli.normalizedPath`), do not cover those requests.
- **Host-based server selection:** The server index is an explicit input to the model rather than derived from `Host` header parsing, wildcard `server_name` precedence (`*.example.com`, `.example.com`, regex names), or `listen ... default_server`. Example: two servers on the same port where `Host: api.example.com` selects a wildcard name over a default server.
- **Redirect target formatting (`absolute_redirect`, `port_in_redirect`, `server_name_in_redirect`):** The model checks the redirect status code and target path, not whether nginx emits a relative `Location: /dir/` or an absolute `Location: http://s0.example.com:8080/dir/`.
- **HTTP/2 and TLS behavior:** Protocol-level behaviors such as TLS termination, SNI server selection, client certificate verification, and HTTP/2 pseudo-header validation (`:authority`, `:path`) are not modeled. Example: an HTTP/2 request rejected at the framing layer before location selection.
- **Large request bodies beyond test sizes:** The differential test sends small bodies (bytes to kilobytes) around small configured limits; behavior specific to gigabyte-scale uploads (disk buffering via `client_body_temp_path`, timeouts, or OS limits) is not exercised by the test harness.
- **Backend responses and `X-Accel-Redirect`:** Proxying terminates the model with `proxy_pass(upstream)`; status codes, headers, or `X-Accel-Redirect` internal redirects returned by an upstream server are outside the model.

## Replay of Checker Counterexamples on a Real nginx

`tests/test_nginx_replay.py` runs the 77 nginx fixtures through the checker and replays every safety counterexample, non-regression counterexample and effectiveness witness on a real nginx serving each version (93 requests). All 41 witnesses and 41 of 52 counterexamples agree with the model. The 11 others come from modelling limits, and none shows a model bug:

- A pattern that the model leaves uninterpreted (`~ \.php\b`, 2 requests): the checker assumes a match that the real pattern does not have, so the counterexample is not a real request.
- A request that needs a path to be both a file and a directory, which no machine can build (1 request).
- One or both versions have no modelled outcome (`unmodeled`, 8 requests: an IPv6 `deny`, an uninterpreted pattern in a `rewrite`, a `fastcgi_pass` behind `error_page`, a location nested in a regular expression location, two versions with different numbers of servers); the side that has an outcome agrees with nginx.

Before the fixtures of nested locations were added, the count was 32 of 43, with the same 11 kinds except one: a server that answers every request with `return 301` was opaque, and the change of its status was not replayed exactly. A `return` that comes first at server level is now modelled and that counterexample reproduces. The model also answers 400 to a path that does not start with `/`, as nginx does before it selects a location; without that, the checker gave paths such as `.css` for the regular expressions of the new fixtures, which no client can send.
