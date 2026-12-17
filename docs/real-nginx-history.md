# The nginx checker on real configuration histories

The nginx examples of the paper are written for it. This page measures what the frontend and the
checker do with real configurations: the histories of public nginx configurations, one pair of consecutive
versions at a time. The point is a coverage number and the list of what blocks the rest.

Measured three times: on 2026-12-13 at the commit that adds this page, on 2026-12-13 again after the frontend
covers the constructs that blocked most pairs, and on 2026-12-15, after the nginx intents are decided in Lean
(request kind `nginx_intent`), the checker became near-linear in the number of locations and the inference
was verified through `nginx_intent` (see [Before and after](#before-and-after)). The tables give the third
measurement.

A certified answer is not always a certificate of behaviour. Each one falls in one of three classes:

- **(a) same directives**: V1 and V2 differ only in comments, layout or order that nginx does not see; every
  request gets the same outcome under the same directives.
- **(b) directives only**: a certified intent whose changes all keep every modeled outcome (status, upstream,
  file) and change only directives that the model does not interpret (`add_header`, `expires`, `gzip`, ...;
  `ignored` in `docs/coverage.md`). The intent certifies which directives changed and where, not what a client
  sees. `infer nginx` says so in the header of the intent and in the report of the hook: `No modeled outcome
  changes; directives changed: add_header on ...`.
- **(c) modeled outcome change**: a certified intent with at least one change of status, upstream or file in a
  modeled location.

## Method

`tests/baselines/nginx_history.py` does every step; `tests/baselines/nginx_history.json` records the series:
the repository URL and the SHAs of the commits that change the configuration, oldest first. No configuration
file is in this repository: `fetch` downloads them from GitHub into `~/.cache/nginx-hist` (or `$NGINX_HIST_DIR`).
Each step says `skipped` and exits with 0 when its input (network, downloaded versions, nginx) is missing.

```
python3 tests/baselines/nginx_history.py fetch            # GitHub API, raw files and archives
python3 tests/baselines/nginx_history.py stock            # mime.types, fastcgi_params, ... of the nginx image
python3 tests/baselines/nginx_history.py run [--stock]
DIFFPROVE_NGINX_IMAGE=nginx:1.30.6 python3 tests/baselines/nginx_history.py replay --sample 1000
python3 tests/baselines/nginx_history.py report [--stock]
```

| series | repository | configuration | commits | distinct versions |
|---|---|---|---|---|
| h5bp | https://github.com/h5bp/server-configs-nginx | `nginx.conf` with its includes, as the repository's `nginx -t` check reads it | 254 | 229 |
| h5bp-ci | same | the same, with `test/vhosts` as `conf.d`, as the repository's own CI serves it (7 servers) | 254 (76 with `test/vhosts`) | 76 |
| discourse | https://github.com/discourse/discourse | `config/nginx.sample.conf` | 148 | 148 |
| mastodon | https://github.com/mastodon/mastodon | `dist/nginx.conf` | 23 | 23 |
| nextcloud | https://github.com/nextcloud/documentation | `admin_manual/installation/nginx-root.conf.sample` | 56 | 56 |

The commits are those that the GitHub API lists for the paths, in date order. A version is the whole set of
configuration files of the commit; two consecutive identical versions count once. Each pair of consecutive
distinct versions (527 pairs) goes through three questions, in a process of its own with a limit of 900 s:

1. parse V1 and V2 (`parse_nginx_conf`): parsed, or refused with the reason of `UnsupportedNginxConfigError`;
   for a parsed version, the number of servers, of locations and of opaque locations, with the reasons;
2. equivalence (`Evolution.find_change` on every request a client can send): `same directives` (V1 and V2 give
   every request the same outcome under the same directives), or a request that differs; the same question is
   then asked with the directives in effect left out, which tells a change of outcome (status, upstream, file)
   from a change of directives only (`add_header`, `expires`, ...);
3. `lean-diff-proof infer nginx V1 V2`: no changed outcome, a certified intent (the inference verifies what it
   writes), or a refusal with its reason. The `class` field of the result records (a), (b) or (c), and
   `outcome_changes` the number of changes of modeled outcome, so that `report` reads the classes from the
   results.

`--stock` puts the include files of the stock nginx image (`mime.types`, `fastcgi_params`, `scgi_params`,
`uwsgi_params`) next to each version, as a real installation has them. It changes only nextcloud, so only
nextcloud is run with it.

## Results per pair

| series | pairs | both parse | certified | (a) same directives | (b) directives only | (c) modeled outcome change | not certified |
|---|---|---|---|---|---|---|---|
| h5bp | 228 | 100 | 100 | 44 | 55 | 1 | 0 |
| h5bp-ci | 75 | 70 | 65 | 24 | 41 | 0 | 5 |
| discourse | 147 | 145 | 128 | 12 | 61 | 55 | 17 |
| mastodon | 22 | 22 | 22 | 1 | 15 | 6 | 0 |
| nextcloud | 55 | 0 | 0 | 0 | 0 | 0 | 0 |
| nextcloud, `--stock` | 55 | 55 | 15 | 14 | 1 | 0 | 40 |
| total (nextcloud with `--stock`) | 527 | 392 | 330 | 95 | 173 | 62 | 62 |

The answers of the checker to the equivalence questions, and of the inference:

| series | pairs | both parse | same directives | other directives only | other outcome | of which unmodeled | checker unsupported | intent certified | no changed outcome | infer refused | crash / timeout | median s | max s |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| h5bp | 228 | 100 | 44 | 55 | 1 | 0 | 0 | 56 | 44 | 0 | 0 | 0.3 | 6.8 |
| h5bp-ci | 75 | 70 | 24 | 42 | 4 | 4 | 0 | 41 | 24 | 5 | 0 | 3.2 | 10.7 |
| discourse | 147 | 145 | 12 | 73 | 60 | 5 | 0 | 116 | 12 | 17 | 0 | 5.4 | 87.3 |
| mastodon | 22 | 22 | 1 | 15 | 6 | 0 | 0 | 21 | 1 | 0 | 0 | 1.6 | 13.5 |
| nextcloud | 55 | 0 | | | | | | | | | 0 | | |
| nextcloud, `--stock` | 55 | 55 | 14 | 28 | 13 | 13 | 0 | 1 | 14 | 40 | 0 | 0.4 | 1.1 |

"Other outcome" counts the pairs where some request changes status, upstream or file; "of which unmodeled"
those where that request ends in an opaque location, which no certified intent can describe. The pairs of class
(c) are exactly the 62 pairs with another outcome in a modeled location (h5bp 1, discourse 55, mastodon 6), and
those of class (b) are pairs with other directives only. The other way round, 17 discourse pairs get no
certified intent: 12 with other directives only and 5 with another outcome in an opaque location.

Times are for the three questions of a pair, three pairs at a time on a 6-core machine. Almost all of it is the
inference; the two equivalence questions together take a median of 0.07 s (h5bp) to 1.0 s (discourse), at most
12 s. No pair came near the 900 s limit; in the second measurement the median of discourse was 17.5 s and its
maximum 803 s.

## Coverage

| series | versions that parse | servers | opaque servers | locations | opaque locations | versions with no opaque location |
|---|---|---|---|---|---|---|
| h5bp | 102 of 229 | 102 | 0 | 137 | 0 | 102 |
| h5bp-ci | 73 of 76 | 511 | 1 | 1015 | 78 | 0 |
| discourse | 147 of 148 | 147 | 14 | 2208 | 16 | 131 |
| mastodon | 23 of 23 | 46 | 0 | 255 | 0 | 23 |
| nextcloud | 0 of 56 (56 of 56 with `--stock`) | 112 | 0 | 844 | 392 | 0 |

A server counts as opaque when all its locations are. The locations of a server that is opaque as a whole are
not all listed, which is why the number of locations grows as the model covers more.

In short:

- **Changes of modeled outcome.** 62 of the 527 pairs (12 %, or 16 % of the 392 parseable pairs) get a
  certified intent with at least one change of status, upstream or file in a modeled location: discourse 55,
  mastodon 6, h5bp 1. These are the pairs where the certificate is about what a client sees. The replay on a real
  nginx reproduces the change for 43 of the 61 it can serve, and agrees that no client sees a change for the 18
  others (below).
- **Other certified answers.** 268 more pairs get a certified answer that is not about behaviour: 95 change only
  comments or layout (a), and 173 change only directives that the model does not interpret (b), such as
  `add_header` or `expires`. In total 330 pairs (63 %, 84 % of the parseable ones) get a certified answer, up from
  277; the gain is in discourse (75 to 128), where nested regular expression locations are now modeled.
- **Parsing** is not the obstacle: 345 of the 532 versions parse (401 with the stock files), and every refusal
  comes from a file that is not in the repository (below).
- **The model** covers most of what is there. h5bp and mastodon are fully modeled in every parsed version, and
  discourse in 131 of 147: nested `location` under an `if` keeps its whole server opaque in 14 versions, and a
  `map` one location in 2. In h5bp-ci about one location per version stays opaque. In nextcloud the locations that
  use `index` with a variable stay opaque, about half of them, which blocks 40 of its 55 inferences.
- **No crash.** No pair crashed, timed out or made the reference evaluator disagree with the checker
  (`internal error`). Every inferred intent was certified, or refused with a reason. Zero pairs are
  `unsupported` by the checker.

### Refusals of the parser (version sides of the pairs)

| series | count | reason |
|---|---|---|
| h5bp | 194 | `No server block found`: the old `nginx.conf` includes `sites-enabled/*`, which the repository leaves empty (the user links a site there) |
| h5bp | 60 | `Included file not found: include /etc/nginx/mime.types`: an absolute path of the machine |
| nextcloud | 110 | `Included file not found: include fastcgi_params`: a file of the nginx package; gone with `--stock` |
| h5bp-ci | 6 | `Included file not found: include h5bp/security/referrer-policy.conf.conf`: a typo in one h5bp commit, which nginx refuses too |
| discourse | 2 | `Included file not found: include /etc/nginx/mime.types` |

### What makes locations opaque (version sides of the pairs)

| reason | where | effect |
|---|---|---|
| nested `location` with an `if` block around them | discourse, 27 version sides | the whole server is opaque |
| `try_files` whose last parameter is a relative URI | h5bp-ci, 142 version sides | the location is opaque |
| `index` with a variable (`index index.php index.html /index.php$request_uri`), `try_files` with `$request_uri`, `fastcgi_pass` | nextcloud, every version | those locations are opaque; the others, and the server that redirects to HTTPS, are modeled |
| `map` at server level, or a variable it defines | h5bp-ci, 2 version sides; discourse, 2 | the whole server, or the location, is opaque |

A `location` nested in a regular expression location, which made one discourse location opaque in 133 versions
of the second measurement, is now modeled.

### Refusals of the inference and of the checker

- 62 inferences are refused, all with a reason. 57 because a change touches an opaque location (`the outcome
  of location = / is not modeled in V1 (index not modeled (variable)), and its directives, or those around it,
  change`): 40 nextcloud (`index` with a variable), 14 discourse (13 nested locations under an `if`, 1 `map`)
  and 3 h5bp-ci (2 `map`, 1 `try_files`). 5 because no description of the change was found: 3 discourse (413
  under other directives) and 2 h5bp-ci (a pattern with a lookahead).
- Zero pairs across all five series are `unsupported` by the checker.

## Replay of the differences on a real nginx

`replay` takes the pairs whose outcome changes in modeled locations, and sends the request of the checker to a
real nginx (`nginx:1.30.6`) serving V1 and to one serving V2, in the world of the request (files, client
address, credentials), with the machinery of `tests/test_nginx_replay.py`. Each configuration is first reduced to
its `http` level, with its includes expanded and the directives bound to a machine left out (`listen`, `ssl_*`,
logs, `user`, cache paths); none of them is modeled.

Of the 62 pairs of class (c), 61 are replayed (the other proxies to an address with a port, below). Each replayed
request falls in one class:

- **client-visible change reproduced**: nginx gives the answers of the model in V1 and in V2, and they differ;
- **no client-visible change, agrees**: nginx gives the answers of the model, and they are the same in V1 and V2
  (the outcome changes, for instance from one file to another, but the status and body that a client sees do not);
- **does not reproduce**: nginx gives another answer than the model in V1 or in V2.

| series | replayed | client-visible change reproduced | no client-visible change, agrees | does not reproduce |
|---|---|---|---|---|
| h5bp | 1 | 1 | 0 | 0 |
| mastodon | 5 | 5 | 0 | 0 |
| discourse | 55 | 37 | 18 | 0 |
| total | 61 | 43 | 18 | 0 |

Examples of reproduced changes: h5bp 072e63e3..c46faae7, `HEAD /.APPCACHE` with `404.html` present, 404 to the
file `404.html` with 404; mastodon c7bab331..a449ee86, `HEAD /emoji/` of 83,886,081 B, 413 to the file `500.html`
with 404; discourse c7243bd6..e8919df1, `/favicon.ico`, 404 to 204.

Every replayed request reproduces. Before the model answered 400 to a path with a null byte, 6 did not
(42 reproduced, 13 agreed). 5 were discourse requests whose path held a null byte (`/backups\x00/`, sent as
`%00`): nginx answers 400 to such a request before it selects a location, and the model answered 413 in V1
and V2. The model now answers 400 there too, and the checkers leave such paths out of the requests that they
range over (`docs/model-gap.md`, null bytes), so the checker gives other requests, such as `/backups\x01/`,
which nginx answers as the model does. The verdicts and classes of the 527 pairs are unchanged. The sixth, discourse
d7a46e17..c7081661, was `POST /uploads/.` of 10,485,761 B, a path that no client request produces, since
nginx resolves the trailing dot segment; the checkers now range over normalized paths only
(`docs/model-gap.md`, normalization), and the request of that pair is `POST /uploads/\x01.`, where nginx
answers 405 in V1 and 413 in V2, as the model does.

One more change of outcome (mastodon 49f57b55..514cd874, `proxy_pass http://127.0.0.1:3000` to
`proxy_pass http://backend`, where `backend` is `127.0.0.1:3000`) is not replayed: the replay serves backends
by upstream name. It is also a limit of the model, which compares upstreams by their text and does not read
`upstream` blocks, so it reports a change that no client sees. The 4 changes of h5bp-ci and 5 of discourse
that go to an opaque location are not in class (c) and are not replayed.

## Before and after

The first measurement, at the commit that adds this page, certified 114 of the 527 pairs (22 %). Most of the
rest was blocked by a few constructs, now modeled:

| construct | before | now |
|---|---|---|
| `return` first among the directives of the rewrite module at server level | the whole server opaque (h5bp default server, nextcloud HTTPS redirect, h5bp-ci) | modeled: every request gets that answer, before the body size is checked, as in nginx |
| `set $v constant` at server level, then `root $v` | the whole discourse server opaque | modeled: the constant is written into `root`, `alias` and `index` when it is set once, first |
| `location` nested in a prefix location | the whole server opaque | modeled when the selection is the same as with the nested locations at the top level (nested regular expressions tried first, `try_files` and handlers not inherited); else opaque, with the reason |
| `break` first among the directives of the rewrite module in a location | opaque | modeled: it stops nothing that is modeled |
| a regular expression with `$` or `^` inside an alternation (`\.php(?:$\|/)`) | the checker answered `unsupported` | the verified compiler takes the alternations apart; every nextcloud pair is answered |
| a named group (`(?<asset_path>.+)`) | the pattern stayed uninterpreted | interpreted, as a numbered group; its variable stays unmodeled |

| series | certified, first | certified, second | certified, third | of which (c), third |
|---|---|---|---|---|
| h5bp | 56 | 100 | 100 | 1 |
| h5bp-ci | 26 | 65 | 65 | 0 |
| discourse | 10 | 75 | 128 | 55 |
| mastodon | 22 | 22 | 22 | 6 |
| nextcloud, `--stock` | 0 | 15 | 15 | 0 |
| total | 114 (22 %) | 277 (53 %) | 330 (63 %) | 62 (12 %) |

The second measurement reported 277 certified answers without classes: 95 of class (a) and 182 certified
intents, of which at most 44 changed a modeled outcome in a modeled location (a review of its results; the
class was not recorded then). Its replay gave 33 requests, of which 28 matched the model: 18 client-visible changes
reproduced, 10 with the same answer in V1 and V2, and 5 not reproduced. The third gives 61 requests: 42, 13 and
6. The gain of the third measurement is in discourse, where a `location` nested in a regular expression location
is now modeled, and where the inference describes 53 more pairs.

The model also answers 400 to a path that does not start with `/`, as nginx does before it selects a
location: without it, the checker gave paths such as `.css` for regular expression locations, which no
client can send. The replay went from 6 changes, all exact, to 33, of which 28 are exact.

What stays unsupported, with the reason:

- `index` with a variable (nextcloud): the index file name depends on the request; not modeled.
- a `location` nested in a regular expression location, or nested locations under an `if` (discourse): the
  selection inside a regular expression location is not the same as at the top level, and is not modeled.
- `try_files` whose last parameter is a relative URI, or that uses captures (`$1.$2`, h5bp-ci): the internal
  redirect it makes is not modeled.
- patterns with a lookahead (`/\.(?!well-known\/)`, h5bp-ci): no verified automaton, so they stay
  uninterpreted oracles; changes they decide are reported, not certified.
- an anchor that stays inside a pattern and is not an unsatisfiable `$/` sequence: refused by the checker.
- absolute includes (`/etc/nginx/mime.types`) and the `sites-enabled/*` of h5bp: refused by the parser.

## Limits

- Five series from four projects, 527 pairs; the configurations are samples and templates that projects ship,
  not the configurations of production servers.
- The history is the date order of the commits that the GitHub API lists for the paths, not a first-parent
  history, and it does not follow renames of the files.
- The equivalence question gives one request per pair. The replay checks those requests only: 61 of them, in
  h5bp, mastodon and discourse.
- Class (b) is a certificate about text: the model does not interpret the directives that change, so it says
  nothing about what a client sees.
- The versions of h5bp that include `sites-enabled/*` would need a site linked there; they are counted as refused.
- The stock files come from the `nginx:1.30.6` image; a distribution package has others (`fastcgi.conf`,
  `snippets/`).
