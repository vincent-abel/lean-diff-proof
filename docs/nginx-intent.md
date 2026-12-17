# Nginx intents

An intent states what a change of configuration is meant to do. `lean-diff-proof verify nginx V1 V2 intent.yaml`
checks it. An nginx intent has one of two forms:

- `delta`: another body limit for one path (see `examples/nginx`);
- `changes`: a list of changes, each with the outcomes before and after. This page is about it.

## Example

```yaml
changes:
  - path: /api/upload
    body_larger_than: 4g
    body_up_to: 16g
    from: status 413
    to: proxy http://upload_service
  - path_prefix: /files/
    from: status 403
    to: proxy http://files
    except:
      - {client: 10.0.0.0/8}
  - path_prefix: /static/
    directives:
      removed: [expires 1h;]
      added: [expires 7d;]

security_invariants:
  - {path: /admin, unauthenticated_status: 401}
```

## Fields

At the top: `changes` (a non-empty list) and `security_invariants`, as with `delta`. If there are several servers,
an invariant needs a `server` index. An intent cannot have both `delta` and `changes`. Unknown keys are errors.

A change tests any of these fields. A field that is absent may have any value.

| key | value |
|---|---|
| `server` | a `server_name`, or the index of the server from 0, or a list of them |
| `path` | an exact path, or a list of them |
| `path_prefix` | the beginning of a path, or a list of them |
| `method` | the name of a method, or a list of them |
| `authenticated` | `true` or `false`: whether the request has valid credentials |
| `body_larger_than`, `body_up_to` | a size such as `1024`, `512k`, `10m` or `4g`; the second one is included |
| `client` | an IPv4 address or CIDR block, or a list of them |

With both `path` and `path_prefix`, a request matches if its path is among the first ones or starts with one of the
second ones. A `server_name` must designate one server, at the same position in V1 and V2. Paths are compared with
the normalized path of the request, as in the output of `extract`.

The other keys of a change:

| key | value |
|---|---|
| `from`, `to` | the outcome of V1 and the one of V2, or a list of outcomes when several are possible |
| `directives` | instead of `from` and `to`: the directives `removed` and `added`, when the outcome is the same |
| `except` | a list of groups of the fields above; the requests of any of them are not in the change |
| `partial` | `true` if some requests of the region may keep their outcome; `false` by default |

An outcome is one of:

| outcome | meaning |
|---|---|
| `proxy http://backend` | the request is passed to this upstream, as written in `proxy_pass` |
| `status 403` | nginx answers with this status |
| `file` | nginx serves any static file |
| `{file: /srv/www}` | nginx serves a file whose name starts with `/srv/www` |
| `{proxy: "http://backend", redirected: true}` | the same, after an internal redirect (`rewrite`, `try_files`, `index`, `error_page`); `false` for without one. `status` and `file` also accept it |

Without `redirected`, an internal redirect before the outcome does not matter.

## Meaning

The region of a change is the set of requests that its fields describe, less its exceptions. For every request
that a client can send, with any files on the disk and any answer of the patterns that are not interpreted:

1. in the region of each change, V1 gives an outcome of `from`;
2. in the region of each change, V2 gives an outcome of `to`;
3. each change has an effect on at least one request;
4. outside the union of the regions, V1 and V2 give the same outcome, under the same directives;
5. the security invariants hold in V2.

`from` and `to` have no outcome in common, so every request of the region changes.

**Static files.** What nginx does for a location with files depends on the disk. Its outcomes are a list, such as
`[file, status 301, status 403, status 404, status 405]`: 301 is the answer for the name of a directory, 403
for a directory without index, 405 for a method such as PUT. An internal redirect that leads to itself when a file is
missing gives HTTP 500.

**Partial changes.** The outcome may depend on something that no field shows: a file, a regular expression in the
middle of a prefix, or whether the request declares the size of its body (nginx checks a declared size first, and
does not check the other ones when it does not read the body). With `partial: true`, `from` and `to` may have common
outcomes, and one of these holds:

- V1 always gives an outcome of `from`, and V2 gives one of `from` or `to`;
- V2 always gives an outcome of `to`, and V1 gives one of `from` or `to`;
- `from` and `to` are each one upstream or one status, and every request that changes goes from the first to the second.

At least one request changes. This is a weaker claim, so it has to be written. The requests that keep their outcome
may have other directives, which the report of such a change does not list.

**Directives.** The model keeps the text of the directives that it does not interpret, such as `add_header` or
`proxy_read_timeout`. When two outcomes only differ by such a text, the change has `directives` instead of `from` and
`to`. The claim is that V1 and V2 give the same outcome, and have the same directives once the `removed` ones are left
out of V1 and the `added` ones out of V2. A directive that moves, for instance from a location to the server, is in
both lists. With `partial: true`, some requests may have the listed directives in both versions. Two kinds of text are not
directives of the file: `match ~ \.php$;` stands for the pattern of the location, on which captures depend, and
`match /api/;` for the path that `proxy_pass` replaces when it has a URI.

## Verification

Intents with `changes` are verified by the compiled checker (`docs/diffprove-check.md`), with the engines
`compiled` and `auto` (the default). With `--engine kernel`, the Lean kernel checks a certificate
of the compiled answer (`NginxCheck.ngVerdicts`, proved sound by `ngCertified_of`) when the certificate is
below the bounds of the section The kernel engine on the certificate checker of `docs/diffprove-check.md`,
and it also checks each counterexample. Locations with `root`, `try_files`, `error_page`, `index` or one
`rewrite` to a fixed URI are read by an abstract evaluation over every set of files (`NginxAbs`); an
obligation that it does not confirm, for instance behind a rewrite that keeps a capture, makes the answer
`unsupported`, never a wrong verdict. It decides both configurations of `examples/nginx` and 74 of the 83
fixtures within 60 s and 4 GB, with the verdict of the compiled checker on every obligation. The real configurations stay on `compiled`: their certificates are
far above the bounds.

The intent is translated and decided in Lean, by the request `nginx_intent` of the checker (section Nginx intents of
`docs/diffprove-check.md`). `DiffProve/Intent.lean` states its meaning, `Intent.NgIntent.Holds`: the outcome lists with
their file prefixes and `redirected`, the claims about directives, the three forms of `partial`, the exceptions and the
security invariants. `Cli.nginxIntent_complete` proves that, unless the answer is `unsupported`, it is `certified`
exactly when that meaning holds for every request that a client can send. Each claim is decided exactly: there are no
undecided claims any more, and the outcomes that the intent does not list are not compared with altered copies of the
versions. Each request that the checker gives is also evaluated again by the Python evaluator.

What stays in Python, and is trusted, is the reading of the YAML file and the resolution of its values to numbers:

- `nginx_changes.parse_intent` and its `_parse_*` functions, with `_overlap` (about 220 lines): the YAML file, the
  names of the servers, the sizes and the methods;
- `nginx_changes._answer_json`, `_header_json`, `_directive_tables` with `_directives_of`, `ChangesProblem.request`
  and `_limit` (about 115 lines): the request `nginx_intent` of `changes`, where a claim about directives becomes two
  tables that give the same number to the contexts whose directives are the same once the listed ones are left out;
- `frontends/nginx._resolve_delta`, `_delta_limits`, `_static_location`, `_resolve_invariants`,
  `NginxServer.select_definite` (about 65 lines), and the end of `symbolic.NginxProblem.__init__` (about 35 lines):
  the request `nginx_intent` of `delta`, with the context id and the body limit of the location that each claim names;
- `frontends/nginx.location_to_json`, which writes the two versions, as for the request `nginx`.

`nginx_changes._altered` and the comparisons with altered copies remain only in the inference, whose results are
verified as above.

Constructs outside the fragment of the checker are unsupported, never accepted. Two versions with another number of
servers cannot be matched, so `changes` does not cover them.

## Inference

```
lean-diff-proof infer nginx V1 V2 [--max-changes 40] [-o intent.yaml]
```

The command proposes an intent from two configurations. It describes what the change does, which may not be what was
intended: the file has to be reviewed. It is written only if the verification above certifies it.

Until no request changes outside the regions found, the inference takes such a request from the checker and
generalises it:

1. it starts from the class of the request: its server, the longest location path that holds its path, and its method,
   credentials, body size and address, between the bounds that the two versions name;
2. it collects all the outcomes of V1 and V2 for this class. If some requests of the class keep their outcome, the
   change is `partial`;
3. it adds, one field after the other, all the other classes for which the same statement holds. The paths of the
   locations that do not follow it become exceptions;
4. at the end, it removes the changes that the others cover.

The comments of the file are for the reviewer:

- each change names the locations that are selected in V1 and V2. They are found with sample requests: when
  several are involved, some may be missing;
- a warning lists the changes where requests without credentials are no longer refused, those where requests
  that got HTTP 403 are accepted, for instance after the removal of `deny`, and those that make a path reachable;
- a warning names each location of V2 that no request reaches, if it is new or if V1 reaches it.

When more than `--max-changes` changes are needed, the command fails and prints those found so far. It also fails,
with the reason, when the outcome of a location that changes is not modeled, or when no statement above describes a change.

## Limits

- A location whose directives are not modeled can stay in both versions, but it cannot be part of a change.
- No field tests a regular expression. A change in such a location is a partial change of the prefixes around it.
- Requests with a body over the limit often need a change of their own, because HTTP 413 hides the rest.
- The result is not the shortest one: it depends on the requests that the checker gives.
- The inference takes from one to ten seconds for a few changed locations.
