/-
  DiffProve.Http
  --------------
  Formal semantics of Nginx-style HTTP request processing.

  A configuration is evaluated for every environment: the files on disk, the client address and
  the answers of the regular expressions that are not interpreted are parameters of the request.
  They are the same for the two versions that a theorem compares.

  Models:
    - Location selection: exact (`=`), longest prefix, `^~`, regular expressions in file order.
      A pattern is interpreted by `DiffProve.Regex`, or it is an oracle of the request.
    - Phase order: `internal` (404), declared `Content-Length` over the limit (413), the rewrite
      directives (`rewrite`, `if`, `set`, `return`), the access phase (`allow`/`deny` 403,
      `auth_basic` 401, combined by `satisfy`), `try_files`, then the content: `proxy_pass` (413
      for a chunked body over the limit, discovered while reading it), a static file, an index
      file, or 404 (405 for a method that the static module does not accept)
    - `limit_except`, whose access rules replace those of the location for the other methods
    - `error_page`, and the other internal redirects: they select a location again, at most 10
      times, then the answer is 500
    - `client_max_body_size 0` as the absence of a limit (`maxBodyBytes := none`)
    - Context ids: every outcome carries the id of the configuration text that is in effect
      for it and that the model does not interpret. Two outcomes are equal only if these
      ids are equal too. Id 0 is the empty text.
    - Hops: every outcome also lists the internal redirects that led to it, each one with the id
      of the text that decided it. They determine the query string, the URI sent to a backend and
      the status that `error_page` gives to the answer.
    - Opaque locations, whose only outcome is `unmodeled ctx`
    - Several servers, the selected one being part of the request
  Assumptions: files and directories that exist are readable, and the clients use IPv4.
  The path of a request is `$uri`: the result of nginx's normalization (percent-decoding, dot
  segments, merged slashes) of the target that the client sends.
  The model is compared with a real nginx by `tests/test_nginx_differential.py`, and
  `docs/model-gap.md` lists its known limits.

  Main theorems:
    - `evalNginx_replace_congr`, `evalNginx_agree_congr`: O(1) congruence per replaced block, for
      servers without internal redirects
    - `evalNginx_reach_congr`: the same with internal redirects, from a finite set of abstract
      states that contains every place a redirect can lead to
    - `evalNginx_select_target_decide`: O(N) route selection, checked by `decide`
-/

import DiffProve.Regex

set_option linter.unusedSimpArgs false

namespace DiffProve.Http

inductive Method where
  | GET
  | POST
  | PUT
  | DELETE
  | HEAD
  | OPTIONS
  | PATCH
  | other (name : String)
  deriving DecidableEq, Repr

/-- The value of `$request_method`. -/
def Method.name : Method → String
  | GET => "GET"
  | POST => "POST"
  | PUT => "PUT"
  | DELETE => "DELETE"
  | HEAD => "HEAD"
  | OPTIONS => "OPTIONS"
  | PATCH => "PATCH"
  | other name => name

/-- The methods that the static module of nginx accepts, `POST` being refused later if there is
    a file. The other ones get a 405. -/
def Method.canRead (m : Method) : Bool := m = .GET || m = .HEAD || m = .POST

/-- What nginx reads outside its configuration and outside the request path. -/
class World where
  clientAddr : Nat               -- IPv4 address of the client, as a number
  fileExists : String → Bool     -- regular files
  dirExists  : String → Bool     -- directories, named without a trailing slash
  requestUri : String            -- `$request_uri`, the request target as sent, with its arguments
  regexAt    : Nat → String → Bool   -- `regexAt i uri`: pattern `i` matches a redirected URI

/-- Environment without any file. -/
instance : World := ⟨0, fun _ => false, fun _ => false, "/", fun _ _ => false⟩

/-- The facts about a request that nginx computes and that the model does not:
    which uninterpreted regular expressions match its path, and which server block was selected
    from the listen address and the Host header. Theorems over requests quantify over them, and
    over the `World`. -/
class RequestEnv where
  regex  : Nat → Bool   -- `regex i`: pattern number `i` matches the request path
  server : Nat          -- position of the selected server block in the configuration
  [world : World]

/-- Environment of a request literal that does not give one: no pattern matches, first server. -/
instance : RequestEnv := ⟨fun _ => false, 0⟩

structure HttpRequest where
  path     : String   -- normalized, as in `$uri`
  method   : Method
  bodySize : Nat      -- bytes
  hasAuth  : Bool     -- valid credentials are supplied
  hasContentLength : Bool   -- `false` for a chunked body, whose size is not declared
  [env : RequestEnv]

abbrev HttpRequest.regex (req : HttpRequest) : Nat → Bool := req.env.regex
abbrev HttpRequest.server (req : HttpRequest) : Nat := req.env.server
abbrev HttpRequest.world (req : HttpRequest) : World := req.env.world

/-- What caused an internal redirect. -/
inductive Cause where
  | rewrite
  | tryFiles
  | index
  | error (code : Nat)    -- `error_page` for this status
  deriving DecidableEq, Repr

structure Hop where
  ctx   : Nat      -- text of the directives that decided the redirect
  cause : Cause
  deriving DecidableEq, Repr

inductive HttpOutcome where
  | proxyPass (upstream : String) (ctx : Nat := 0) (via : List Hop := [])
  | status (code : Nat) (ctx : Nat := 0) (via : List Hop := [])
  | file (path : String) (ctx : Nat := 0) (via : List Hop := [])
  | unmodeled (ctx : Nat) (via : List Hop := [])
      -- whatever nginx does for this request under the text `ctx`
  deriving DecidableEq, Repr

/-- Modifier of a `location`. -/
inductive MatchKind where
  | plain               -- `location /path`
  | exact               -- `location = /path`
  | noRegex             -- `location ^~ /path`
  | regex (id : Nat)    -- `location ~ pattern` and `location ~* pattern`, not interpreted
  | pattern (r : Regex) (nocase : Bool)   -- the same, interpreted
  | named               -- `location @name`, never selected by a request path
  deriving DecidableEq, Repr

/-- `allow` or `deny`, for an inclusive range of addresses or for all of them. -/
structure AccessRule where
  allow : Bool
  range : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

/-- `limit_except`: the access settings of the methods that are not listed. -/
structure LimitExcept where
  methods     : List String
  rules       : List AccessRule
  requireAuth : Bool
  deriving DecidableEq, Repr

/-- `root dir`, or `alias dir` where `dir` replaces the first `strip` characters of the URI. -/
structure Root where
  dir   : String
  strip : Nat := 0
  deriving DecidableEq, Repr

/-- Part of a string with variables. -/
inductive Part where
  | lit (text : String)
  | capture (index : Nat)
  | uri
  | requestUri
  | method
  | var (name : String)      -- variable defined by `set`
  deriving DecidableEq, Repr

abbrev Template := List Part

/-- Condition of an `if`. -/
inductive Cond where
  | truthy (value : Template)             -- neither empty nor "0"
  | equal (value expected : Template)
  | search (value : Template) (r : Regex) (nocase : Bool)
  | file (path : Template)
  | dir (path : Template)
  | entry (path : Template)               -- `-e`
  deriving DecidableEq, Repr

inductive RewriteFlag where
  | next                                  -- no flag: the following directives are executed
  | last
  | stop                                  -- `break`
  | redirect (code : Nat) (ctx : Nat)     -- answer sent to the client
  deriving DecidableEq, Repr

/-- Rewrite directives, in the order of the file. -/
inductive Instr where
  | set (name : String) (value : Template)
  | ret (code : Nat) (ctx : Nat) (plain : Bool)   -- `plain`: `error_page` applies
  | branch (negated : Bool) (cond : Cond) (size : Nat)   -- `if`, followed by its `size` directives
  | rewrite (r : Regex) (replacement : Template) (flag : RewriteFlag)
  deriving DecidableEq, Repr

inductive Fallback where
  | code (status : Nat)
  | uri (value : Template)
  | named (name : String)
  deriving DecidableEq, Repr

structure TryFiles where
  candidates : List (Template × Bool)     -- `true` for a directory
  fallback   : Fallback
  deriving DecidableEq, Repr

inductive ErrorTarget where
  | uri (value : String)
  | named (name : String)
  | redirect (code : Nat) (ctx : Nat)     -- answer sent to the client
  deriving DecidableEq, Repr

structure ErrorPage where
  codes  : List Nat
  target : ErrorTarget
  deriving DecidableEq, Repr

/-- A simplified Nginx `location` block. -/
structure LocationBlock where
  pathPrefix   : String
  kind         : MatchKind := .plain
  maxBodyBytes : Option Nat := some 1048576   -- Nginx default: 1m; `none` = unlimited
  requireAuth  : Bool := false
  upstream     : Option String := none
  returnStatus : Option Nat := none
  isOpaque     : Bool := false                -- contains a directive that is not modeled
  ctx          : Nat := 0
  isInternal   : Bool := false
  rules        : List AccessRule := []
  satisfyAny   : Bool := false
  limitExcept  : Option LimitExcept := none
  program      : List Instr := []
  tryFiles     : Option TryFiles := none
  root         : Option Root := none          -- `none`: nothing is served from files
  index        : List String := ["index.html"]
  errorPages   : List ErrorPage := []
  hopCtx       : Nat := 0                     -- text of the directives that can redirect
  deriving DecidableEq, Repr

/-!
  1. Strings
  ----------
-/

/-- Pure, kernel-reducible string prefix check (avoids opaque `@[extern]` `String.startsWith`). -/
def strStartsWith (s pre : String) : Bool :=
  pre.toList.isPrefixOf s.toList

def endsWithSlash (s : String) : Bool :=
  match s.toList.getLast? with
  | some c => Nat.beq c.toNat 47
  | none => false

def dropTrailingSlashes (s : String) : String :=
  String.ofList (s.toList.reverse.dropWhile (fun c => Nat.beq c.toNat 47)).reverse

/-- The part of a URI before its arguments. -/
def withoutArgs (s : String) : String :=
  String.ofList (s.toList.takeWhile (fun c => !Nat.beq c.toNat 63))

/-- A path under `p` is also under every prefix of `p`. -/
theorem strStartsWith_trans {s p q : String} (hs : strStartsWith s p = true)
    (hp : strStartsWith p q = true) : strStartsWith s q = true := by
  unfold strStartsWith at *
  rw [List.isPrefixOf_iff_prefix] at *
  exact hp.trans hs

theorem strStartsWith_append (s t : String) : strStartsWith (s ++ t) s = true := by
  simp [strStartsWith]

theorem strStartsWith_empty (s : String) : strStartsWith s "" = true := by
  simp [strStartsWith]

theorem withoutArgs_startsWith {s h : String} (hs : strStartsWith s h = true) :
    strStartsWith (withoutArgs s) (withoutArgs h) = true := by
  unfold strStartsWith withoutArgs at *
  rw [List.isPrefixOf_iff_prefix] at *
  simp only [String.toList_ofList]
  obtain ⟨t, ht⟩ := hs
  rw [← ht, List.takeWhile_append]
  split
  · next hAll =>
    have : List.takeWhile (fun c => !Nat.beq c.toNat 63) h.toList = h.toList :=
      (List.takeWhile_prefix _).eq_of_length hAll
    rw [this]
    exact List.prefix_append _ _
  · exact List.prefix_refl _

/-- The last character of a concatenation is the one of its second part. -/
theorem endsWithSlash_append (s t : String) (ht : t.toList ≠ []) :
    endsWithSlash (s ++ t) = endsWithSlash t := by
  unfold endsWithSlash
  rw [String.toList_append, List.getLast?_append]
  cases h : t.toList.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp h) ht
  | some c => rfl

/-!
  2. Location selection
  ---------------------
-/

def LocationBlock.matchesExact (loc : LocationBlock) (path : String) : Bool :=
  match loc.kind with
  | .exact => path == loc.pathPrefix
  | _ => false

def LocationBlock.matchesPrefix (loc : LocationBlock) (path : String) : Bool :=
  match loc.kind with
  | .plain | .noRegex => strStartsWith path loc.pathPrefix
  | _ => false

def LocationBlock.matchesRegex (loc : LocationBlock) (path : String) (regex : Nat → Bool) : Bool :=
  match loc.kind with
  | .regex i => regex i
  | .pattern r nocase => r.test nocase path
  | _ => false

def LocationBlock.isNamed (loc : LocationBlock) (name : String) : Bool :=
  match loc.kind with
  | .named => loc.pathPrefix == name
  | _ => false

/-- Whether the location can be selected for a path, other locations being ignored. -/
def LocationBlock.matchesPath (loc : LocationBlock) (path : String) (regex : Nat → Bool) : Bool :=
  match loc.kind with
  | .plain | .noRegex => strStartsWith path loc.pathPrefix
  | .exact => path == loc.pathPrefix
  | .regex i => regex i
  | .pattern r nocase => r.test nocase path
  | .named => false

/-- Whether the location can be selected for the request, other locations being ignored. -/
def LocationBlock.matchesRequest (loc : LocationBlock) (req : HttpRequest) : Bool :=
  match loc.kind with
  | .plain | .noRegex => strStartsWith req.path loc.pathPrefix
  | .exact => req.path == loc.pathPrefix
  | .regex i => req.regex i
  | .pattern r nocase => r.test nocase req.path
  | .named => false

/-- Longest matching prefix location, starting from the candidate `best`. -/
def longestPrefix (path : String) :
    List LocationBlock → Option LocationBlock → Option LocationBlock
  | [], best => best
  | loc :: rest, best =>
    if loc.matchesPrefix path then
      match best with
      | none => longestPrefix path rest (some loc)
      | some b =>
        if loc.pathPrefix.length > b.pathPrefix.length then
          longestPrefix path rest (some loc)
        else
          longestPrefix path rest (some b)
    else
      longestPrefix path rest best

/-- First matching regular expression location, unless the remembered prefix is a `^~` one. -/
def selectRegex (locs : List LocationBlock) (path : String) (regex : Nat → Bool)
    (best : Option LocationBlock) : Option LocationBlock :=
  match best with
  | some b =>
    if b.kind = .noRegex then some b
    else
      match locs.find? (·.matchesRegex path regex) with
      | some loc => some loc
      | none => some b
  | none => locs.find? (·.matchesRegex path regex)

/-- Location selection: an exact match wins, then the longest prefix is remembered, then the
    regular expressions are tried in file order unless that prefix is a `^~` one. -/
def selectLocation (locs : List LocationBlock) (path : String) (regex : Nat → Bool) :
    Option LocationBlock :=
  match locs.find? (·.matchesExact path) with
  | some loc => some loc
  | none => selectRegex locs path regex (longestPrefix path locs none)

/-!
  3. Processing in one location
  -----------------------------
-/

/-- Whether a body of `size` bytes is over `limit` (`none` = unlimited). -/
def exceedsLimit (size : Nat) (limit : Option Nat) : Bool :=
  match limit with
  | none => false
  | some maxBytes => decide (size > maxBytes)

def AccessRule.covers (rule : AccessRule) (addr : Nat) : Bool :=
  match rule.range with
  | none => true
  | some (lo, hi) => decide (lo ≤ addr) && decide (addr ≤ hi)

/-- The verdict of the first rule that covers the address, if there is one. -/
def addressAllowed (addr : Nat) : List AccessRule → Option Bool
  | [] => none
  | rule :: rest => if rule.covers addr then some rule.allow else addressAllowed addr rest

/-- Access phase: the status of the refusal, if there is one. The address is checked first. With
    `satisfy any`, an accepted address or valid credentials are enough. -/
def refusal (verdict : Option Bool) (requireAuth hasAuth satisfyAny : Bool) : Option Nat :=
  if satisfyAny then
    if verdict = some true then none
    else if requireAuth then (if hasAuth then none else some 401)
    else if verdict = some false then some 403
    else none
  else if verdict = some false then some 403
  else if requireAuth && !hasAuth then some 401
  else none

def LocationBlock.refusal (loc : LocationBlock) (req : HttpRequest) (method : Method) : Option Nat :=
  match loc.limitExcept with
  | none =>
    Http.refusal (addressAllowed req.world.clientAddr loc.rules) loc.requireAuth req.hasAuth loc.satisfyAny
  | some l =>
    if l.methods.contains method.name then
      Http.refusal (addressAllowed req.world.clientAddr loc.rules) loc.requireAuth req.hasAuth loc.satisfyAny
    else
      Http.refusal (addressAllowed req.world.clientAddr l.rules) l.requireAuth req.hasAuth loc.satisfyAny

/-- Processing of a client request by a location that neither redirects internally nor serves
    files (`LocationBlock.isDirect`). An opaque location has the single outcome `unmodeled ctx`. -/
def LocationBlock.handle (loc : LocationBlock) (req : HttpRequest) : HttpOutcome :=
  if loc.isOpaque then
    HttpOutcome.unmodeled loc.ctx
  else if loc.isInternal then
    HttpOutcome.status 404 loc.ctx
  else if req.hasContentLength && exceedsLimit req.bodySize loc.maxBodyBytes then
    HttpOutcome.status 413 loc.ctx
  else
    match loc.returnStatus with
    | some code => HttpOutcome.status code loc.ctx
    | none =>
      match loc.refusal req req.method with
      | some code => HttpOutcome.status code loc.ctx
      | none =>
        match loc.upstream with
        | some u =>
          if !req.hasContentLength && exceedsLimit req.bodySize loc.maxBodyBytes then
            HttpOutcome.status 413 loc.ctx
          else
            HttpOutcome.proxyPass u loc.ctx
        | none => HttpOutcome.status (if req.method.canRead then 404 else 405) loc.ctx

def LocationBlock.isDirect (loc : LocationBlock) : Bool :=
  loc.isOpaque ||
    (loc.program.isEmpty && loc.tryFiles.isNone && loc.root.isNone && loc.errorPages.isEmpty)

/-- State of a request when a location is about to be selected for it. -/
structure State where
  uri        : String
  method     : Method
  name       : Option String := none    -- named location to enter
  isInternal : Bool := false            -- there was an internal redirect
  bodyDone   : Bool := false            -- a 413 was produced: the size is not checked any more
  errorUsed  : Bool := false            -- an `error_page` was applied: no other one is
  vars       : List (String × String) := []
  via        : List Hop := []           -- latest first

def State.init (req : HttpRequest) : State := { uri := req.path, method := req.method }

inductive Step where
  | done (outcome : HttpOutcome)
  | goto (next : State)

def Part.eval (req : HttpRequest) (method : Method) (uri : String) (vars : List (String × String))
    (captures : List (Nat × List Char)) : Part → String
  | .lit text => text
  | .capture i => Regex.capture captures i
  | .uri => uri
  | .requestUri => req.world.requestUri
  | .method => method.name
  | .var name =>
    match vars.find? (·.1 == name) with
    | some v => v.2
    | none => ""

def evalTemplate (req : HttpRequest) (method : Method) (uri : String)
    (vars : List (String × String)) (captures : List (Nat × List Char)) : Template → String
  | [] => ""
  | [part] => part.eval req method uri vars captures
  | part :: rest =>
    part.eval req method uri vars captures ++ evalTemplate req method uri vars captures rest

def isFile (w : World) (path : String) : Bool := !endsWithSlash path && w.fileExists path
def isDir (w : World) (path : String) : Bool := w.dirExists (dropTrailingSlashes path)
def isEntry (w : World) (path : String) : Bool := isFile w path || isDir w path

/-- State of the rewrite phase. -/
structure Frame where
  uri      : String
  vars     : List (String × String)
  changed  : Bool := false     -- a location has to be selected again
  rewrote  : Bool := false     -- a `rewrite` was applied
  taken    : Bool := false     -- inside an `if`, where `try_files` is not inherited

def Cond.eval (req : HttpRequest) (method : Method) (f : Frame) : Cond → Bool
  | .truthy v =>
    let value := evalTemplate req method f.uri f.vars [] v
    !(value == "" || value == "0")
  | .equal v e => evalTemplate req method f.uri f.vars [] v == evalTemplate req method f.uri f.vars [] e
  | .search v r nocase => r.test nocase (evalTemplate req method f.uri f.vars [] v)
  | .file p => isFile req.world (evalTemplate req method f.uri f.vars [] p)
  | .dir p => isDir req.world (evalTemplate req method f.uri f.vars [] p)
  | .entry p => isEntry req.world (evalTemplate req method f.uri f.vars [] p)

inductive ProgramResult where
  | stop (code : Nat) (ctx : Nat) (plain : Bool)
  | next (f : Frame)

/-- Rewrite phase. The first argument is the number of directives to skip. -/
def exec (req : HttpRequest) (method : Method) : Nat → List Instr → Frame → ProgramResult
  | _, [], f => .next f
  | skip + 1, _ :: rest, f => exec req method skip rest f
  | 0, .set name value :: rest, f =>
    exec req method 0 rest
      { f with vars := (name, evalTemplate req method f.uri f.vars [] value) :: f.vars }
  | 0, .ret code ctx plain :: _, _ => .stop code ctx plain
  | 0, .branch negated cond size :: rest, f =>
    if cond.eval req method f != negated then exec req method 0 rest { f with taken := true }
    else exec req method size rest f
  | 0, .rewrite r replacement flag :: rest, f =>
    match r.search false f.uri with
    | none => exec req method 0 rest f
    | some captures =>
      let uri := evalTemplate req method f.uri f.vars captures replacement
      match flag with
      | .next => exec req method 0 rest { f with uri := uri, changed := true, rewrote := true }
      | .last => .next { f with uri := uri, changed := true, rewrote := true }
      | .stop => .next { f with uri := uri, changed := false, rewrote := true }
      | .redirect code ctx => .stop code ctx false

/-- An answer with an error status: `error_page` applies, once per request. -/
def LocationBlock.fail (loc : LocationBlock) (s : State) (code : Nat) (ctx : Nat) : Step :=
  if s.errorUsed then .done (.status code ctx s.via)
  else
    match loc.errorPages.find? (·.codes.contains code) with
    | none => .done (.status code ctx s.via)
    | some page =>
      match page.target with
      | .redirect code' ctx' => .done (.status code' ctx' (⟨loc.hopCtx, .error code⟩ :: s.via))
      | .uri value =>
        .goto { s with
          uri := value, name := none, isInternal := true, errorUsed := true
          method := if s.method = .HEAD then .HEAD else .GET
          via := ⟨loc.hopCtx, .error code⟩ :: s.via }
      | .named name =>
        .goto { s with
          name := some name, isInternal := true, errorUsed := true
          via := ⟨loc.hopCtx, .error code⟩ :: s.via }

def Root.path (root : Root) (uri : String) : String :=
  root.dir ++ String.ofList (uri.toList.drop root.strip)

inductive IndexResult where
  | redirect (uri : String)
  | missingDir
  | noIndex

/-- Index file of the directory `uri`. The directory is checked after the first missing file. -/
def findIndex (w : World) (root : Root) (uri : String) : Bool → List String → IndexResult
  | _, [] => .noIndex
  | dirChecked, name :: rest =>
    if strStartsWith name "/" then .redirect name
    else if isEntry w (root.path uri ++ name) then .redirect (uri ++ name)
    else if dirChecked || isDir w (root.path uri) then findIndex w root uri true rest
    else .missingDir

/-- Index and static files. -/
def LocationBlock.serveFile (loc : LocationBlock) (req : HttpRequest) (root : Root) (s : State) : Step :=
  if !s.method.canRead then loc.fail s 405 loc.ctx
  else if endsWithSlash s.uri then
    match findIndex req.world root s.uri false loc.index with
    | .redirect uri =>
      .goto { s with
        uri := uri, name := none, isInternal := true, via := ⟨loc.hopCtx, .index⟩ :: s.via }
    | .missingDir => loc.fail s 404 loc.ctx
    | .noIndex => loc.fail s 403 loc.ctx
  else if isFile req.world (root.path s.uri) then
    if s.method = .POST then loc.fail s 405 loc.ctx
    else .done (.file (root.path s.uri) loc.ctx s.via)
  else if isDir req.world (root.path s.uri) then .done (.status 301 loc.ctx s.via)
  else loc.fail s 404 loc.ctx

def LocationBlock.content (loc : LocationBlock) (req : HttpRequest) (s : State) : Step :=
  match loc.upstream with
  | some u =>
    if !s.bodyDone && (!req.hasContentLength && exceedsLimit req.bodySize loc.maxBodyBytes) then
      loc.fail { s with bodyDone := true } 413 loc.ctx
    else .done (.proxyPass u loc.ctx s.via)
  | none =>
    match loc.root with
    | some root => loc.serveFile req root s
    | none => loc.fail s (if s.method.canRead then 404 else 405) loc.ctx

/-- Whether a candidate of `try_files`, whose value is `uri`, exists. `$uri` follows `alias`. -/
def candidateExists (w : World) (root : Root) (template : Template) (wantDir : Bool) (uri : String) : Bool :=
  let path := if template = [.uri] then root.path uri else root.dir ++ uri
  if wantDir then isDir w path else isFile w path

/-- The URI of the first candidate of `try_files` that exists. -/
def findCandidate (req : HttpRequest) (root : Root) (s : State) : List (Template × Bool) → Option String
  | [] => none
  | (template, wantDir) :: rest =>
    let uri := evalTemplate req s.method s.uri s.vars [] template
    if candidateExists req.world root template wantDir uri then some uri
    else findCandidate req root s rest

def LocationBlock.serve (loc : LocationBlock) (req : HttpRequest) (tryFiles : Option TryFiles)
    (s : State) : Step :=
  match tryFiles with
  | none => loc.content req s
  | some t =>
    match findCandidate req (loc.root.getD ⟨"html", 0⟩) s t.candidates with
    | some uri => loc.content req { s with uri := uri }
    | none =>
      match t.fallback with
      | .code code => loc.fail s code loc.ctx
      | .uri value =>
        .goto { s with
          uri := withoutArgs (evalTemplate req s.method s.uri s.vars [] value)
          name := none, isInternal := true, via := ⟨loc.hopCtx, .tryFiles⟩ :: s.via }
      | .named name =>
        .goto { s with name := some name, isInternal := true, via := ⟨loc.hopCtx, .tryFiles⟩ :: s.via }

def LocationBlock.afterRewrite (loc : LocationBlock) (req : HttpRequest) (s : State) (f : Frame) : Step :=
  let s' := { s with
    uri := f.uri, vars := f.vars
    via := if f.rewrote then ⟨loc.hopCtx, .rewrite⟩ :: s.via else s.via }
  if f.changed then .goto { s' with name := none, isInternal := true }
  else
    match loc.refusal req s.method with
    | some code => loc.fail s' code loc.ctx
    | none => loc.serve req (if f.taken then none else loc.tryFiles) s'

/-- Processing of a request in the selected location. A named location is entered after the checks
    of `internal` and of the declared size. -/
def LocationBlock.step (loc : LocationBlock) (req : HttpRequest) (s : State) : Step :=
  if loc.isOpaque then .done (.unmodeled loc.ctx s.via)
  else if s.name.isNone && (loc.isInternal && !s.isInternal) then loc.fail s 404 loc.ctx
  else if s.name.isNone && (!s.bodyDone &&
      (req.hasContentLength && exceedsLimit req.bodySize loc.maxBodyBytes)) then
    loc.fail { s with bodyDone := true } 413 loc.ctx
  else
    match loc.returnStatus with
    | some code => .done (.status code loc.ctx s.via)
    | none =>
      match exec req s.method 0 loc.program { uri := s.uri, vars := s.vars } with
      | .stop code ctx plain =>
        if plain then loc.fail s code ctx else .done (.status code ctx s.via)
      | .next f => loc.afterRewrite req s f

/-!
  4. Evaluation
  -------------
-/

/-- Answers of the uninterpreted patterns for the current URI. -/
def State.regex (s : State) (req : HttpRequest) : Nat → Bool :=
  if s.isInternal then fun i => req.world.regexAt i s.uri else req.regex

def selectState (locs : List LocationBlock) (req : HttpRequest) (s : State) : Option LocationBlock :=
  match s.name with
  | some name => locs.find? (·.isNamed name)
  | none => selectLocation locs s.uri (s.regex req)

/-- Evaluation with `left` internal redirects allowed. The next one is answered by 500. -/
def evalFrom (locs : List LocationBlock) (req : HttpRequest) (left : Nat) (s : State) : HttpOutcome :=
  match selectState locs req s with
  | none => .status (if s.name.isNone then 404 else 500) 0 s.via
  | some loc =>
    match loc.step req s with
    | .done outcome => outcome
    | .goto next =>
      match left with
      | 0 => .status 500 0 next.via
      | left + 1 => evalFrom locs req left next

def maxRedirects : Nat := 10

def evalNginx (locs : List LocationBlock) (req : HttpRequest) : HttpOutcome :=
  evalFrom locs req maxRedirects (State.init req)

/-- Evaluation of a server whose locations are all direct, see `evalNginx_direct`. -/
def evalDirect (locs : List LocationBlock) (req : HttpRequest) : HttpOutcome :=
  match selectLocation locs req.path req.regex with
  | none => HttpOutcome.status 404
  | some loc => loc.handle req

/-- nginx refuses with 400 a request whose path holds a null byte (`%00`), when it parses the
    request, before it selects a server or a location. No other byte is refused at that stage. -/
def hasNullByte (path : String) : Bool := path.toList.contains '\x00'

/-- Evaluation of a configuration with several servers. -/
def evalServers (servers : List (List LocationBlock)) (req : HttpRequest) : HttpOutcome :=
  if hasNullByte req.path then HttpOutcome.status 400 else
  match servers[req.server]? with
  | none => HttpOutcome.unmodeled 0
  | some locs => evalNginx locs req

theorem step_direct (loc : LocationBlock) (req : HttpRequest) (h : loc.isDirect = true) :
    loc.step req (State.init req) = .done (loc.handle req) := by
  unfold LocationBlock.isDirect at h
  unfold LocationBlock.step LocationBlock.handle State.init
  cases hOpaque : loc.isOpaque with
  | true => simp
  | false =>
    simp only [hOpaque, Bool.false_or, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨hProgram, hTry⟩, hRoot⟩, hPages⟩ := h
    simp only [hProgram, exec, LocationBlock.afterRewrite, LocationBlock.serve, LocationBlock.content,
      LocationBlock.fail, hTry, hRoot, hPages, List.find?_nil]
    simp
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · split <;> rfl
            · rfl

/-!
  5. Compositional differential congruence
  ----------------------------------------
  Two location lists that agree block by block (same match, same handling of the request
  where the block matches) give the same outcome.
-/

def LocationBlock.sameMatch (a b : LocationBlock) : Prop :=
  a.pathPrefix = b.pathPrefix ∧ a.kind = b.kind

/-- The lists differ by blocks with the same match, related by `E` when `M` says they match. -/
inductive LocsAgree (M : LocationBlock → Bool) (E : LocationBlock → LocationBlock → Prop) :
    List LocationBlock → List LocationBlock → Prop where
  | nil : LocsAgree M E [] []
  | swap {a b : LocationBlock} {t1 t2 : List LocationBlock} :
      a.sameMatch b → (M a = true → E a b) → LocsAgree M E t1 t2 →
      LocsAgree M E (a :: t1) (b :: t2)

/-- Same handling of a client request by direct locations. -/
def SameHandling (req : HttpRequest) (a b : LocationBlock) : Prop := a.handle req = b.handle req

abbrev RequestAgree (req : HttpRequest) : List LocationBlock → List LocationBlock → Prop :=
  LocsAgree (·.matchesRequest req) (SameHandling req)

theorem LocsAgree.append {M : LocationBlock → Bool} {E : LocationBlock → LocationBlock → Prop}
    (hE : ∀ a, E a a) (xs : List LocationBlock) {t1 t2 : List LocationBlock}
    (h : LocsAgree M E t1 t2) : LocsAgree M E (xs ++ t1) (xs ++ t2) := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact LocsAgree.swap ⟨rfl, rfl⟩ (fun _ => hE x) ih

theorem LocsAgree.refl {M : LocationBlock → Bool} {E : LocationBlock → LocationBlock → Prop}
    (hE : ∀ a, E a a) (xs : List LocationBlock) : LocsAgree M E xs xs := by
  have h := LocsAgree.append (M := M) hE xs LocsAgree.nil
  simpa using h

theorem RequestAgree.append (req : HttpRequest) (xs : List LocationBlock)
    {t1 t2 : List LocationBlock} (h : RequestAgree req t1 t2) :
    RequestAgree req (xs ++ t1) (xs ++ t2) :=
  LocsAgree.append (E := SameHandling req) (fun _ => rfl) xs h

theorem RequestAgree.refl (req : HttpRequest) (xs : List LocationBlock) : RequestAgree req xs xs :=
  LocsAgree.refl (E := SameHandling req) (fun _ => rfl) xs

/-- Both selections fail, or they give blocks with the same match that are related by `E`. -/
def SelAgree (E : LocationBlock → LocationBlock → Prop) :
    Option LocationBlock → Option LocationBlock → Prop
  | none, none => True
  | some a, some b => a.sameMatch b ∧ E a b
  | _, _ => False

theorem SelAgree.of_eq {E : LocationBlock → LocationBlock → Prop} (hE : ∀ a, E a a)
    {o1 o2 : Option LocationBlock} (h : o1 = o2) : SelAgree E o1 o2 := by
  subst h
  cases o1 with
  | none => trivial
  | some a => exact ⟨⟨rfl, rfl⟩, hE a⟩

theorem find_agree {M : LocationBlock → Bool} {E : LocationBlock → LocationBlock → Prop}
    (p : LocationBlock → Bool)
    (hCongr : ∀ a b : LocationBlock, a.sameMatch b → p a = p b)
    (hMatch : ∀ a : LocationBlock, p a = true → M a = true)
    {l1 l2 : List LocationBlock} (h : LocsAgree M E l1 l2) :
    SelAgree E (l1.find? p) (l2.find? p) := by
  induction h with
  | nil => trivial
  | @swap a b t1 t2 hSame hHandle _ ih =>
    have hp := hCongr a b hSame
    cases ha : p a with
    | true =>
      rw [List.find?_cons_of_pos ha, List.find?_cons_of_pos (hp ▸ ha)]
      exact ⟨hSame, hHandle (hMatch a ha)⟩
    | false =>
      have hb : p b = false := hp ▸ ha
      rw [List.find?_cons_of_neg (by simp [ha]), List.find?_cons_of_neg (by simp [hb])]
      exact ih

theorem matchesPrefix_path (loc : LocationBlock) (path : String) (regex : Nat → Bool)
    (h : loc.matchesPrefix path = true) : loc.matchesPath path regex = true := by
  unfold LocationBlock.matchesPrefix at h
  unfold LocationBlock.matchesPath
  split at h <;> simp_all

theorem matchesExact_path (loc : LocationBlock) (path : String) (regex : Nat → Bool)
    (h : loc.matchesExact path = true) : loc.matchesPath path regex = true := by
  unfold LocationBlock.matchesExact at h
  unfold LocationBlock.matchesPath
  split at h <;> simp_all

theorem matchesRegex_path (loc : LocationBlock) (path : String) (regex : Nat → Bool)
    (h : loc.matchesRegex path regex = true) : loc.matchesPath path regex = true := by
  unfold LocationBlock.matchesRegex at h
  unfold LocationBlock.matchesPath
  split at h <;> simp_all

theorem longestPrefix_agree {E : LocationBlock → LocationBlock → Prop} (path : String)
    (regex : Nat → Bool) {l1 l2 : List LocationBlock}
    (h : LocsAgree (·.matchesPath path regex) E l1 l2) :
    ∀ {best1 best2 : Option LocationBlock}, SelAgree E best1 best2 →
      SelAgree E (longestPrefix path l1 best1) (longestPrefix path l2 best2) := by
  induction h with
  | nil => intro _ _ hBest; exact hBest
  | @swap a b t1 t2 hSame hHandle _ ih =>
    intro best1 best2 hBest
    have hMatch : a.matchesPrefix path = b.matchesPrefix path := by
      unfold LocationBlock.matchesPrefix
      rw [hSame.1, hSame.2]
    simp only [longestPrefix]
    rw [← hMatch]
    split
    · next ha =>
      have hab : SelAgree E (some a) (some b) :=
        ⟨hSame, hHandle (matchesPrefix_path a path regex ha)⟩
      cases best1 with
      | none =>
        cases best2 with
        | none => exact ih hab
        | some y => exact hBest.elim
      | some x =>
        cases best2 with
        | none => exact hBest.elim
        | some y =>
          have hPath : x.pathPrefix = y.pathPrefix := hBest.1.1
          dsimp only
          rw [← hSame.1, ← hPath]
          split
          · exact ih hab
          · exact ih hBest
    · exact ih hBest

theorem selectLocation_agree {E : LocationBlock → LocationBlock → Prop} (path : String)
    (regex : Nat → Bool) {l1 l2 : List LocationBlock}
    (h : LocsAgree (·.matchesPath path regex) E l1 l2) :
    SelAgree E (selectLocation l1 path regex) (selectLocation l2 path regex) := by
  have hExact := find_agree (·.matchesExact path)
    (by intro a b hs; simp only [LocationBlock.matchesExact]; rw [hs.1, hs.2])
    (fun a => matchesExact_path a path regex) h
  have hRegex := find_agree (·.matchesRegex path regex)
    (by intro a b hs; simp only [LocationBlock.matchesRegex]; rw [hs.2])
    (fun a => matchesRegex_path a path regex) h
  have hPrefix := longestPrefix_agree path regex h (best1 := none) (best2 := none) trivial
  unfold selectLocation
  revert hExact hRegex hPrefix
  generalize l1.find? (·.matchesExact path) = e1
  generalize l2.find? (·.matchesExact path) = e2
  generalize longestPrefix path l1 none = p1
  generalize longestPrefix path l2 none = p2
  unfold selectRegex
  generalize l1.find? (·.matchesRegex path regex) = r1
  generalize l2.find? (·.matchesRegex path regex) = r2
  intro hExact hRegex hPrefix
  cases e1 with
  | some a =>
    cases e2 with
    | some b => exact hExact
    | none => exact hExact.elim
  | none =>
    cases e2 with
    | some b => exact hExact.elim
    | none =>
      cases p1 with
      | none =>
        cases p2 with
        | none => exact hRegex
        | some y => exact hPrefix.elim
      | some x =>
        cases p2 with
        | none => exact hPrefix.elim
        | some y =>
          have hKind : x.kind = y.kind := hPrefix.1.2
          dsimp only
          rw [← hKind]
          split
          · exact hPrefix
          · cases r1 with
            | none =>
              cases r2 with
              | none => exact hPrefix
              | some b => exact hRegex.elim
            | some a =>
              cases r2 with
              | none => exact hRegex.elim
              | some b => exact hRegex

theorem find_mem_direct {locs : List LocationBlock} (h : locs.all (·.isDirect) = true)
    {loc : LocationBlock} (hMem : loc ∈ locs) : loc.isDirect = true :=
  List.all_eq_true.mp h loc hMem

theorem longestPrefix_mem (path : String) (locs : List LocationBlock) :
    ∀ (best : Option LocationBlock) (loc : LocationBlock),
      longestPrefix path locs best = some loc → loc ∈ locs ∨ best = some loc := by
  induction locs with
  | nil => intro best loc h; exact Or.inr h
  | cons x xs ih =>
    intro best loc h
    simp only [longestPrefix] at h
    split at h
    · split at h
      · rcases ih _ _ h with hm | hb
        · exact Or.inl (List.mem_cons_of_mem _ hm)
        · cases hb; exact Or.inl (List.mem_cons_self ..)
      · split at h
        · rcases ih _ _ h with hm | hb
          · exact Or.inl (List.mem_cons_of_mem _ hm)
          · cases hb; exact Or.inl (List.mem_cons_self ..)
        · rcases ih _ _ h with hm | hb
          · exact Or.inl (List.mem_cons_of_mem _ hm)
          · exact Or.inr hb
    · rcases ih _ _ h with hm | hb
      · exact Or.inl (List.mem_cons_of_mem _ hm)
      · exact Or.inr hb

theorem selectLocation_mem {locs : List LocationBlock} {path : String} {regex : Nat → Bool}
    {loc : LocationBlock} (h : selectLocation locs path regex = some loc) : loc ∈ locs := by
  unfold selectLocation at h
  split at h
  · next hFind => cases h; exact List.mem_of_find?_eq_some hFind
  · unfold selectRegex at h
    split at h
    · next b hLongest =>
      have hb : b ∈ locs := by
        rcases longestPrefix_mem path locs none b hLongest with hm | hn
        · exact hm
        · cases hn
      split at h
      · cases h; exact hb
      · split at h
        · next hFind => cases h; exact List.mem_of_find?_eq_some hFind
        · cases h; exact hb
    · exact List.mem_of_find?_eq_some h

theorem selectState_mem {locs : List LocationBlock} {req : HttpRequest} {s : State}
    {loc : LocationBlock} (h : selectState locs req s = some loc) : loc ∈ locs := by
  unfold selectState at h
  split at h
  · exact List.mem_of_find?_eq_some h
  · exact selectLocation_mem h

theorem evalNginx_direct (locs : List LocationBlock) (req : HttpRequest)
    (h : locs.all (·.isDirect) = true) : evalNginx locs req = evalDirect locs req := by
  unfold evalNginx evalDirect evalFrom maxRedirects
  have hSel : selectState locs req (State.init req) = selectLocation locs req.path req.regex := rfl
  rw [hSel]
  cases hLoc : selectLocation locs req.path req.regex with
  | none => rfl
  | some loc =>
    simp only [step_direct loc req (find_mem_direct h (selectLocation_mem hLoc))]

theorem evalNginx_agree_congr (req : HttpRequest) {l1 l2 : List LocationBlock}
    (h1 : l1.all (·.isDirect) = true) (h2 : l2.all (·.isDirect) = true)
    (h : RequestAgree req l1 l2) : evalNginx l1 req = evalNginx l2 req := by
  have hSel := selectLocation_agree (E := SameHandling req) req.path req.regex h
  rw [evalNginx_direct l1 req h1, evalNginx_direct l2 req h2]
  unfold evalDirect
  revert hSel
  generalize selectLocation l1 req.path req.regex = s1
  generalize selectLocation l2 req.path req.regex = s2
  intro hSel
  cases s1 with
  | none =>
    cases s2 with
    | none => rfl
    | some b => exact hSel.elim
  | some a =>
    cases s2 with
    | none => exact hSel.elim
    | some b => exact hSel.2

/-- Replacing one block by another one with the same match preserves the outcome of every
    request that the two blocks handle alike. -/
theorem evalNginx_replace_congr
    (pre suf : List LocationBlock) (l1 l2 : LocationBlock) (req : HttpRequest)
    (hDirect1 : (pre ++ (l1 :: suf)).all (·.isDirect) = true)
    (hDirect2 : (pre ++ (l2 :: suf)).all (·.isDirect) = true)
    (hSame : l1.sameMatch l2)
    (hHandle : l1.matchesRequest req = true → l1.handle req = l2.handle req) :
    evalNginx (pre ++ (l1 :: suf)) req = evalNginx (pre ++ (l2 :: suf)) req :=
  evalNginx_agree_congr req hDirect1 hDirect2
    (LocsAgree.append (E := SameHandling req) (fun _ => rfl) pre
      (LocsAgree.swap hSame hHandle (LocsAgree.refl (E := SameHandling req) (fun _ => rfl) suf)))

/-- `ServersAgree req n s1 s2`: the servers at positions `n`, `n + 1`, ... handle `req` alike
    whenever they are the ones selected for it. -/
inductive ServersAgree (req : HttpRequest) :
    Nat → List (List LocationBlock) → List (List LocationBlock) → Prop where
  | nil {n : Nat} : ServersAgree req n [] []
  | cons {n : Nat} {a b : List LocationBlock} {t1 t2 : List (List LocationBlock)} :
      (req.server = n → evalNginx a req = evalNginx b req) →
      ServersAgree req (n + 1) t1 t2 → ServersAgree req n (a :: t1) (b :: t2)

theorem evalServers_agree_aux (req : HttpRequest) {n : Nat} {s1 s2 : List (List LocationBlock)}
    (h : ServersAgree req n s1 s2) :
    ∀ i, req.server = n + i →
      (match s1[i]? with | none => HttpOutcome.unmodeled 0 | some locs => evalNginx locs req) =
      (match s2[i]? with | none => HttpOutcome.unmodeled 0 | some locs => evalNginx locs req) := by
  induction h with
  | nil => intro i _; rfl
  | cons hHead _ ih =>
    intro i hi
    cases i with
    | zero => simpa using hHead (by simpa using hi)
    | succ j => simpa using ih j (by omega)

theorem evalServers_agree_congr (req : HttpRequest) {s1 s2 : List (List LocationBlock)}
    (h : ServersAgree req 0 s1 s2) : evalServers s1 req = evalServers s2 req := by
  unfold evalServers
  split
  · rfl
  · exact evalServers_agree_aux req h req.server (by simp)

/-!
  6. O(N) decidable route selection
  ---------------------------------
  `selectDefinite` computes the selected location when it does not depend on an uninterpreted
  regular expression. It evaluates on literals, so `decide` settles the premise of
  `evalNginx_select_target_decide`.
-/

/-- First interpreted pattern that matches, or the outer `none` if an uninterpreted one comes
    before it. -/
def firstPattern (path : String) : List LocationBlock → Option (Option LocationBlock)
  | [] => some none
  | loc :: rest =>
    match loc.kind with
    | .regex _ => none
    | .pattern r nocase => if r.test nocase path then some (some loc) else firstPattern path rest
    | _ => firstPattern path rest

def selectDefinite (locs : List LocationBlock) (path : String) : Option LocationBlock :=
  match locs.find? (·.matchesExact path) with
  | some loc => some loc
  | none =>
    match longestPrefix path locs none with
    | none => (firstPattern path locs).getD none
    | some b =>
      if b.kind = .noRegex then some b
      else
        match firstPattern path locs with
        | none => none
        | some none => some b
        | some (some loc) => some loc

theorem firstPattern_find (path : String) (regex : Nat → Bool) (locs : List LocationBlock) :
    ∀ r, firstPattern path locs = some r → locs.find? (·.matchesRegex path regex) = r := by
  induction locs with
  | nil => intro r h; cases h; rfl
  | cons loc rest ih =>
    intro r h
    simp only [firstPattern] at h
    split at h
    · cases h
    · next p nocase hKind =>
      split at h
      · next hTest =>
        cases h
        exact List.find?_cons_of_pos (by simp [LocationBlock.matchesRegex, hKind, hTest])
      · next hTest =>
        rw [List.find?_cons_of_neg (by simp [LocationBlock.matchesRegex, hKind, hTest])]
        exact ih r h
    · next hNotRegex hNotPattern =>
      rw [List.find?_cons_of_neg ?_]
      · exact ih r h
      · unfold LocationBlock.matchesRegex
        split <;> simp_all

theorem selectLocation_of_definite (locs : List LocationBlock) (path : String)
    (target : LocationBlock) (h : selectDefinite locs path = some target) (regex : Nat → Bool) :
    selectLocation locs path regex = some target := by
  unfold selectDefinite at h
  unfold selectLocation
  split at h
  · exact h
  · unfold selectRegex
    split at h
    · next hLongest =>
      rw [hLongest]
      dsimp only
      cases hFirst : firstPattern path locs with
      | none => rw [hFirst] at h; cases h
      | some r =>
        rw [hFirst] at h
        rw [firstPattern_find path regex locs r hFirst]
        exact h
    · next b hLongest =>
      rw [hLongest]
      dsimp only
      split at h
      · next hb => simp only [hb, ite_true]; exact h
      · next hb =>
        simp only [hb, ite_false]
        split at h
        · cases h
        · next hFirst => rw [firstPattern_find path regex locs _ hFirst]; exact h
        · next hFirst => rw [firstPattern_find path regex locs _ hFirst]; exact h

theorem evalNginx_select_target_decide
    (locs : List LocationBlock) (target : LocationBlock) (path : String) (req : HttpRequest)
    (hPath : req.path = path)
    (hSel : selectDefinite locs path = some target) (hDirect : target.isDirect = true) :
    evalNginx locs req = target.handle req := by
  have h := selectLocation_of_definite locs path target hSel req.regex
  have hState : selectState locs req (State.init req) = some target := by
    show selectLocation locs req.path req.regex = some target
    rw [hPath]; exact h
  unfold evalNginx evalFrom
  simp only [hState, step_direct target req hDirect]

/-- Outcome of the requests that are answered before any file or redirect is considered. -/
def LocationBlock.early (loc : LocationBlock) (req : HttpRequest) : Option HttpOutcome :=
  if req.hasContentLength && exceedsLimit req.bodySize loc.maxBodyBytes then
    some (HttpOutcome.status 413 loc.ctx)
  else
    match loc.returnStatus with
    | some code => some (HttpOutcome.status code loc.ctx)
    | none => (loc.refusal req req.method).map fun code => HttpOutcome.status code loc.ctx

/-- Nothing in the location changes the statuses of `early`: no rewrite directive, no
    `error_page` for them. -/
def LocationBlock.answersEarly (loc : LocationBlock) : Bool :=
  !loc.isOpaque && !loc.isInternal && loc.program.isEmpty &&
    loc.errorPages.all fun page => page.codes.all fun code => !([401, 403, 413].contains code)

theorem refusal_code (verdict : Option Bool) (requireAuth hasAuth satisfyAny : Bool) (code : Nat)
    (h : refusal verdict requireAuth hasAuth satisfyAny = some code) : code = 401 ∨ code = 403 := by
  unfold refusal at h
  repeat' split at h
  all_goals first
    | (injection h with h; subst h; simp)
    | cases h

theorem locationRefusal_code (loc : LocationBlock) (req : HttpRequest) (method : Method) (code : Nat)
    (h : loc.refusal req method = some code) : code = 401 ∨ code = 403 := by
  unfold LocationBlock.refusal at h
  split at h
  · exact refusal_code _ _ _ _ _ h
  · split at h
    · exact refusal_code _ _ _ _ _ h
    · exact refusal_code _ _ _ _ _ h

theorem fail_plain (loc : LocationBlock) (s : State) (code ctx : Nat)
    (hPages : (loc.errorPages.all fun page => page.codes.all fun c => !([401, 403, 413].contains c)) = true)
    (hCode : code = 401 ∨ code = 403 ∨ code = 413) :
    loc.fail s code ctx = .done (.status code ctx s.via) := by
  unfold LocationBlock.fail
  split
  · rfl
  · have hNone : loc.errorPages.find? (·.codes.contains code) = none := by
      rw [List.find?_eq_none]
      intro page hPage hIn
      have hCodes := List.all_eq_true.mp (List.all_eq_true.mp hPages page hPage) code
        (List.contains_iff_mem.mp hIn)
      rcases hCode with h | h | h <;> subst h <;> simp at hCodes
    rw [hNone]

theorem evalNginx_select_early
    (locs : List LocationBlock) (target : LocationBlock) (path : String) (req : HttpRequest)
    (outcome : HttpOutcome) (hPath : req.path = path)
    (hSel : selectDefinite locs path = some target) (hTarget : target.answersEarly = true)
    (h : target.early req = some outcome) : evalNginx locs req = outcome := by
  have hLoc := selectLocation_of_definite locs path target hSel req.regex
  have hState : selectState locs req (State.init req) = some target := by
    show selectLocation locs req.path req.regex = some target
    rw [hPath]; exact hLoc
  have hStep : target.step req (State.init req) = .done outcome := by
    unfold LocationBlock.answersEarly at hTarget
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hTarget
    obtain ⟨⟨⟨hOpaque, hInternal⟩, hProgram⟩, hPages⟩ := hTarget
    unfold LocationBlock.early at h
    unfold LocationBlock.step
    simp only [hOpaque, hInternal, hProgram, exec, State.init, Option.isNone_none, Bool.false_and,
      Bool.and_false, Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and]
    split at h
    · next hSize =>
      injection h with h
      simp only [hSize, ite_true]
      rw [fail_plain target _ _ _ hPages (Or.inr (Or.inr rfl))]
      exact congrArg Step.done h
    · next hSize =>
      simp only [hSize, Bool.false_eq_true, ite_false]
      split at h
      · next code hReturn =>
        injection h with h
        simp only [hReturn, h]
      · next hReturn =>
        simp only [hReturn, LocationBlock.afterRewrite, Bool.false_eq_true, ite_false]
        cases hRefusal : target.refusal req req.method with
        | none => rw [hRefusal] at h; cases h
        | some code =>
          rw [hRefusal] at h
          injection h with h
          have hCode := locationRefusal_code target req req.method code hRefusal
          simp only
          rw [fail_plain target _ _ _ hPages (by rcases hCode with h | h <;> simp [h])]
          exact congrArg Step.done h
  unfold evalNginx evalFrom
  simp only [hState, hStep]

/-- The server at position `k` handles the requests for which it is selected. -/
theorem evalServers_select (servers : List (List LocationBlock)) (locs : List LocationBlock)
    (k : Nat) (req : HttpRequest) (hServer : req.server = k) (hGet : servers[k]? = some locs)
    (hPath : hasNullByte req.path = false) :
    evalServers servers req = evalNginx locs req := by
  simp only [evalServers, hServer, hGet, hPath, Bool.false_eq_true, ite_false]

/-!
  7. Servers with internal redirects
  ----------------------------------
  An `AbsState` describes a set of states. `LocationBlock.targets` gives the abstract states that
  an internal redirect of the location can lead to, so a list that is closed under it contains
  every redirect of a server. A changed location is harmless if, in each of these states, either
  V1 and V2 select the same unchanged location, or the changed one can only match when it already
  matches the request path.
-/

inductive AbsUri where
  | request                        -- the request path
  | exactly (uri : String)
  | under (start : String)         -- any URI with this beginning
  | requestThen (suffix : String)  -- the request path followed by the suffix
  deriving DecidableEq, Repr

structure AbsState where
  name : Option String             -- named location to enter
  uri  : AbsUri
  deriving DecidableEq, Repr

def AbsUri.Holds (path : String) : AbsUri → String → Prop
  | .request, uri => uri = path
  | .exactly u, uri => uri = u
  | .under start, uri => strStartsWith uri start = true
  | .requestThen suffix, uri => uri = path ++ suffix

def AbsState.Holds (path : String) (a : AbsState) (s : State) : Prop :=
  s.name = a.name ∧ a.uri.Holds path s.uri

/-- URIs given by a template, or `none` for the current URI. -/
def templateUri : Template → Option AbsUri
  | [.uri] => none
  | [.lit text] => some (.exactly text)
  | .lit text :: _ => some (.under text)
  | _ => some (.under "")

def fallbackUri (value : Template) : AbsUri :=
  match templateUri value with
  | some (.exactly text) => .exactly (withoutArgs text)
  | some (.under text) => .under (withoutArgs text)
  | _ => .under ""

def rewriteUris (current : AbsUri) (program : List Instr) : List AbsUri :=
  program.filterMap fun
    | .rewrite _ replacement _ => some ((templateUri replacement).getD current)
    | _ => none

def candidateUris (tryFiles : Option TryFiles) : List AbsUri :=
  match tryFiles with
  | some t => t.candidates.filterMap fun c => templateUri c.1
  | none => []

def AbsUri.index (a : AbsUri) (name : String) : Option AbsUri :=
  if strStartsWith name "/" then some (.exactly name)
  else
    match a with
    | .request => some (.requestThen name)
    | .exactly uri => if endsWithSlash uri then some (.exactly (uri ++ name)) else none
    | .under start => some (.under start)
    | .requestThen suffix =>
      if suffix.toList = [] ∨ endsWithSlash suffix = true then some (.under "") else none

def LocationBlock.errorTargets (loc : LocationBlock) (uris : List AbsUri) : List AbsState :=
  loc.errorPages.flatMap fun page =>
    match page.target with
    | .uri value => [⟨none, .exactly value⟩]
    | .named name => uris.map (⟨some name, ·⟩)
    | .redirect _ _ => []

def LocationBlock.fallbackTargets (loc : LocationBlock) (uris : List AbsUri) : List AbsState :=
  match loc.tryFiles with
  | none => []
  | some t =>
    match t.fallback with
    | .code _ => []
    | .uri value => [⟨none, fallbackUri value⟩]
    | .named name => uris.map (⟨some name, ·⟩)

def LocationBlock.indexTargets (loc : LocationBlock) (uris : List AbsUri) : List AbsState :=
  if loc.root.isSome then
    uris.flatMap fun uri => loc.index.filterMap fun name => (uri.index name).map (⟨none, ·⟩)
  else []

/-- Every state that an internal redirect of the location can lead to. -/
def LocationBlock.targets (loc : LocationBlock) (a : AbsState) : List AbsState :=
  if loc.isOpaque then []
  else
    let rewritten := rewriteUris a.uri loc.program
    let uris := a.uri :: (rewritten ++ candidateUris loc.tryFiles)
    loc.errorTargets uris ++ (rewritten.map (⟨none, ·⟩) ++
      (loc.fallbackTargets uris ++ loc.indexTargets uris))

theorem templateUri_holds (req : HttpRequest) (method : Method) (uri : String)
    (vars : List (String × String)) (captures : List (Nat × List Char)) (path : String)
    (t : Template) :
    (templateUri t = none ∧ evalTemplate req method uri vars captures t = uri) ∨
    (∃ a, templateUri t = some a ∧ a.Holds path (evalTemplate req method uri vars captures t)) := by
  unfold templateUri
  split
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨_, rfl, rfl⟩
  · next text rest _ =>
    refine Or.inr ⟨_, rfl, ?_⟩
    cases rest with
    | nil =>
      show strStartsWith text text = true
      simp [strStartsWith]
    | cons p ps => exact strStartsWith_append text _
  · exact Or.inr ⟨_, rfl, strStartsWith_empty _⟩

theorem fallbackUri_holds (req : HttpRequest) (method : Method) (uri : String)
    (vars : List (String × String)) (path : String) (t : Template) :
    (fallbackUri t).Holds path (withoutArgs (evalTemplate req method uri vars [] t)) := by
  unfold fallbackUri
  rcases templateUri_holds req method uri vars [] path t with ⟨h, _⟩ | ⟨a, h, hHolds⟩
  · rw [h]; exact strStartsWith_empty _
  · rw [h]
    cases a with
    | request => exact strStartsWith_empty _
    | exactly text => exact congrArg withoutArgs hHolds
    | under text => exact withoutArgs_startsWith hHolds
    | requestThen suffix => exact strStartsWith_empty _

/-- What the rewrite phase can do to the URI. -/
def FrameUri (path : String) (start : AbsUri) (rewritten : List AbsUri) (f : Frame) : Prop :=
  (f.changed = false ∧ start.Holds path f.uri) ∨ ∃ a ∈ rewritten, a.Holds path f.uri

theorem exec_uri (req : HttpRequest) (method : Method) (path : String) (start : AbsUri)
    (all : List AbsUri) (program : List Instr) :
    ∀ (skip : Nat) (f f' : Frame), (∀ a ∈ rewriteUris start program, a ∈ all) →
      FrameUri path start all f → exec req method skip program f = .next f' →
      FrameUri path start all f' := by
  induction program with
  | nil =>
    intro skip f f' _ hf h
    have : f = f' := by
      cases skip <;> (simp only [exec] at h; injection h)
    exact this ▸ hf
  | cons instr rest ih =>
    intro skip f f' hSub hf h
    have hRest : ∀ a ∈ rewriteUris start rest, a ∈ all := by
      intro a ha
      apply hSub
      unfold rewriteUris at *
      rw [List.filterMap_cons]
      split
      · exact ha
      · exact List.mem_cons_of_mem _ ha
    cases skip with
    | succ skip => exact ih skip f f' hRest hf (by simpa only [exec] using h)
    | zero =>
      cases instr with
      | set name value =>
        simp only [exec] at h
        exact ih 0 _ f' hRest (by simpa only [FrameUri] using hf) h
      | ret code ctx plain => simp only [exec] at h; cases h
      | branch negated cond size =>
        simp only [exec] at h
        split at h
        · exact ih 0 _ f' hRest (by simpa only [FrameUri] using hf) h
        · exact ih size f f' hRest hf h
      | rewrite r replacement flag =>
        simp only [exec] at h
        split at h
        · exact ih 0 f f' hRest hf h
        · next captures _ =>
          have hHead : (templateUri replacement).getD start ∈ all := by
            apply hSub
            simp [rewriteUris]
          have hNew : ∃ a ∈ all,
              a.Holds path (evalTemplate req method f.uri f.vars captures replacement) := by
            rcases templateUri_holds req method f.uri f.vars captures path replacement with
              ⟨hNone, hEval⟩ | ⟨a, hSome, hHolds⟩
            · rw [hEval]
              rcases hf with ⟨_, hStart⟩ | hOld
              · exact ⟨start, by simpa [hNone] using hHead, hStart⟩
              · exact hOld
            · exact ⟨a, by simpa [hSome] using hHead, hHolds⟩
          cases flag with
          | next => exact ih 0 _ f' hRest (Or.inr hNew) h
          | last => injection h with h; subst h; exact Or.inr hNew
          | stop => injection h with h; subst h; exact Or.inr hNew
          | redirect code ctx => cases h

/-- The list contains the current URI of the state. -/
def HasUri (path : String) (uris : List AbsUri) (uri : String) : Prop :=
  ∃ a ∈ uris, a.Holds path uri

/-- The state was reached by an internal redirect and is described by the list. -/
def HasState (path : String) (states : List AbsState) (s : State) : Prop :=
  s.isInternal = true ∧ ∃ a ∈ states, a.Holds path s

theorem HasState.left {path : String} {xs ys : List AbsState} {s : State}
    (h : HasState path xs s) : HasState path (xs ++ ys) s := by
  obtain ⟨hInt, a, ha, hs⟩ := h
  exact ⟨hInt, a, List.mem_append_left _ ha, hs⟩

theorem HasState.right {path : String} {xs ys : List AbsState} {s : State}
    (h : HasState path ys s) : HasState path (xs ++ ys) s := by
  obtain ⟨hInt, a, ha, hs⟩ := h
  exact ⟨hInt, a, List.mem_append_right _ ha, hs⟩

theorem fail_target (loc : LocationBlock) (path : String) (uris : List AbsUri) (s s' : State)
    (code ctx : Nat) (hUri : HasUri path uris s.uri) (h : loc.fail s code ctx = .goto s') :
    HasState path (loc.errorTargets uris) s' := by
  unfold LocationBlock.fail at h
  split at h
  · cases h
  · split at h
    · cases h
    · next page hPage =>
      have hMem := List.mem_of_find?_eq_some hPage
      split at h
      · cases h
      · next value hTarget =>
        injection h with h
        subst h
        refine ⟨rfl, ⟨none, .exactly value⟩, ?_, rfl, rfl⟩
        unfold LocationBlock.errorTargets
        rw [List.mem_flatMap]
        exact ⟨page, hMem, by rw [hTarget]; simp⟩
      · next name hTarget =>
        injection h with h
        subst h
        obtain ⟨a, ha, hHolds⟩ := hUri
        refine ⟨rfl, ⟨some name, a⟩, ?_, rfl, hHolds⟩
        unfold LocationBlock.errorTargets
        rw [List.mem_flatMap]
        exact ⟨page, hMem, by rw [hTarget]; exact List.mem_map.mpr ⟨a, ha, rfl⟩⟩

theorem findIndex_uri (w : World) (root : Root) (path uri : String) (a : AbsUri)
    (hHolds : a.Holds path uri) (hSlash : endsWithSlash uri = true) (names : List String) :
    ∀ (checked : Bool) (u : String), findIndex w root uri checked names = .redirect u →
      ∃ name ∈ names, ∃ a', a.index name = some a' ∧ a'.Holds path u := by
  induction names with
  | nil => intro checked u h; cases h
  | cons name rest ih =>
    intro checked u h
    simp only [findIndex] at h
    split at h
    · next hAbs =>
      injection h with h
      exact ⟨name, List.mem_cons_self .., .exactly name, by simp [AbsUri.index, hAbs], h.symm⟩
    · next hAbs =>
      split at h
      · injection h with h
        subst h
        refine ⟨name, List.mem_cons_self .., ?_⟩
        unfold AbsUri.index
        cases a with
        | request =>
          have : uri = path := hHolds
          exact ⟨.requestThen name, by simp [hAbs], by rw [this]; rfl⟩
        | exactly v =>
          have : uri = v := hHolds
          exact ⟨.exactly (v ++ name), by simp [hAbs, ← this, hSlash], by rw [this]; rfl⟩
        | under start =>
          exact ⟨.under start, by simp [hAbs],
            strStartsWith_trans (strStartsWith_append uri name) hHolds⟩
        | requestThen suffix =>
          have hUri : uri = path ++ suffix := hHolds
          refine ⟨.under "", ?_, strStartsWith_empty _⟩
          have : suffix.toList = [] ∨ endsWithSlash suffix = true := by
            by_cases hNil : suffix.toList = []
            · exact Or.inl hNil
            · refine Or.inr ?_
              rw [← endsWithSlash_append path suffix hNil, ← hUri]
              exact hSlash
          simp only [hAbs, this, ite_true]
          rfl
      · split at h
        · obtain ⟨n, hn, a', hIndex, hu⟩ := ih true u h
          exact ⟨n, List.mem_cons_of_mem _ hn, a', hIndex, hu⟩
        · cases h

theorem serveFile_target (loc : LocationBlock) (req : HttpRequest) (root : Root) (path : String)
    (uris : List AbsUri) (s s' : State) (hRoot : loc.root = some root)
    (hUri : HasUri path uris s.uri) (h : loc.serveFile req root s = .goto s') :
    HasState path (loc.errorTargets uris) s' ∨ HasState path (loc.indexTargets uris) s' := by
  unfold LocationBlock.serveFile at h
  split at h
  · exact Or.inl (fail_target loc path uris s s' _ _ hUri h)
  · split at h
    · next hSlash =>
      split at h
      · next u hIndex =>
        injection h with h
        subst h
        obtain ⟨a, ha, hHolds⟩ := hUri
        obtain ⟨name, hName, a', hAbs, hu⟩ :=
          findIndex_uri req.world root path s.uri a hHolds hSlash loc.index false u hIndex
        refine Or.inr ⟨rfl, ⟨none, a'⟩, ?_, rfl, hu⟩
        unfold LocationBlock.indexTargets
        simp only [hRoot, Option.isSome_some, ite_true]
        rw [List.mem_flatMap]
        exact ⟨a, ha, List.mem_filterMap.mpr ⟨name, hName, by rw [hAbs]; rfl⟩⟩
      · exact Or.inl (fail_target loc path uris s s' _ _ hUri h)
      · exact Or.inl (fail_target loc path uris s s' _ _ hUri h)
    · split at h
      · split at h
        · exact Or.inl (fail_target loc path uris s s' _ _ hUri h)
        · cases h
      · split at h
        · cases h
        · exact Or.inl (fail_target loc path uris s s' _ _ hUri h)

theorem content_target (loc : LocationBlock) (req : HttpRequest) (path : String)
    (uris : List AbsUri) (s s' : State) (hUri : HasUri path uris s.uri)
    (h : loc.content req s = .goto s') :
    HasState path (loc.errorTargets uris) s' ∨ HasState path (loc.indexTargets uris) s' := by
  unfold LocationBlock.content at h
  split at h
  · split at h
    · refine Or.inl (fail_target loc path uris _ s' _ _ ?_ h)
      exact hUri
    · cases h
  · split at h
    · next root hRoot => exact serveFile_target loc req root path uris s s' hRoot hUri h
    · exact Or.inl (fail_target loc path uris s s' _ _ hUri h)

theorem findCandidate_uri (req : HttpRequest) (root : Root) (path : String) (s : State)
    (candidates : List (Template × Bool)) :
    ∀ u, findCandidate req root s candidates = some u →
      u = s.uri ∨ HasUri path (candidates.filterMap fun c => templateUri c.1) u := by
  induction candidates with
  | nil => intro u h; cases h
  | cons c rest ih =>
    obtain ⟨template, wantDir⟩ := c
    intro u h
    simp only [findCandidate] at h
    split at h
    · injection h with h
      subst h
      rcases templateUri_holds req s.method s.uri s.vars [] path template with
        ⟨_, hEval⟩ | ⟨a, hSome, hHolds⟩
      · exact Or.inl hEval
      · exact Or.inr ⟨a, by simp [hSome], hHolds⟩
    · rcases ih u h with hSame | ⟨a, ha, hHolds⟩
      · exact Or.inl hSame
      · refine Or.inr ⟨a, ?_, hHolds⟩
        rw [List.filterMap_cons]
        split
        · exact ha
        · exact List.mem_cons_of_mem _ ha

/-- States after the access phase, when `uris` contains the candidates of `try_files`. -/
theorem serve_target (loc : LocationBlock) (req : HttpRequest) (path : String)
    (uris : List AbsUri) (tryFiles : Option TryFiles) (s s' : State)
    (hTry : tryFiles = none ∨ tryFiles = loc.tryFiles)
    (hCandidates : ∀ a ∈ candidateUris loc.tryFiles, a ∈ uris)
    (hUri : HasUri path uris s.uri) (h : loc.serve req tryFiles s = .goto s') :
    HasState path (loc.errorTargets uris) s' ∨
      HasState path (loc.fallbackTargets uris ++ loc.indexTargets uris) s' := by
  have hContent : ∀ t : State, HasUri path uris t.uri → loc.content req t = .goto s' →
      HasState path (loc.errorTargets uris) s' ∨
        HasState path (loc.fallbackTargets uris ++ loc.indexTargets uris) s' := by
    intro t ht hc
    rcases content_target loc req path uris t s' ht hc with hl | hr
    · exact Or.inl hl
    · exact Or.inr hr.right
  unfold LocationBlock.serve at h
  split at h
  · exact hContent s hUri h
  · next t =>
    have hLoc : loc.tryFiles = some t := by
      rcases hTry with hNone | hSome
      · cases hNone
      · exact hSome.symm
    split at h
    · next u hFound =>
      refine hContent _ ?_ h
      rcases findCandidate_uri req _ path s t.candidates u hFound with hSame | ⟨a, ha, hHolds⟩
      · exact hSame ▸ hUri
      · exact ⟨a, hCandidates a (by simpa [candidateUris, hLoc] using ha), hHolds⟩
    · split at h
      · exact Or.inl (fail_target loc path uris s s' _ _ hUri h)
      · next value hFallback =>
        injection h with h
        subst h
        refine Or.inr (HasState.left ⟨rfl, ⟨none, fallbackUri value⟩, ?_, rfl, ?_⟩)
        · simp [LocationBlock.fallbackTargets, hLoc, hFallback]
        · exact fallbackUri_holds req s.method s.uri s.vars path value
      · next name hFallback =>
        injection h with h
        subst h
        obtain ⟨a, ha, hHolds⟩ := hUri
        refine Or.inr (HasState.left ⟨rfl, ⟨some name, a⟩, ?_, rfl, hHolds⟩)
        simp only [LocationBlock.fallbackTargets, hLoc, hFallback]
        exact List.mem_map.mpr ⟨a, ha, rfl⟩

/-- `targets` contains every internal redirect. -/
theorem step_target (loc : LocationBlock) (req : HttpRequest) (path : String) (a : AbsState)
    (s s' : State) (hs : a.Holds path s) (h : loc.step req s = .goto s') :
    HasState path (loc.targets a) s' := by
  unfold LocationBlock.targets
  unfold LocationBlock.step at h
  split at h
  · cases h
  · next hOpaque =>
    simp only [hOpaque]
    generalize hRewritten : rewriteUris a.uri loc.program = rewritten
    generalize hUris : a.uri :: (rewritten ++ candidateUris loc.tryFiles) = uris
    have hStart : HasUri path uris s.uri :=
      ⟨a.uri, by rw [← hUris]; exact List.mem_cons_self .., hs.2⟩
    have hFail : ∀ (t : State) (code ctx : Nat), HasUri path uris t.uri →
        loc.fail t code ctx = .goto s' →
        HasState path (loc.errorTargets uris ++ (rewritten.map (⟨none, ·⟩) ++
          (loc.fallbackTargets uris ++ loc.indexTargets uris))) s' :=
      fun t code ctx ht hf => (fail_target loc path uris t s' code ctx ht hf).left
    simp only [Bool.false_eq_true, ite_false]
    split at h
    · exact hFail _ _ _ (by exact hStart) h
    · split at h
      · exact hFail _ _ _ (by exact hStart) h
      · split at h
        · cases h
        · split at h
          · split at h
            · exact hFail s _ _ hStart h
            · cases h
          · next f hExec =>
            have hFrame := exec_uri req s.method path a.uri rewritten loc.program 0 _ f
              (by intro b hb; rw [← hRewritten]; exact hb) (Or.inl ⟨rfl, hs.2⟩) hExec
            have hUri : HasUri path uris f.uri := by
              rcases hFrame with ⟨_, hHolds⟩ | ⟨b, hb, hHolds⟩
              · exact ⟨a.uri, by rw [← hUris]; exact List.mem_cons_self .., hHolds⟩
              · exact ⟨b, by rw [← hUris]; simp [hb], hHolds⟩
            have hTry : (if f.taken then none else loc.tryFiles) = none ∨
                (if f.taken then none else loc.tryFiles) = loc.tryFiles := by
              cases f.taken
              · exact Or.inr rfl
              · exact Or.inl rfl
            have hCandidates : ∀ b ∈ candidateUris loc.tryFiles, b ∈ uris := by
              intro b hb
              rw [← hUris]
              exact List.mem_cons_of_mem _ (List.mem_append_right _ hb)
            unfold LocationBlock.afterRewrite at h
            dsimp only at h
            split at h
            · next hChanged =>
              injection h with h
              subst h
              rcases hFrame with ⟨hFalse, _⟩ | ⟨b, hb, hHolds⟩
              · rw [hFalse] at hChanged; cases hChanged
              · exact HasState.right (HasState.left
                  ⟨rfl, ⟨none, b⟩, List.mem_map.mpr ⟨b, hb, rfl⟩, rfl, hHolds⟩)
            · split at h
              · exact hFail _ _ _ hUri h
              · have hServe := serve_target loc req path uris _ _ s' hTry hCandidates (by exact hUri) h
                rcases hServe with hl | hr
                · exact hl.left
                · exact hr.right.right

/-- The list contains the redirects of a client request and of its own states. -/
def isClosed (locs : List LocationBlock) (reach : List AbsState) : Bool :=
  (⟨none, .request⟩ :: reach).all fun a =>
    locs.all fun loc => (loc.targets a).all (reach.contains ·)

def strEndsWith (s suffix : String) : Bool := suffix.toList.isSuffixOf s.toList

/-- No beginning of `suffix` is an end of `s`. -/
def noOverlap (s suffix : String) : Bool :=
  (List.range suffix.toList.length).all fun k => !(suffix.toList.take (k + 1)).isSuffixOf s.toList

/-- In this state, the location cannot be selected unless it matches the request path. -/
def LocationBlock.avoids (loc : LocationBlock) (a : AbsState) : Bool :=
  match a.name with
  | some name => !loc.isNamed name
  | none =>
    match loc.kind with
    | .named => true
    | .regex _ => false
    | .pattern r nocase =>
      match a.uri with
      | .request => true
      | .exactly uri => !r.test nocase uri
      | _ => false
    | .exact =>
      match a.uri with
      | .request => true
      | .exactly uri => !(uri == loc.pathPrefix)
      | .under start => !strStartsWith loc.pathPrefix start
      | .requestThen suffix => !strEndsWith loc.pathPrefix suffix
    | _ =>
      match a.uri with
      | .request => true
      | .exactly uri => !strStartsWith uri loc.pathPrefix
      | .under start => !strStartsWith loc.pathPrefix start && !strStartsWith start loc.pathPrefix
      | .requestThen suffix => noOverlap loc.pathPrefix suffix

def LocationBlock.matchesState (loc : LocationBlock) (req : HttpRequest) (s : State) : Bool :=
  match s.name with
  | some name => loc.isNamed name
  | none => loc.matchesPath s.uri (s.regex req)

/-- Two beginnings of one string: one of them is a beginning of the other one. -/
theorem startsWith_total {s p q : String} (hp : strStartsWith s p = true)
    (hq : strStartsWith s q = true) : strStartsWith p q = true ∨ strStartsWith q p = true := by
  unfold strStartsWith at *
  rw [List.isPrefixOf_iff_prefix] at *
  rcases Nat.le_total q.toList.length p.toList.length with hLe | hLe
  · exact Or.inl (List.prefix_of_prefix_length_le hq hp hLe)
  · exact Or.inr (List.isPrefixOf_iff_prefix.mpr (List.prefix_of_prefix_length_le hp hq hLe))

theorem startsWith_of_noOverlap {path suffix p : String} (hFree : noOverlap p suffix = true)
    (h : strStartsWith (path ++ suffix) p = true) : strStartsWith path p = true := by
  unfold strStartsWith at *
  rw [List.isPrefixOf_iff_prefix] at *
  rw [String.toList_append] at h
  rcases Nat.le_total p.toList.length path.toList.length with hLe | hLe
  · exact List.prefix_of_prefix_length_le h (List.prefix_append _ _) hLe
  · obtain ⟨t, ht⟩ := List.prefix_of_prefix_length_le (List.prefix_append _ _) h hLe
    cases t with
    | nil => rw [← ht]; simp
    | cons c cs =>
      exfalso
      rw [← ht, List.prefix_append_right_inj] at h
      have hLen := h.length_le
      have hAll := List.all_eq_true.mp hFree cs.length
        (List.mem_range.mpr (Nat.lt_of_succ_le (by simpa using hLen)))
      have hTake : suffix.toList.take (cs.length + 1) = c :: cs := by
        have := List.prefix_iff_eq_take.mp h
        simpa using this.symm
      have hEnd : (c :: cs).isSuffixOf (path.toList ++ c :: cs) = true := by
        rw [List.isSuffixOf_iff_suffix]
        exact List.suffix_append _ _
      rw [hTake, ← ht, hEnd] at hAll
      cases hAll

theorem avoids_matches (loc : LocationBlock) (req : HttpRequest) (a : AbsState) (s : State)
    (hAvoids : loc.avoids a = true) (hs : a.Holds req.path s)
    (hMatch : loc.matchesState req s = true) : loc.matchesRequest req = true := by
  obtain ⟨hName, hUri⟩ := hs
  unfold LocationBlock.avoids at hAvoids
  unfold LocationBlock.matchesState at hMatch
  rw [hName] at hMatch
  cases hA : a.name with
  | some name =>
    rw [hA] at hMatch hAvoids
    simp only at hMatch hAvoids
    rw [hMatch] at hAvoids
    cases hAvoids
  | none =>
    rw [hA] at hMatch hAvoids
    simp only [LocationBlock.matchesPath] at hMatch hAvoids
    unfold LocationBlock.matchesRequest
    have hPrefix : (match a.uri with
        | .request => true
        | .exactly uri => !strStartsWith uri loc.pathPrefix
        | .under start => !strStartsWith loc.pathPrefix start && !strStartsWith start loc.pathPrefix
        | .requestThen suffix => noOverlap loc.pathPrefix suffix) = true →
        strStartsWith s.uri loc.pathPrefix = true → strStartsWith req.path loc.pathPrefix = true := by
      intro hFree hStart
      cases hU : a.uri with
      | request => rw [hU] at hUri; rw [← show s.uri = req.path from hUri]; exact hStart
      | exactly uri =>
        rw [hU] at hUri hFree
        rw [show s.uri = uri from hUri] at hStart
        simp [hStart] at hFree
      | under start =>
        rw [hU] at hUri hFree
        rcases startsWith_total hStart hUri with h | h <;> simp [h] at hFree
      | requestThen suffix =>
        rw [hU] at hUri hFree
        rw [show s.uri = req.path ++ suffix from hUri] at hStart
        exact startsWith_of_noOverlap hFree hStart
    cases hKind : loc.kind with
    | plain => rw [hKind] at hMatch hAvoids; exact hPrefix hAvoids hMatch
    | noRegex => rw [hKind] at hMatch hAvoids; exact hPrefix hAvoids hMatch
    | named => rw [hKind] at hMatch; cases hMatch
    | regex i => rw [hKind] at hAvoids; cases hAvoids
    | pattern r nocase =>
      rw [hKind] at hMatch hAvoids
      cases hU : a.uri with
      | request => rw [hU] at hUri; rw [← show s.uri = req.path from hUri]; exact hMatch
      | exactly uri =>
        rw [hU] at hUri hAvoids
        rw [show s.uri = uri from hUri] at hMatch
        simp only at hMatch hAvoids
        rw [hMatch] at hAvoids
        cases hAvoids
      | under start => rw [hU] at hAvoids; cases hAvoids
      | requestThen suffix => rw [hU] at hAvoids; cases hAvoids
    | exact =>
      rw [hKind] at hMatch hAvoids
      simp only [beq_iff_eq] at hMatch
      cases hU : a.uri with
      | request =>
        rw [hU] at hUri
        simp only [beq_iff_eq]
        rw [← show s.uri = req.path from hUri]; exact hMatch
      | exactly uri =>
        rw [hU] at hUri hAvoids
        rw [← hMatch, show s.uri = uri from hUri] at hAvoids
        simp at hAvoids
      | under start =>
        rw [hU] at hUri hAvoids
        rw [← hMatch] at hAvoids
        simp [show strStartsWith s.uri start = true from hUri] at hAvoids
      | requestThen suffix =>
        rw [hU] at hUri hAvoids
        have hEnd : strEndsWith (req.path ++ suffix) suffix = true := by
          unfold strEndsWith
          rw [List.isSuffixOf_iff_suffix, String.toList_append]
          exact List.suffix_append _ _
        rw [← hMatch, show s.uri = req.path ++ suffix from hUri] at hAvoids
        simp only [hEnd] at hAvoids
        cases hAvoids

/-- V1 and V2 select the same block in this state, whatever the uninterpreted patterns say. -/
def isSettled (l1 l2 : List LocationBlock) (a : AbsState) : Bool :=
  match a.name with
  | some name => decide (l1.find? (·.isNamed name) = l2.find? (·.isNamed name))
  | none =>
    match a.uri with
    | .exactly uri =>
      (selectDefinite l1 uri).isSome && decide (selectDefinite l1 uri = selectDefinite l2 uri)
    | _ => false

/-- The lists differ by blocks with the same match that avoid the states of `loose`, and that
    process alike every state of the requests whose path they match. -/
inductive Changes (req : HttpRequest) (loose : List AbsState) :
    List LocationBlock → List LocationBlock → Prop where
  | refl (xs : List LocationBlock) : Changes req loose xs xs
  | keep (x : LocationBlock) {t1 t2 : List LocationBlock} :
      Changes req loose t1 t2 → Changes req loose (x :: t1) (x :: t2)
  | swap {a b : LocationBlock} {t1 t2 : List LocationBlock} :
      a.sameMatch b → loose.all (a.avoids ·) = true →
      (a.matchesRequest req = true → ∀ s, a.step req s = b.step req s) →
      Changes req loose t1 t2 → Changes req loose (a :: t1) (b :: t2)

theorem Changes.append {req : HttpRequest} {loose : List AbsState} (xs : List LocationBlock)
    {t1 t2 : List LocationBlock} (h : Changes req loose t1 t2) :
    Changes req loose (xs ++ t1) (xs ++ t2) := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact Changes.keep x ih

def SameStep (req : HttpRequest) (s : State) (a b : LocationBlock) : Prop :=
  a.step req s = b.step req s

theorem Changes.agree {req : HttpRequest} {loose : List AbsState} {l1 l2 : List LocationBlock}
    (h : Changes req loose l1 l2) (s : State)
    (hMatch : ∀ loc : LocationBlock, loose.all (loc.avoids ·) = true →
      loc.matchesState req s = true → loc.matchesRequest req = true) :
    LocsAgree (·.matchesState req s) (SameStep req s) l1 l2 := by
  induction h with
  | refl xs => exact LocsAgree.refl (E := SameStep req s) (fun _ => rfl) xs
  | keep x _ ih => exact LocsAgree.swap ⟨rfl, rfl⟩ (fun _ => rfl) ih
  | swap hSame hAvoids hStep _ ih =>
    exact LocsAgree.swap hSame (fun hm => hStep (hMatch _ hAvoids hm) s) ih

theorem selectState_agree {req : HttpRequest} {s : State} {l1 l2 : List LocationBlock}
    (h : LocsAgree (·.matchesState req s) (SameStep req s) l1 l2) :
    SelAgree (SameStep req s) (selectState l1 req s) (selectState l2 req s) := by
  unfold selectState
  cases hName : s.name with
  | some name =>
    refine find_agree (·.isNamed name) ?_ ?_ h
    · intro a b hs; simp only [LocationBlock.isNamed]; rw [hs.1, hs.2]
    · intro a ha; simpa [LocationBlock.matchesState, hName] using ha
  | none =>
    refine selectLocation_agree s.uri (s.regex req) ?_
    have hFun : (fun loc : LocationBlock => loc.matchesState req s) =
        (fun loc => loc.matchesPath s.uri (s.regex req)) := by
      funext loc; simp [LocationBlock.matchesState, hName]
    rw [← hFun]; exact h

theorem isSettled_select {l1 l2 : List LocationBlock} {req : HttpRequest} {a : AbsState} {s : State}
    (h : isSettled l1 l2 a = true) (hs : a.Holds req.path s) :
    selectState l1 req s = selectState l2 req s := by
  obtain ⟨hName, hUri⟩ := hs
  unfold isSettled at h
  unfold selectState
  rw [hName]
  cases hA : a.name with
  | some name => rw [hA] at h; exact of_decide_eq_true h
  | none =>
    rw [hA] at h
    cases hU : a.uri with
    | exactly uri =>
      rw [hU] at h hUri
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hSome, hEq⟩ := h
      obtain ⟨target, hTarget⟩ := Option.isSome_iff_exists.mp hSome
      simp only
      rw [show s.uri = uri from hUri, selectLocation_of_definite l1 uri target hTarget,
        selectLocation_of_definite l2 uri target (hEq ▸ hTarget)]
    | request => rw [hU] at h; cases h
    | under start => rw [hU] at h; cases h
    | requestThen suffix => rw [hU] at h; cases h

/-- States met by the evaluation of a request, `reach` being closed under redirects. -/
def Met (req : HttpRequest) (reach : List AbsState) (s : State) : Prop :=
  s = State.init req ∨ HasState req.path reach s

theorem evalFrom_congr (req : HttpRequest) (reach : List AbsState) (l1 l2 : List LocationBlock)
    (hClosed : isClosed l1 reach = true)
    (hSel : ∀ s, Met req reach s →
      SelAgree (SameStep req s) (selectState l1 req s) (selectState l2 req s)) :
    ∀ (left : Nat) (s : State), Met req reach s →
      evalFrom l1 req left s = evalFrom l2 req left s := by
  have hNext : ∀ s loc s', Met req reach s → selectState l1 req s = some loc →
      loc.step req s = .goto s' → Met req reach s' := by
    intro s loc s' hs hLoc hStep
    have hAll := List.all_eq_true.mp hClosed
    have hState : ∃ a ∈ (⟨none, .request⟩ :: reach : List AbsState), a.Holds req.path s := by
      rcases hs with hInit | ⟨_, a, ha, hHolds⟩
      · exact ⟨⟨none, .request⟩, List.mem_cons_self .., by rw [hInit]; exact ⟨rfl, rfl⟩⟩
      · exact ⟨a, List.mem_cons_of_mem _ ha, hHolds⟩
    obtain ⟨a, ha, hHolds⟩ := hState
    obtain ⟨hInt, b, hb, hHolds'⟩ := step_target loc req req.path a s s' hHolds hStep
    have hIn := List.all_eq_true.mp (List.all_eq_true.mp (hAll a ha) loc (selectState_mem hLoc)) b hb
    exact Or.inr ⟨hInt, b, List.contains_iff_mem.mp hIn, hHolds'⟩
  intro left
  induction left with
  | zero =>
    intro s hs
    have h := hSel s hs
    unfold evalFrom
    cases h1 : selectState l1 req s with
    | none =>
      cases h2 : selectState l2 req s with
      | none => rfl
      | some b => rw [h1, h2] at h; exact h.elim
    | some a =>
      cases h2 : selectState l2 req s with
      | none => rw [h1, h2] at h; exact h.elim
      | some b =>
        rw [h1, h2] at h
        have hStep : a.step req s = b.step req s := h.2
        simp only [hStep]
  | succ left ih =>
    intro s hs
    have h := hSel s hs
    unfold evalFrom
    cases h1 : selectState l1 req s with
    | none =>
      cases h2 : selectState l2 req s with
      | none => rfl
      | some b => rw [h1, h2] at h; exact h.elim
    | some a =>
      cases h2 : selectState l2 req s with
      | none => rw [h1, h2] at h; exact h.elim
      | some b =>
        rw [h1, h2] at h
        have hStep : a.step req s = b.step req s := h.2
        simp only [← hStep]
        cases hA : a.step req s with
        | done outcome => rfl
        | goto next => exact ih next (hNext s a next hs h1 hA)

/-- Congruence for servers with internal redirects. `reach` contains every state that a redirect
    can lead to, and `loose` those in which the selected location is not known to be the same. -/
theorem evalNginx_reach_congr (req : HttpRequest) {l1 l2 : List LocationBlock}
    (reach loose : List AbsState)
    (hClosed : isClosed l1 reach = true)
    (hSettled : reach.all (fun a => loose.contains a || isSettled l1 l2 a) = true)
    (h : Changes req loose l1 l2) : evalNginx l1 req = evalNginx l2 req := by
  refine evalFrom_congr req reach l1 l2 hClosed ?_ maxRedirects _ (Or.inl rfl)
  intro s hs
  rcases hs with hInit | ⟨_, a, ha, hHolds⟩
  · subst hInit
    exact selectState_agree (h.agree _ (fun _ _ hm => hm))
  · have hCase := List.all_eq_true.mp hSettled a ha
    rw [Bool.or_eq_true] at hCase
    rcases hCase with hLoose | hSame
    · refine selectState_agree (h.agree s ?_)
      intro loc hAvoids hm
      exact avoids_matches loc req a s
        (List.all_eq_true.mp hAvoids a (List.contains_iff_mem.mp hLoose)) hHolds hm
    · exact SelAgree.of_eq (E := SameStep req s) (fun _ => rfl) (isSettled_select hSame hHolds)

/-- The body limit only matters through its comparison with the size of the request. -/
theorem step_limit_congr (loc : LocationBlock) (limit : Option Nat) (req : HttpRequest)
    (h : exceedsLimit req.bodySize loc.maxBodyBytes = exceedsLimit req.bodySize limit) (s : State) :
    loc.step req s = ({ loc with maxBodyBytes := limit } : LocationBlock).step req s := by
  unfold LocationBlock.step LocationBlock.afterRewrite LocationBlock.serve LocationBlock.content
    LocationBlock.serveFile LocationBlock.fail LocationBlock.refusal
  simp only [h]

end DiffProve.Http
