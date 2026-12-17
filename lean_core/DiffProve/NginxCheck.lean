/-
  DiffProve.NginxCheck
  --------------------
  The certificate checker of the `kernel` engine on Nginx intents: one Boolean function of the
  request `j` and of an untrusted certificate, evaluated by the kernel (`decide +kernel`), whose
  verdicts mean the obligations of `Holds j` for the intent that `Cli.decode j` gives.

  The certificate holds the product of `DiffProve.PathCert` over the matchers of the locations of
  V1 and V2 and the path automata of the intent (`NginxRead.comps`), the constants of the
  projection of the other dimensions (`NginxProj.Params`), the disjunct chosen for each partial
  change, and a witness request for the effect of each change (or of the `delta`). The checker:

    - decodes the request itself (`ctxOf j`): nothing of the producer is trusted about V1, V2 or
      the intent;
    - checks the base conditions (`baseOk`): the product, the compilation of the patterns, no
      oracle location, every location direct, the constants of every location and of every region
      among those of the projection;
    - evaluates each obligation of the plan (`planOf`) over every pair (product state,
      representative of the other dimensions) (`forallReads`): a region and `Cli.Sendable` are read
      at the state (`NginxRead`), the outcome of V1 and of V2 too (`outcomeAt`), and the
      representatives answer every read as any request of the state does (`NginxProj.Agree`);
    - checks a witness of an effect on the concrete request (`Http.evalServers` itself).

  `ngVerdicts_sound` gives the meaning of each verdict (`NgOb.Means`), and `ngCertified_of` the
  meaning of the request, `Holds j`, when every verdict is `true`, for the same `j` as
  `KernelRun.run_sound_of`.
-/

import DiffProve.NginxAbs
import DiffProve.KernelRun

namespace DiffProve.NginxCheck

open Lean (Json)
open DiffProve.Http DiffProve.Intent DiffProve.PathCert DiffProve.NginxRead DiffProve.NginxProj DiffProve.NginxAbs
open DiffProve.NginxSym (SymHttpRequest HttpReqSet RequestCore)
open DiffProve.Cli (NgList Sendable)

/-! ### What the checker reads from the request -/

/-- V1, V2 and the intent of a request `nginx_intent`, decoded. -/
structure Ctx where
  old : List (List LocationBlock)
  new : List (List LocationBlock)
  intent : NgIntent

def ctxOf (j : Json) : Option Ctx :=
  match Cli.decode j with
  | .ok (.nginxIntent old new i) => some ⟨old, new, i⟩
  | _ => none

namespace Ctx

variable (x : Ctx)

def servers : List (List LocationBlock) := x.old ++ x.new

def paths : List (Bool × String) := intentPaths x.intent

def n : Nat := x.old.length

def changes : List NgChange :=
  match x.intent with
  | .changes cs _ => cs
  | .delta .. => []

def invariants : List NgInvariant :=
  match x.intent with
  | .changes _ is => is
  | .delta _ is => is

end Ctx

/-! ### The texts after the request path in the URIs of the locations that are not direct -/

/-- The texts that the candidates of `try_files` add after the request path (`$uri/`). -/
def candSufs (l : LocationBlock) : List String :=
  match l.tryFiles with
  | some t => t.candidates.filterMap fun c => match tmplA (.path "") c.1 with
    | some (.path suf) => some suf
    | _ => none
  | none => []

/-- The index files of a location that serves files, when they are relative. -/
def idxSufs (l : LocationBlock) : List String :=
  if l.root.isSome then l.index.filter (fun n => !strStartsWith n "/") else []

/-- The texts after the request path that the abstract evaluation reads (`NginxAbs.AUri.path`):
    nothing, a candidate of `try_files`, an index file, or both. Another one is not read: the
    evaluation answers `none` for it. -/
def sufsOf (x : Ctx) : List String :=
  let locs := x.servers.flatten
  let cs := locs.flatMap candSufs
  let is := locs.flatMap idxSufs
  ("" :: (cs ++ is ++ cs.flatMap fun c => is.map (c ++ ·))).eraseDups

/-! ### Boxes: the regions of invariants and of a `delta` -/

/-- A region given by fields, each absent field any value: the requests that an intent with
    `changes` is about (`possible n`, when `possible = some n`), a server, the prefix `/`, one of
    some paths (when there are some), credentials or not, a body size in `[lo, hi]`. -/
structure Box where
  possible : Option Nat := none
  server   : Option Nat := none
  slash    : Bool := false
  paths    : List (Bool × String) := []
  auth     : Option Bool := none
  body     : Option (Nat × Option Nat) := none

/-- The part of a box for `possible n`, with the test of the prefix `/` given as `slash`. -/
def possIn (o : Option Nat) (slash : Bool) (r : HttpRequest) : Bool :=
  match o with
  | none => true
  | some n => slash && decide (r.world.clientAddr ≤ maxIp) && decide (r.server < n)

/-- The part of a box for its server. -/
def srvIn (o : Option Nat) (r : HttpRequest) : Bool :=
  match o with
  | none => true
  | some s => decide (r.server = s)

/-- The part of a box for its body size. -/
def bodyBox (o : Option (Nat × Option Nat)) (r : HttpRequest) : Bool :=
  match o with
  | none => true
  | some (lo, none) => decide (lo ≤ r.bodySize)
  | some (lo, some hi) => decide (lo ≤ r.bodySize) && decide (r.bodySize ≤ hi)

/-- Membership in a box, the test of the prefix `/` given as `slash` and of each path as `bit`. -/
def Box.at (b : Box) (slash : Bool) (bit : Bool × String → Bool) (r : HttpRequest) : Bool :=
  possIn b.possible slash r && srvIn b.server r &&
  (if b.slash then slash else true) &&
  (if b.paths.isEmpty then true else b.paths.any bit) &&
  authIn b.auth r && bodyBox b.body r

/-- The boxes of the parts of an invariant, with their outcomes; `possible n` for an intent with
    `changes`, where the parts are intersected with it. -/
def invBoxes (possible : Option Nat) (i : NgInvariant) : List (Box × List NgAnswer) :=
  let refused : NgAnswer := { kind := .status i.status, redirected := some false, ctx := i.ctx }
  let b : Box := { possible := possible, server := some i.server, slash := true,
                   paths := [(false, i.path)], auth := some false }
  match i.limit with
  | none => [(b, [refused])]
  | some l =>
    [({ b with body := some (0, some l) }, [refused]),
     ({ b with body := some (l + 1, none) },
       [refused, { kind := .status 413, redirected := some false, ctx := i.ctx }])]

/-- The boxes of the parts of a `delta`, with their outcomes. -/
def deltaBoxes (d : NgDelta) : List (Box × List NgAnswer) :=
  let b : Box := { server := some d.server, paths := [(false, d.path)] }
  let proxied : NgAnswer := { kind := .proxy d.upstream, redirected := some false, ctx := some d.ctx }
  match d.newMax with
  | none => [(b, [proxied])]
  | some l =>
    [({ b with body := some (0, some l) }, [proxied]),
     ({ b with body := some (l + 1, none) },
       [{ kind := .status 413, redirected := some false, ctx := some d.ctx }])]

/-- The box of the region of a `delta`. -/
def deltaBox (d : NgDelta) : Box :=
  { server := some d.server, paths := (d.isPrefix, d.path) :: (d.redirected.map (false, ·)).toList,
    body := some (d.lower + 1, d.upper) }

/-- The boxes of the safety parts of an intent with a `delta`: those of the `delta`, then those of
    each invariant, as `NgIntent.Holds` lists them. -/
def deltaParts (d : NgDelta) (is : List NgInvariant) : List (Box × List NgAnswer) :=
  deltaBoxes d ++ is.flatMap (invBoxes none)

/-! ### The certificate -/

/-- The certificate, from the untrusted producer. -/
structure NgCert where
  path      : PathCert
  params    : Params
  /-- For each partial change: `0` for `from` then `from` or `to`, `1` for `to` then `from` or
      `to`, `2` for a replacement. -/
  choices   : List Nat
  /-- For each change (or for the `delta`, the first entry): a request that the versions answer
      differently, or `none` when the change has no effect. -/
  witnesses : List (Option SymHttpRequest)
  /-- One product state per group of states with the same acceptances. -/
  groups    : List Nat
  /-- For each product state, the state of `groups` of its group. -/
  groupOf   : List Nat

/-! ### The reads at a product state -/

section Reads

variable (x : Ctx) (c : PathCert)

def sendR (i : Nat) (r : HttpRequest) : Bool := sendableRead x.servers x.paths c i r

def changeR (ch : NgChange) (i : Nat) (r : HttpRequest) : Bool := changeRead x.servers x.paths c x.n ch i r

def boxR (b : Box) (i : Nat) (r : HttpRequest) : Bool :=
  b.at (slashBit x.servers x.paths c i) (pathBit x.servers x.paths c i) r

/-- The outcome of V1 (`ofV1`) or of V2 for a request on the server `s`, at the state `i`: the
    winner is read once per state and server, whatever the other dimensions. -/
def outR (ofV1 : Bool) (i s : Nat) (r : HttpRequest) : HttpOutcome :=
  let (voff, n) := if ofV1 then (0, x.old.length) else (x.old.length, x.new.length)
  if s < n then
    match winnerAt x.servers x.paths c (voff + s) i with
    | none => HttpOutcome.status 404
    | some loc => loc.handle r
  else HttpOutcome.unmodeled 0

/-- The requests that an intent with `changes` is about, outside every change. -/
def outsideR (i : Nat) (r : HttpRequest) : Bool :=
  boxR x c { possible := some x.n } i r && !(x.changes.any fun ch => changeR x c ch i r)

/-- The acceptances of every component at the state `i`: every read of the state is a function of
    them. -/
def accs (i : Nat) : List Bool :=
  (List.range (comps x.servers x.paths).length).map (accAt (comps x.servers x.paths) c i)

/-- The offset and the servers of V1 (`ofV1`) or of V2 in the layout. -/
def verOf (ofV1 : Bool) : Nat × List (List LocationBlock) :=
  if ofV1 then (0, x.old) else (x.old.length, x.new)

/-- Whether the outcome of a request on the server `s` at the state `i` is read by `outR`: no
    such server, no location selected, or a direct one. -/
def directAt (ofV1 : Bool) (i s : Nat) : Bool :=
  if s < (verOf x ofV1).2.length then
    match winnerAt x.servers x.paths c ((verOf x ofV1).1 + s) i with
    | none => true
    | some loc => loc.isDirect
  else true

/-- The location that the server `vs` of the layout selects for an abstract URI, the request path
    ending at the state `i`; `none` for a text after the path that the signature does not read. -/
def selAt (vs i : Nat) : AUri → Option (Option LocationBlock)
  | .path suf => if suf ∈ sufsOf x then some (winnerAt x.servers x.paths c vs (runFrom c i suf.toList)) else none
  | .lit u => some (winnerAt x.servers x.paths c vs (runFrom c 0 u.toList))

/-- The abstract outcomes of V1 (`ofV1`) or of V2 for a request on the server `s` at the state
    `i`, for every set of files (`NginxAbs.aEval`). -/
def absOut (ofV1 : Bool) (i s : Nat) (q : HttpRequest) : Option (List AOut) :=
  aEval q ((verOf x ofV1).2.getD s []) (selAt x c ((verOf x ofV1).1 + s) i) maxRedirects (AState.init q.method)

/-- Every outcome of V1 (`ofV1`) or of V2 is one of `allowed`. -/
def outOk (allowed : List NgAnswer) (ofV1 : Bool) (i s : Nat) (q : HttpRequest) : Bool :=
  if directAt x c ofV1 i s then coversAny allowed (outR x c ofV1 i s q)
  else
    match absOut x c ofV1 i s q with
    | some outs => outs.all fun a => allowed.any (coversA · a)
    | none => false

/-- V1 and V2 select the same blocks in every state of the evaluation of a request on the server
    `s` at the state `i` (`NginxAbs.aSame`): they give it the same outcome. -/
def lockR (i s : Nat) (q : HttpRequest) : Bool :=
  decide (s < x.old.length) && decide (s < x.new.length) &&
    aSame q (x.old.getD s []) (x.new.getD s []) (selAt x c s i) (selAt x c (x.old.length + s) i)
      maxRedirects (AState.init q.method)

end Reads

/-- The test of every state below a bound. -/
def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => f k && allBelow f k

/-- The methods of the representatives of the requests that a client can send: the seven known
    ones, the `other` of each listed name that is not a known one, and `other fresh`. -/
def methodRepsS (names : List String) : List Method :=
  [.GET, .POST, .PUT, .DELETE, .HEAD, .OPTIONS, .PATCH] ++
    (names.filter (fun m => !Cli.standardMethods.contains m)).map .other ++ [.other (fresh names)]

/-- The representatives on the server `s` of the requests that a client can send. -/
def repsAt (P : Params) (s : Nat) : List HttpRequest :=
  (methodRepsS P.names).flatMap fun m => (cands P.bodyTs).eraseDups.flatMap fun b =>
    [false, true].flatMap fun cl => [false, true].flatMap fun a =>
      ((cands P.addrTs).eraseDups.filter (· ≤ 4294967295)).map fun ad => mkReq m b cl a ad s

/-- **The loop of a check**: every group of product states (one state per group) whose paths a
    client can send, every server below the bound, and every representative of the server:
    `!(sendR && reg) || ok`. -/
def forallReads (x : Ctx) (cert : NgCert) (reg : Nat → HttpRequest → Bool)
    (ok : Nat → Nat → HttpRequest → Bool) : Bool :=
  cert.groups.all fun i => !normBit x.servers x.paths cert.path i ||
    (List.range (cert.params.N + 1)).all fun s => (repsAt cert.params s).all fun q =>
      !(sendR x cert.path i q && reg i q) || ok i s q

/-- The signature of a product state: the acceptances at the state reached from it by each text of
    `sufsOf` (the first one empty: the state itself). -/
def sig (x : Ctx) (c : PathCert) (sufs : List String) (i : Nat) : List (List Bool) :=
  sufs.map fun suf => accs x c (runFrom c i suf.toList)

/-- Every state is in the group of a state of `groups` with the same signature. -/
def groupsOk (x : Ctx) (cert : NgCert) : Bool :=
  let sufs := sufsOf x
  allBelow (fun i => let g := cert.groupOf.getD i 0
    decide (g ∈ cert.groups) && sig x cert.path sufs i == sig x cert.path sufs g) cert.path.states.length

section Checks

variable (x : Ctx) (cert : NgCert)

/-- Every request of the region `reg` that a client can send gets an outcome of `allowed` from V1
    (`ofV1`) or V2. -/
def decidesB (reg : Nat → HttpRequest → Bool) (ofV1 : Bool) (allowed : List NgAnswer) : Bool :=
  forallReads x cert reg fun i s q => outOk x cert.path allowed ofV1 i s q

/-- Every request of the region that a client can send gets from V1 and V2 outcomes that `e1` and
    `e2` make equal; with `joint` (when `e1 = e2`), also when both select the same blocks. -/
def sameB (reg : Nat → HttpRequest → Bool) (joint : Bool) (e1 e2 : HttpOutcome → HttpOutcome) : Bool :=
  forallReads x cert reg fun i s q =>
    (directAt x cert.path true i s && directAt x cert.path false i s &&
      e1 (outR x cert.path true i s q) == e2 (outR x cert.path false i s q)) ||
    (joint && lockR x cert.path i s q)

/-- A partial change that replaces `a` by `b`. -/
def replacesB (reg : Nat → HttpRequest → Bool) : Option (NgAnswer × NgAnswer) → Bool
  | none => false
  | some (a, b) => forallReads x cert reg fun i s q =>
      (directAt x cert.path true i s && directAt x cert.path false i s &&
        ((a.covers (outR x cert.path true i s q) && b.covers (outR x cert.path false i s q)) ||
          erase (outR x cert.path true i s q) == erase (outR x cert.path false i s q))) ||
      lockR x cert.path i s q

end Checks

/-! ### The obligations -/

/-- An obligation of the plan (changes, invariants and parts counted from 0). -/
inductive NgOb where
  /-- V1 (`ofV1`), or V2, gives the requests of the change `k` an outcome of the list `l`. -/
  | decides (ofV1 : Bool) (k : Nat) (l : NgList)
  /-- The change `k` replaces one outcome by another (a partial change). -/
  | replaces (k : Nat)
  /-- V1 and V2 give the requests of the change `k` the same outcome, but for its directives. -/
  | directives (k : Nat)
  /-- The witness of the certificate is a request of the change `k` that V1 and V2 answer
      differently. -/
  | effect (k : Nat)
  /-- V1 and V2 give every request of the change `k` the same outcome. -/
  | noEffect (k : Nat)
  /-- V2 gives every part of the invariant `k` one of its outcomes. -/
  | invariant (k : Nat)
  /-- V1 and V2 give every request outside the changes the same outcome. -/
  | regression
  /-- V2 gives the part `k` of the `delta` and of its invariants one of its outcomes. -/
  | deltaPart (k : Nat)
  /-- The witness of the certificate is a request of the `delta` and of its witness region whose
      outcomes visibly differ. -/
  | deltaEffect
  /-- V1 and V2 give every request outside the `delta` the same outcome. -/
  | deltaRegression
  deriving DecidableEq, Repr

/-- The obligations of a change: its claim (the disjunct `choice` of a partial change), then its
    effect. -/
def changePlan (k : Nat) (ch : NgChange) (choice : Nat) (effect : Bool) : List NgOb :=
  (match ch.claim with
    | .directives .. => [.directives k]
    | .outcomes .. =>
      if ch.isPartial then
        match choice with
        | 0 => [.decides true k .before, .decides false k .both]
        | 1 => [.decides false k .after, .decides true k .both]
        | _ => [.replaces k]
      else [.decides true k .before, .decides false k .after]) ++
  [if effect then .effect k else .noEffect k]

/-- The obligations of an intent, in the order of the answer of the checker. -/
def planOf (x : Ctx) (cert : NgCert) : List NgOb :=
  match x.intent with
  | .changes cs is =>
    (cs.zipIdx.flatMap fun (ch, k) =>
      changePlan k ch (cert.choices.getD k 0) ((cert.witnesses.getD k none).isSome)) ++
    (List.range is.length).map NgOb.invariant ++ [.regression]
  | .delta d is =>
    (List.range (deltaParts d is).length).map NgOb.deltaPart ++ [.deltaEffect, .deltaRegression]

/-- The test of a witness of an effect: a request that a client can send, in the region of the
    change, answered differently. -/
def effectB (x : Ctx) (ch : NgChange) (s : SymHttpRequest) : Bool :=
  let r := s.toHttpRequest
  sendableAt (Cli.normalizedPath.accepts r.path.toList) r &&
    (ch.header.regionIn x.n r && ch.excepts.all fun e => !e.regionIn x.n r) &&
    evalServers x.old r != evalServers x.new r

/-- Membership in the witness region of a `delta`. -/
def witnessIn (d : NgDelta) (r : HttpRequest) : Bool :=
  decide (r.server = d.server) && decide (r.path.toList = d.path.toList) && decide (r.method = .POST) &&
    r.hasAuth && r.hasContentLength && decide (r.bodySize = d.witness)

/-- `Intent.VisiblyDiffer`, as a test. -/
def visiblyB : HttpOutcome → HttpOutcome → Bool
  | .unmodeled .., _ | _, .unmodeled .. => false
  | .proxyPass u _ _, .proxyPass u' _ _ => u != u'
  | .status c _ _, .status c' _ _ => c != c'
  | .file p _ _, .file p' _ _ => p != p'
  | _, _ => true

/-- The test of the witness of a `delta`. -/
def deltaEffectB (x : Ctx) (d : NgDelta) (s : SymHttpRequest) : Bool :=
  let r := s.toHttpRequest
  sendableAt (Cli.normalizedPath.accepts r.path.toList) r &&
    (Box.at (deltaBox d) (strStartsWith r.path "/") (fun p => pathIn p r) r && witnessIn d r) &&
    visiblyB (evalServers x.old r) (evalServers x.new r)

/-- The verdict of an obligation. -/
def obCheck (x : Ctx) (cert : NgCert) : NgOb → Bool
  | .decides ofV1 k l =>
    match x.changes[k]? with
    | some ch => decidesB x cert (changeR x cert.path ch) ofV1 (l.of ch)
    | none => false
  | .replaces k =>
    match x.changes[k]? with
    | some ch =>
      match ch.claim with
      | .outcomes before after => replacesB x cert (changeR x cert.path ch) (replacement before after)
      | .directives .. => false
    | none => false
  | .directives k =>
    match x.changes[k]? with
    | some ch =>
      match ch.claim with
      | .directives t1 t2 => sameB x cert (changeR x cert.path ch) false
          (relabel (lookupCtx t1) (lookupCtx t1)) (relabel (lookupCtx t2) (lookupCtx t2))
      | .outcomes .. => false
    | none => false
  | .effect k =>
    match x.changes[k]?, cert.witnesses.getD k none with
    | some ch, some s => effectB x ch s
    | _, _ => false
  | .noEffect k =>
    match x.changes[k]? with
    | some ch => sameB x cert (changeR x cert.path ch) true id id
    | none => false
  | .invariant k =>
    match x.invariants[k]? with
    | some i => (invBoxes (some x.n) i).all fun p =>
        decidesB x cert (boxR x cert.path p.1) false p.2
    | none => false
  | .regression => sameB x cert (outsideR x cert.path) true id id
  | .deltaPart k =>
    match x.intent with
    | .delta d is =>
      match (deltaParts d is)[k]? with
      | some p => decidesB x cert (boxR x cert.path p.1) false p.2
      | none => false
    | .changes .. => false
  | .deltaEffect =>
    match x.intent, cert.witnesses.getD 0 none with
    | .delta d _, some s => deltaEffectB x d s
    | _, _ => false
  | .deltaRegression =>
    match x.intent with
    | .delta d _ => sameB x cert (fun i r => !boxR x cert.path (deltaBox d) i r) true id id
    | .changes .. => false

/-! ### The base conditions -/

def possOk (P : Params) (o : Option Nat) : Bool :=
  match o with
  | none => true
  | some n => decide (n ≤ P.N)

def srvOk (P : Params) (o : Option Nat) : Bool :=
  match o with
  | none => true
  | some s => decide (s < P.N)

def bodyOk (P : Params) (o : Option (Nat × Option Nat)) : Bool :=
  match o with
  | none => true
  | some (lo, none) => decide (lo ∈ P.bodyTs)
  | some (lo, some hi) => decide (lo ∈ P.bodyTs) && decide (hi ∈ P.bodyTs)

/-- The constants of a box are among those of `P`. -/
def boxOkB (P : Params) (b : Box) : Bool :=
  possOk P b.possible && srvOk P b.server && bodyOk P b.body

/-- Every box and every header of the intent has its constants in `P`, and its paths among those
    of the product. -/
def intentOkB (x : Ctx) (P : Params) : Bool :=
  match x.intent with
  | .changes cs is =>
    cs.all (fun ch => (ch.header :: ch.excepts).all (headerOkB P x.n)) &&
      is.all (fun i => (invBoxes (some x.n) i).all (boxOkB P ·.1)) && boxOkB P { possible := some x.n }
  | .delta d is =>
    (deltaParts d is).all (boxOkB P ·.1) && boxOkB P (deltaBox d)

/-- The conditions under which every read of a product state means what it tests. -/
def baseOk (x : Ctx) (cert : NgCert) : Bool :=
  let P := cert.params
  check (comps x.servers x.paths) cert.path &&
    (x.servers.all (·.all compOk) && noOracle x.servers) &&
    (x.servers.all (·.all (locOkB P)) && decide (x.old.length ≤ P.N) && decide (x.new.length ≤ P.N) &&
      Cli.standardMethods.all (fun m => decide (m ∈ P.names)) && decide (maxIp ∈ P.addrTs)) &&
    intentOkB x P && groupsOk x cert

/-- Whether an obligation says that a change has no effect (a certified intent has none). -/
def NgOb.isNoEffect : NgOb → Bool
  | .noEffect _ => true
  | _ => false

/-- **The checker.** Every obligation of the plan with its verdict, if the request decodes to an
    intent and the base conditions hold. -/
def ngVerdicts (j : Json) (cert : NgCert) : Option (List (NgOb × Bool)) :=
  match ctxOf j with
  | some x => if baseOk x cert then some ((planOf x cert).map fun ob => (ob, obCheck x cert ob)) else none
  | none => none

/-- **Certified**: every verdict is `true`, and no change is without effect (`ngCertified_of`). -/
def ngCertifies (j : Json) (cert : NgCert) : Bool :=
  match ngVerdicts j cert with
  | some vs => vs.all fun v => v.2 && !v.1.isNoEffect
  | none => false

end DiffProve.NginxCheck

namespace DiffProve.NginxCheck

open DiffProve.Http DiffProve.Intent DiffProve.NginxProj

/-! ### The constants of the projection, as the producer computes them (untrusted: `baseOk`
    checks them) -/

def ruleTs (rules : List AccessRule) : List Nat :=
  rules.flatMap fun r => match r.range with
    | none => []
    | some (lo, hi) => [lo, hi]

def locBodyTs (l : LocationBlock) : List Nat := l.maxBodyBytes.toList

def locAddrTs (l : LocationBlock) : List Nat :=
  ruleTs l.rules ++ (l.limitExcept.map (ruleTs ·.rules)).getD []

def locNames (l : LocationBlock) : List String := (l.limitExcept.map (·.methods)).getD []

def headerBodyTs (h : NgHeader) : List Nat := (h.largerThan.map (· + 1)).getD 0 :: h.upTo.toList

def headerAddrTs (h : NgHeader) : List Nat :=
  (h.clients.map fun cs => cs.flatMap fun c => [c.lo, c.hi]).getD []

def headerServers (h : NgHeader) : List Nat := h.servers.getD []

def boxBodyTs (b : Box) : List Nat :=
  match b.body with
  | none => []
  | some (lo, hi) => lo :: hi.toList

def defaultParams (x : Ctx) : Params :=
  let locs := x.servers.flatten
  let headers := x.changes.flatMap fun ch => ch.header :: ch.excepts
  let boxes : List Box := match x.intent with
    | .changes _ is => is.flatMap fun i => (invBoxes (some x.n) i).map (·.1)
    | .delta d is => deltaBox d :: (deltaParts d is).map (·.1)
  let servers := headers.flatMap headerServers ++ boxes.flatMap fun b => b.server.toList
  { bodyTs := (locs.flatMap locBodyTs ++ headers.flatMap headerBodyTs ++ boxes.flatMap boxBodyTs).eraseDups
    addrTs := (maxIp :: locs.flatMap locAddrTs ++ headers.flatMap headerAddrTs).eraseDups
    N := (x.old.length :: x.new.length :: servers.map (· + 1)).foldl max 0
    names := (Cli.standardMethods ++ locs.flatMap locNames ++
      headers.flatMap fun h => h.methods.getD []).eraseDups }

end DiffProve.NginxCheck
