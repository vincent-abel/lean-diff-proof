/-
  DiffProve.NginxAbs
  ------------------
  The outcomes of a server whose selected location is not direct (`root`, `try_files`,
  `error_page`, `index`, named locations), for every set of files and directories, read from
  abstract states that the kernel evaluates.

  An abstract state (`AState`) stands for the states of `Http.State` whose URI is the request path
  followed by a known text (`AUri.path`) or a known text (`AUri.lit`), with the other fields known
  (the method up to `MAgree`). The world (files, directories) is not known: every test of a file or
  of a directory gives both answers, so the abstract evaluation (`aEval`) gives a list of abstract
  outcomes (`AOut`) that covers the outcome of every world. The location that a redirected URI
  selects is given by a function `sel` (read from a product of automata by `NginxCheck`). A program
  of one `rewrite` whose replacement is a URI of the fragment is read with both answers of its
  pattern (only the match for `^`); a URI or a construct outside this fragment (another rewrite
  program, a template with a variable or a capture, a fallback URI that depends on the path) makes
  the evaluation answer `none`.

  Main theorems:
    - `aEval_sound`: every outcome of `Http.evalFrom` from a state that an abstract state stands
      for is covered by an abstract outcome of `aEval`;
    - `aSame_sound`: when `aSame` holds, two servers that select the same blocks in every abstract
      state that the evaluation meets give the same outcome (`Http.evalFrom`), for every world;
    - `evalNginx_of_direct`: a server whose selected location is direct answers `handle`.
-/

import DiffProve.NginxProj

set_option linter.deprecated false

namespace DiffProve.NginxAbs

open DiffProve.Http DiffProve.Intent DiffProve.NginxProj

/-! ### Abstract URIs, states and outcomes -/

/-- A URI: the request path followed by `suf`, or the text `u`. -/
inductive AUri where
  | path (suf : String)
  | lit (u : String)
  deriving DecidableEq, Repr

def AUri.denote (p : String) : AUri → String
  | .path suf => p ++ suf
  | .lit u => u

/-- The URI followed by a text. -/
def AUri.catLit (a : AUri) (t : String) : AUri :=
  match a with
  | .path suf => .path (suf ++ t)
  | .lit u => .lit (u ++ t)

theorem AUri.denote_catLit (p : String) (a : AUri) (t : String) :
    (a.catLit t).denote p = a.denote p ++ t := by
  cases a <;> simp [AUri.catLit, AUri.denote, String.append_assoc]

/-- Two methods that every test of the evaluation answers alike, the listed names being `names`. -/
structure MAgree (names : List String) (m m' : Method) : Prop where
  canRead : m.canRead = m'.canRead
  post    : m = .POST ↔ m' = .POST
  head    : m = .HEAD ↔ m' = .HEAD
  name    : ∀ L : List String, (∀ n ∈ L, n ∈ names) → L.contains m.name = L.contains m'.name

theorem MAgree.refl (names : List String) (m : Method) : MAgree names m m :=
  ⟨rfl, Iff.rfl, Iff.rfl, fun _ _ => rfl⟩

theorem MAgree.proj (names : List String) (m : Method) : MAgree names m (projMethod names m) where
  canRead := (projMethod_canRead names m).symm
  post := by cases m <;> simp [projMethod] <;> split <;> simp
  head := by cases m <;> simp [projMethod] <;> split <;> simp
  name := fun L hL => (projMethod_name_mem hL m).symm

structure AState where
  uri        : AUri
  name       : Option String
  method     : Method
  internal   : Bool
  bodyDone   : Bool
  errorUsed  : Bool
  redirected : Bool
  deriving DecidableEq, Repr

/-- The abstract state stands for the state `s` of a request whose path is `p`. -/
structure Matches (names : List String) (p : String) (a : AState) (s : State) : Prop where
  uri       : s.uri = a.uri.denote p
  name      : s.name = a.name
  method    : MAgree names s.method a.method
  internal  : s.isInternal = a.internal
  bodyDone  : s.bodyDone = a.bodyDone
  errorUsed : s.errorUsed = a.errorUsed
  vars      : s.vars = []
  red       : s.via.isEmpty = !a.redirected

/-- The abstract state of a client request whose method is `m`. -/
def AState.init (m : Method) : AState :=
  ⟨.path "", none, m, false, false, false, false⟩

theorem matches_init (names : List String) (r : HttpRequest) :
    Matches names r.path (AState.init (projMethod names r.method)) (State.init r) where
  uri := by simp [State.init, AState.init, AUri.denote]
  name := rfl
  method := MAgree.proj names r.method
  internal := rfl
  bodyDone := rfl
  errorUsed := rfl
  vars := rfl
  red := rfl

inductive AKind where
  | proxy (u : String)
  | status (c : Nat)
  | file (dir : String)       -- a static file whose name starts with `dir`
  | unmod
  deriving DecidableEq, Repr

structure AOut where
  kind : AKind
  ctx  : Nat
  red  : Bool
  deriving DecidableEq, Repr

def AOut.Covers (a : AOut) (o : HttpOutcome) : Prop :=
  outcomeCtx o = a.ctx ∧ (outcomeVia o).isEmpty = !a.red ∧
  match a.kind, o with
  | .proxy u, .proxyPass u' _ _ => u = u'
  | .status c, .status c' _ _ => c = c'
  | .file d, .file p _ _ => d.toList <+: p.toList
  | .unmod, .unmodeled _ _ => True
  | _, _ => False

/-- `NgAnswer.covers`, for every outcome that the abstract outcome covers. -/
def coversA (n : NgAnswer) (a : AOut) : Bool :=
  (match n.redirected with
    | none => true
    | some b => b == a.red) &&
  (match n.ctx with
    | none => true
    | some c => c == a.ctx) &&
  match n.kind, a.kind with
  | .proxy u, .proxy u' => u == u'
  | .status c, .status c' => c == c'
  | .file d, .file d' => d.toList.isPrefixOf d'.toList
  | _, _ => false

theorem coversA_sound {n : NgAnswer} {a : AOut} {o : HttpOutcome} (ho : a.Covers o)
    (h : coversA n a = true) : n.covers o = true := by
  obtain ⟨hctx, hred, hk⟩ := ho
  unfold coversA at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  unfold NgAnswer.covers NgAnswer.fits
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · cases hr : n.redirected with
    | none => rfl
    | some b =>
      rw [hr] at h1
      simp only [beq_iff_eq] at h1 ⊢
      rw [h1, hred]; simp
  · cases hc : n.ctx with
    | none => rfl
    | some c =>
      rw [hc] at h2
      simp only [beq_iff_eq] at h2 ⊢
      rw [hctx, h2]
  · cases hn : n.kind <;> cases ha : a.kind <;> rw [hn, ha] at h3 <;> simp only [Bool.false_eq_true] at h3 <;>
      rw [ha] at hk <;> cases o <;> simp_all [List.isPrefixOf_iff_prefix]
    · exact List.IsPrefix.trans h3 hk

/-! ### The abstract evaluation of one location -/

inductive ARes where
  | done (o : AOut)
  | goto (a : AState)
  deriving DecidableEq, Repr

def ARes.Covers (names : List String) (p : String) : ARes → Step → Prop
  | .done a, .done o => a.Covers o
  | .goto a, .goto s => Matches names p a s
  | _, _ => False

/-- `LocationBlock.fail`. -/
def aFail (loc : LocationBlock) (a : AState) (code ctx : Nat) : List ARes :=
  if a.errorUsed then [.done ⟨.status code, ctx, a.redirected⟩]
  else
    match loc.errorPages.find? (·.codes.contains code) with
    | none => [.done ⟨.status code, ctx, a.redirected⟩]
    | some page =>
      match page.target with
      | .redirect code' ctx' => [.done ⟨.status code', ctx', true⟩]
      | .uri value => [.goto { a with uri := .lit value, name := none, internal := true, errorUsed := true, method := (if a.method = .HEAD then .HEAD else .GET), redirected := true }]
      | .named name => [.goto { a with name := some name, internal := true, errorUsed := true, redirected := true }]

/-- The URI of a part of a template, if it is a text or the URI. -/
def partA (cur : AUri) : Part → Option AUri
  | .lit t => some (.lit t)
  | .uri => some cur
  | _ => none

/-- Two URIs one after the other, when the result is a URI of the fragment. -/
def aCat : AUri → AUri → Option AUri
  | .lit u, .lit v => some (.lit (u ++ v))
  | .path s, .lit v => some (.path (s ++ v))
  | .lit u, .path s => if u = "" then some (.path s) else none
  | .path _, .path _ => none

def tmplA (cur : AUri) : Template → Option AUri
  | [] => some (.lit "")
  | [x] => partA cur x
  | x :: rest =>
    match partA cur x, tmplA cur rest with
    | some a, some b => aCat a b
    | _, _ => none

/-- Whether the URI ends with a slash, if it is known. -/
def slashA : AUri → Option Bool
  | .lit u => some (endsWithSlash u)
  | .path s => if s.toList = [] then none else some (endsWithSlash s)

inductive AIdx where
  | redirect (u : AUri)
  | missing
  | noIndex

/-- `Http.findIndex`, every test of a file or a directory having both answers. -/
def aIndex (cur : AUri) : List String → List AIdx
  | [] => [.noIndex]
  | name :: rest =>
    if strStartsWith name "/" then [.redirect (.lit name)]
    else .redirect (cur.catLit name) :: .missing :: aIndex cur rest

/-- `LocationBlock.serveFile`; `ns`: the URI is known not to end with a slash. -/
def aServeFile (loc : LocationBlock) (root : Root) (a : AState) (ns : Bool) : List ARes :=
  if !a.method.canRead then aFail loc a 405 loc.ctx
  else
    let idx := (aIndex a.uri loc.index).flatMap fun
      | .redirect u => [ARes.goto { a with uri := u, name := none, internal := true, redirected := true }]
      | .missing => aFail loc a 404 loc.ctx
      | .noIndex => aFail loc a 403 loc.ctx
    let plain := (if a.method = .POST then aFail loc a 405 loc.ctx
        else [ARes.done ⟨.file root.dir, loc.ctx, a.redirected⟩]) ++
      ARes.done ⟨.status 301, loc.ctx, a.redirected⟩ :: aFail loc a 404 loc.ctx
    match slashA a.uri with
    | some true => idx
    | some false => plain
    | none => if ns then plain else idx ++ plain

/-- `LocationBlock.content`, for the request `q`. -/
def aContent (q : HttpRequest) (loc : LocationBlock) (a : AState) (ns : Bool) : List ARes :=
  match loc.upstream with
  | some u =>
    if !a.bodyDone && (!q.hasContentLength && exceedsLimit q.bodySize loc.maxBodyBytes) then
      aFail loc { a with bodyDone := true } 413 loc.ctx
    else [.done ⟨.proxy u, loc.ctx, a.redirected⟩]
  | none =>
    match loc.root with
    | some root => aServeFile loc root a ns
    | none => aFail loc a (if a.method.canRead then 404 else 405) loc.ctx

/-- The URIs of the candidates of `try_files`, each with whether a file found there shows that the URI
    does not end with a slash (`st`: the root of the test does not strip the URI). -/
def candsA (cur : AUri) (st : Bool) : List (Template × Bool) → Option (List (AUri × Bool))
  | [] => some []
  | c :: rest =>
    match tmplA cur c.1, candsA cur st rest with
    | some u, some us => some ((u, !c.2 && (!decide (c.1 = [.uri]) || st)) :: us)
    | _, _ => none

/-- `LocationBlock.serve`. -/
def aServe (q : HttpRequest) (loc : LocationBlock) (tf : Option TryFiles) (a : AState) : Option (List ARes) :=
  match tf with
  | none => some (aContent q loc a false)
  | some t =>
    let fb : Option (List ARes) := match t.fallback with
      | .code c => some (aFail loc a c loc.ctx)
      | .uri v =>
        match tmplA a.uri v with
        | some (.lit u) => some [.goto { a with uri := .lit (withoutArgs u), name := none, internal := true, redirected := true }]
        | _ => none
      | .named n => some [.goto { a with name := some n, internal := true, redirected := true }]
    match candsA a.uri (decide ((loc.root.getD ⟨"html", 0⟩).strip = 0)) t.candidates, fb with
    | some us, some f => some ((us.flatMap fun u => aContent q loc { a with uri := u.1 } u.2) ++ f)
    | _, _ => none

/-- `LocationBlock.afterRewrite` when the URI is not to be selected again: the access phase, then
    the content. -/
def aPlain (q : HttpRequest) (loc : LocationBlock) (a : AState) : Option (List ARes) :=
  match loc.refusal q a.method with
  | some code => some (aFail loc a code loc.ctx)
  | none => aServe q loc loc.tryFiles a

/-- A pattern that matches at the start of every subject, without captures: `^`. -/
def matchesAll : Regex → Bool
  | .empty => true
  | .bol => true
  | .seq a b => matchesAll a && matchesAll b
  | _ => false

/-- The only directive of a program that is one `rewrite`. -/
def oneRewrite : List Instr → Option (Regex × Template × RewriteFlag)
  | [.rewrite rx t flag] => some (rx, t, flag)
  | _ => none

/-- `LocationBlock.afterRewrite` once the pattern of a `rewrite` matched and the URI is `u`. -/
def aHit (q : HttpRequest) (loc : LocationBlock) (a : AState) (u : AUri) : RewriteFlag → Option (List ARes)
  | .redirect code ctx => some [.done ⟨.status code, ctx, a.redirected⟩]
  | .stop => aPlain q loc { a with uri := u, redirected := true }
  | _ => some [.goto { a with uri := u, name := none, internal := true, redirected := true }]

/-- `LocationBlock.step`, for the request `q`: `none` for a rewrite program other than one `rewrite`
    whose replacement is a URI of the fragment. Both answers of its pattern are taken, unless it
    matches every URI (`matchesAll`). -/
def aStep (q : HttpRequest) (loc : LocationBlock) (a : AState) : Option (List ARes) :=
  if loc.isOpaque then some [.done ⟨.unmod, loc.ctx, a.redirected⟩]
  else if a.name.isNone && (loc.isInternal && !a.internal) then some (aFail loc a 404 loc.ctx)
  else if a.name.isNone && (!a.bodyDone && (q.hasContentLength && exceedsLimit q.bodySize loc.maxBodyBytes)) then
    some (aFail loc { a with bodyDone := true } 413 loc.ctx)
  else
    match loc.returnStatus with
    | some code => some [.done ⟨.status code, loc.ctx, a.redirected⟩]
    | none =>
      if loc.program.isEmpty then aPlain q loc a
      else
        match oneRewrite loc.program with
        | none => none
        | some (rx, t, flag) =>
          match tmplA a.uri t with
          | none => none
          | some u =>
            match aHit q loc a u flag, (if matchesAll rx then some [] else aPlain q loc a) with
            | some xs, some ys => some (xs ++ ys)
            | _, _ => none

/-! ### The abstract evaluation of a server -/

/-- The location selected in an abstract state: by name, or given by `sel` for its URI (`none`:
    not known). -/
def selA (locs : List LocationBlock) (sel : AUri → Option (Option LocationBlock)) (a : AState) :
    Option (Option LocationBlock) :=
  match a.name with
  | some n => some (locs.find? (·.isNamed n))
  | none => sel a.uri

/-- The abstract outcomes of a list of results, the redirects evaluated by `k`. -/
def joinRes (k : AState → Option (List AOut)) : List ARes → Option (List AOut)
  | [] => some []
  | .done o :: rest => (joinRes k rest).map (o :: ·)
  | .goto b :: rest =>
    match k b, joinRes k rest with
    | some xs, some ys => some (xs ++ ys)
    | _, _ => none

/-- `Http.evalFrom`, with `left` internal redirects allowed. -/
def aEval (q : HttpRequest) (locs : List LocationBlock) (sel : AUri → Option (Option LocationBlock)) :
    Nat → AState → Option (List AOut)
  | left, a =>
    match selA locs sel a with
    | none => none
    | some none => some [⟨.status (if a.name.isNone then 404 else 500), 0, a.redirected⟩]
    | some (some loc) =>
      match aStep q loc a with
      | none => none
      | some rs => joinRes (fun b => match left with
          | 0 => some [⟨.status 500, 0, b.redirected⟩]
          | l + 1 => aEval q locs sel l b) rs

/-- Two servers select the same block in every abstract state that the evaluation meets. -/
def aSame (q : HttpRequest) (l1 l2 : List LocationBlock) (sel1 sel2 : AUri → Option (Option LocationBlock)) :
    Nat → AState → Bool
  | left, a =>
    match selA l1 sel1 a, selA l2 sel2 a with
    | some w1, some w2 =>
      decide (w1 = w2) &&
      match w1 with
      | none => true
      | some loc =>
        match aStep q loc a with
        | none => false
        | some rs => rs.all fun
          | .done _ => true
          | .goto b => match left with
            | 0 => true
            | l + 1 => aSame q l1 l2 sel1 sel2 l b
    | _, _ => false

/-! ### Soundness of one location -/

section Sound

variable {names : List String} {p : String}

theorem cov_status {a : AState} {s : State} (hm : Matches names p a s) (code ctx : Nat) :
    (ARes.done ⟨.status code, ctx, a.redirected⟩).Covers names p (.done (.status code ctx s.via)) := by
  refine ⟨rfl, ?_, rfl⟩
  simp only [outcomeVia, hm.red]

theorem cov_mem {x : ARes} {l : List ARes} {st : Step} (hx : x ∈ l) (h : x.Covers names p st) :
    ∃ y ∈ l, y.Covers names p st := ⟨x, hx, h⟩

theorem aFail_sound {loc : LocationBlock} {a : AState} {s : State} (hm : Matches names p a s) (code ctx : Nat) :
    ∃ x ∈ aFail loc a code ctx, x.Covers names p (loc.fail s code ctx) := by
  unfold aFail LocationBlock.fail
  rw [hm.errorUsed]
  cases a.errorUsed with
  | true => exact ⟨_, List.mem_singleton_self _, cov_status hm code ctx⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases loc.errorPages.find? (·.codes.contains code) with
    | none => exact ⟨_, List.mem_singleton_self _, cov_status hm code ctx⟩
    | some page =>
      simp only
      cases page.target with
      | redirect c' x' =>
        exact ⟨_, List.mem_singleton_self _, rfl, by simp [outcomeVia], rfl⟩
      | uri value =>
        refine ⟨_, List.mem_singleton_self _, ?_⟩
        have hh := hm.method.head
        refine ⟨rfl, rfl, ?_, rfl, hm.bodyDone, rfl, hm.vars, by simp⟩
        by_cases h1 : s.method = .HEAD
        · have h2 := hh.1 h1
          simp only [h1, h2, ↓reduceIte]; exact MAgree.refl _ _
        · have h2 : ¬ a.method = .HEAD := fun h => h1 (hh.2 h)
          simp only [h1, h2, ↓reduceIte]; exact MAgree.refl _ _
      | named n =>
        exact ⟨_, List.mem_singleton_self _, hm.uri, rfl, hm.method, rfl, hm.bodyDone, rfl, hm.vars, by simp⟩

theorem aCat_denote {x y z : AUri} (h : aCat x y = some z) : z.denote p = x.denote p ++ y.denote p := by
  cases x with
  | lit u =>
    cases y with
    | lit v => simp only [aCat, Option.some.injEq] at h; subst h; rfl
    | path t =>
      simp only [aCat] at h
      split at h
      · next hu => simp only [Option.some.injEq] at h; subst h; subst hu; simp [AUri.denote]
      · cases h
  | path t =>
    cases y with
    | lit v => simp only [aCat, Option.some.injEq] at h; subst h; simp [AUri.denote, String.append_assoc]
    | path _ => simp only [aCat, reduceCtorEq] at h

theorem partA_denote (req : HttpRequest) (m : Method) (cur : AUri) (vars : List (String × String))
    (caps : List (Nat × List Char)) {x : Part} {u : AUri} (h : partA cur x = some u) :
    x.eval req m (cur.denote p) vars caps = u.denote p := by
  cases x <;> simp only [partA, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

theorem tmplA_denote (req : HttpRequest) (m : Method) (cur : AUri) (vars : List (String × String))
    (caps : List (Nat × List Char)) : ∀ (t : Template) {u : AUri}, tmplA cur t = some u →
      evalTemplate req m (cur.denote p) vars caps t = u.denote p
  | [], u, h => by simp only [tmplA, Option.some.injEq] at h; subst h; rfl
  | [x], u, h => by simp only [tmplA] at h; exact partA_denote req m cur vars caps h
  | x :: y :: rest, u, h => by
    simp only [tmplA] at h
    cases hx : partA cur x with
    | none => rw [hx] at h; cases h
    | some a =>
      cases ht : tmplA cur (y :: rest) with
      | none => rw [hx, ht] at h; cases h
      | some b =>
        rw [hx, ht] at h
        simp only at h
        rw [aCat_denote h, ← partA_denote req m cur vars caps hx, ← tmplA_denote req m cur vars caps (y :: rest) ht]
        rfl

theorem slashA_sound {a : AUri} {b : Bool} (h : slashA a = some b) : endsWithSlash (a.denote p) = b := by
  cases a with
  | lit u => simp only [slashA, Option.some.injEq] at h; exact h
  | path s =>
    simp only [slashA] at h
    split at h
    · cases h
    · next hs => simp only [Option.some.injEq] at h; rw [← h]; exact endsWithSlash_append p s hs

/-- An answer of `Http.findIndex` and an abstract one. -/
def IdxRel (p : String) : AIdx → IndexResult → Prop
  | .redirect u, .redirect v => v = u.denote p
  | .missing, .missingDir => True
  | .noIndex, .noIndex => True
  | _, _ => False

theorem aIndex_sound (w : World) (root : Root) (cur : AUri) : ∀ (names' : List String) (dc : Bool),
    ∃ x ∈ aIndex cur names', IdxRel p x (findIndex w root (cur.denote p) dc names')
  | [], dc => ⟨.noIndex, by simp [aIndex], by simp [findIndex, IdxRel]⟩
  | name :: rest, dc => by
    unfold aIndex findIndex
    by_cases hs : strStartsWith name "/" = true
    · simp only [hs, ↓reduceIte]
      exact ⟨_, List.mem_singleton_self _, rfl⟩
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      split
      · exact ⟨_, List.mem_cons_self .., by simp [IdxRel, AUri.denote_catLit]⟩
      · split
        · obtain ⟨x, hx, hr⟩ := aIndex_sound w root cur rest true
          exact ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx), hr⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), trivial⟩

theorem prefix_root_path (root : Root) (uri : String) : root.dir.toList <+: (root.path uri).toList := by
  simp only [Root.path, String.toList_append]
  exact List.prefix_append _ _

theorem aServeFile_sound (req : HttpRequest) {loc : LocationBlock} {root : Root} {a : AState} {s : State}
    (hm : Matches names p a s) {ns : Bool} (hns : ns = true → endsWithSlash s.uri = false) :
    ∃ x ∈ aServeFile loc root a ns, x.Covers names p (loc.serveFile req root s) := by
  unfold aServeFile LocationBlock.serveFile
  rw [hm.method.canRead]
  cases hc : a.method.canRead with
  | false => exact aFail_sound hm 405 loc.ctx
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hidx : endsWithSlash s.uri = true →
        ∃ x ∈ (aIndex a.uri loc.index).flatMap (fun
          | .redirect u => [ARes.goto { a with uri := u, name := none, internal := true, redirected := true }]
          | .missing => aFail loc a 404 loc.ctx
          | .noIndex => aFail loc a 403 loc.ctx),
          x.Covers names p (match findIndex req.world root s.uri false loc.index with
            | .redirect uri =>
              .goto { s with uri := uri, name := none, isInternal := true, via := ⟨loc.hopCtx, .index⟩ :: s.via }
            | .missingDir => loc.fail s 404 loc.ctx
            | .noIndex => loc.fail s 403 loc.ctx) := by
      intro _
      obtain ⟨y, hy, hr⟩ := aIndex_sound (p := p) req.world root a.uri loc.index false
      rw [← hm.uri] at hr
      revert hr
      cases findIndex req.world root s.uri false loc.index with
      | redirect v =>
        cases y with
        | redirect u =>
          intro hr
          refine ⟨_, List.mem_flatMap.2 ⟨_, hy, List.mem_singleton_self _⟩, hr, rfl, hm.method, rfl,
            hm.bodyDone, hm.errorUsed, hm.vars, by simp⟩
        | _ => intro hr; cases hr
      | missingDir =>
        cases y with
        | missing =>
          intro _
          obtain ⟨z, hz, hc⟩ := aFail_sound (loc := loc) hm 404 loc.ctx
          exact ⟨z, List.mem_flatMap.2 ⟨_, hy, hz⟩, hc⟩
        | _ => intro hr; cases hr
      | noIndex =>
        cases y with
        | noIndex =>
          intro _
          obtain ⟨z, hz, hc⟩ := aFail_sound (loc := loc) hm 403 loc.ctx
          exact ⟨z, List.mem_flatMap.2 ⟨_, hy, hz⟩, hc⟩
        | _ => intro hr; cases hr
    have hplain : endsWithSlash s.uri = false →
        ∃ x ∈ (if a.method = .POST then aFail loc a 405 loc.ctx
            else [ARes.done ⟨.file root.dir, loc.ctx, a.redirected⟩]) ++
          ARes.done ⟨.status 301, loc.ctx, a.redirected⟩ :: aFail loc a 404 loc.ctx,
          x.Covers names p (if isFile req.world (root.path s.uri) then
              (if s.method = .POST then loc.fail s 405 loc.ctx
               else .done (.file (root.path s.uri) loc.ctx s.via))
            else if isDir req.world (root.path s.uri) then .done (.status 301 loc.ctx s.via)
            else loc.fail s 404 loc.ctx) := by
      intro _
      by_cases hf : isFile req.world (root.path s.uri) = true
      · rw [if_pos hf]
        by_cases hp : s.method = .POST
        · have hp' := hm.method.post.1 hp
          rw [if_pos hp, if_pos hp']
          obtain ⟨z, hz, hc⟩ := aFail_sound (loc := loc) hm 405 loc.ctx
          exact ⟨z, List.mem_append_left _ hz, hc⟩
        · have hp' : ¬ a.method = .POST := fun h => hp (hm.method.post.2 h)
          rw [if_neg hp, if_neg hp']
          refine ⟨_, List.mem_append_left _ (List.mem_singleton_self _), rfl, ?_, prefix_root_path root s.uri⟩
          simp only [outcomeVia, hm.red]
      · rw [if_neg hf]
        by_cases hd : isDir req.world (root.path s.uri) = true
        · rw [if_pos hd]
          exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), cov_status hm 301 loc.ctx⟩
        · rw [if_neg hd]
          obtain ⟨z, hz, hc⟩ := aFail_sound (loc := loc) hm 404 loc.ctx
          exact ⟨z, List.mem_append_right _ (List.mem_cons_of_mem _ hz), hc⟩
    cases hsl : slashA a.uri with
    | some b =>
      have he := slashA_sound (p := p) hsl
      rw [← hm.uri] at he
      cases b with
      | true => simp only [he, ↓reduceIte]; exact hidx he
      | false => simp only [he, Bool.false_eq_true, ↓reduceIte]; exact hplain he
    | none =>
      simp only
      cases he : endsWithSlash s.uri with
      | true =>
        simp only [↓reduceIte]
        cases ns with
        | true => rw [hns rfl] at he; cases he
        | false =>
          obtain ⟨z, hz, hc⟩ := hidx he
          exact ⟨z, List.mem_append_left _ hz, hc⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨z, hz, hc⟩ := hplain he
        cases ns with
        | true => exact ⟨z, hz, hc⟩
        | false => exact ⟨z, List.mem_append_right _ hz, hc⟩

theorem Matches.withBody {a : AState} {s : State} (hm : Matches names p a s) :
    Matches names p { a with bodyDone := true } { s with bodyDone := true } :=
  ⟨hm.uri, hm.name, hm.method, hm.internal, rfl, hm.errorUsed, hm.vars, hm.red⟩

theorem Matches.withUri {a : AState} {s : State} (hm : Matches names p a s) {u : AUri} {v : String}
    (hv : v = u.denote p) : Matches names p { a with uri := u } { s with uri := v } :=
  ⟨hv, hm.name, hm.method, hm.internal, hm.bodyDone, hm.errorUsed, hm.vars, hm.red⟩

variable {P : Params} {r q : HttpRequest}

theorem refusal_agree_m (h : Agree P r q) {m m' : Method} (hm : MAgree P.names m m') {loc : LocationBlock}
    (hok : locOkB P loc = true) : loc.refusal r m = loc.refusal q m' := by
  simp only [locOkB, Bool.and_eq_true] at hok
  obtain ⟨⟨_, hrules⟩, hle⟩ := hok
  unfold LocationBlock.refusal
  rw [addressAllowed_agree h _ hrules, h.auth]
  cases hl : loc.limitExcept with
  | none => rfl
  | some l =>
    rw [hl] at hle
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hle
    simp only
    rw [hm.name l.methods hle.1, addressAllowed_agree h _ hle.2]

theorem limit_agree (h : Agree P r q) {loc : LocationBlock} (hok : locOkB P loc = true) :
    exceedsLimit r.bodySize loc.maxBodyBytes = exceedsLimit q.bodySize loc.maxBodyBytes := by
  apply exceedsLimit_agree h
  intro l hl
  simp only [locOkB, Bool.and_eq_true] at hok
  have := hok.1.1
  rw [hl] at this
  simpa using this

theorem aContent_sound (h : Agree P r q) {loc : LocationBlock} (hok : locOkB P loc = true) {a : AState}
    {s : State} (hm : Matches P.names p a s) {ns : Bool} (hns : ns = true → endsWithSlash s.uri = false) :
    ∃ x ∈ aContent q loc a ns, x.Covers P.names p (loc.content r s) := by
  unfold aContent LocationBlock.content
  cases hu : loc.upstream with
  | some u =>
    dsimp only
    rw [hm.bodyDone, h.cl, limit_agree h hok]
    by_cases hc : (!a.bodyDone && (!q.hasContentLength && exceedsLimit q.bodySize loc.maxBodyBytes)) = true
    · rw [if_pos hc, if_pos hc]
      exact aFail_sound hm.withBody 413 loc.ctx
    · rw [if_neg hc, if_neg hc]
      exact ⟨_, List.mem_singleton_self _, rfl, by simp only [outcomeVia, hm.red], rfl⟩
  | none =>
    dsimp only
    cases hr : loc.root with
    | some root => exact aServeFile_sound r hm hns
    | none =>
      dsimp only
      rw [hm.method.canRead]
      exact aFail_sound hm _ loc.ctx

theorem findCandidate_some (req : HttpRequest) (root : Root) (s : State) :
    ∀ (cands : List (Template × Bool)) {uri : String}, findCandidate req root s cands = some uri →
      ∃ c ∈ cands, uri = evalTemplate req s.method s.uri s.vars [] c.1 ∧
        candidateExists req.world root c.1 c.2 uri = true
  | [], _, h => by simp [findCandidate] at h
  | c :: rest, uri, h => by
    unfold findCandidate at h
    simp only at h
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      exact ⟨c, List.mem_cons_self .., h.symm, h ▸ hc⟩
    · obtain ⟨c', hc, he⟩ := findCandidate_some req root s rest h
      exact ⟨c', List.mem_cons_of_mem _ hc, he⟩

theorem endsWithSlash_congr {a b : String} (h : a.toList = b.toList) : endsWithSlash a = endsWithSlash b := by
  unfold endsWithSlash; rw [h]

/-- A file found by a candidate of `try_files` does not end with a slash, nor does its URI. -/
theorem candidate_noSlash {w : World} {root : Root} {t : Template} {uri : String}
    (h : candidateExists w root t false uri = true) (hst : t = [.uri] → root.strip = 0) :
    endsWithSlash uri = false := by
  by_cases he : uri.toList = []
  · unfold endsWithSlash; rw [he]; rfl
  · unfold candidateExists isFile at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
    have h1 := h.1
    split at h1
    · next ht =>
      have hs := hst ht
      unfold Root.path at h1
      rw [hs, List.drop_zero] at h1
      rw [endsWithSlash_append _ _ (by rw [String.toList_ofList]; exact he),
        endsWithSlash_congr (b := uri) (by rw [String.toList_ofList])] at h1
      exact h1
    · rw [endsWithSlash_append _ _ he] at h1
      exact h1

theorem candsA_mem (cur : AUri) (st : Bool) : ∀ (cands : List (Template × Bool)) {us : List (AUri × Bool)},
    candsA cur st cands = some us →
    ∀ c ∈ cands, ∃ u ∈ us, tmplA cur c.1 = some u.1 ∧ u.2 = (!c.2 && (!decide (c.1 = [.uri]) || st))
  | [], _, _, c, hc => by cases hc
  | c :: rest, us, h, c', hc' => by
    unfold candsA at h
    cases h1 : tmplA cur c.1 with
    | none => rw [h1] at h; cases h
    | some u =>
      cases h2 : candsA cur st rest with
      | none => rw [h1, h2] at h; cases h
      | some vs =>
        rw [h1, h2] at h
        simp only [Option.some.injEq] at h
        subst h
        rcases List.mem_cons.1 hc' with rfl | hc'
        · exact ⟨_, List.mem_cons_self .., h1, rfl⟩
        · obtain ⟨v, hv, hv'⟩ := candsA_mem cur st rest h2 c' hc'
          exact ⟨v, List.mem_cons_of_mem _ hv, hv'⟩

theorem aServe_sound (h : Agree P r q) {loc : LocationBlock} (hok : locOkB P loc = true) (tf : Option TryFiles)
    {a : AState} {s : State} (hm : Matches P.names p a s) {rs : List ARes} (hr : aServe q loc tf a = some rs) :
    ∃ x ∈ rs, x.Covers P.names p (loc.serve r tf s) := by
  cases tf with
  | none =>
    simp only [aServe, Option.some.injEq] at hr
    subst hr
    exact aContent_sound h hok hm (fun h => absurd h Bool.false_ne_true)
  | some t =>
    simp only [aServe] at hr
    split at hr
    · next us f hus hf =>
      simp only [Option.some.injEq] at hr
      subst hr
      simp only [LocationBlock.serve]
      cases hc : findCandidate r (loc.root.getD ⟨"html", 0⟩) s t.candidates with
      | some uri =>
        simp only
        obtain ⟨c, hcm, hcu, hex⟩ := findCandidate_some r _ s t.candidates hc
        obtain ⟨u, hu, hut, hflag⟩ := candsA_mem a.uri _ t.candidates hus c hcm
        have hv : uri = u.1.denote p := by
          rw [hcu, hm.vars, hm.uri]; exact tmplA_denote r s.method a.uri [] [] c.1 hut
        have hns : u.2 = true → endsWithSlash ({ s with uri := uri } : State).uri = false := by
          intro h2
          rw [hflag] at h2
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq,
            decide_eq_false_iff_not] at h2
          obtain ⟨hd, hst⟩ := h2
          rw [hd] at hex
          exact candidate_noSlash hex (fun ht => by
            rcases hst with hst | hst
            · exact absurd ht hst
            · exact hst)
        obtain ⟨z, hz, hcov⟩ := aContent_sound h hok (hm.withUri hv) hns
        exact ⟨z, List.mem_append_left _ (List.mem_flatMap.2 ⟨u, hu, hz⟩), hcov⟩
      | none =>
        simp only
        revert hf
        cases t.fallback with
        | code c =>
          intro hf
          simp only [Option.some.injEq] at hf
          subst hf
          obtain ⟨z, hz, hcov⟩ := aFail_sound (loc := loc) hm c loc.ctx
          exact ⟨z, List.mem_append_right _ hz, hcov⟩
        | uri v =>
          intro hf
          simp only at hf
          split at hf
          · next u hu =>
            simp only [Option.some.injEq] at hf
            subst hf
            have hv : evalTemplate r s.method s.uri s.vars [] v = u := by
              rw [hm.vars, hm.uri]; exact tmplA_denote r s.method a.uri [] [] v hu
            refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
            refine ⟨by rw [hv]; rfl, rfl, hm.method, rfl, hm.bodyDone, hm.errorUsed, hm.vars, by simp⟩
          · cases hf
        | named n =>
          intro hf
          simp only [Option.some.injEq] at hf
          subst hf
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hm.uri, rfl, hm.method, rfl,
            hm.bodyDone, hm.errorUsed, hm.vars, by simp⟩
    · cases hr

theorem state_eta (s : State) : { s with uri := s.uri, vars := s.vars, via := s.via } = s := rfl

theorem aPlain_sound (h : Agree P r q) {loc : LocationBlock} (hok : locOkB P loc = true)
    {a : AState} {s : State} (hm : Matches P.names p a s) {m : Method} (hmm : MAgree P.names m a.method)
    {rs : List ARes} (hr : aPlain q loc a = some rs) :
    ∃ x ∈ rs, x.Covers P.names p (match loc.refusal r m with
      | some code => loc.fail s code loc.ctx
      | none => loc.serve r loc.tryFiles s) := by
  unfold aPlain at hr
  rw [refusal_agree_m h hmm hok]
  split at hr
  · simp only [Option.some.injEq] at hr; subst hr
    exact aFail_sound hm _ loc.ctx
  · exact aServe_sound h hok loc.tryFiles hm hr

theorem oneRewrite_some : ∀ {l : List Instr} {rx : Regex} {t : Template} {flag : RewriteFlag},
    oneRewrite l = some (rx, t, flag) → l = [.rewrite rx t flag]
  | [.rewrite _ _ _], _, _, _, h => by simp only [oneRewrite, Option.some.injEq, Prod.mk.injEq] at h; rw [h.1, h.2.1, h.2.2]
  | [], _, _, _, h => by simp [oneRewrite] at h
  | [.set _ _], _, _, _, h => by simp [oneRewrite] at h
  | [.ret _ _ _], _, _, _, h => by simp [oneRewrite] at h
  | [.branch _ _ _], _, _, _, h => by simp [oneRewrite] at h
  | _ :: _ :: _, _, _, _, h => by simp [oneRewrite] at h

theorem run_self_of_matchesAll (nc : Bool) : ∀ {rx : Regex}, matchesAll rx = true →
    ∀ {p : Regex.Pos}, p.atStart = true → p ∈ Regex.run nc rx p
  | .empty, _, p, _ => by simp [Regex.run]
  | .bol, _, p, hp => by simp [Regex.run, hp]
  | .seq a b, h, p, hp => by
    simp only [matchesAll, Bool.and_eq_true] at h
    simp only [Regex.run, List.mem_flatMap]
    exact ⟨p, run_self_of_matchesAll nc h.1 hp, run_self_of_matchesAll nc h.2 hp⟩
  | .lit _, h, _, _ => by simp [matchesAll] at h
  | .cls _ _, h, _, _ => by simp [matchesAll] at h
  | .eol, h, _, _ => by simp [matchesAll] at h
  | .alt _ _, h, _, _ => by simp [matchesAll] at h
  | .rep _ _ _ _, h, _, _ => by simp [matchesAll] at h
  | .group _ _, h, _, _ => by simp [matchesAll] at h

theorem search_of_matchesAll {rx : Regex} (h : matchesAll rx = true) (nc : Bool) (u : String) :
    rx.search nc u ≠ none := by
  unfold Regex.search
  cases u.toList with
  | nil =>
    have hself := run_self_of_matchesAll nc h (p := { rest := [], atStart := true }) rfl
    simp only [Regex.searchFrom]
    cases hr : Regex.run nc rx { rest := [], atStart := true } with
    | nil => rw [hr] at hself; cases hself
    | cons x xs => simp
  | cons c cs =>
    have hself := run_self_of_matchesAll nc h (p := { rest := c :: cs, atStart := true }) rfl
    simp only [Regex.searchFrom]
    cases hr : Regex.run nc rx { rest := c :: cs, atStart := true } with
    | nil => rw [hr] at hself; cases hself
    | cons x xs => simp

theorem aStep_sound (h : Agree P r q) {loc : LocationBlock} (hok : locOkB P loc = true)
    {a : AState} {s : State} (hm : Matches P.names p a s) {rs : List ARes} (hr : aStep q loc a = some rs) :
    ∃ x ∈ rs, x.Covers P.names p (loc.step r s) := by
  unfold aStep at hr
  unfold LocationBlock.step
  rw [hm.name, hm.internal, hm.bodyDone, h.cl, limit_agree h hok]
  split
  · rw [if_pos (by assumption)] at hr
    simp only [Option.some.injEq] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, rfl, by simp only [outcomeVia, hm.red], trivial⟩
  · rw [if_neg (by assumption)] at hr
    split
    · rw [if_pos (by assumption)] at hr
      simp only [Option.some.injEq] at hr; subst hr
      exact aFail_sound hm 404 loc.ctx
    · rw [if_neg (by assumption)] at hr
      split
      · rw [if_pos (by assumption)] at hr
        simp only [Option.some.injEq] at hr; subst hr
        exact aFail_sound hm.withBody 413 loc.ctx
      · rw [if_neg (by assumption)] at hr
        cases hrs : loc.returnStatus with
        | some code =>
          rw [hrs] at hr
          simp only [Option.some.injEq] at hr; subst hr
          exact ⟨_, List.mem_singleton_self _, cov_status hm code loc.ctx⟩
        | none =>
          rw [hrs] at hr
          simp only at hr ⊢
          by_cases hp : loc.program.isEmpty = true
          · rw [if_pos hp] at hr
            have hprog : loc.program = [] := List.isEmpty_iff.1 hp
            rw [hprog]
            simp only [exec, LocationBlock.afterRewrite, Bool.false_eq_true, ↓reduceIte]
            exact aPlain_sound h hok hm hm.method hr
          · rw [if_neg hp] at hr
            cases ho : oneRewrite loc.program with
            | none => rw [ho] at hr; cases hr
            | some x =>
              obtain ⟨rx, t, flag⟩ := x
              rw [ho] at hr
              simp only at hr
              rw [oneRewrite_some ho]
              cases hu : tmplA a.uri t with
              | none => rw [hu] at hr; cases hr
              | some u =>
                rw [hu] at hr
                simp only at hr
                cases hh : aHit q loc a u flag with
                | none => rw [hh] at hr; cases hr
                | some xs =>
                  cases hmiss : (if matchesAll rx = true then some [] else aPlain q loc a) with
                  | none => rw [hh, hmiss] at hr; cases hr
                  | some ys =>
                    rw [hh, hmiss] at hr
                    simp only [Option.some.injEq] at hr; subst hr
                    simp only [exec]
                    cases hs : rx.search false s.uri with
                    | none =>
                      simp only [LocationBlock.afterRewrite, Bool.false_eq_true, ↓reduceIte]
                      by_cases hall : matchesAll rx = true
                      · exact absurd hs (search_of_matchesAll hall false s.uri)
                      · rw [if_neg hall] at hmiss
                        obtain ⟨x, hx, hc⟩ := aPlain_sound h hok hm hm.method hmiss
                        exact ⟨x, List.mem_append_right _ hx, hc⟩
                    | some caps =>
                      have huri : evalTemplate r s.method s.uri s.vars caps t = u.denote p := by
                        rw [hm.uri]; exact tmplA_denote r s.method a.uri s.vars caps t hu
                      cases flag with
                      | next =>
                        simp only [aHit, Option.some.injEq] at hh; subst hh
                        simp only [LocationBlock.afterRewrite, ↓reduceIte]
                        exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _),
                          huri, rfl, hm.method, rfl, hm.bodyDone, hm.errorUsed, hm.vars, rfl⟩
                      | last =>
                        simp only [aHit, Option.some.injEq] at hh; subst hh
                        simp only [LocationBlock.afterRewrite, ↓reduceIte]
                        exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _),
                          huri, rfl, hm.method, rfl, hm.bodyDone, hm.errorUsed, hm.vars, rfl⟩
                      | stop =>
                        simp only [aHit] at hh
                        simp only [LocationBlock.afterRewrite, Bool.false_eq_true, ↓reduceIte]
                        have hm' : Matches P.names p { a with uri := u, redirected := true }
                            { s with uri := evalTemplate r s.method s.uri s.vars caps t, vars := s.vars,
                                     via := ⟨loc.hopCtx, .rewrite⟩ :: s.via } :=
                          ⟨huri, hm.name, hm.method, hm.internal, hm.bodyDone, hm.errorUsed, hm.vars, rfl⟩
                        obtain ⟨x, hx, hc⟩ := aPlain_sound h hok hm' hm.method hh
                        exact ⟨x, List.mem_append_left _ hx, hc⟩
                      | redirect code ctx =>
                        simp only [aHit, Option.some.injEq] at hh; subst hh
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), cov_status hm code ctx⟩

/-! ### Soundness of the evaluation of a server -/

theorem selA_sound {locs : List LocationBlock} {sel : AUri → Option (Option LocationBlock)}
    (hsel : ∀ (u : AUri) (w : Option LocationBlock), sel u = some w → ∀ rx, selectLocation locs (u.denote r.path) rx = w)
    {a : AState} {s : State} (hm : Matches names r.path a s) {w : Option LocationBlock} (h : selA locs sel a = some w) :
    selectState locs r s = w := by
  unfold selA at h
  unfold selectState
  rw [hm.name]
  cases hn : a.name with
  | some n => rw [hn] at h; simp only [Option.some.injEq] at h; exact h
  | none => rw [hn] at h; simp only; rw [hm.uri]; exact hsel _ _ h _

theorem joinRes_done {k : AState → Option (List AOut)} : ∀ {rs : List ARes} {outs : List AOut},
    joinRes k rs = some outs → ∀ {o : AOut}, ARes.done o ∈ rs → o ∈ outs
  | [], _, _, _, hx => by cases hx
  | .done o' :: rest, outs, h, o, hx => by
    simp only [joinRes] at h
    cases hj : joinRes k rest with
    | none => rw [hj] at h; cases h
    | some ys =>
      rw [hj] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      rcases List.mem_cons.1 hx with hx | hx
      · cases hx; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (joinRes_done hj hx)
  | .goto b :: rest, outs, h, o, hx => by
    simp only [joinRes] at h
    split at h
    · next xs ys _ hj =>
      simp only [Option.some.injEq] at h
      subst h
      rcases List.mem_cons.1 hx with hx | hx
      · cases hx
      · exact List.mem_append_right _ (joinRes_done hj hx)
    · cases h

theorem joinRes_goto {k : AState → Option (List AOut)} : ∀ {rs : List ARes} {outs : List AOut},
    joinRes k rs = some outs → ∀ {b : AState}, ARes.goto b ∈ rs → ∃ xs, k b = some xs ∧ ∀ o ∈ xs, o ∈ outs
  | [], _, _, _, hx => by cases hx
  | .done o' :: rest, outs, h, b, hx => by
    simp only [joinRes] at h
    cases hj : joinRes k rest with
    | none => rw [hj] at h; cases h
    | some ys =>
      rw [hj] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      rcases List.mem_cons.1 hx with hx | hx
      · cases hx
      · obtain ⟨xs, hk, hs⟩ := joinRes_goto hj hx
        exact ⟨xs, hk, fun o ho => List.mem_cons_of_mem _ (hs o ho)⟩
  | .goto b' :: rest, outs, h, b, hx => by
    simp only [joinRes] at h
    split at h
    · next xs ys hk hj =>
      simp only [Option.some.injEq] at h
      subst h
      rcases List.mem_cons.1 hx with hx | hx
      · cases hx; exact ⟨xs, hk, fun o ho => List.mem_append_left _ ho⟩
      · obtain ⟨zs, hk', hs⟩ := joinRes_goto hj hx
        exact ⟨zs, hk', fun o ho => List.mem_append_right _ (hs o ho)⟩
    · cases h

/-- **The abstract evaluation covers every world.** Every outcome of `Http.evalFrom` from a state
    that an abstract state stands for is covered by one of its abstract outcomes, when `sel` gives
    the selection of every URI it knows and the constants of the locations are those of `P`. -/
theorem aEval_sound (h : Agree P r q) {locs : List LocationBlock} (hlocs : locs.all (locOkB P) = true)
    {sel : AUri → Option (Option LocationBlock)}
    (hsel : ∀ (u : AUri) (w : Option LocationBlock), sel u = some w → ∀ rx, selectLocation locs (u.denote r.path) rx = w) :
    ∀ (left : Nat) (a : AState) (s : State), Matches P.names r.path a s → ∀ outs, aEval q locs sel left a = some outs →
      ∃ o ∈ outs, o.Covers (evalFrom locs r left s) := by
  intro left
  induction left with
  | zero =>
    intro a s hm outs ho
    unfold aEval at ho
    unfold evalFrom
    split at ho
    · cases ho
    · next hw =>
      rw [selA_sound hsel hm hw]
      simp only [Option.some.injEq] at ho; subst ho
      refine ⟨_, List.mem_singleton_self _, rfl, by simp only [outcomeVia, hm.red], ?_⟩
      simp only [hm.name]
    · next loc hw =>
      rw [selA_sound hsel hm hw]
      have hloc : locOkB P loc = true := List.all_eq_true.1 hlocs loc (selectState_mem (selA_sound hsel hm hw))
      split at ho
      · cases ho
      · next rs hrs =>
        obtain ⟨x, hx, hcov⟩ := aStep_sound h hloc hm hrs
        simp only
        revert hcov
        cases loc.step r s with
        | done o =>
          cases x with
          | done ao => intro hcov; exact ⟨ao, joinRes_done ho hx, hcov⟩
          | goto _ => intro hcov; cases hcov
        | goto next =>
          cases x with
          | done _ => intro hcov; cases hcov
          | goto b =>
            intro hcov
            obtain ⟨xs, hk, hsub⟩ := joinRes_goto ho hx
            simp only [Option.some.injEq] at hk; subst hk
            exact ⟨_, hsub _ (List.mem_singleton_self _), rfl, by simp only [outcomeVia, hcov.red], rfl⟩
  | succ l ih =>
    intro a s hm outs ho
    unfold aEval at ho
    unfold evalFrom
    split at ho
    · cases ho
    · next hw =>
      rw [selA_sound hsel hm hw]
      simp only [Option.some.injEq] at ho; subst ho
      refine ⟨_, List.mem_singleton_self _, rfl, by simp only [outcomeVia, hm.red], ?_⟩
      simp only [hm.name]
    · next loc hw =>
      rw [selA_sound hsel hm hw]
      have hloc : locOkB P loc = true := List.all_eq_true.1 hlocs loc (selectState_mem (selA_sound hsel hm hw))
      split at ho
      · cases ho
      · next rs hrs =>
        obtain ⟨x, hx, hcov⟩ := aStep_sound h hloc hm hrs
        simp only
        revert hcov
        cases loc.step r s with
        | done o =>
          cases x with
          | done ao => intro hcov; exact ⟨ao, joinRes_done ho hx, hcov⟩
          | goto _ => intro hcov; cases hcov
        | goto next =>
          cases x with
          | done _ => intro hcov; cases hcov
          | goto b =>
            intro hcov
            obtain ⟨xs, hk, hsub⟩ := joinRes_goto ho hx
            obtain ⟨o, ho', hc⟩ := ih b next hcov xs hk
            exact ⟨o, hsub o ho', hc⟩

/-- **Two servers that select the same blocks give the same outcome**, for every world. -/
theorem aSame_sound (h : Agree P r q) {l1 l2 : List LocationBlock} (hl1 : l1.all (locOkB P) = true)
    {sel1 sel2 : AUri → Option (Option LocationBlock)}
    (hsel1 : ∀ (u : AUri) (w : Option LocationBlock), sel1 u = some w → ∀ rx, selectLocation l1 (u.denote r.path) rx = w)
    (hsel2 : ∀ (u : AUri) (w : Option LocationBlock), sel2 u = some w → ∀ rx, selectLocation l2 (u.denote r.path) rx = w) :
    ∀ (left : Nat) (a : AState) (s : State), Matches P.names r.path a s → aSame q l1 l2 sel1 sel2 left a = true →
      evalFrom l1 r left s = evalFrom l2 r left s := by
  intro left
  induction left with
  | zero =>
    intro a s hm hs
    unfold aSame at hs
    split at hs
    · next w1 w2 h1 h2 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨he, _⟩ := hs
      subst he
      unfold evalFrom
      rw [selA_sound hsel1 hm h1, selA_sound hsel2 hm h2]
    · cases hs
  | succ l ih =>
    intro a s hm hs
    unfold aSame at hs
    split at hs
    · next w1 w2 h1 h2 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨he, hrest⟩ := hs
      subst he
      unfold evalFrom
      rw [selA_sound hsel1 hm h1, selA_sound hsel2 hm h2]
      cases w1 with
      | none => rfl
      | some loc =>
        simp only at hrest ⊢
        have hloc : locOkB P loc = true :=
          List.all_eq_true.1 hl1 loc (selectState_mem (selA_sound hsel1 hm h1))
        split at hrest
        · cases hrest
        · next rs hrs =>
          cases hst : loc.step r s with
          | done o => rfl
          | goto next =>
            obtain ⟨x, hx, hcov⟩ := aStep_sound h hloc hm hrs
            rw [hst] at hcov
            cases x with
            | done _ => cases hcov
            | goto b =>
              have hb := List.all_eq_true.1 hrest _ hx
              simp only at hb
              exact ih b next hcov hb
    · cases hs

/-- **A server whose selected location is direct** answers with `handle`, and `404` without a
    selected location. -/
theorem evalNginx_of_direct (locs : List LocationBlock) (req : HttpRequest) :
    (selectLocation locs req.path req.regex = none → evalNginx locs req = .status 404) ∧
    (∀ loc, selectLocation locs req.path req.regex = some loc → loc.isDirect = true →
      evalNginx locs req = loc.handle req) := by
  have hsel : selectState locs req (State.init req) = selectLocation locs req.path req.regex := by
    simp [selectState, State.init, State.regex]
  refine ⟨fun hn => ?_, fun loc hl hd => ?_⟩
  · unfold evalNginx evalFrom
    rw [hsel, hn]
    rfl
  · unfold evalNginx evalFrom
    rw [hsel, hl]
    simp only [step_direct loc req hd]

end Sound

end DiffProve.NginxAbs
