/-
  DiffProve.NginxProj
  -------------------
  A finite set of representatives for the dimensions of a request other than its path.

  `DiffProve.NginxRead` reads the region, `Cli.Sendable` and the outcome of a request (direct
  locations) at the product state of its path, from its other dimensions: the method, the body
  size, the content length, the credentials, the client address and the server. Each of them is
  read only through comparisons with constants of the configuration and of the intent: a body
  size against limits and bounds, an address against the bounds of ranges, a server against
  indices, a method against lists of names. So each dimension is projected onto a finite set of
  representatives that answers every such comparison as the value itself does:

    - a number onto the largest candidate at most it, the candidates being `0`, every threshold
      `t` and `t + 1` (`projNat`); `projNat_le_iff`, `le_projNat_iff`: `x ≤ t` and `t ≤ x` are
      unchanged for every threshold `t`;
    - a server onto itself below a bound `N`, onto `N` from it on (`projServer`);
    - a method onto itself when it is one of the seven known methods or an `other` whose name is
      listed, onto `other fresh` otherwise, `fresh` being a name longer than every listed one
      (`projMethod`); the tests of a method by name are unchanged (`projMethod_name_mem`).

  A check over the representatives (finite lists, decided by the kernel) then covers every request.
-/

import DiffProve.NginxRead

namespace DiffProve.NginxProj

open DiffProve.Http

/-! ### Numbers -/

/-- The candidates of the thresholds `ts`: `0`, each threshold and the number after it. -/
def cands (ts : List Nat) : List Nat := 0 :: ts.flatMap (fun t => [t, t + 1])

def projGo (x : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | c :: cs, acc => projGo x cs (if c ≤ x ∧ acc < c then c else acc)

theorem projGo_spec (x : Nat) : ∀ (cs : List Nat) (acc : Nat), acc ≤ x →
    projGo x cs acc ≤ x ∧ acc ≤ projGo x cs acc ∧ (projGo x cs acc = acc ∨ projGo x cs acc ∈ cs) ∧
      ∀ c ∈ cs, c ≤ x → c ≤ projGo x cs acc := by
  intro cs
  induction cs with
  | nil => intro acc h; exact ⟨h, Nat.le_refl _, Or.inl rfl, fun c hc => by cases hc⟩
  | cons c cs ih =>
    intro acc h
    by_cases hc : c ≤ x ∧ acc < c
    · have hn : (if c ≤ x ∧ acc < c then c else acc) = c := by
        simp only [hc, and_self, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := ih c hc.1
      simp only [projGo, hn]
      refine ⟨h1, by omega, ?_, ?_⟩
      · rcases h3 with h3 | h3
        · exact Or.inr (by rw [h3]; exact List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h3)
      · intro d hd hdx
        rcases List.mem_cons.1 hd with rfl | hd
        · exact h2
        · exact h4 d hd hdx
    · have hn : (if c ≤ x ∧ acc < c then c else acc) = acc := by
        simp only [hc, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := ih acc h
      simp only [projGo, hn]
      refine ⟨h1, h2, ?_, ?_⟩
      · rcases h3 with h3 | h3
        · exact Or.inl h3
        · exact Or.inr (List.mem_cons_of_mem _ h3)
      · intro d hd hdx
        rcases List.mem_cons.1 hd with rfl | hd
        · have : d ≤ acc := by
            by_cases hle : d ≤ x
            · have := hc; omega
            · exact absurd hdx hle
          omega
        · exact h4 d hd hdx

/-- The largest candidate at most `x`. -/
def projNat (ts : List Nat) (x : Nat) : Nat := projGo x (cands ts) 0

theorem projNat_le (ts : List Nat) (x : Nat) : projNat ts x ≤ x :=
  (projGo_spec x (cands ts) 0 (Nat.zero_le _)).1

theorem projNat_mem (ts : List Nat) (x : Nat) : projNat ts x ∈ cands ts := by
  rcases (projGo_spec x (cands ts) 0 (Nat.zero_le _)).2.2.1 with h | h
  · unfold projNat; rw [h]; exact List.mem_cons_self ..
  · exact h

theorem le_projNat_of_cand {ts : List Nat} {x c : Nat} (hc : c ∈ cands ts) (hx : c ≤ x) :
    c ≤ projNat ts x :=
  (projGo_spec x (cands ts) 0 (Nat.zero_le _)).2.2.2 c hc hx

theorem cand_of_mem {ts : List Nat} {t : Nat} (ht : t ∈ ts) : t ∈ cands ts ∧ t + 1 ∈ cands ts := by
  constructor <;>
  · apply List.mem_cons_of_mem
    exact List.mem_flatMap.2 ⟨t, ht, by simp⟩

/-- `t ≤ x` is unchanged by the projection, for a threshold `t`. -/
theorem le_projNat_iff {ts : List Nat} {t : Nat} (ht : t ∈ ts) (x : Nat) :
    t ≤ projNat ts x ↔ t ≤ x := by
  constructor
  · intro h; exact Nat.le_trans h (projNat_le ts x)
  · intro h; exact le_projNat_of_cand (cand_of_mem ht).1 h

/-- `x ≤ t` is unchanged by the projection, for a threshold `t`. -/
theorem projNat_le_iff {ts : List Nat} {t : Nat} (ht : t ∈ ts) (x : Nat) :
    projNat ts x ≤ t ↔ x ≤ t := by
  constructor
  · intro h
    by_cases hx : x ≤ t
    · exact hx
    · have := le_projNat_of_cand (cand_of_mem ht).2 (show t + 1 ≤ x by omega)
      omega
  · intro h; exact Nat.le_trans (projNat_le ts x) h

theorem decide_le_proj {ts : List Nat} {t : Nat} (ht : t ∈ ts) (x : Nat) :
    decide (t ≤ projNat ts x) = decide (t ≤ x) := by
  simp only [le_projNat_iff ht]

theorem decide_proj_le {ts : List Nat} {t : Nat} (ht : t ∈ ts) (x : Nat) :
    decide (projNat ts x ≤ t) = decide (x ≤ t) := by
  simp only [projNat_le_iff ht]

/-! ### Servers -/

def projServer (N s : Nat) : Nat := if s < N then s else N

theorem projServer_lt {N s n : Nat} (hn : n ≤ N) : (projServer N s < n) = (s < n) := by
  unfold projServer
  by_cases h : s < N <;> simp only [h, ↓reduceIte] <;> apply propext <;> omega

theorem projServer_mem {N s : Nat} {l : List Nat} (hl : ∀ x ∈ l, x < N) : (projServer N s ∈ l) ↔ (s ∈ l) := by
  unfold projServer
  by_cases h : s < N
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    constructor
    · intro hm; have := hl _ hm; omega
    · intro hm; have := hl _ hm; omega

theorem projServer_getElem? {N s : Nat} {α : Type} {l : List α} (hl : l.length ≤ N) :
    l[projServer N s]? = l[s]? := by
  unfold projServer
  by_cases h : s < N
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-! ### Methods -/

/-- A name longer than every name of the list. -/
def fresh (names : List String) : String := String.ofList (List.replicate (names.foldl (fun a n => max a n.length) 0 + 1) 'x')

theorem foldl_max_ge : ∀ (names : List String) (a : Nat), a ≤ names.foldl (fun a n => max a n.length) a ∧
    ∀ n ∈ names, n.length ≤ names.foldl (fun a n => max a n.length) a := by
  intro names
  induction names with
  | nil => intro a; exact ⟨Nat.le_refl _, fun n hn => by cases hn⟩
  | cons m ms ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (max a m.length)
    simp only [List.foldl_cons]
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun n hn => ?_⟩
    rcases List.mem_cons.1 hn with rfl | hn
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 n hn

theorem fresh_not_mem (names : List String) : fresh names ∉ names := by
  intro h
  have h1 := (foldl_max_ge names 0).2 _ h
  have h2 : (fresh names).length = names.foldl (fun a n => max a n.length) 0 + 1 := by
    simp [fresh]
  omega

/-- The method itself when it is known by name or listed, `other fresh` otherwise. -/
def projMethod (names : List String) : Method → Method
  | .other n => if names.contains n then .other n else .other (fresh names)
  | m => m

/-- The name of a method is in a list of listed names exactly when the name of its projection is. -/
theorem projMethod_name_mem {names L : List String} (hL : ∀ n ∈ L, n ∈ names) (m : Method) :
    L.contains (projMethod names m).name = L.contains m.name := by
  cases m with
  | other n =>
    simp only [projMethod]
    by_cases hn : names.contains n = true
    · simp only [hn, ↓reduceIte]
    · simp only [hn, Bool.false_eq_true, ↓reduceIte, Method.name]
      have h1 : L.contains (fresh names) = false := by
        cases h : L.contains (fresh names) with
        | false => rfl
        | true => exact absurd (hL _ (List.contains_iff_mem.1 h)) (fresh_not_mem names)
      have h2 : L.contains n = false := by
        cases h : L.contains n with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.2 (hL _ (List.contains_iff_mem.1 h))) hn
      rw [h1, h2]
  | _ => rfl

theorem projMethod_canRead (names : List String) (m : Method) :
    (projMethod names m).canRead = m.canRead := by
  cases m with
  | other n =>
    simp only [projMethod]
    split <;> rfl
  | _ => rfl

/-- The standard names are names of known methods: `other` of a standard name is listed when the
    list holds the standard names. -/
theorem projMethod_mem_named {names ms : List String} (hms : ∀ n ∈ ms, n ∈ names) (m : Method) :
    (projMethod names m ∈ NginxSym.namedMethods ms) ↔ (m ∈ NginxSym.namedMethods ms) := by
  rw [NginxSym.mem_namedMethods, NginxSym.mem_namedMethods, projMethod_name_mem hms]

theorem projMethod_standard {names : List String} (hstd : ∀ n ∈ Cli.standardMethods, n ∈ names) (m : Method) :
    (projMethod names m ∉ Cli.standardMethods.map Method.other) ↔ (m ∉ Cli.standardMethods.map Method.other) := by
  cases m with
  | other n =>
    simp only [projMethod]
    by_cases hn : names.contains n = true
    · simp only [hn, ↓reduceIte]
    · simp only [hn, Bool.false_eq_true, ↓reduceIte]
      have hfn : fresh names ∉ Cli.standardMethods := fun h => fresh_not_mem names (hstd _ h)
      have hnn : n ∉ Cli.standardMethods := fun h => hn (List.contains_iff_mem.2 (hstd _ h))
      simp only [List.mem_map, Method.other.injEq, exists_eq_right, hfn, hnn, not_false_eq_true]
  | _ => rfl

/-- The methods the representatives range over: the seven known ones, the `other` of each listed
    name, and `other fresh`. -/
def methodReps (names : List String) : List Method :=
  [.GET, .POST, .PUT, .DELETE, .HEAD, .OPTIONS, .PATCH] ++ names.map .other ++ [.other (fresh names)]

theorem projMethod_mem_reps (names : List String) (m : Method) : projMethod names m ∈ methodReps names := by
  unfold methodReps
  cases m with
  | other n =>
    simp only [projMethod]
    by_cases hn : names.contains n = true
    · simp only [hn, ↓reduceIte]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨n, List.contains_iff_mem.1 hn, rfl⟩))
    · simp only [hn, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_append_right _ (List.mem_singleton.2 rfl)
  | _ => simp [projMethod]

/-! ### Requests that every comparison answers alike -/

/-- The constants the comparisons use, given by the producer of the certificate and checked
    against the configuration and the intent (`headerOkB`, `locOkB`): the thresholds of the body
    size and of the client address, a bound on the servers, and the listed method names. -/
structure Params where
  bodyTs : List Nat
  addrTs : List Nat
  N      : Nat
  names  : List String

/-- Two requests that every comparison with the constants of `P` answers alike. -/
structure Agree (P : Params) (r r' : HttpRequest) : Prop where
  cl         : r.hasContentLength = r'.hasContentLength
  auth       : r.hasAuth = r'.hasAuth
  bodyLe     : ∀ t ∈ P.bodyTs, (r.bodySize ≤ t ↔ r'.bodySize ≤ t)
  leBody     : ∀ t ∈ P.bodyTs, (t ≤ r.bodySize ↔ t ≤ r'.bodySize)
  addrLe     : ∀ t ∈ P.addrTs, (r.world.clientAddr ≤ t ↔ r'.world.clientAddr ≤ t)
  leAddr     : ∀ t ∈ P.addrTs, (t ≤ r.world.clientAddr ↔ t ≤ r'.world.clientAddr)
  server     : r.server < P.N → r.server = r'.server
  serverHigh : P.N ≤ r.server → P.N ≤ r'.server
  methodName : ∀ L : List String, (∀ n ∈ L, n ∈ P.names) → L.contains r.method.name = L.contains r'.method.name
  canRead    : r.method.canRead = r'.method.canRead
  standard   : (r.method ∉ Cli.standardMethods.map Method.other) ↔ (r'.method ∉ Cli.standardMethods.map Method.other)

/-- A request with the given dimensions, its path empty and its environment answering nothing. -/
def mkReq (m : Method) (b : Nat) (cl a : Bool) (ad s : Nat) : HttpRequest where
  path := ""
  method := m
  bodySize := b
  hasAuth := a
  hasContentLength := cl
  env := {
    regex := fun _ => false
    server := s
    world := {
      clientAddr := ad
      fileExists := fun _ => false
      dirExists := fun _ => false
      requestUri := "/"
      regexAt := fun _ _ => false
    }
  }

/-- The representative of a request: its dimensions projected. -/
def projReq (P : Params) (r : HttpRequest) : HttpRequest :=
  mkReq (projMethod P.names r.method) (projNat P.bodyTs r.bodySize) r.hasContentLength r.hasAuth
    (projNat P.addrTs r.world.clientAddr) (projServer P.N r.server)

/-- **A request and its representative agree** when the standard method names are listed. -/
theorem agree_proj (P : Params) (hstd : ∀ n ∈ Cli.standardMethods, n ∈ P.names) (r : HttpRequest) :
    Agree P r (projReq P r) where
  cl := rfl
  auth := rfl
  bodyLe := fun t ht => (projNat_le_iff ht r.bodySize).symm
  leBody := fun t ht => (le_projNat_iff ht r.bodySize).symm
  addrLe := fun t ht => (projNat_le_iff ht r.world.clientAddr).symm
  leAddr := fun t ht => (le_projNat_iff ht r.world.clientAddr).symm
  server := fun h => by
    show r.server = projServer P.N r.server
    unfold projServer; simp [h]
  serverHigh := fun h => by
    show P.N ≤ projServer P.N r.server
    unfold projServer
    have : ¬ r.server < P.N := by omega
    simp [this]
  methodName := fun L hL => (projMethod_name_mem hL r.method).symm
  canRead := (projMethod_canRead P.names r.method).symm
  standard := (projMethod_standard hstd r.method).symm

/-- The representatives a check ranges over. -/
def reps (P : Params) : List HttpRequest :=
  (methodReps P.names).flatMap fun m => (cands P.bodyTs).flatMap fun b => [false, true].flatMap fun cl =>
    [false, true].flatMap fun a => (cands P.addrTs).flatMap fun ad => (List.range (P.N + 1)).map fun s =>
      mkReq m b cl a ad s

theorem projReq_mem (P : Params) (r : HttpRequest) : projReq P r ∈ reps P := by
  unfold reps projReq
  have hs : projServer P.N r.server ∈ List.range (P.N + 1) := by
    rw [List.mem_range]; unfold projServer; split <;> omega
  have hb : ∀ x : Bool, x ∈ [false, true] := by intro x; cases x <;> simp
  exact List.mem_flatMap.2 ⟨_, projMethod_mem_reps P.names r.method,
    List.mem_flatMap.2 ⟨_, projNat_mem _ _, List.mem_flatMap.2 ⟨_, hb _,
      List.mem_flatMap.2 ⟨_, hb _, List.mem_flatMap.2 ⟨_, projNat_mem _ _,
        List.mem_map.2 ⟨_, hs, rfl⟩⟩⟩⟩⟩⟩

/-! ### Every comparison is unchanged -/

section Agree

variable {P : Params} {r r' : HttpRequest}

theorem decide_le_body (h : Agree P r r') {t : Nat} (ht : t ∈ P.bodyTs) :
    decide (r.bodySize ≤ t) = decide (r'.bodySize ≤ t) := by
  simp only [h.bodyLe t ht]

theorem decide_body_ge (h : Agree P r r') {t : Nat} (ht : t ∈ P.bodyTs) :
    decide (t ≤ r.bodySize) = decide (t ≤ r'.bodySize) := by
  simp only [h.leBody t ht]

theorem exceedsLimit_agree (h : Agree P r r') {limit : Option Nat} (hl : ∀ l, limit = some l → l ∈ P.bodyTs) :
    exceedsLimit r.bodySize limit = exceedsLimit r'.bodySize limit := by
  cases limit with
  | none => rfl
  | some l =>
    have := h.bodyLe l (hl l rfl)
    simp only [exceedsLimit, gt_iff_lt]
    apply decide_eq_decide.2
    omega

/-- The ranges of the rules are thresholds of the address. -/
def rulesOkB (P : Params) (rules : List AccessRule) : Bool :=
  rules.all fun rule => match rule.range with
    | none => true
    | some (lo, hi) => decide (lo ∈ P.addrTs) && decide (hi ∈ P.addrTs)

theorem addressAllowed_agree (h : Agree P r r') : ∀ (rules : List AccessRule), rulesOkB P rules = true →
    addressAllowed r.world.clientAddr rules = addressAllowed r'.world.clientAddr rules := by
  intro rules
  induction rules with
  | nil => intro _; rfl
  | cons rule rest ih =>
    intro hok
    simp only [rulesOkB, List.all_cons, Bool.and_eq_true] at hok
    have hcov : rule.covers r.world.clientAddr = rule.covers r'.world.clientAddr := by
      unfold AccessRule.covers
      cases hr : rule.range with
      | none => rfl
      | some p =>
        obtain ⟨lo, hi⟩ := p
        have h1 := hok.1
        simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at h1
        simp only [h.leAddr lo h1.1, h.addrLe hi h1.2]
    simp only [addressAllowed, hcov]
    split
    · rfl
    · exact ih hok.2

/-- The constants of a location are among those of `P`. -/
def locOkB (P : Params) (loc : LocationBlock) : Bool :=
  (match loc.maxBodyBytes with
    | none => true
    | some l => decide (l ∈ P.bodyTs)) &&
  rulesOkB P loc.rules &&
  (match loc.limitExcept with
    | none => true
    | some l => l.methods.all (fun n => decide (n ∈ P.names)) && rulesOkB P l.rules)

theorem refusal_agree (h : Agree P r r') {loc : LocationBlock} (hok : locOkB P loc = true) :
    loc.refusal r r.method = loc.refusal r' r'.method := by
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
    rw [h.methodName l.methods hle.1, addressAllowed_agree h _ hle.2]

/-- **The outcome of a direct location is unchanged.** -/
theorem handle_agree (h : Agree P r r') {loc : LocationBlock} (hok : locOkB P loc = true) :
    loc.handle r = loc.handle r' := by
  have hb : exceedsLimit r.bodySize loc.maxBodyBytes = exceedsLimit r'.bodySize loc.maxBodyBytes := by
    apply exceedsLimit_agree h
    intro l hl
    simp only [locOkB, Bool.and_eq_true] at hok
    have := hok.1.1
    rw [hl] at this
    simpa using this
  unfold LocationBlock.handle
  rw [h.cl, hb, refusal_agree h hok, h.canRead]

end Agree

/-! ### The reads of `NginxRead` are unchanged -/

section Reads

open DiffProve.Intent DiffProve.NginxRead DiffProve.PathCert

variable {P : Params} {r r' : HttpRequest}

theorem server_lt_agree (h : Agree P r r') {n : Nat} (hn : n ≤ P.N) :
    decide (r.server < n) = decide (r'.server < n) := by
  by_cases hs : r.server < P.N
  · rw [h.server hs]
  · have h2 := h.serverHigh (by omega)
    apply decide_eq_decide.2
    omega

theorem server_mem_agree (h : Agree P r r') {l : List Nat} (hl : ∀ x ∈ l, x < P.N) :
    decide (r.server ∈ l) = decide (r'.server ∈ l) := by
  by_cases hs : r.server < P.N
  · rw [h.server hs]
  · have h2 := h.serverHigh (by omega)
    apply decide_eq_decide.2
    constructor
    · intro hm; have := hl _ hm; omega
    · intro hm; have := hl _ hm; omega

/-- The constants of a header are among those of `P`. -/
def headerOkB (P : Params) (n : Nat) (h : NgHeader) : Bool :=
  decide (n ≤ P.N) && decide (maxIp ∈ P.addrTs) &&
  (match h.servers with
    | none => true
    | some ss => ss.all fun x => decide (x < P.N)) &&
  (match h.methods with
    | none => true
    | some ms => ms.all fun x => decide (x ∈ P.names)) &&
  decide ((h.largerThan.map (· + 1)).getD 0 ∈ P.bodyTs) &&
  (match h.upTo with
    | none => true
    | some hi => decide (hi ∈ P.bodyTs)) &&
  (match h.clients with
    | none => true
    | some cs => cs.all fun c => decide (c.lo ∈ P.addrTs) && decide (c.hi ∈ P.addrTs))

theorem regionAt_agree (h : Agree P r r') {n : Nat} {hd : NgHeader} (hok : headerOkB P n hd = true)
    (slash : Bool) (bit : Bool × String → Bool) :
    NgHeader.regionAt n hd slash bit r = NgHeader.regionAt n hd slash bit r' := by
  simp only [headerOkB, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hn, hmax⟩, hsrv⟩, hms⟩, hlo⟩, hhi⟩, hcl⟩ := hok
  have e1 : decide (r.world.clientAddr ≤ maxIp) = decide (r'.world.clientAddr ≤ maxIp) := by
    simp only [h.addrLe _ hmax]
  have e2 := server_lt_agree h hn
  have e3 : serversIn hd.servers r = serversIn hd.servers r' := by
    unfold serversIn
    cases hs : hd.servers with
    | none => rfl
    | some ss =>
      rw [hs] at hsrv
      simp only [List.all_eq_true, decide_eq_true_eq] at hsrv
      exact server_mem_agree h hsrv
  have e4 : methodsIn hd.methods r = methodsIn hd.methods r' := by
    unfold methodsIn
    cases hm : hd.methods with
    | none => rfl
    | some ms =>
      rw [hm] at hms
      simp only [List.all_eq_true, decide_eq_true_eq] at hms
      simp only
      apply decide_eq_decide.2
      rw [NginxSym.mem_namedMethods, NginxSym.mem_namedMethods, h.methodName ms hms]
  have e5 : authIn hd.authenticated r = authIn hd.authenticated r' := by
    unfold authIn; rw [h.auth]
  have e6 : bodyIn hd.largerThan hd.upTo r = bodyIn hd.largerThan hd.upTo r' := by
    unfold bodyIn
    split
    · rfl
    · cases hu : hd.upTo with
      | none => simp only [h.leBody _ hlo]
      | some hi =>
        rw [hu] at hhi
        simp only [decide_eq_true_eq] at hhi
        simp only [h.leBody _ hlo, h.bodyLe _ hhi]
  have e7 : clientsIn hd.clients r = clientsIn hd.clients r' := by
    unfold clientsIn
    cases hc : hd.clients with
    | none => rfl
    | some cs =>
      rw [hc] at hcl
      simp only
      apply NginxRead.any_congr_mem
      intro c hcm
      have := List.all_eq_true.1 hcl c hcm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      simp only [h.leAddr _ this.1, h.addrLe _ this.2]
  simp only [NgHeader.regionAt, e1, e2, e3, e4, e5, e6, e7]

theorem all_congr_mem {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.all f = l.all g
  | [], _ => rfl
  | a :: t, h => by
    simp only [List.all_cons, h a (List.mem_cons_self ..),
      all_congr_mem (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem changeAt_agree (h : Agree P r r') {n : Nat} {ch : NgChange}
    (hok : (ch.header :: ch.excepts).all (headerOkB P n) = true) (slash : Bool) (bit : Bool × String → Bool) :
    NgChange.regionAt n ch slash bit r = NgChange.regionAt n ch slash bit r' := by
  simp only [List.all_cons, Bool.and_eq_true] at hok
  unfold NgChange.regionAt
  rw [regionAt_agree h hok.1]
  congr 1
  exact all_congr_mem fun e he => by rw [regionAt_agree h (List.all_eq_true.1 hok.2 e he)]

theorem sendableAt_agree (h : Agree P r r') (hmax : 4294967295 ∈ P.addrTs) (norm : Bool) :
    sendableAt norm r = sendableAt norm r' := by
  unfold sendableAt
  have e1 : decide (r.method ∉ Cli.standardMethods.map Method.other) =
      decide (r'.method ∉ Cli.standardMethods.map Method.other) := decide_eq_decide.2 h.standard
  simp only [e1, h.addrLe _ hmax]

theorem longestPrefixAcc_mem : ∀ (ls : List (LocationBlock × Bool)) (best : Option LocationBlock) (l : LocationBlock),
    longestPrefixAcc ls best = some l → best = some l ∨ l ∈ ls.map Prod.fst := by
  intro ls
  induction ls with
  | nil => intro best l h; exact Or.inl h
  | cons x rest ih =>
    intro best l h
    obtain ⟨loc, a⟩ := x
    simp only [longestPrefixAcc] at h
    have step : ∀ b', longestPrefixAcc rest b' = some l → (b' = some loc ∨ b' = best) →
        best = some l ∨ l ∈ (List.map Prod.fst ((loc, a) :: rest)) := by
      intro b' hb' hb
      rcases ih b' l hb' with h1 | h1
      · rcases hb with rfl | rfl
        · right; simp only [Option.some.injEq] at h1; subst h1; exact List.mem_cons_self ..
        · left; exact h1
      · right; exact List.mem_cons_of_mem _ h1
    split at h
    · split at h
      · exact step _ h (Or.inl rfl)
      · split at h
        · exact step _ h (Or.inl rfl)
        · exact step _ h (Or.inr rfl)
    · exact step _ h (Or.inr rfl)

theorem find_map_mem {q : LocationBlock × Bool → Bool} {ls : List (LocationBlock × Bool)} {l : LocationBlock}
    (h : (ls.find? q).map Prod.fst = some l) : l ∈ ls.map Prod.fst := by
  cases hf : ls.find? q with
  | none => rw [hf] at h; cases h
  | some x =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact List.mem_map_of_mem (List.mem_of_find?_eq_some hf)

theorem selectFromAccs_mem {ls : List (LocationBlock × Bool)} {rx : Nat → Bool} {l : LocationBlock}
    (h : selectFromAccs ls rx = some l) : l ∈ ls.map Prod.fst := by
  unfold selectFromAccs at h
  split at h
  · next loc hloc => simp only [Option.some.injEq] at h; subst h; exact find_map_mem hloc
  · split at h
    · next b hb =>
      have hbm : b ∈ ls.map Prod.fst := by
        rcases longestPrefixAcc_mem ls none b hb with h1 | h1
        · cases h1
        · exact h1
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact hbm
      · split at h
        · next loc hloc => simp only [Option.some.injEq] at h; subst h; exact find_map_mem hloc
        · simp only [Option.some.injEq] at h; subst h; exact hbm
    · exact find_map_mem h

/-- **The outcome read is unchanged** when every location of the layout has its constants in `P`. -/
theorem outcomeAt_agree (h : Agree P r r') {servers : List (List LocationBlock)} {paths : List (Bool × String)}
    {c : PathCert} (hlocs : servers.all (·.all (locOkB P)) = true) {voff n : Nat} (hn : n ≤ P.N) (i : Nat) :
    outcomeAt servers paths c voff n i r = outcomeAt servers paths c voff n i r' := by
  unfold outcomeAt
  have e1 := server_lt_agree h hn
  by_cases hs : r.server < n
  · have hs' : r'.server < n := by simpa [hs] using e1
    have heq : r.server = r'.server := h.server (by omega)
    simp only [hs', ↓reduceIte, heq]
    cases hw : winnerAt servers paths c (voff + r'.server) i with
    | none => rfl
    | some loc =>
      simp only
      have hmem := selectFromAccs_mem hw
      rw [readSlice_fst] at hmem
      have hall : ∀ ls ∈ servers, ls.all (locOkB P) = true := fun ls hl => List.all_eq_true.1 hlocs ls hl
      have hloc : locOkB P loc = true := by
        by_cases hlt : voff + r'.server < servers.length
        · exact List.all_eq_true.1 (hall _ (getD_mem_of_lt hlt [])) loc hmem
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hmem
          cases hmem
      exact handle_agree h hloc
  · have hs' : ¬ r'.server < n := by simpa [hs] using e1
    simp only [hs, hs', ↓reduceIte]

end Reads

end DiffProve.NginxProj
