/-
  DiffProve.NginxCheckSound
  -------------------------
  The meaning of the verdicts of the certificate checker `NginxCheck.ngVerdicts`.

    - `Base`: what `baseOk` gives (the product is checked, the locations are direct, their
      patterns compile, the constants of the configuration and of the intent are those of the
      projection, the groups of product states are groups of equal acceptances);
    - group congruence (`SameAcc`): every read of a product state (`sendR`, `changeR`, `boxR`,
      `outR`, `outsideR`) is a function of the acceptances at the state, so one state per group
      stands for the group;
    - `Agree` invariance: every read gives the same answer on a request and on its representative
      (`NginxProj.projReq`), which is among those of its server (`projReq_mem_repsAt`);
    - `forallReads_sound`: a loop of a check covers every request that a client can send;
    - the region of each obligation, read at the product state (`BoxFor`, `Matches`);
    - `obCheck_sound`: each verdict `true` means its obligation (`NgOb.Means`);
    - `ngVerdicts_sound` and `ngCertified_of`: the verdicts of a request, and `Cli.Holds j` when
      every verdict is `true` and no change is without effect, for the same `j` as
      `KernelRun.run_sound_of`, with `valid = Cli.Sendable`.
-/

import DiffProve.NginxCheck

namespace DiffProve.NginxCheck

open Lean (Json)
open DiffProve.Http DiffProve.Intent DiffProve.PathCert DiffProve.NginxRead DiffProve.NginxProj DiffProve.NginxAbs
open DiffProve.NginxSym (SymHttpRequest HttpReqSet RequestCore)
open DiffProve.Cli (NgList Sendable)

/-! ### What `baseOk` gives -/

structure Base (x : Ctx) (cert : NgCert) : Prop where
  check   : check (comps x.servers x.paths) cert.path = true
  compOk  : x.servers.all (·.all compOk) = true
  noOr    : noOracle x.servers = true
  locs    : x.servers.all (·.all (locOkB cert.params)) = true
  oldN    : x.old.length ≤ cert.params.N
  newN    : x.new.length ≤ cert.params.N
  std     : ∀ n ∈ Cli.standardMethods, n ∈ cert.params.names
  maxIp   : maxIp ∈ cert.params.addrTs
  intent  : intentOkB x cert.params = true
  groups  : groupsOk x cert = true

theorem base_of {x : Ctx} {cert : NgCert} (h : baseOk x cert = true) : Base x cert := by
  unfold baseOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2, h3⟩, ⟨⟨⟨⟨h5, h6⟩, h7⟩, h8⟩, h9⟩⟩, h10⟩, h11⟩ := h
  exact ⟨h1, h2, h3, h5, h6, h7, fun n hn => of_decide_eq_true (List.all_eq_true.1 h8 n hn), h9, h10, h11⟩

/-! ### Group congruence -/

/-- Two product states with the same acceptances of every component. -/
def SameAcc (x : Ctx) (c : PathCert) (i g : Nat) : Prop :=
  ∀ k, accAt (comps x.servers x.paths) c i k = accAt (comps x.servers x.paths) c g k

theorem sameAcc_of {x : Ctx} {c : PathCert} {i g : Nat} (h : accs x c i = accs x c g) : SameAcc x c i g := by
  intro k
  by_cases hk : k < (comps x.servers x.paths).length
  · have := congrArg (fun l => l[k]?) h
    simp only [accs, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at this
    exact this
  · have hn : (comps x.servers x.paths)[k]? = none := List.getElem?_eq_none (by omega)
    simp only [accAt, hn]

section Same

variable {x : Ctx} {c : PathCert} {i g : Nat} (h : SameAcc x c i g)
include h

theorem readSlice_same : ∀ (locs : List LocationBlock) (j : Nat),
    readSlice (comps x.servers x.paths) c i j locs = readSlice (comps x.servers x.paths) c g j locs := by
  intro locs
  induction locs with
  | nil => intro _; rfl
  | cons l ls ih => intro j; simp only [readSlice, h j, ih]

theorem winnerAt_same (s : Nat) : winnerAt x.servers x.paths c s i = winnerAt x.servers x.paths c s g := by
  unfold winnerAt
  rw [readSlice_same h]

theorem normBit_same : normBit x.servers x.paths c i = normBit x.servers x.paths c g := h _

theorem slashBit_same : slashBit x.servers x.paths c i = slashBit x.servers x.paths c g := h _

theorem pathBit_same : pathBit x.servers x.paths c i = pathBit x.servers x.paths c g := by
  funext p; exact h _

theorem sendR_same (r : HttpRequest) : sendR x c i r = sendR x c g r := by
  unfold sendR sendableRead; rw [normBit_same h]

theorem changeR_same (ch : NgChange) (r : HttpRequest) : changeR x c ch i r = changeR x c ch g r := by
  unfold changeR changeRead; rw [slashBit_same h, pathBit_same h]

theorem boxR_same (b : Box) (r : HttpRequest) : boxR x c b i r = boxR x c b g r := by
  unfold boxR; rw [slashBit_same h, pathBit_same h]

theorem outR_same (ofV1 : Bool) (s : Nat) (r : HttpRequest) : outR x c ofV1 i s r = outR x c ofV1 g s r := by
  simp only [outR, winnerAt_same h]

theorem outsideR_same (r : HttpRequest) : outsideR x c i r = outsideR x c g r := by
  simp only [outsideR, boxR_same h, changeR_same h]

theorem directAt_same (ofV1 : Bool) (s : Nat) : directAt x c ofV1 i s = directAt x c ofV1 g s := by
  simp only [directAt, winnerAt_same h]

end Same

/-! ### The signature of a product state -/

theorem runFrom_append (c : PathCert) : ∀ (a b : List Char) (i : Nat),
    runFrom c i (a ++ b) = runFrom c (runFrom c i a) b
  | [], _, _ => rfl
  | ch :: rest, b, i => by simp only [List.cons_append, runFrom]; exact runFrom_append c rest b _

/-- Two product states whose states reached by every text of `sufsOf` have the same acceptances. -/
def SameSig (x : Ctx) (c : PathCert) (i g : Nat) : Prop :=
  ∀ suf ∈ sufsOf x, SameAcc x c (runFrom c i suf.toList) (runFrom c g suf.toList)

theorem empty_mem_sufsOf (x : Ctx) : "" ∈ sufsOf x := by
  unfold sufsOf
  exact List.mem_eraseDups.2 (List.mem_cons_self ..)

theorem SameSig.acc {x : Ctx} {c : PathCert} {i g : Nat} (h : SameSig x c i g) : SameAcc x c i g :=
  h "" (empty_mem_sufsOf x)

theorem sameSig_of {x : Ctx} {c : PathCert} {i g : Nat} (h : sig x c (sufsOf x) i = sig x c (sufsOf x) g) :
    SameSig x c i g := by
  intro suf hsuf
  unfold sig at h
  exact sameAcc_of ((List.map_inj_left.1 h) suf hsuf)

section SameS

variable {x : Ctx} {c : PathCert} {i g : Nat} (h : SameSig x c i g)
include h

theorem selAt_same (vs : Nat) : selAt x c vs i = selAt x c vs g := by
  funext u
  cases u with
  | lit v => rfl
  | path suf =>
    simp only [selAt]
    split
    · next hm => rw [winnerAt_same (h suf hm)]
    · rfl

theorem absOut_same (ofV1 : Bool) (s : Nat) (q : HttpRequest) : absOut x c ofV1 i s q = absOut x c ofV1 g s q := by
  simp only [absOut, selAt_same h]

theorem outOk_same (allowed : List NgAnswer) (ofV1 : Bool) (s : Nat) (q : HttpRequest) :
    outOk x c allowed ofV1 i s q = outOk x c allowed ofV1 g s q := by
  simp only [outOk, directAt_same h.acc, outR_same h.acc, absOut_same h]

theorem lockR_same (s : Nat) (q : HttpRequest) : lockR x c i s q = lockR x c g s q := by
  simp only [lockR, selAt_same h]

end SameS

/-! ### The representative of a request is among those of its server -/

theorem allBelow_spec {f : Nat → Bool} : ∀ {n : Nat}, allBelow f n = true → ∀ k < n, f k = true
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, h, k, hk => by
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases hkn : k = n
    · subst hkn; exact h.1
    · exact allBelow_spec h.2 k (by omega)

theorem sendable_parts {r : HttpRequest} (hs : Sendable r) :
    Cli.normalizedPath.accepts r.path.toList = true ∧ r.method ∉ Cli.standardMethods.map Method.other ∧
      r.world.clientAddr ≤ 4294967295 := by
  have := (sendable_iff r).1 hs
  simp only [sendableAt, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1, this.2.1, this.2.2⟩

theorem projMethod_mem_repsS (names : List String) (m : Method) (hm : m ∉ Cli.standardMethods.map Method.other) :
    projMethod names m ∈ methodRepsS names := by
  unfold methodRepsS
  cases m with
  | other n =>
    simp only [projMethod]
    by_cases hn : names.contains n = true
    · simp only [hn, ↓reduceIte]
      have hns : n ∉ Cli.standardMethods := fun h => hm (List.mem_map.2 ⟨n, h, rfl⟩)
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨n, ?_, rfl⟩))
      rw [List.mem_filter]
      refine ⟨List.contains_iff_mem.1 hn, ?_⟩
      simp only [Bool.not_eq_true']
      cases hc : Cli.standardMethods.contains n with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.1 hc) hns
    · simp only [hn, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_append_right _ (List.mem_singleton.2 rfl)
  | _ => simp [projMethod]

theorem projReq_mem_repsAt (P : Params) {r : HttpRequest} (hs : Sendable r) :
    projReq P r ∈ repsAt P (projServer P.N r.server) := by
  obtain ⟨_, hm, ha⟩ := sendable_parts hs
  have hb : ∀ y : Bool, y ∈ [false, true] := by intro y; cases y <;> simp
  unfold repsAt projReq
  refine List.mem_flatMap.2 ⟨_, projMethod_mem_repsS P.names r.method hm, ?_⟩
  refine List.mem_flatMap.2 ⟨_, List.mem_eraseDups.2 (projNat_mem P.bodyTs r.bodySize), ?_⟩
  refine List.mem_flatMap.2 ⟨_, hb r.hasContentLength, ?_⟩
  refine List.mem_flatMap.2 ⟨_, hb r.hasAuth, ?_⟩
  refine List.mem_map.2 ⟨_, ?_, rfl⟩
  rw [List.mem_filter]
  refine ⟨List.mem_eraseDups.2 (projNat_mem P.addrTs r.world.clientAddr), ?_⟩
  have := projNat_le P.addrTs r.world.clientAddr
  exact decide_eq_true (by omega)

theorem projServer_lt_succ (N s : Nat) : projServer N s < N + 1 := by
  unfold projServer; split <;> omega

/-! ### The loop of a check covers every request that a client can send -/

theorem forallReads_sound {x : Ctx} {cert : NgCert} (hb : Base x cert)
    {reg : Nat → HttpRequest → Bool} {ok : Nat → Nat → HttpRequest → Bool}
    (hregG : ∀ i g, SameAcc x cert.path i g → ∀ q, reg i q = reg g q)
    (hokG : ∀ i g, SameSig x cert.path i g → ∀ s q, ok i s q = ok g s q)
    (hregA : ∀ i r r', Agree cert.params r r' → reg i r = reg i r')
    (h : forallReads x cert reg ok = true)
    {r : HttpRequest} (hs : Sendable r) (hr : reg (runFrom cert.path 0 r.path.toList) r = true) :
    ok (runFrom cert.path 0 r.path.toList) (projServer cert.params.N r.server) (projReq cert.params r) = true := by
  let i := runFrom cert.path 0 r.path.toList
  have hi : i < cert.path.states.length := runFrom_lt hb.check _
  have hg := allBelow_spec hb.groups i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hgmem, hgacc⟩ := hg
  have hsig : SameSig x cert.path i (cert.groupOf.getD i 0) := sameSig_of (beq_iff_eq.1 hgacc)
  have hsame : SameAcc x cert.path i (cert.groupOf.getD i 0) := hsig.acc
  have hall := List.all_eq_true.1 h _ hgmem
  have hnorm : normBit x.servers x.paths cert.path (cert.groupOf.getD i 0) = true := by
    rw [← normBit_same hsame, normBit_read hb.check]
    exact (sendable_parts hs).1
  rw [hnorm] at hall
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at hall
  have hag := agree_proj cert.params hb.std r
  have hq := hall _ (projServer_lt_succ _ _) _ (projReq_mem_repsAt cert.params hs)
  have hsend : sendR x cert.path (cert.groupOf.getD i 0) (projReq cert.params r) = true := by
    rw [← sendR_same hsame]
    unfold sendR sendableRead
    rw [← sendableAt_agree hag hb.maxIp]
    have e := (sendable_iff r).1 hs
    rw [← normBit_read hb.check] at e
    exact e
  have hreg' : reg (cert.groupOf.getD i 0) (projReq cert.params r) = true := by
    rw [← hregG _ _ hsame, ← hregA _ _ _ hag]
    exact hr
  rw [hsend, hreg'] at hq
  simp only [Bool.and_self, Bool.not_true, Bool.false_or] at hq
  rw [hokG _ _ hsig]
  exact hq

/-! ### Every read gives the same answer on a request and on its representative -/

section Agree

variable {P : Params} {r r' : HttpRequest}

theorem possIn_agree (h : Agree P r r') (hmax : maxIp ∈ P.addrTs) {o : Option Nat} (ho : possOk P o = true)
    (slash : Bool) : possIn o slash r = possIn o slash r' := by
  cases o with
  | none => rfl
  | some n =>
    simp only [possOk, decide_eq_true_eq] at ho
    simp only [possIn, h.addrLe _ hmax, server_lt_agree h ho]

theorem srvIn_agree (h : Agree P r r') {o : Option Nat} (ho : srvOk P o = true) : srvIn o r = srvIn o r' := by
  cases o with
  | none => rfl
  | some s =>
    simp only [srvOk, decide_eq_true_eq] at ho
    simp only [srvIn]
    by_cases hs : r.server < P.N
    · rw [h.server hs]
    · have h2 := h.serverHigh (by omega)
      apply decide_eq_decide.2
      constructor <;> intro e <;> omega

theorem bodyBox_agree (h : Agree P r r') {o : Option (Nat × Option Nat)} (ho : bodyOk P o = true) :
    bodyBox o r = bodyBox o r' := by
  match o, ho with
  | none, _ => rfl
  | some (lo, none), ho =>
    simp only [bodyOk, decide_eq_true_eq] at ho
    simp only [bodyBox, h.leBody _ ho]
  | some (lo, some hi), ho =>
    simp only [bodyOk, Bool.and_eq_true, decide_eq_true_eq] at ho
    simp only [bodyBox, h.leBody _ ho.1, h.bodyLe _ ho.2]

theorem boxAt_agree (h : Agree P r r') (hmax : maxIp ∈ P.addrTs) {b : Box} (hok : boxOkB P b = true)
    (slash : Bool) (bit : Bool × String → Bool) : b.at slash bit r = b.at slash bit r' := by
  simp only [boxOkB, Bool.and_eq_true] at hok
  unfold Box.at
  rw [possIn_agree h hmax hok.1.1, srvIn_agree h hok.1.2, bodyBox_agree h hok.2]
  unfold authIn
  rw [h.auth]

end Agree

/-! ### The facts of the intent that `intentOkB` and the plan give -/

theorem mem_changes {x : Ctx} {ch : NgChange} (hch : ch ∈ x.changes) :
    ∃ cs is, x.intent = .changes cs is ∧ ch ∈ cs := by
  obtain ⟨old, new, intent⟩ := x
  cases intent with
  | delta d is => cases hch
  | changes cs is => exact ⟨cs, is, rfl, hch⟩

theorem changePaths_in {x : Ctx} {ch : NgChange} (hch : ch ∈ x.changes) : ∀ p ∈ changePaths ch, p ∈ x.paths := by
  obtain ⟨cs, is, hx, hmem⟩ := mem_changes hch
  unfold Ctx.paths
  rw [hx]
  exact changePaths_sub cs is hmem

theorem headers_ok {x : Ctx} {P : Params} (hint : intentOkB x P = true) {ch : NgChange} (hch : ch ∈ x.changes) :
    (ch.header :: ch.excepts).all (headerOkB P x.n) = true := by
  obtain ⟨cs, is, hx, hmem⟩ := mem_changes hch
  unfold intentOkB at hint
  rw [hx] at hint
  simp only [Bool.and_eq_true] at hint
  exact List.all_eq_true.1 hint.1.1 ch hmem

theorem changeR_agree {x : Ctx} {cert : NgCert} (hb : Base x cert) {ch : NgChange} (hch : ch ∈ x.changes)
    (i : Nat) {r r' : HttpRequest} (h : Agree cert.params r r') :
    changeR x cert.path ch i r = changeR x cert.path ch i r' := by
  unfold changeR changeRead
  exact changeAt_agree h (headers_ok hb.intent hch) _ _

theorem changeR_read {x : Ctx} {cert : NgCert} (hb : Base x cert) {ch : NgChange} (hch : ch ∈ x.changes)
    (r : HttpRequest) :
    changeR x cert.path ch (runFrom cert.path 0 r.path.toList) r = true ↔ ReqMem (ch.region x.n) r :=
  (changeRead_iff hb.check x.n (changePaths_in hch) r).symm

theorem boxAt_congr (b : Box) (slash : Bool) {bit bit' : Bool × String → Bool} (r : HttpRequest)
    (h : ∀ p ∈ b.paths, bit p = bit' p) : b.at slash bit r = b.at slash bit' r := by
  unfold Box.at
  rw [any_congr_mem h]

theorem boxR_read {x : Ctx} {cert : NgCert} (hb : Base x cert) {b : Box} (hp : ∀ p ∈ b.paths, p ∈ x.paths)
    (r : HttpRequest) :
    boxR x cert.path b (runFrom cert.path 0 r.path.toList) r =
      b.at (strStartsWith r.path "/") (fun p => pathIn p r) r := by
  unfold boxR
  rw [slashBit_read hb.check]
  exact boxAt_congr b _ r fun p hpm => pathBit_read hb.check (hp p hpm) r

/-! ### The outcome read at the representative is the outcome of the version -/

theorem projServer_eq {N s n : Nat} (hn : n ≤ N) (h : projServer N s < n) : projServer N s = s := by
  by_cases hs : s < N
  · simp [projServer, hs]
  · simp only [projServer, hs, ↓reduceIte] at h ⊢; omega

theorem winner_read {x : Ctx} {cert : NgCert} (hb : Base x cert) {V : List (List LocationBlock)} {voff : Nat}
    (hblk : Block x.servers V voff) {s : Nat} (hs : s < V.length) (path : String) (rx : Nat → Bool) :
    selectLocation (V.getD s []) path rx =
      winnerAt x.servers x.paths cert.path (voff + s) (runFrom cert.path 0 path.toList) := by
  rw [← hblk.2 s hs]
  exact winnerAt_read hb.check hb.compOk hb.noOr (by have := hblk.1; omega) path rx

theorem locs_ok {x : Ctx} {cert : NgCert} (hb : Base x cert) {V : List (List LocationBlock)} {voff : Nat}
    (hblk : Block x.servers V voff) {s : Nat} (hs : s < V.length) : (V.getD s []).all (locOkB cert.params) = true := by
  rw [← hblk.2 s hs]
  exact List.all_eq_true.1 hb.locs _ (getD_mem_of_lt (by have := hblk.1; omega) [])

theorem evalServers_some {V : List (List LocationBlock)} {r : HttpRequest} (hnull : hasNullByte r.path = false)
    (hs : r.server < V.length) : evalServers V r = evalNginx (V.getD r.server []) r := by
  unfold evalServers
  rw [hnull]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [List.getElem?_eq_getElem hs, List.getElem_eq_getD (l := V) (i := r.server) (h := hs) (fallback := [])]

theorem evalServers_none {V : List (List LocationBlock)} {r : HttpRequest} (hnull : hasNullByte r.path = false)
    (hs : ¬ r.server < V.length) : evalServers V r = .unmodeled 0 := by
  unfold evalServers
  rw [hnull]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [List.getElem?_eq_none (by omega)]

/-- The selection that `selAt` reads at the state of the request path is that of the server. -/
theorem selAt_sound {x : Ctx} {cert : NgCert} (hb : Base x cert) {V : List (List LocationBlock)} {voff : Nat}
    (hblk : Block x.servers V voff) {r : HttpRequest} (hs : r.server < V.length) {vs : Nat} (hvs : vs = voff + r.server) :
    ∀ (u : AUri) (w : Option LocationBlock), selAt x cert.path vs (runFrom cert.path 0 r.path.toList) u = some w →
      ∀ rx, selectLocation (V.getD r.server []) (u.denote r.path) rx = w := by
  intro u w hu rx
  rw [winner_read hb hblk hs, ← hvs]
  cases u with
  | lit v =>
    simp only [selAt, Option.some.injEq] at hu
    rw [← hu]; rfl
  | path suf =>
    simp only [selAt] at hu
    split at hu
    · simp only [Option.some.injEq] at hu
      rw [← hu]
      show winnerAt x.servers x.paths cert.path vs (runFrom cert.path 0 (r.path ++ suf).toList) = _
      rw [String.toList_append, runFrom_append]
    · cases hu

section Gen

variable {x : Ctx} {cert : NgCert} (hb : Base x cert) {V : List (List LocationBlock)} {voff : Nat}
  (hblk : Block x.servers V voff) (hVN : V.length ≤ cert.params.N) {r : HttpRequest} (hs : Sendable r)
include hb hblk hVN hs

theorem outGen_eq
    (hd : (if projServer cert.params.N r.server < V.length then
      (match winnerAt x.servers x.paths cert.path (voff + projServer cert.params.N r.server)
          (runFrom cert.path 0 r.path.toList) with
        | none => true
        | some loc => loc.isDirect) else true) = true) :
    (if projServer cert.params.N r.server < V.length then
      (match winnerAt x.servers x.paths cert.path (voff + projServer cert.params.N r.server)
          (runFrom cert.path 0 r.path.toList) with
        | none => HttpOutcome.status 404
        | some loc => loc.handle (projReq cert.params r)) else HttpOutcome.unmodeled 0) = evalServers V r := by
  have hnull := Cli.Sendable_no_null hs
  by_cases hlt : projServer cert.params.N r.server < V.length
  · have hsp := projServer_eq hVN hlt
    rw [if_pos hlt] at hd ⊢
    rw [hsp] at hd ⊢
    rw [hsp] at hlt
    rw [evalServers_some hnull hlt]
    have hw := winner_read hb hblk hlt r.path r.regex
    obtain ⟨h404, hdir⟩ := evalNginx_of_direct (V.getD r.server []) r
    cases hwin : winnerAt x.servers x.paths cert.path (voff + r.server) (runFrom cert.path 0 r.path.toList) with
    | none => rw [h404 (by rw [hw, hwin])]
    | some loc =>
      rw [hwin] at hd
      simp only at hd ⊢
      have hsel : selectLocation (V.getD r.server []) r.path r.regex = some loc := by rw [hw, hwin]
      rw [hdir loc hsel hd]
      have hloc : locOkB cert.params loc = true :=
        List.all_eq_true.1 (locs_ok hb hblk hlt) loc (selectLocation_mem hsel)
      exact (handle_agree (agree_proj cert.params hb.std r) hloc).symm
  · rw [if_neg hlt]
    have hr : ¬ r.server < V.length := by
      have := projServer_lt (s := r.server) hVN; rw [this] at hlt; exact hlt
    rw [evalServers_none hnull hr]

theorem absGen_sound (hlt : projServer cert.params.N r.server < V.length) {outs : List AOut}
    (ho : aEval (projReq cert.params r) (V.getD (projServer cert.params.N r.server) [])
      (selAt x cert.path (voff + projServer cert.params.N r.server) (runFrom cert.path 0 r.path.toList))
      maxRedirects (AState.init (projReq cert.params r).method) = some outs) :
    ∃ o ∈ outs, o.Covers (evalServers V r) := by
  have hnull := Cli.Sendable_no_null hs
  have hsp := projServer_eq hVN hlt
  rw [hsp] at ho hlt
  rw [evalServers_some hnull hlt]
  exact aEval_sound (agree_proj cert.params hb.std r) (locs_ok hb hblk hlt) (selAt_sound hb hblk hlt rfl)
    maxRedirects _ _ (matches_init cert.params.names r) outs ho

end Gen

/-- The outcome read at the representative is that of the version, when it is read by `outR`. -/
theorem outR_proj {x : Ctx} {cert : NgCert} (hb : Base x cert) (ofV1 : Bool) {r : HttpRequest} (hs : Sendable r)
    (hd : directAt x cert.path ofV1 (runFrom cert.path 0 r.path.toList) (projServer cert.params.N r.server) = true) :
    outR x cert.path ofV1 (runFrom cert.path 0 r.path.toList) (projServer cert.params.N r.server)
      (projReq cert.params r) = evalServers (if ofV1 then x.old else x.new) r := by
  cases ofV1 with
  | true =>
    simp only [directAt, verOf, ↓reduceIte] at hd
    have := outGen_eq hb (block_old x.old x.new : Block x.servers x.old 0) hb.oldN hs hd
    simp only [outR, ↓reduceIte]
    exact this
  | false =>
    simp only [directAt, verOf, Bool.false_eq_true, ↓reduceIte] at hd
    have := outGen_eq hb (block_new x.old x.new : Block x.servers x.new x.old.length) hb.newN hs hd
    simp only [outR, Bool.false_eq_true, ↓reduceIte]
    exact this

theorem absOut_sound {x : Ctx} {cert : NgCert} (hb : Base x cert) (ofV1 : Bool) {r : HttpRequest} (hs : Sendable r)
    (hd : directAt x cert.path ofV1 (runFrom cert.path 0 r.path.toList) (projServer cert.params.N r.server) = false)
    {outs : List AOut}
    (ho : absOut x cert.path ofV1 (runFrom cert.path 0 r.path.toList) (projServer cert.params.N r.server)
      (projReq cert.params r) = some outs) :
    ∃ o ∈ outs, o.Covers (evalServers (if ofV1 then x.old else x.new) r) := by
  have hlt : projServer cert.params.N r.server < (verOf x ofV1).2.length := by
    unfold directAt at hd
    split at hd
    · assumption
    · cases hd
  cases ofV1 with
  | true =>
    simp only [verOf, ↓reduceIte] at hlt
    simp only [absOut, verOf, ↓reduceIte] at ho
    exact absGen_sound hb (block_old x.old x.new : Block x.servers x.old 0) hb.oldN hs hlt ho
  | false =>
    simp only [verOf, Bool.false_eq_true, ↓reduceIte] at hlt
    simp only [absOut, verOf, Bool.false_eq_true, ↓reduceIte] at ho
    exact absGen_sound hb (block_new x.old x.new : Block x.servers x.new x.old.length) hb.newN hs hlt ho

theorem outOk_sound {x : Ctx} {cert : NgCert} (hb : Base x cert) (ofV1 : Bool) {r : HttpRequest} (hs : Sendable r)
    {allowed : List NgAnswer}
    (h : outOk x cert.path allowed ofV1 (runFrom cert.path 0 r.path.toList) (projServer cert.params.N r.server)
      (projReq cert.params r) = true) :
    coversAny allowed (evalServers (if ofV1 then x.old else x.new) r) = true := by
  unfold outOk at h
  split at h
  · next hd => rw [← outR_proj hb ofV1 hs hd]; exact h
  · next hd =>
    split at h
    · next outs ho =>
      obtain ⟨o, hmem, hcov⟩ := absOut_sound hb ofV1 hs (by simpa using hd) ho
      obtain ⟨n, hn, hc⟩ := List.any_eq_true.1 (List.all_eq_true.1 h o hmem)
      exact List.any_eq_true.2 ⟨n, hn, coversA_sound hcov hc⟩
    · cases h

/-- V1 and V2 give the same outcome when they select the same blocks (`lockR`). -/
theorem lockR_sound {x : Ctx} {cert : NgCert} (hb : Base x cert) {r : HttpRequest} (hs : Sendable r)
    (h : lockR x cert.path (runFrom cert.path 0 r.path.toList) (projServer cert.params.N r.server)
      (projReq cert.params r) = true) :
    evalServers x.old r = evalServers x.new r := by
  have hnull := Cli.Sendable_no_null hs
  unfold lockR at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hsp := projServer_eq hb.oldN h1
  rw [hsp] at h1 h2 h3
  rw [evalServers_some hnull h1, evalServers_some hnull h2]
  exact aSame_sound (agree_proj cert.params hb.std r)
    (locs_ok hb (block_old x.old x.new : Block x.servers x.old 0) h1)
    (selAt_sound hb (block_old x.old x.new : Block x.servers x.old 0) h1 (by omega))
    (selAt_sound hb (block_new x.old x.new : Block x.servers x.new x.old.length) h2 rfl)
    maxRedirects _ _ (matches_init cert.params.names r) h3

/-! ### The regions of the obligations, as boxes -/

theorem mem_inter' (a b : HttpReqSet) (r : HttpRequest) : ReqMem (SymSet.inter a b) r ↔ ReqMem a r ∧ ReqMem b r :=
  SymSet.mem_inter _ _ _

theorem mem_allOf' (l : List HttpReqSet) (r : HttpRequest) : ReqMem (allOf l) r ↔ ∀ s ∈ l, ReqMem s r :=
  allOf_mem _ _

theorem mem_pathSet (b : Bool) (p : String) (r : HttpRequest) : ReqMem (pathSet b p) r ↔ pathIn (b, p) r = true := by
  have e : pathSet b p = HttpReqSet.ofPath (pathComp (b, p)) := by cases b <;> rfl
  unfold ReqMem
  rw [e, HttpReqSet.mem_ofPath]
  show (pathComp (b, p)).accepts r.path.toList = true ↔ _
  rw [pathComp_accepts]

theorem mem_slash (r : HttpRequest) : ReqMem (pathSet true "/") r ↔ strStartsWith r.path "/" = true :=
  mem_pathSet true "/" r

theorem mem_onServer (s : Nat) (r : HttpRequest) : ReqMem (onServer s) r ↔ r.server = s := by
  unfold ReqMem onServer
  rw [HttpReqSet.mem_ofServer, NatSet.mem_singleton]
  rfl

theorem mem_auth (b : Bool) (r : HttpRequest) : ReqMem (HttpReqSet.ofHasAuth (EnumSet.ofList [b])) r ↔ r.hasAuth = b := by
  unfold ReqMem
  rw [HttpReqSet.mem_ofHasAuth, EnumSet.mem_ofList, List.mem_singleton]
  rfl

theorem mem_cl (b : Bool) (r : HttpRequest) : ReqMem (HttpReqSet.ofHasCL (EnumSet.ofList [b])) r ↔ r.hasContentLength = b := by
  unfold ReqMem
  rw [HttpReqSet.mem_ofHasCL, EnumSet.mem_ofList, List.mem_singleton]
  rfl

theorem mem_bodyRange (lo hi : Nat) (r : HttpRequest) :
    ReqMem (HttpReqSet.ofBodySize (NatSet.range lo hi)) r ↔ lo ≤ r.bodySize ∧ r.bodySize ≤ hi := by
  unfold ReqMem
  rw [HttpReqSet.mem_ofBodySize, NatSet.mem_range]
  rfl

theorem mem_bodyAtLeast (lo : Nat) (r : HttpRequest) :
    ReqMem (HttpReqSet.ofBodySize (NatSet.atLeast lo)) r ↔ lo ≤ r.bodySize := by
  unfold ReqMem
  rw [HttpReqSet.mem_ofBodySize, NatSet.mem_atLeast]
  rfl

theorem mem_possible (n : Nat) (r : HttpRequest) :
    ReqMem (possible n) r ↔ possIn (some n) (strStartsWith r.path "/") r = true := by
  have h := NgHeader.regionIn_eq n ({} : NgHeader) r
  have he : ({} : NgHeader).region n = allOf [possible n] := rfl
  rw [he, mem_allOf'] at h
  simp only [List.mem_singleton, forall_eq] at h
  rw [h]
  simp [NgHeader.regionIn, serversIn, methodsIn, authIn, bodyIn, clientsIn, possIn]

theorem mem_anyOf_paths (ps : List (Bool × String)) (r : HttpRequest) :
    ReqMem (anyOf (ps.map fun p => pathSet p.1 p.2)) r ↔ ps.any (fun p => pathIn p r) = true := by
  unfold ReqMem
  rw [anyOf_mem, List.any_eq_true]
  constructor
  · rintro ⟨s, hs, hm⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
    exact ⟨p, hp, (mem_pathSet p.1 p.2 r).1 hm⟩
  · rintro ⟨p, hp, hm⟩
    exact ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, (mem_pathSet p.1 p.2 r).2 hm⟩

/-- A box describes a set of requests, its path tests being the tests of the request's path. -/
def BoxFor (b : Box) (set : HttpReqSet) : Prop :=
  ∀ r, ReqMem set r ↔ b.at (strStartsWith r.path "/") (fun p => pathIn p r) r = true

/-- Boxes and sets, one for one, with the same outcomes. -/
def Matches : List (Box × List NgAnswer) → List (HttpReqSet × List NgAnswer) → Prop
  | [], [] => True
  | b :: bs, p :: ps => b.2 = p.2 ∧ BoxFor b.1 p.1 ∧ Matches bs ps
  | _, _ => False

theorem Matches.append : ∀ {bs ps bs' ps'}, Matches bs ps → Matches bs' ps' → Matches (bs ++ bs') (ps ++ ps')
  | [], [], _, _, _, h' => h'
  | _ :: _, _ :: _, _, _, ⟨h1, h2, h3⟩, h' => ⟨h1, h2, Matches.append h3 h'⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem Matches.flatMap {α : Type} {f : α → List (Box × List NgAnswer)} {g : α → List (HttpReqSet × List NgAnswer)}
    (h : ∀ a, Matches (f a) (g a)) : ∀ l : List α, Matches (l.flatMap f) (l.flatMap g)
  | [] => trivial
  | a :: l => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact Matches.append (h a) (Matches.flatMap h l)

theorem Matches.get : ∀ {bs ps}, Matches bs ps → ∀ {k : Nat} {b}, bs[k]? = some b →
    ∃ p, ps[k]? = some p ∧ b.2 = p.2 ∧ BoxFor b.1 p.1
  | [], [], _, _, _, hk => by cases hk
  | b' :: bs, p' :: ps, ⟨h1, h2, h3⟩, k, b, hk => by
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact ⟨p', rfl, h1, h2⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk ⊢
      exact Matches.get h3 hk
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

theorem Matches.length : ∀ {bs ps}, Matches bs ps → bs.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, _, h⟩ => by simp [Matches.length h]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem Matches.exists : ∀ {bs ps}, Matches bs ps → ∀ p ∈ ps, ∃ b ∈ bs, b.2 = p.2 ∧ BoxFor b.1 p.1
  | [], [], _, _, hp => by cases hp
  | b :: bs, p' :: ps, ⟨h1, h2, h3⟩, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨b, List.mem_cons_self .., h1, h2⟩
    · obtain ⟨b', hb', e1, e2⟩ := Matches.exists h3 p hp
      exact ⟨b', List.mem_cons_of_mem _ hb', e1, e2⟩
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

/-- The set of a part of an invariant: with `possible n` for an intent with `changes`. -/
def invSet (po : Option Nat) (s : HttpReqSet) : HttpReqSet :=
  match po with
  | none => s
  | some n => SymSet.inter (possible n) s

theorem mem_invSet (po : Option Nat) (s : HttpReqSet) (r : HttpRequest) :
    ReqMem (invSet po s) r ↔ possIn po (strStartsWith r.path "/") r = true ∧ ReqMem s r := by
  cases po with
  | none => simp [invSet, possIn]
  | some n => rw [invSet, mem_inter', mem_possible]

theorem invBoxes_matches (po : Option Nat) (i : NgInvariant) :
    Matches (invBoxes po i) (i.parts.map fun p => (invSet po p.1, p.2)) := by
  have base : ∀ r, ReqMem (allOf [pathSet true "/", onServer i.server, pathSet false i.path,
      HttpReqSet.ofHasAuth (EnumSet.ofList [false])]) r ↔
      strStartsWith r.path "/" = true ∧ r.server = i.server ∧ pathIn (false, i.path) r = true ∧ r.hasAuth = false := by
    intro r
    rw [mem_allOf']
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
      mem_onServer, mem_pathSet, mem_auth]
    exact Iff.rfl
  have base' : ∀ (extra : HttpReqSet) r, ReqMem (allOf ([pathSet true "/", onServer i.server, pathSet false i.path,
      HttpReqSet.ofHasAuth (EnumSet.ofList [false])] ++ [extra])) r ↔
      (strStartsWith r.path "/" = true ∧ r.server = i.server ∧ pathIn (false, i.path) r = true ∧ r.hasAuth = false) ∧
        ReqMem extra r := by
    intro extra r
    rw [mem_allOf', ← base, mem_allOf']
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · intro h; exact ⟨fun s hs => h s (Or.inl hs), h extra (Or.inr rfl)⟩
    · rintro ⟨h1, h2⟩ s (hs | rfl)
      · exact h1 s hs
      · exact h2
  unfold invBoxes NgInvariant.parts
  cases hl : i.limit with
  | none =>
    refine ⟨rfl, fun r => ?_, trivial⟩
    rw [mem_invSet, base]
    simp only [Box.at, srvIn, authIn, bodyBox, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true,
      List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq]
    grind
  | some l =>
    refine ⟨rfl, fun r => ?_, rfl, fun r => ?_, trivial⟩
    · rw [mem_invSet, base', mem_bodyRange]
      simp only [Box.at, srvIn, authIn, bodyBox, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true,
        List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq]
      grind
    · rw [mem_invSet, base', mem_bodyAtLeast]
      simp only [Box.at, srvIn, authIn, bodyBox, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true,
        List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq]
      grind

theorem mem_target (d : NgDelta) (r : HttpRequest) :
    ReqMem (allOf [onServer d.server, pathSet false d.path]) r ↔ r.server = d.server ∧ pathIn (false, d.path) r = true := by
  rw [mem_allOf']
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, mem_onServer, mem_pathSet]

theorem deltaBoxes_matches (d : NgDelta) : Matches (deltaBoxes d) d.parts := by
  unfold deltaBoxes NgDelta.parts
  cases hl : d.newMax with
  | none =>
    refine ⟨rfl, fun r => ?_, trivial⟩
    rw [mem_target]
    simp only [Box.at, possIn, srvIn, authIn, bodyBox, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
      List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq]
    grind
  | some l =>
    refine ⟨rfl, fun r => ?_, rfl, fun r => ?_, trivial⟩
    · rw [mem_inter', mem_target, mem_bodyRange]
      simp only [Box.at, possIn, srvIn, authIn, bodyBox, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
        List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq]
      grind
    · rw [mem_inter', mem_target, mem_bodyAtLeast]
      simp only [Box.at, possIn, srvIn, authIn, bodyBox, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
        List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq]
      grind

theorem deltaParts_matches (d : NgDelta) (is : List NgInvariant) :
    Matches (deltaParts d is) (d.parts ++ is.flatMap NgInvariant.parts) := by
  refine Matches.append (deltaBoxes_matches d) (Matches.flatMap (fun i => ?_) is)
  have := invBoxes_matches none i
  simpa [invSet] using this

theorem deltaBox_for (d : NgDelta) : BoxFor (deltaBox d) d.region := by
  intro r
  have hany : anyOf (pathSet d.isPrefix d.path :: (d.redirected.map (pathSet false ·)).toList) =
      anyOf (((d.isPrefix, d.path) :: (d.redirected.map ((false, ·))).toList).map fun p => pathSet p.1 p.2) := by
    cases d.redirected <;> rfl
  unfold NgDelta.region
  rw [mem_allOf']
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, mem_onServer]
  rw [hany, mem_anyOf_paths]
  cases hu : d.upper with
  | none =>
    simp only [hu, mem_bodyAtLeast, Box.at, deltaBox, possIn, srvIn, authIn, bodyBox, Bool.false_eq_true,
      ↓reduceIte, List.isEmpty_cons, Bool.and_eq_true, decide_eq_true_eq]
    grind
  | some hi =>
    simp only [hu, mem_bodyRange, Box.at, deltaBox, possIn, srvIn, authIn, bodyBox, Bool.false_eq_true,
      ↓reduceIte, List.isEmpty_cons, Bool.and_eq_true, decide_eq_true_eq]
    grind

theorem witnessIn_mem {d : NgDelta} {r : HttpRequest} (h : witnessIn d r = true) : ReqMem d.witnessRegion r := by
  unfold witnessIn at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  unfold NgDelta.witnessRegion
  rw [mem_allOf']
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, mem_onServer, mem_pathSet,
    mem_auth, mem_cl, mem_bodyRange]
  refine ⟨h1, ?_, ?_, h4, h5, by omega, by omega⟩
  · simp only [pathIn, decide_eq_true_eq]; exact h2
  · unfold ReqMem
    rw [HttpReqSet.mem_ofMethod]
    show r.method ∈ [Method.POST]
    rw [h3]; exact List.mem_singleton.2 rfl

theorem visiblyB_iff {o o' : HttpOutcome} (h : visiblyB o o' = true) : VisiblyDiffer o o' := by
  cases o <;> cases o' <;> simp_all [visiblyB, VisiblyDiffer]

/-! ### The paths and the constants of the boxes -/

theorem invBoxes_paths (po : Option Nat) (i : NgInvariant) : ∀ b ∈ invBoxes po i, b.1.paths = [(false, i.path)] := by
  unfold invBoxes
  cases i.limit <;> simp

theorem invPath_in {x : Ctx} {i : NgInvariant} (hi : i ∈ x.invariants) : (false, i.path) ∈ x.paths := by
  obtain ⟨old, new, intent⟩ := x
  have hm : (false, i.path) ∈ (Ctx.invariants ⟨old, new, intent⟩).flatMap invariantPaths :=
    List.mem_flatMap.2 ⟨i, hi, List.mem_singleton.2 rfl⟩
  cases intent with
  | changes cs is => exact List.mem_append_right _ hm
  | delta d is => exact List.mem_append_right _ hm

theorem deltaParts_paths (d : NgDelta) (is : List NgInvariant) :
    ∀ b ∈ deltaParts d is, ∀ p ∈ b.1.paths, p ∈ intentPaths (.delta d is) := by
  intro b hb p hp
  unfold deltaParts at hb
  rcases List.mem_append.1 hb with hb | hb
  · have : b.1.paths = [(false, d.path)] := by
      unfold deltaBoxes at hb
      cases hl : d.newMax <;> simp only [hl, List.mem_cons, List.mem_nil_iff, or_false] at hb
      · subst hb; rfl
      · rcases hb with rfl | rfl <;> rfl
    rw [this, List.mem_singleton] at hp
    subst hp
    exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · obtain ⟨i, hi, hb⟩ := List.mem_flatMap.1 hb
    rw [invBoxes_paths none i b hb, List.mem_singleton] at hp
    subst hp
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨i, hi, List.mem_singleton.2 rfl⟩)

theorem deltaBox_paths (d : NgDelta) (is : List NgInvariant) :
    ∀ p ∈ (deltaBox d).paths, p ∈ intentPaths (.delta d is) := by
  intro p hp
  simp only [deltaBox, List.mem_cons] at hp
  apply List.mem_append_left
  unfold deltaPaths
  rcases hp with rfl | hp
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)

theorem invBoxes_some (n : Nat) (i : NgInvariant) :
    invBoxes (some n) i = (invBoxes none i).map fun b => ({ b.1 with possible := some n }, b.2) := by
  unfold invBoxes
  cases i.limit <;> rfl

theorem invBoxes_ok {x : Ctx} {cert : NgCert} (hb : Base x cert) {i : NgInvariant} (hi : i ∈ x.invariants) :
    ∀ b ∈ invBoxes (some x.n) i, boxOkB cert.params b.1 = true := by
  have hint := hb.intent
  obtain ⟨old, new, intent⟩ := x
  cases intent with
  | changes cs is =>
    unfold intentOkB at hint
    simp only [Bool.and_eq_true] at hint
    exact List.all_eq_true.1 (List.all_eq_true.1 hint.1.2 i hi)
  | delta d is =>
    unfold intentOkB at hint
    simp only [Bool.and_eq_true] at hint
    intro b hbm
    rw [invBoxes_some, List.mem_map] at hbm
    obtain ⟨b0, hb0, rfl⟩ := hbm
    have h0 := List.all_eq_true.1 hint.1 b0
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, hi, hb0⟩))
    have hn := hb.oldN
    simp only [boxOkB, possOk, Bool.and_eq_true, decide_eq_true_eq] at h0 ⊢
    exact ⟨⟨hn, h0.1.2⟩, h0.2⟩

/-! ### The region outside the changes -/

theorem outsideR_agree {x : Ctx} {cert : NgCert} (hb : Base x cert) (i : Nat) {r r' : HttpRequest}
    (h : Agree cert.params r r') : outsideR x cert.path i r = outsideR x cert.path i r' := by
  unfold outsideR boxR
  have hok : boxOkB cert.params { possible := some x.n } = true := by
    simp only [boxOkB, possOk, srvOk, bodyOk, Bool.and_true, decide_eq_true_eq]
    exact hb.oldN
  rw [boxAt_agree h hb.maxIp hok]
  congr 2
  exact any_congr_mem fun ch hch => changeR_agree hb hch i h

theorem outsideR_read {x : Ctx} {cert : NgCert} (hb : Base x cert) (r : HttpRequest) :
    outsideR x cert.path (runFrom cert.path 0 r.path.toList) r = true ↔
      ReqMem (SymSet.diff (possible x.n) (anyOf (x.changes.map (NgChange.region x.n)))) r := by
  unfold outsideR
  rw [boxR_read hb (by intro p hp; cases hp) r]
  unfold ReqMem
  rw [SymSet.mem_diff, anyOf_mem]
  have e1 : SymSet.mem (possible x.n) (RequestCore.of r) ↔ possIn (some x.n) (strStartsWith r.path "/") r = true :=
    mem_possible x.n r
  rw [e1]
  have e2 : (∃ s ∈ x.changes.map (NgChange.region x.n), SymSet.mem s (RequestCore.of r)) ↔
      (x.changes.any fun ch => changeR x cert.path ch (runFrom cert.path 0 r.path.toList) r) = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨s, hs, hm⟩
      obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 hs
      exact ⟨ch, hch, (changeR_read hb hch r).2 hm⟩
    · rintro ⟨ch, hch, hm⟩
      exact ⟨_, List.mem_map.2 ⟨ch, hch, rfl⟩, (changeR_read hb hch r).1 hm⟩
  rw [e2]
  simp only [Box.at, srvIn, authIn, bodyBox, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, Bool.and_true,
    Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true]

/-! ### The meaning of each obligation -/

/-- What the verdict `true` of an obligation means, for the intent of `x`, the requests being
    those that a client can send (`Cli.Sendable`). -/
def NgOb.Means (x : Ctx) : NgOb → Prop
  | .decides ofV1 k l => ∃ ch ∈ x.changes[k]?,
      NgDecides Sendable (evalServers (if ofV1 then x.old else x.new)) (ch.region x.n) (l.of ch)
  | .replaces k => ∃ ch ∈ x.changes[k]?, ∃ before after, ch.claim = .outcomes before after ∧
      Replaces Sendable (evalServers x.old) (evalServers x.new) (ch.region x.n) (replacement before after)
  | .directives k => ∃ ch ∈ x.changes[k]?, ∃ t1 t2, ch.claim = .directives t1 t2 ∧
      ∀ r, Sendable r → ReqMem (ch.region x.n) r →
        relabel (lookupCtx t1) (lookupCtx t1) (evalServers x.old r) =
          relabel (lookupCtx t2) (lookupCtx t2) (evalServers x.new r)
  | .effect k => ∃ ch ∈ x.changes[k]?, NgDiffersIn Sendable (evalServers x.old) (evalServers x.new) (ch.region x.n)
  | .noEffect k => ∃ ch ∈ x.changes[k]?,
      ¬ NgDiffersIn Sendable (evalServers x.old) (evalServers x.new) (ch.region x.n)
  | .invariant k => ∃ i ∈ x.invariants[k]?, ∀ p ∈ i.parts,
      NgDecides Sendable (evalServers x.new) (SymSet.inter (possible x.n) p.1) p.2
  | .regression => ¬ NgDiffersIn Sendable (evalServers x.old) (evalServers x.new)
      (SymSet.diff (possible x.n) (anyOf (x.changes.map (NgChange.region x.n))))
  | .deltaPart k => ∃ d is, x.intent = .delta d is ∧ ∃ p ∈ (d.parts ++ is.flatMap NgInvariant.parts)[k]?,
      NgDecides Sendable (evalServers x.new) p.1 p.2
  | .deltaEffect => ∃ d is, x.intent = .delta d is ∧ ∃ r, Sendable r ∧
      ReqMem (SymSet.inter d.region d.witnessRegion) r ∧ VisiblyDiffer (evalServers x.old r) (evalServers x.new r)
  | .deltaRegression => ∃ d is, x.intent = .delta d is ∧
      ¬ NgDiffersIn Sendable (evalServers x.old) (evalServers x.new) (SymSet.compl d.region)

section Sound

variable {x : Ctx} {cert : NgCert}

/-- A check of `decidesB` over a region read at the product state. -/
theorem decidesB_sound (hb : Base x cert) {reg : Nat → HttpRequest → Bool} {ofV1 : Bool} {allowed : List NgAnswer}
    (hregG : ∀ i g, SameAcc x cert.path i g → ∀ q, reg i q = reg g q)
    (hregA : ∀ i r r', Agree cert.params r r' → reg i r = reg i r')
    (h : decidesB x cert reg ofV1 allowed = true)
    {r : HttpRequest} (hs : Sendable r) (hr : reg (runFrom cert.path 0 r.path.toList) r = true) :
    coversAny allowed (evalServers (if ofV1 then x.old else x.new) r) = true := by
  have := forallReads_sound hb (ok := fun i s q => outOk x cert.path allowed ofV1 i s q)
    hregG (fun i g hs s q => outOk_same hs allowed ofV1 s q) hregA h hs hr
  exact outOk_sound hb ofV1 hs this

/-- A check of `sameB` over a region read at the product state. -/
theorem sameB_sound (hb : Base x cert) {joint : Bool} {e1 e2 : HttpOutcome → HttpOutcome}
    (hj : joint = true → e1 = e2) {reg : Nat → HttpRequest → Bool}
    (hregG : ∀ i g, SameAcc x cert.path i g → ∀ q, reg i q = reg g q)
    (hregA : ∀ i r r', Agree cert.params r r' → reg i r = reg i r')
    (h : sameB x cert reg joint e1 e2 = true)
    {r : HttpRequest} (hs : Sendable r) (hr : reg (runFrom cert.path 0 r.path.toList) r = true) :
    e1 (evalServers x.old r) = e2 (evalServers x.new r) := by
  have := forallReads_sound hb (ok := fun i s q =>
      (directAt x cert.path true i s && directAt x cert.path false i s &&
        e1 (outR x cert.path true i s q) == e2 (outR x cert.path false i s q)) ||
      (joint && lockR x cert.path i s q))
    hregG (fun i g hs s q => by simp only [directAt_same hs.acc, outR_same hs.acc, lockR_same hs]) hregA h hs hr
  simp only [Bool.or_eq_true, Bool.and_eq_true] at this
  rcases this with ⟨⟨h1, h2⟩, h3⟩ | ⟨hjt, hl⟩
  · rw [outR_proj hb true hs h1, outR_proj hb false hs h2] at h3
    simpa using h3
  · rw [hj hjt, lockR_sound hb hs hl]

theorem changeR_groups {ch : NgChange} : ∀ i g, SameAcc x cert.path i g → ∀ q,
    changeR x cert.path ch i q = changeR x cert.path ch g q :=
  fun _ _ hs q => changeR_same hs ch q

theorem boxR_groups {b : Box} : ∀ i g, SameAcc x cert.path i g → ∀ q,
    boxR x cert.path b i q = boxR x cert.path b g q :=
  fun _ _ hs q => boxR_same hs b q

theorem mem_get {α : Type} {l : List α} {k : Nat} {a : α} (h : l[k]? = some a) : a ∈ l :=
  List.mem_iff_getElem?.2 ⟨k, h⟩

/-- **The verdict of each obligation means it.** -/
theorem obCheck_sound (hb : Base x cert) : ∀ (ob : NgOb), obCheck x cert ob = true → ob.Means x
  | .decides ofV1 k l, h => by
    simp only [obCheck] at h
    cases hk : x.changes[k]? with
    | none => rw [hk] at h; cases h
    | some ch =>
      rw [hk] at h
      have hch := mem_get hk
      exact ⟨ch, hk, fun r hs hr => decidesB_sound hb changeR_groups
        (fun i _ _ ha => changeR_agree hb hch i ha) h hs ((changeR_read hb hch r).2 hr)⟩
  | .replaces k, h => by
    simp only [obCheck] at h
    cases hk : x.changes[k]? with
    | none => rw [hk] at h; cases h
    | some ch =>
      simp only [hk] at h
      have hch := mem_get hk
      cases hcl : ch.claim with
      | directives => simp [hcl] at h
      | outcomes before after =>
        simp only [hcl] at h
        refine ⟨ch, hk, before, after, hcl, ?_⟩
        cases hrep : replacement before after with
        | none => rw [hrep] at h; cases h
        | some ab =>
          obtain ⟨a, b⟩ := ab
          rw [hrep] at h
          intro r hs hr
          have := forallReads_sound hb (reg := changeR x cert.path ch)
            (ok := fun i s q => (directAt x cert.path true i s && directAt x cert.path false i s &&
              ((a.covers (outR x cert.path true i s q) && b.covers (outR x cert.path false i s q)) ||
                erase (outR x cert.path true i s q) == erase (outR x cert.path false i s q))) ||
              lockR x cert.path i s q)
            changeR_groups (fun i g hs s q => by simp only [directAt_same hs.acc, outR_same hs.acc, lockR_same hs])
            (fun i _ _ ha => changeR_agree hb hch i ha) h hs ((changeR_read hb hch r).2 hr)
          simp only [Bool.or_eq_true, Bool.and_eq_true] at this
          rcases this with ⟨⟨h1, h2⟩, h3⟩ | hl
          · rw [outR_proj hb true hs h1, outR_proj hb false hs h2] at h3
            simpa only [↓reduceIte, Bool.false_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using h3
          · right; rw [lockR_sound hb hs hl]
  | .directives k, h => by
    simp only [obCheck] at h
    cases hk : x.changes[k]? with
    | none => rw [hk] at h; cases h
    | some ch =>
      simp only [hk] at h
      have hch := mem_get hk
      cases hcl : ch.claim with
      | outcomes => simp [hcl] at h
      | directives t1 t2 =>
        simp only [hcl] at h
        exact ⟨ch, hk, t1, t2, hcl, fun r hs hr => sameB_sound hb (joint := false) (fun h => absurd h Bool.false_ne_true) changeR_groups
          (fun i _ _ ha => changeR_agree hb hch i ha) h hs ((changeR_read hb hch r).2 hr)⟩
  | .effect k, h => by
    simp only [obCheck] at h
    cases hk : x.changes[k]? with
    | none => rw [hk] at h; cases h
    | some ch =>
      cases hw : cert.witnesses.getD k none with
      | none => rw [hk, hw] at h; cases h
      | some w =>
        rw [hk, hw] at h
        refine ⟨ch, hk, w.toHttpRequest, ?_⟩
        unfold effectB at h
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, Bool.not_eq_true'] at h
        obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
        exact ⟨(sendable_iff _).2 h1, (NgChange.regionIn_eq _ _ _).2 ⟨h2, h3⟩, h4⟩
  | .noEffect k, h => by
    simp only [obCheck] at h
    cases hk : x.changes[k]? with
    | none => rw [hk] at h; cases h
    | some ch =>
      rw [hk] at h
      have hch := mem_get hk
      refine ⟨ch, hk, ?_⟩
      rintro ⟨r, hs, hr, hne⟩
      exact hne (sameB_sound hb (fun _ => rfl) changeR_groups (fun i _ _ ha => changeR_agree hb hch i ha) h hs
        ((changeR_read hb hch r).2 hr))
  | .invariant k, h => by
    simp only [obCheck] at h
    cases hk : x.invariants[k]? with
    | none => rw [hk] at h; cases h
    | some i =>
      rw [hk] at h
      have hi := mem_get hk
      refine ⟨i, hk, fun p hp r hs hr => ?_⟩
      have hpm : (invSet (some x.n) p.1, p.2) ∈ i.parts.map fun p => (invSet (some x.n) p.1, p.2) :=
        List.mem_map.2 ⟨p, hp, rfl⟩
      obtain ⟨b, hbm, hans, hfor⟩ := (invBoxes_matches (some x.n) i).exists _ hpm
      have hcheck := List.all_eq_true.1 h b hbm
      have hpaths : ∀ q ∈ b.1.paths, q ∈ x.paths := by
        rw [invBoxes_paths _ i b hbm]
        intro q hq
        rw [List.mem_singleton] at hq
        subst hq
        exact invPath_in hi
      have hin : boxR x cert.path b.1 (runFrom cert.path 0 r.path.toList) r = true := by
        rw [boxR_read hb hpaths r]
        exact (hfor r).1 hr
      have := decidesB_sound hb boxR_groups
        (fun _ _ _ ha => by unfold boxR; exact boxAt_agree ha hb.maxIp (invBoxes_ok hb hi b hbm) _ _) hcheck hs hin
      rw [hans] at this
      simpa using this
  | .regression, h => by
    simp only [obCheck] at h
    rintro ⟨r, hs, hr, hne⟩
    exact hne (sameB_sound hb (fun _ => rfl) (fun i g hsg q => outsideR_same hsg q) (fun i _ _ ha => outsideR_agree hb i ha) h hs
      ((outsideR_read hb r).2 hr))
  | .deltaPart k, h => by
    simp only [obCheck] at h
    cases hx : x.intent with
    | changes cs is => rw [hx] at h; cases h
    | delta d is =>
      simp only [hx] at h
      cases hk : (deltaParts d is)[k]? with
      | none => simp [hk] at h
      | some b =>
        simp only [hk] at h
        obtain ⟨p, hp, hans, hfor⟩ := (deltaParts_matches d is).get hk
        refine ⟨d, is, hx, p, hp, fun r hs hr => ?_⟩
        have hbm := mem_get hk
        have hpaths : ∀ q ∈ b.1.paths, q ∈ x.paths := by
          unfold Ctx.paths; rw [hx]; exact deltaParts_paths d is b hbm
        have hok : boxOkB cert.params b.1 = true := by
          have hint := hb.intent
          unfold intentOkB at hint
          rw [hx] at hint
          simp only [Bool.and_eq_true] at hint
          exact List.all_eq_true.1 hint.1 b hbm
        have hin : boxR x cert.path b.1 (runFrom cert.path 0 r.path.toList) r = true := by
          rw [boxR_read hb hpaths r]
          exact (hfor r).1 hr
        have := decidesB_sound hb boxR_groups
          (fun _ _ _ ha => by unfold boxR; exact boxAt_agree ha hb.maxIp hok _ _) h hs hin
        rw [hans] at this
        simpa using this
  | .deltaEffect, h => by
    simp only [obCheck] at h
    cases hx : x.intent with
    | changes cs is => rw [hx] at h; cases h
    | delta d is =>
      cases hw : cert.witnesses.getD 0 none with
      | none => rw [hx, hw] at h; cases h
      | some w =>
        rw [hx, hw] at h
        refine ⟨d, is, hx, w.toHttpRequest, ?_⟩
        unfold deltaEffectB at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
        refine ⟨(sendable_iff _).2 h1, (mem_inter' _ _ _).2 ⟨(deltaBox_for d _).2 h2, witnessIn_mem h3⟩,
          visiblyB_iff h4⟩
  | .deltaRegression, h => by
    simp only [obCheck] at h
    cases hx : x.intent with
    | changes cs is => rw [hx] at h; cases h
    | delta d is =>
      rw [hx] at h
      refine ⟨d, is, hx, ?_⟩
      rintro ⟨r, hs, hr, hne⟩
      have hpaths : ∀ q ∈ (deltaBox d).paths, q ∈ x.paths := by
        unfold Ctx.paths; rw [hx]; exact deltaBox_paths d is
      have hok : boxOkB cert.params (deltaBox d) = true := by
        have hint := hb.intent
        unfold intentOkB at hint
        rw [hx] at hint
        simp only [Bool.and_eq_true] at hint
        exact hint.2
      have hin : (!boxR x cert.path (deltaBox d) (runFrom cert.path 0 r.path.toList) r) = true := by
        rw [boxR_read hb hpaths r]
        have hr' : ¬ ReqMem d.region r := by
          unfold ReqMem; rw [← SymSet.mem_compl]; exact hr
        cases hc : (deltaBox d).at (strStartsWith r.path "/") (fun p => pathIn p r) r with
        | false => rfl
        | true => exact absurd ((deltaBox_for d r).2 hc) hr'
      exact hne (sameB_sound hb (fun _ => rfl) (reg := fun i r => !boxR x cert.path (deltaBox d) i r)
        (fun i g hsg q => by simp only [boxR_same hsg])
        (fun _ _ _ ha => by unfold boxR; rw [boxAt_agree ha hb.maxIp hok]) h hs hin)

end Sound

/-! ### The meaning of the verdicts, and of a certified request -/

theorem decode_of_ctx {j : Json} {x : Ctx} (h : ctxOf j = some x) :
    Cli.decode j = .ok (.nginxIntent x.old x.new x.intent) := by
  unfold ctxOf at h
  split at h
  · next old new i hd =>
    simp only [Option.some.injEq] at h
    subst h
    exact hd
  · cases h

theorem ngVerdicts_eq {j : Json} {cert : NgCert} {vs : List (NgOb × Bool)} (h : ngVerdicts j cert = some vs) :
    ∃ x, ctxOf j = some x ∧ baseOk x cert = true ∧ vs = (planOf x cert).map fun ob => (ob, obCheck x cert ob) := by
  unfold ngVerdicts at h
  cases hx : ctxOf j with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h
    by_cases hb : baseOk x cert = true
    · simp only [hb, ↓reduceIte, Option.some.injEq] at h
      exact ⟨x, rfl, hb, h.symm⟩
    · simp [hb] at h

/-- **The meaning of the verdicts.** Every obligation whose verdict is `true` holds, for the intent
    decoded from the request. -/
theorem ngVerdicts_sound {j : Json} {cert : NgCert} {vs : List (NgOb × Bool)} (h : ngVerdicts j cert = some vs) :
    ∃ x, ctxOf j = some x ∧ ∀ v ∈ vs, v.2 = true → v.1.Means x := by
  obtain ⟨x, hx, hb, rfl⟩ := ngVerdicts_eq h
  refine ⟨x, hx, fun v hv ht => ?_⟩
  obtain ⟨ob, _, rfl⟩ := List.mem_map.1 hv
  exact obCheck_sound (base_of hb) ob ht

/-- **One obligation, by its index.** -/
theorem ngVerdicts_get {j : Json} {cert : NgCert} {vs : List (NgOb × Bool)} (h : ngVerdicts j cert = some vs)
    {k : Nat} {ob : NgOb} (hk : vs[k]? = some (ob, true)) : ∃ x, ctxOf j = some x ∧ ob.Means x := by
  obtain ⟨x, hx, hm⟩ := ngVerdicts_sound h
  exact ⟨x, hx, hm _ (mem_get hk) rfl⟩

theorem opt_unique {α : Type} {o : Option α} {a : α} (ho : o = some a) {P : α → Prop} (h : ∃ b ∈ o, P b) : P a := by
  obtain ⟨b, hb, hp⟩ := h
  rw [ho] at hb
  cases hb
  exact hp

/-- The meaning of an intent from the meaning of every obligation of its plan, when none says that a
    change has no effect. -/
theorem holds_of_plan (x : Ctx) (cert : NgCert)
    (hno : ∀ ob ∈ planOf x cert, ob.isNoEffect = false) (hmean : ∀ ob ∈ planOf x cert, ob.Means x) :
    x.intent.Holds Sendable x.old x.new := by
  obtain ⟨old, new, intent⟩ := x
  cases intent with
  | changes cs is =>
    have hplan : planOf ⟨old, new, .changes cs is⟩ cert =
        (cs.zipIdx.flatMap fun (ch, k) =>
          changePlan k ch (cert.choices.getD k 0) ((cert.witnesses.getD k none).isSome)) ++
        (List.range is.length).map NgOb.invariant ++ [.regression] := rfl
    refine ⟨fun c hc => ?_, fun i hi p hp => ?_, ?_⟩
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hc
      have hz : (c, k) ∈ cs.zipIdx := List.mem_zipIdx_iff_getElem?.2 hk
      have hin : ∀ ob ∈ changePlan k c (cert.choices.getD k 0) ((cert.witnesses.getD k none).isSome),
          ob.Means ⟨old, new, .changes cs is⟩ := fun ob hob => hmean ob (by
        rw [hplan]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨(c, k), hz, hob⟩)))
      have hno' : ∀ ob ∈ changePlan k c (cert.choices.getD k 0) ((cert.witnesses.getD k none).isSome),
          ob.isNoEffect = false := fun ob hob => hno ob (by
        rw [hplan]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨(c, k), hz, hob⟩)))
      have hlast : ∀ choice eff, (if eff then NgOb.effect k else NgOb.noEffect k) ∈ changePlan k c choice eff := by
        intro choice eff
        unfold changePlan
        exact List.mem_append_right _ (List.mem_singleton.2 rfl)
      have heff : NgDiffersIn Sendable (evalServers old) (evalServers new) (c.region old.length) := by
        cases hw : (cert.witnesses.getD k none).isSome with
        | false =>
          have := hno' _ (hlast _ _)
          rw [hw] at this
          cases this
        | true =>
          have := hin _ (hlast _ _)
          rw [hw] at this
          exact opt_unique hk this
      have hdec : ∀ ofV1 l, NgOb.decides ofV1 k l ∈ changePlan k c (cert.choices.getD k 0)
          ((cert.witnesses.getD k none).isSome) →
          NgDecides Sendable (evalServers (if ofV1 then old else new)) (c.region old.length) (l.of c) :=
        fun ofV1 l hm => opt_unique hk (hin _ hm)
      generalize (cert.witnesses.getD k none).isSome = eff at hin hdec
      generalize cert.choices.getD k 0 = choice at hin hdec
      unfold NgChange.Holds
      refine ⟨?_, heff⟩
      cases hcl : c.claim with
      | directives t1 t2 =>
        have hm := opt_unique hk (hin (.directives k) (by simp [changePlan, hcl]))
        obtain ⟨t1', t2', he, hh⟩ := hm
        rw [hcl] at he
        cases he
        exact hh
      | outcomes before after =>
        have hb : NgList.of c .before = before := by simp [NgList.of, hcl]
        have ha : NgList.of c .after = after := by simp [NgList.of, hcl]
        have hbo : NgList.of c .both = before ++ after := by simp [NgList.of, hcl]
        simp only
        cases hp : c.isPartial with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have h1 := hdec true .before (by simp [changePlan, hcl, hp])
          have h2 := hdec false .after (by simp [changePlan, hcl, hp])
          rw [hb] at h1
          rw [ha] at h2
          exact ⟨by simpa using h1, by simpa using h2⟩
        | true =>
          simp only [↓reduceIte]
          cases choice with
          | zero =>
            have h1 := hdec true .before (by simp [changePlan, hcl, hp])
            have h2 := hdec false .both (by simp [changePlan, hcl, hp])
            rw [hb] at h1
            rw [hbo] at h2
            exact Or.inl ⟨by simpa using h1, by simpa using h2⟩
          | succ m =>
            cases m with
            | zero =>
              have h1 := hdec false .after (by simp [changePlan, hcl, hp])
              have h2 := hdec true .both (by simp [changePlan, hcl, hp])
              rw [ha] at h1
              rw [hbo] at h2
              exact Or.inr (Or.inl ⟨by simpa using h1, by simpa using h2⟩)
            | succ m =>
              have hm := opt_unique hk (hin (.replaces k) (by simp [changePlan, hcl, hp]))
              obtain ⟨b', a', he, hh⟩ := hm
              rw [hcl] at he
              cases he
              exact Or.inr (Or.inr hh)
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hi
      have hlt : k < is.length := (List.getElem?_eq_some_iff.1 hk).1
      have hm := hmean (.invariant k) (by
        rw [hplan]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨k, List.mem_range.2 hlt, rfl⟩)))
      exact opt_unique hk hm p hp
    · exact hmean .regression (by rw [hplan]; exact List.mem_append_right _ (List.mem_singleton.2 rfl))
  | delta d is =>
    have hplan : planOf ⟨old, new, .delta d is⟩ cert =
        (List.range (deltaParts d is).length).map NgOb.deltaPart ++ [.deltaEffect, .deltaRegression] := rfl
    have hinj : ∀ {d' is'}, NgIntent.delta d is = NgIntent.delta d' is' → d' = d ∧ is' = is := by
      intro d' is' h
      cases h
      exact ⟨rfl, rfl⟩
    refine ⟨fun p hp => ?_, ?_, ?_⟩
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hp
      have hlt : k < (deltaParts d is).length := by
        rw [(deltaParts_matches d is).length]
        exact (List.getElem?_eq_some_iff.1 hk).1
      have hm := hmean (.deltaPart k) (by
        rw [hplan]
        exact List.mem_append_left _ (List.mem_map.2 ⟨k, List.mem_range.2 hlt, rfl⟩))
      obtain ⟨d', is', he, hh⟩ := hm
      obtain ⟨rfl, rfl⟩ := hinj he
      exact opt_unique hk hh
    · have hm := hmean .deltaEffect (by rw [hplan]; simp)
      obtain ⟨d', is', he, hh⟩ := hm
      obtain ⟨rfl, rfl⟩ := hinj he
      exact hh
    · have hm := hmean .deltaRegression (by rw [hplan]; simp)
      obtain ⟨d', is', he, hh⟩ := hm
      obtain ⟨rfl, rfl⟩ := hinj he
      exact hh

/-- **Certified by the kernel.** When every verdict of the checker is `true` and no change is
    without effect, the request holds: `Cli.Holds j`, the contract of `KernelRun.run_sound_of`, for
    the requests that a client can send. -/
theorem ngCertified_of {j : Json} {cert : NgCert} (h : ngCertifies j cert = true) : Cli.Holds j := by
  unfold ngCertifies at h
  cases hv : ngVerdicts j cert with
  | none => rw [hv] at h; cases h
  | some vs =>
    rw [hv] at h
    obtain ⟨x, hx, hb, rfl⟩ := ngVerdicts_eq hv
    have hall : ∀ ob ∈ planOf x cert, obCheck x cert ob = true ∧ ob.isNoEffect = false := by
      intro ob hob
      have := List.all_eq_true.1 h (ob, obCheck x cert ob) (List.mem_map.2 ⟨ob, hob, rfl⟩)
      simpa using this
    exact ⟨_, decode_of_ctx hx, holds_of_plan x cert (fun ob hob => (hall ob hob).2)
      (fun ob hob => obCheck_sound (base_of hb) ob (hall ob hob).1)⟩

/-- The same, from the verdicts that the kernel computed: the form of the generated files. -/
theorem ngCertified_of_verdicts {j : Json} {cert : NgCert} {vs : List (NgOb × Bool)}
    (h : ngVerdicts j cert = some vs) (hvs : (vs.all fun v => v.2 && !v.1.isNoEffect) = true) : Cli.Holds j :=
  ngCertified_of (by unfold ngCertifies; rw [h]; exact hvs)

end DiffProve.NginxCheck
