/-
  DiffProve.NginxRead
  -------------------
  The region of an Nginx intent and `Cli.Sendable`, read from the product state of
  `DiffProve.PathCert` and the dimensions of the request other than the path.

  The product of `PathCert.layout` holds, after the matchers of the locations of V1 and V2, the
  automata of the paths the obligations test (`extras`): `Cli.normalizedPath` (the paths a client
  can send), the prefix `/` (the requests an intent with `changes` is about), and every exact path
  and prefix of the intent (the headers and the exceptions of the changes, the paths of the
  invariants and of a `delta`, `intentPaths`). Each path test of a request is then the acceptance
  of one component at the product state where the run of its path ends:

    - `normBit_read`, `slashBit_read`, `pathBit_read`: the bits read at the product state are the
      tests of the path;
    - `NgHeader.regionAt`, `NgChange.regionAt`, `sendableAt`: the tests of `Intent.NgHeader.regionIn`
      and of `Cli.Sendable`, with the path tests given as bits; `headerRead_eq`, `changeRead_iff`
      and `sendableRead_iff` state that, with the bits read at the product state of the request's
      path, they are membership in the region of a header, of a change, and `Cli.Sendable`.

  So every path-dependent part of an obligation is a function of the product state, and the
  rest of the request enters only through its other dimensions. No automaton combination.
-/

import DiffProve.PathCert
import DiffProve.Cli

namespace DiffProve.NginxRead

open DiffProve.Http DiffProve.Intent DiffProve.PathCert
open DiffProve.NginxSym (RequestCore)

/-! ### The path automata of an intent -/

/-- The automaton of an exact path (`false`) or of a prefix (`true`). -/
def pathComp (p : Bool × String) : DFA := if p.1 then DFA.prefixPath p.2 else DFA.exactPath p.2

def changePaths (c : NgChange) : List (Bool × String) :=
  c.header.paths ++ c.excepts.flatMap (·.paths)

def invariantPaths (i : NgInvariant) : List (Bool × String) := [(false, i.path)]

def deltaPaths (d : NgDelta) : List (Bool × String) :=
  (d.isPrefix, d.path) :: (false, d.path) :: (d.redirected.map (false, ·)).toList

/-- Every exact path and prefix an intent tests. -/
def intentPaths : NgIntent → List (Bool × String)
  | .changes cs is => cs.flatMap changePaths ++ is.flatMap invariantPaths
  | .delta d is => deltaPaths d ++ is.flatMap invariantPaths

/-- The automata after the locations: the paths a client can send, the prefix `/`, the paths of
    the intent. -/
def extras (paths : List (Bool × String)) : List DFA :=
  Cli.normalizedPath :: DFA.prefixPath "/" :: paths.map pathComp

/-! ### The bits read at a product state -/

section Bits

variable (servers : List (List LocationBlock)) (paths : List (Bool × String)) (c : PathCert)

/-- The components of the product of an intent: the locations, then `extras`. -/
abbrev comps : List DFA := layout servers (extras paths)

/-- The position of the first of `extras` in the layout. -/
def base : Nat := servers.flatten.length

def normBit (i : Nat) : Bool := accAt (comps servers paths) c i (base servers)

def slashBit (i : Nat) : Bool := accAt (comps servers paths) c i (base servers + 1)

def pathBit (i : Nat) (p : Bool × String) : Bool :=
  accAt (comps servers paths) c i (base servers + 2 + paths.idxOf p)

end Bits

theorem layout_extra (servers : List (List LocationBlock)) (extra : List DFA) (k : Nat) :
    (layout servers extra)[servers.flatten.length + k]? = extra[k]? := by
  unfold layout
  rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map]
  congr 1
  omega

theorem normBit_read {servers : List (List LocationBlock)} {paths : List (Bool × String)} {c : PathCert}
    (h : check (comps servers paths) c = true) (w : List Char) :
    normBit servers paths c (runFrom c 0 w) = Cli.normalizedPath.accepts w := by
  have hk : (comps servers paths)[servers.flatten.length + 0]? = some Cli.normalizedPath := by
    rw [layout_extra]; rfl
  rw [Nat.add_zero] at hk
  exact accAt_read h w _ _ hk

theorem slashBit_read {servers : List (List LocationBlock)} {paths : List (Bool × String)} {c : PathCert}
    (h : check (comps servers paths) c = true) (path : String) :
    slashBit servers paths c (runFrom c 0 path.toList) = strStartsWith path "/" := by
  have hk : (comps servers paths)[servers.flatten.length + 1]? = some (DFA.prefixPath "/") := by
    rw [layout_extra]; rfl
  unfold slashBit base
  rw [accAt_read h path.toList _ _ hk, prefixPath_accepts_eq]

/-- The test of a path field of the intent on a request. -/
theorem pathComp_accepts (p : Bool × String) (r : HttpRequest) :
    (pathComp p).accepts r.path.toList = pathIn p r := by
  obtain ⟨isPre, s⟩ := p
  cases isPre with
  | true =>
    show (DFA.prefixPath s).accepts r.path.toList = s.toList.isPrefixOf r.path.toList
    rw [prefixPath_accepts_eq]
    rfl
  | false =>
    show (DFA.exactPath s).accepts r.path.toList = decide (r.path.toList = s.toList)
    cases h : (DFA.exactPath s).accepts r.path.toList with
    | true => exact (decide_eq_true ((DFA.accepts_exactPath s _).1 h)).symm
    | false =>
      symm
      apply decide_eq_false
      intro he
      have := (DFA.accepts_exactPath s _).2 he
      rw [h] at this; cases this

theorem pathBit_read {servers : List (List LocationBlock)} {paths : List (Bool × String)} {c : PathCert}
    (h : check (comps servers paths) c = true) {p : Bool × String} (hp : p ∈ paths) (r : HttpRequest) :
    pathBit servers paths c (runFrom c 0 r.path.toList) p = pathIn p r := by
  have hidx : paths.idxOf p < paths.length := List.idxOf_lt_length_iff.2 hp
  have hget : paths[paths.idxOf p]? = some p := by
    rw [List.getElem?_eq_getElem hidx, List.getElem_idxOf hidx]
  have hk : (comps servers paths)[servers.flatten.length + (2 + paths.idxOf p)]? = some (pathComp p) := by
    rw [layout_extra, Nat.add_comm 2]
    simp only [extras, List.getElem?_cons_succ, List.getElem?_map, hget]
    rfl
  unfold pathBit base
  rw [show servers.flatten.length + 2 + paths.idxOf p = servers.flatten.length + (2 + paths.idxOf p) by omega,
    accAt_read h r.path.toList _ _ hk, pathComp_accepts]

/-! ### The region and `Sendable`, with the path tests given as bits -/

theorem any_congr_mem {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.any f = l.any g
  | [], _ => rfl
  | a :: t, h => by
    simp only [List.any_cons, h a (List.mem_cons_self ..),
      any_congr_mem (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- `NgHeader.regionIn` with the test of the prefix `/` given as `slash` and the test of each
    path field given by `bit`. -/
def NgHeader.regionAt (n : Nat) (h : NgHeader) (slash : Bool) (bit : Bool × String → Bool)
    (r : HttpRequest) : Bool :=
  (slash && decide (r.world.clientAddr ≤ maxIp) && decide (r.server < n)) &&
    serversIn h.servers r &&
    (if h.paths.isEmpty then true else h.paths.any bit) &&
    methodsIn h.methods r &&
    authIn h.authenticated r &&
    bodyIn h.largerThan h.upTo r &&
    clientsIn h.clients r

theorem NgHeader.regionAt_eq (n : Nat) (h : NgHeader) {slash : Bool} {bit : Bool × String → Bool}
    {r : HttpRequest} (hs : slash = strStartsWith r.path "/") (hb : ∀ p ∈ h.paths, bit p = pathIn p r) :
    NgHeader.regionAt n h slash bit r = h.regionIn n r := by
  have hany : h.paths.any bit = h.paths.any (fun p => pathIn p r) := any_congr_mem hb
  simp only [NgHeader.regionAt, NgHeader.regionIn, hs, hany]

/-- `NgChange.regionIn_eq` with the path tests given as bits: the header holds, no exception. -/
def NgChange.regionAt (n : Nat) (c : NgChange) (slash : Bool) (bit : Bool × String → Bool)
    (r : HttpRequest) : Bool :=
  NgHeader.regionAt n c.header slash bit r && c.excepts.all fun e => !NgHeader.regionAt n e slash bit r

/-- The test of `Cli.Sendable` with the test of `Cli.normalizedPath` given as `norm`. -/
def sendableAt (norm : Bool) (r : HttpRequest) : Bool :=
  norm && (decide (r.method ∉ Cli.standardMethods.map Method.other) &&
    decide (r.world.clientAddr ≤ 4294967295))

theorem sendable_iff (r : HttpRequest) :
    Cli.Sendable r ↔ sendableAt (Cli.normalizedPath.accepts r.path.toList) r = true := by
  unfold Cli.Sendable Cli.sendable sendableAt
  rw [NginxSym.HttpReqSet.mem_box]
  simp only [DFA.mem, FinCofin.mem, NatSet.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    EnumSet.mem_univ, NatSet.mem_univ, RequestCore.of, true_and, and_true, Nat.zero_le]

/-! ### Read at the product state of the request's path -/

section Read

variable (servers : List (List LocationBlock)) (paths : List (Bool × String)) (c : PathCert)

/-- Membership in the region of a header, read at the product state `i`, the other dimensions
    from `r`. -/
def headerRead (n : Nat) (h : NgHeader) (i : Nat) (r : HttpRequest) : Bool :=
  NgHeader.regionAt n h (slashBit servers paths c i) (pathBit servers paths c i) r

def changeRead (n : Nat) (ch : NgChange) (i : Nat) (r : HttpRequest) : Bool :=
  NgChange.regionAt n ch (slashBit servers paths c i) (pathBit servers paths c i) r

def sendableRead (i : Nat) (r : HttpRequest) : Bool := sendableAt (normBit servers paths c i) r

end Read

theorem headerRead_eq {servers : List (List LocationBlock)} {paths : List (Bool × String)} {c : PathCert}
    (hc : check (comps servers paths) c = true) (n : Nat) {h : NgHeader} (hp : ∀ p ∈ h.paths, p ∈ paths)
    (r : HttpRequest) :
    headerRead servers paths c n h (runFrom c 0 r.path.toList) r = h.regionIn n r :=
  NgHeader.regionAt_eq n h (slashBit_read hc r.path) (fun p hp' => pathBit_read hc (hp p hp') r)

/-- **The region of a change, read at the product state.** When the paths of the change are among
    the paths of the product, membership in the region of the change is the test read at the
    product state where the run of the request's path ends. -/
theorem changeRead_iff {servers : List (List LocationBlock)} {paths : List (Bool × String)} {c : PathCert}
    (hc : check (comps servers paths) c = true) (n : Nat) {ch : NgChange}
    (hp : ∀ p ∈ changePaths ch, p ∈ paths) (r : HttpRequest) :
    ReqMem (ch.region n) r ↔ changeRead servers paths c n ch (runFrom c 0 r.path.toList) r = true := by
  rw [NgChange.regionIn_eq]
  have hh : headerRead servers paths c n ch.header (runFrom c 0 r.path.toList) r = ch.header.regionIn n r :=
    headerRead_eq hc n (fun p hp' => hp p (List.mem_append_left _ hp')) r
  have he : ∀ e ∈ ch.excepts,
      headerRead servers paths c n e (runFrom c 0 r.path.toList) r = e.regionIn n r := by
    intro e hemem
    exact headerRead_eq hc n (fun p hp' => hp p (List.mem_append_right _
      (List.mem_flatMap.2 ⟨e, hemem, hp'⟩))) r
  unfold changeRead NgChange.regionAt
  show _ ↔ (headerRead servers paths c n ch.header _ r &&
    ch.excepts.all fun e => !headerRead servers paths c n e _ r) = true
  rw [hh, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun e hemem => by rw [he e hemem, h2 e hemem]; rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun e hemem => ?_⟩
    have := h2 e hemem
    rw [he e hemem] at this
    simpa using this

/-- **`Sendable`, read at the product state.** -/
theorem sendableRead_iff {servers : List (List LocationBlock)} {paths : List (Bool × String)} {c : PathCert}
    (hc : check (comps servers paths) c = true) (r : HttpRequest) :
    Cli.Sendable r ↔ sendableRead servers paths c (runFrom c 0 r.path.toList) r = true := by
  rw [sendable_iff]
  unfold sendableRead
  rw [normBit_read hc]

theorem changePaths_sub (cs : List NgChange) (is : List NgInvariant) {ch : NgChange} (hch : ch ∈ cs) :
    ∀ p ∈ changePaths ch, p ∈ intentPaths (.changes cs is) :=
  fun _ hp => List.mem_append_left _ (List.mem_flatMap.2 ⟨ch, hch, hp⟩)

/-! ### The outcome of a version, read at the product state (direct locations) -/

/-- No location asks the environment for a regular expression (`regex i`, an oracle). -/
def noOracle (servers : List (List LocationBlock)) : Bool :=
  servers.all (·.all fun l => match l.kind with
    | .regex _ => false
    | _ => true)

theorem find_congr_mem {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.find? f = l.find? g
  | [], _ => rfl
  | a :: t, h => by
    simp only [List.find?_cons, h a (List.mem_cons_self ..),
      find_congr_mem (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- Without oracle locations, the selection does not read the environment. -/
theorem selectFromAccs_rx {ls : List (LocationBlock × Bool)}
    (h : ∀ x ∈ ls, (match x.1.kind with | .regex _ => false | _ => true) = true) (rx rx' : Nat → Bool) :
    selectFromAccs ls rx = selectFromAccs ls rx' := by
  have hf : (ls.find? fun x => accRegex x.1 rx x.2) = (ls.find? fun x => accRegex x.1 rx' x.2) := by
    apply find_congr_mem
    intro x hx
    have := h x hx
    unfold accRegex
    split <;> simp_all
  unfold selectFromAccs
  rw [hf]

theorem readSlice_mem_fst (ds : List DFA) (c : PathCert) (i : Nat) :
    ∀ (locs : List LocationBlock) (j : Nat) (x : LocationBlock × Bool), x ∈ readSlice ds c i j locs → x.1 ∈ locs := by
  intro locs
  induction locs with
  | nil => intro _ _ hx; cases hx
  | cons l ls ih =>
    intro j x hx
    simp only [readSlice, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih (j + 1) x hx)

/-- The winner of the server `s` of the layout at the product state `i`. -/
def winnerAt (servers : List (List LocationBlock)) (paths : List (Bool × String)) (c : PathCert)
    (s i : Nat) : Option LocationBlock :=
  selectFromAccs (readSlice (comps servers paths) c i (offsetOf servers s) (servers.getD s [])) (fun _ => false)

theorem getD_mem_of_lt {α : Type} {l : List α} {s : Nat} (hs : s < l.length) (d : α) : l.getD s d ∈ l := by
  rw [← List.getElem_eq_getD (l := l) (i := s) (h := hs) (fallback := d)]
  exact List.getElem_mem hs

/-- **The winner of a server, read at the product state.** -/
theorem winnerAt_read {servers : List (List LocationBlock)} {paths : List (Bool × String)} {c : PathCert}
    (hc : check (comps servers paths) c = true) (hok : servers.all (·.all compOk) = true)
    (hno : noOracle servers = true) {s : Nat} (hs : s < servers.length) (path : String) (rx : Nat → Bool) :
    selectLocation (servers.getD s []) path rx = winnerAt servers paths c s (runFrom c 0 path.toList) := by
  rw [selectLocation_layout hc hok hs path rx]
  apply selectFromAccs_rx
  intro x hx
  have hmem := readSlice_mem_fst _ _ _ _ _ x hx
  have hall := List.all_eq_true.1 hno _ (getD_mem_of_lt hs [])
  exact List.all_eq_true.1 hall x.1 hmem

/-- The outcome of the version whose servers are those of the layout from `voff` on (`n` of them),
    read at the product state `i`: the winner of the request's server, handled, `404` without one,
    `unmodeled 0` outside the servers. -/
def outcomeAt (servers : List (List LocationBlock)) (paths : List (Bool × String)) (c : PathCert)
    (voff n i : Nat) (r : HttpRequest) : HttpOutcome :=
  if r.server < n then
    match winnerAt servers paths c (voff + r.server) i with
    | none => HttpOutcome.status 404
    | some loc => loc.handle r
  else HttpOutcome.unmodeled 0

/-- The servers of a version are a block of the layout. -/
def Block (servers V : List (List LocationBlock)) (voff : Nat) : Prop :=
  voff + V.length ≤ servers.length ∧ ∀ s < V.length, servers.getD (voff + s) [] = V.getD s []

theorem block_old (old new : List (List LocationBlock)) : Block (old ++ new) old 0 := by
  refine ⟨by simp, fun s hs => ?_⟩
  rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hs]

theorem block_new (old new : List (List LocationBlock)) : Block (old ++ new) new old.length := by
  refine ⟨by simp, fun s hs => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- **The outcome of a version, read at the product state.** For a version whose locations are all
    direct, a block of a checked layout without oracle locations and whose patterns compile, the
    outcome of `Http.evalServers` on every request without a null byte is read at the product
    state where the run of its path ends, from the other dimensions of the request. -/
theorem outcomeAt_read {servers V : List (List LocationBlock)} {paths : List (Bool × String)} {c : PathCert}
    {voff : Nat} (hc : check (comps servers paths) c = true) (hok : servers.all (·.all compOk) = true)
    (hno : noOracle servers = true) (hb : Block servers V voff)
    (hdirect : V.all (·.all LocationBlock.isDirect) = true) (r : HttpRequest)
    (hnull : hasNullByte r.path = false) :
    evalServers V r = outcomeAt servers paths c voff V.length (runFrom c 0 r.path.toList) r := by
  unfold evalServers outcomeAt
  rw [hnull]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hs : r.server < V.length
  · simp only [hs, ↓reduceIte]
    rw [List.getElem?_eq_getElem hs]
    have hge : V[r.server] = V.getD r.server [] :=
      List.getElem_eq_getD (l := V) (i := r.server) (h := hs) (fallback := [])
    have hd : (V.getD r.server []).all LocationBlock.isDirect = true :=
      List.all_eq_true.1 hdirect _ (getD_mem_of_lt hs [])
    simp only
    rw [hge, evalNginx_direct _ r hd]
    unfold evalDirect
    rw [← hb.2 r.server hs, winnerAt_read hc hok hno (by have := hb.1; omega) r.path r.regex]
    rfl
  · simp only [hs, ↓reduceIte]
    rw [List.getElem?_eq_none (by omega)]

end DiffProve.NginxRead
