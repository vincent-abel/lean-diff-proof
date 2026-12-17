/-
  DiffProve.FirewallSym
  ---------------------
  Verified symbolic firewall evaluator and differential checker built on `DiffProve.SymSet` and
  `DiffProve.Network`.

  Interface names are sets of strings with exact names and prefixes (`PrefixSet`), so `-i eth+` is in
  the stateless fragment; the opaque tests that read no version (`Match.opaque`, such as
  `-m policy`) are unknown Booleans of the packet (`StatelessPacket.opaques`, `LitSet`), and the
  theorems quantify over all their values.

  Contents:
    1. Stateless packet representation (`StatelessPacket`) and `PacketSet` (`SymSet`)
    2. Guard compilation (`compileMatch`, `compileCond`, `compileRule`) and correctness
    3. Symbolic chain execution (`symEvalRules`, `symEvalCalled`, `symEvalChain`, `symEvalRuleset`)
       for flat chains and user-defined chains (jumps, goto, return, continue), with partition
       correctness theorems relating directly to `DiffProve.Network.evalChain` and `evalRuleset`
    4. Executable equivalence and differential evolution checkers (`checkEquiv`, `checkSafety`,
       `checkEffectiveness`, `checkNonRegression`, `checkDiffEvolution`) with soundness and
       completeness theorems connecting to `DiffProve.Core.CertifiedEvolution`
-/

import DiffProve.SymSet
import DiffProve.Core
import DiffProve.Network

namespace DiffProve.FirewallSym

open DiffProve
open DiffProve.Network

/-! ## 1. Stateless packet space and symbolic packet sets -/

instance : Enumerable ConnState where
  elems := [.new, .established, .related, .invalid, .untracked]
  nodup := by decide
  complete := fun s => by cases s <;> decide

instance : Fresh (Option Nat) :=
  Fresh.ofInjective some (fun _ _ h => Option.some.inj h)

/-- The stateless header fields of an IPv4 packet, with bounds enforced by `Fin`, and the results of
    the opaque tests that read no version (`Match.opaque`). -/
structure StatelessPacket where
  srcIp     : Fin 4294967296
  dstIp     : Fin 4294967296
  srcPort   : Fin 65536
  dstPort   : Fin 65536
  proto     : Fin 256
  inIface   : BoundedPrefixSet.BoundedStr 15
  outIface  : BoundedPrefixSet.BoundedStr 15
  connState : ConnState
  tcpFlags  : Fin 64
  icmpType  : Fin 256
  icmpCode  : Fin 256
  srcMac    : Option Nat
  /-- `opaques i` is `oracle i 0`, the result of the uninterpreted test `i`. -/
  opaques   : Nat → Bool

/-- The header fields; the results of the opaque tests are a function. -/
instance : Repr StatelessPacket where
  reprPrec sp n := reprPrec (sp.srcIp, sp.dstIp, sp.srcPort, sp.dstPort, sp.proto, sp.inIface.1,
    sp.outIface.1, sp.connState, sp.tcpFlags, sp.icmpType, sp.icmpCode, sp.srcMac) n

namespace StatelessPacket

/-- Embed a stateless packet into `Network.Packet` with default kernel environment. -/
def toPacket (sp : StatelessPacket) : Packet where
  srcIp     := sp.srcIp.val
  dstIp     := sp.dstIp.val
  srcPort   := sp.srcPort.val
  dstPort   := sp.dstPort.val
  proto     := sp.proto.val
  inIface   := sp.inIface.1
  outIface  := sp.outIface.1
  connState := sp.connState
  tcpFlags  := sp.tcpFlags.val
  icmpType  := sp.icmpType.val
  icmpCode  := sp.icmpCode.val
  srcMac    := sp.srcMac
  oracle    := fun i version => if version = 0 then sp.opaques i else false

theorem toPacket_headerValid (sp : StatelessPacket) : sp.toPacket.headerValid :=
  ⟨sp.srcIp.isLt, sp.dstIp.isLt, sp.srcPort.isLt, sp.dstPort.isLt,
   sp.proto.isLt, sp.tcpFlags.isLt, sp.icmpType.isLt, sp.icmpCode.isLt,
   sp.inIface.2, sp.outIface.2⟩

theorem toPacket_attrValid (sp : StatelessPacket) : sp.toPacket.attrValid := by
  simp only [Packet.attrValid, toPacket]
  exact ⟨⟨by decide, by decide⟩, by decide, Iff.rfl, fun h => absurd rfl h, fun _ => rfl⟩

theorem toPacket_valid (sp : StatelessPacket) : sp.toPacket.valid :=
  ⟨sp.toPacket_headerValid, sp.toPacket_attrValid,
   fun _ _ => ⟨fun _ _ _ => Nat.le_refl 0, fun _ => Nat.le_refl 0⟩⟩

/-- Project a header-valid `Network.Packet` onto its stateless fields. -/
def ofPacket (p : Packet) (hp : p.headerValid) : StatelessPacket where
  srcIp     := ⟨p.srcIp, hp.1⟩
  dstIp     := ⟨p.dstIp, hp.2.1⟩
  srcPort   := ⟨p.srcPort, hp.2.2.1⟩
  dstPort   := ⟨p.dstPort, hp.2.2.2.1⟩
  proto     := ⟨p.proto, hp.2.2.2.2.1⟩
  inIface   := ⟨p.inIface, hp.2.2.2.2.2.2.2.2.1⟩
  outIface  := ⟨p.outIface, hp.2.2.2.2.2.2.2.2.2⟩
  connState := p.connState
  tcpFlags  := ⟨p.tcpFlags, hp.2.2.2.2.2.1⟩
  icmpType  := ⟨p.icmpType, hp.2.2.2.2.2.2.1⟩
  icmpCode  := ⟨p.icmpCode, hp.2.2.2.2.2.2.2.1⟩
  srcMac    := p.srcMac
  opaques   := fun i => p.oracle i 0

theorem ofPacket_toPacket (sp : StatelessPacket) (hp : sp.toPacket.headerValid) :
    ofPacket sp.toPacket hp = sp := by
  cases sp; rfl

end StatelessPacket

/-- Nested product type of all 13 stateless packet fields: the fields of the source side and the
    opaque tests, then the fields of the destination side and of the protocol. -/
abbrev PacketTuple : Type :=
  (BoundedPrefixSet.BoundedStr 15 × Fin 4294967296 × Fin 65536 × Option Nat × (Nat → Bool)) ×
  (BoundedPrefixSet.BoundedStr 15 × Fin 4294967296 × Fin 256 × Fin 65536 × ConnState × Fin 64 × Fin 256 × Fin 256)

instance : RecordTuple StatelessPacket PacketTuple where
  toTuple sp :=
    ((sp.inIface, sp.srcIp, sp.srcPort, sp.srcMac, sp.opaques),
     (sp.outIface, sp.dstIp, sp.proto, sp.dstPort, sp.connState, sp.tcpFlags, sp.icmpType,
      sp.icmpCode))
  ofTuple t :=
    { srcIp := t.1.2.1, dstIp := t.2.2.1, srcPort := t.1.2.2.1, dstPort := t.2.2.2.2.1,
      proto := t.2.2.2.1, inIface := t.1.1, outIface := t.2.1, connState := t.2.2.2.2.2.1,
      tcpFlags := t.2.2.2.2.2.2.1, icmpType := t.2.2.2.2.2.2.2.1,
      icmpCode := t.2.2.2.2.2.2.2.2, srcMac := t.1.2.2.2.1, opaques := t.1.2.2.2.2 }
  toTuple_ofTuple _ := rfl

/-- Nested `CubeSet` over the source side: input interface, source address, source port, source
    MAC address, and the opaque tests. -/
abbrev SrcCube : Type :=
  CubeSet (BoundedPrefixSet 15)
  (CubeSet (BoundedSet 4294967296)
  (CubeSet (BoundedSet 65536)
  (CubeSet (FinCofin (Option Nat))
  LitSet)))

/-- Nested `CubeSet` over the destination side and the protocol fields. -/
abbrev DstCube : Type :=
  CubeSet (BoundedPrefixSet 15)
  (CubeSet (BoundedSet 4294967296)
  (CubeSet (BoundedSet 256)
  (CubeSet (BoundedSet 65536)
  (CubeSet (EnumSet ConnState)
  (CubeSet (EnumSet (Fin 64))
  (CubeSet (BoundedSet 256)
  (BoundedSet 256)))))))

/-- `CubeSet` over the 12 stateless packet fields, as a product of the source side and of the
    destination side. A chain that tests one side under a condition on the other is then a short
    list of products, in place of one cube for each pair. -/
abbrev PacketCube : Type := CubeSet SrcCube DstCube

/-- Symbolic set of stateless IPv4 packets. -/
abbrev PacketSet : Type := RecordSet PacketCube StatelessPacket

namespace PacketSet

/-- A single-cube packet set with per-field constraints (defaulting to unconstrained). -/
def box
    (srcIp     : BoundedSet 4294967296 := BoundedSet.univ)
    (dstIp     : BoundedSet 4294967296 := BoundedSet.univ)
    (srcPort   : BoundedSet 65536      := BoundedSet.univ)
    (dstPort   : BoundedSet 65536      := BoundedSet.univ)
    (proto     : BoundedSet 256        := BoundedSet.univ)
    (inIface   : BoundedPrefixSet 15   := BoundedPrefixSet.const true)
    (outIface  : BoundedPrefixSet 15   := BoundedPrefixSet.const true)
    (connState : EnumSet ConnState     := EnumSet.univ)
    (tcpFlags  : EnumSet (Fin 64)      := EnumSet.univ)
    (icmpType  : BoundedSet 256        := BoundedSet.univ)
    (icmpCode  : BoundedSet 256        := BoundedSet.univ)
    (srcMac    : FinCofin (Option Nat) := FinCofin.univ)
    (opaques   : LitSet                := LitSet.univ) : PacketSet :=
  ⟨CubeSet.cube
    (CubeSet.cube inIface (CubeSet.cube srcIp (CubeSet.cube srcPort (CubeSet.cube srcMac opaques))))
    (CubeSet.cube outIface (CubeSet.cube dstIp (CubeSet.cube proto (CubeSet.cube dstPort
      (CubeSet.cube connState (CubeSet.cube tcpFlags (CubeSet.cube icmpType icmpCode)))))))⟩

theorem mem_box
    (srcIp     : BoundedSet 4294967296)
    (dstIp     : BoundedSet 4294967296)
    (srcPort   : BoundedSet 65536)
    (dstPort   : BoundedSet 65536)
    (proto     : BoundedSet 256)
    (inIface   : BoundedPrefixSet 15)
    (outIface  : BoundedPrefixSet 15)
    (connState : EnumSet ConnState)
    (tcpFlags  : EnumSet (Fin 64))
    (icmpType  : BoundedSet 256)
    (icmpCode  : BoundedSet 256)
    (srcMac    : FinCofin (Option Nat))
    (opaques   : LitSet)
    (sp : StatelessPacket) :
    SymSet.mem (box srcIp dstIp srcPort dstPort proto inIface outIface connState tcpFlags
      icmpType icmpCode srcMac opaques) sp ↔
      srcIp.mem sp.srcIp ∧ dstIp.mem sp.dstIp ∧ srcPort.mem sp.srcPort ∧ dstPort.mem sp.dstPort ∧
      proto.mem sp.proto ∧ inIface.mem sp.inIface ∧ outIface.mem sp.outIface ∧
      connState.mem sp.connState ∧ tcpFlags.mem sp.tcpFlags ∧ icmpType.mem sp.icmpType ∧
      icmpCode.mem sp.icmpCode ∧ srcMac.mem sp.srcMac ∧ opaques.mem sp.opaques := by
  have hc : ∀ {σ τ : Type} {α β : Type} [SymSet σ α] [SymSet τ β] (s : σ) (t : τ) (p : α × β),
      SymSet.mem (CubeSet.cube s t) p ↔ SymSet.mem s p.1 ∧ SymSet.mem t p.2 :=
    fun s t p => CubeSet.mem_cube s t p
  show SymSet.mem (σ := PacketCube) (CubeSet.cube _ _) (RecordTuple.toTuple sp) ↔ _
  simp only [RecordTuple.toTuple, hc]
  constructor
  · rintro ⟨⟨h6, h1, h3, h12, h13⟩, h7, h2, h5, h4, h8, h9, h10, h11⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨⟨h6, h1, h3, h12, h13⟩, h7, h2, h5, h4, h8, h9, h10, h11⟩

end PacketSet

/-! ## 2. Stateless fragment and guard compilation -/

/-- Whether a `Match` depends only on the stateless header fields modeled by `PacketSet`, or is an
    uninterpreted test that reads no version. -/
def isStatelessMatch : Match → Bool
  | .srcRange _       => true
  | .dstRange _       => true
  | .srcPorts _       => true
  | .dstPorts _       => true
  | .eitherPorts _    => true
  | .proto _          => true
  | .inIface _ _      => true
  | .outIface _ _     => true
  | .states _         => true
  | .tcpFlags _ _     => true
  | .icmp _ _         => true
  | .hasSrcMac        => true
  | .srcMac _         => true
  | .opaque _         => true
  | _                 => false

def isStatelessCond (c : Cond) : Bool := isStatelessMatch c.test

/-- Whether a `Target` performs no state update. -/
def isStatelessTarget : Target → Bool
  | .update _ => false
  | _         => true

def isStatelessRule (r : Rule) : Bool :=
  r.conds.all isStatelessCond && isStatelessTarget r.target

def isStatelessRules (rs : List Rule) : Bool :=
  rs.all isStatelessRule

def isStatelessChains (cs : Chains) : Bool :=
  cs.all fun c => isStatelessRules c.2

/-- The interface names (length ≤ 15) that `ifaceMatches name wild` accepts. -/
def ifaceSet (name : List Char) (wild : Bool) : BoundedPrefixSet 15 :=
  if wild then BoundedPrefixSet.ofPrefix name else BoundedPrefixSet.exact name

theorem mem_ifaceSet (name : List Char) (wild : Bool) (iface : BoundedPrefixSet.BoundedStr 15) :
    SymSet.mem (ifaceSet name wild) iface ↔ ifaceMatches name wild iface.1 = true := by
  show (ifaceSet name wild).mem iface ↔ _
  cases wild
  · simp [ifaceSet, ifaceMatches, BoundedPrefixSet.mem_exact]
  · simp [ifaceSet, ifaceMatches, BoundedPrefixSet.mem_ofPrefix]

/-- Compile a stateless `Match` into its exact `PacketSet`. -/
def compileMatch : Match → PacketSet
  | .srcRange r => PacketSet.box (srcIp := BoundedSet.range r.lo r.hi)
  | .dstRange r => PacketSet.box (dstIp := BoundedSet.range r.lo r.hi)
  | .srcPorts rs => PacketSet.box (srcPort := BoundedSet.ofRanges (rs.map fun r => (r.lo, r.hi)))
  | .dstPorts rs => PacketSet.box (dstPort := BoundedSet.ofRanges (rs.map fun r => (r.lo, r.hi)))
  | .eitherPorts rs =>
    let ps := BoundedSet.ofRanges (rs.map fun r => (r.lo, r.hi))
    SymSet.union (PacketSet.box (srcPort := ps)) (PacketSet.box (dstPort := ps))
  | .proto n => PacketSet.box (proto := BoundedSet.range n n)
  | .inIface name wild => PacketSet.box (inIface := ifaceSet name wild)
  | .outIface name wild => PacketSet.box (outIface := ifaceSet name wild)
  | .states ss => PacketSet.box (connState := EnumSet.ofList ss)
  | .tcpFlags mask comp =>
    PacketSet.box (tcpFlags := EnumSet.ofPred fun f => decide (f.val &&& mask = comp))
  | .icmp t code =>
    PacketSet.box
      (icmpType := BoundedSet.range t t)
      (icmpCode := match code with | none => BoundedSet.univ | some c => BoundedSet.range c c)
  | .hasSrcMac => PacketSet.box (srcMac := FinCofin.cofin [none])
  | .srcMac a => PacketSet.box (srcMac := FinCofin.singleton (some a))
  | .opaque i => PacketSet.box (opaques := LitSet.holds i)
  | _ => SymSet.empty

/-- Compile a possibly negated `Cond` into its `PacketSet`. -/
def compileCond (c : Cond) : PacketSet :=
  if c.negated then SymSet.compl (compileMatch c.test) else compileMatch c.test

/-- Compile the guard (conjunction of all conditions) of a `Rule` into a `PacketSet`. -/
def compileRule (r : Rule) : PacketSet :=
  r.conds.foldl (fun acc c => SymSet.inter acc (compileCond c)) SymSet.univ

theorem mem_compileMatch (m : Match) (hm : isStatelessMatch m = true)
    (p : Packet) (hp : p.headerValid) (s : State) :
    SymSet.mem (compileMatch m) (StatelessPacket.ofPacket p hp) ↔ m.holds p s = true := by
  cases m with
  | srcRange r =>
    simp [compileMatch, PacketSet.mem_box, BoundedSet.mem_range, BoundedSet.mem_univ,
          FinCofin.mem_univ, BoundedPrefixSet.mem_univ', LitSet.mem_univ, EnumSet.mem_univ, Match.holds, Network.Interval.contains,
          StatelessPacket.ofPacket]
  | dstRange r =>
    simp [compileMatch, PacketSet.mem_box, BoundedSet.mem_range, BoundedSet.mem_univ,
          FinCofin.mem_univ, BoundedPrefixSet.mem_univ', LitSet.mem_univ, EnumSet.mem_univ, Match.holds, Network.Interval.contains,
          StatelessPacket.ofPacket]
  | srcPorts rs =>
    simp only [compileMatch, PacketSet.mem_box, BoundedSet.mem_ofRanges, BoundedSet.mem_univ,
               FinCofin.mem_univ, BoundedPrefixSet.mem_univ', LitSet.mem_univ, EnumSet.mem_univ, true_and, and_true, Match.holds,
               List.any_eq_true, Network.Interval.contains, decide_eq_true_eq,
               StatelessPacket.ofPacket, List.mem_map, Prod.exists]
    exact ⟨fun ⟨_, _, ⟨r, hr, h⟩, hle⟩ => by cases h; exact ⟨r, hr, hle⟩,
           fun ⟨r, hr, hle⟩ => ⟨r.lo, r.hi, ⟨r, hr, rfl⟩, hle⟩⟩
  | dstPorts rs =>
    simp only [compileMatch, PacketSet.mem_box, BoundedSet.mem_ofRanges, BoundedSet.mem_univ,
               FinCofin.mem_univ, BoundedPrefixSet.mem_univ', LitSet.mem_univ, EnumSet.mem_univ, true_and, and_true, Match.holds,
               List.any_eq_true, Network.Interval.contains, decide_eq_true_eq,
               StatelessPacket.ofPacket, List.mem_map, Prod.exists]
    exact ⟨fun ⟨_, _, ⟨r, hr, h⟩, hle⟩ => by cases h; exact ⟨r, hr, hle⟩,
           fun ⟨r, hr, hle⟩ => ⟨r.lo, r.hi, ⟨r, hr, rfl⟩, hle⟩⟩
  | eitherPorts rs =>
    simp only [compileMatch, SymSet.mem_union, PacketSet.mem_box, BoundedSet.mem_ofRanges,
               BoundedSet.mem_univ, FinCofin.mem_univ, BoundedPrefixSet.mem_univ', LitSet.mem_univ, EnumSet.mem_univ, true_and, and_true,
               Match.holds, List.any_eq_true, Bool.or_eq_true, Network.Interval.contains,
               decide_eq_true_eq, StatelessPacket.ofPacket, List.mem_map, Prod.exists]
    constructor
    · rintro (⟨_, _, ⟨r, hr, h⟩, hle⟩ | ⟨_, _, ⟨r, hr, h⟩, hle⟩)
      · cases h; exact ⟨r, hr, Or.inl hle⟩
      · cases h; exact ⟨r, hr, Or.inr hle⟩
    · rintro ⟨r, hr, h | h⟩
      · exact Or.inl ⟨r.lo, r.hi, ⟨r, hr, rfl⟩, h⟩
      · exact Or.inr ⟨r.lo, r.hi, ⟨r, hr, rfl⟩, h⟩
  | proto n =>
    simp only [compileMatch, PacketSet.mem_box, BoundedSet.mem_range, BoundedSet.mem_univ,
               FinCofin.mem_univ, BoundedPrefixSet.mem_univ', LitSet.mem_univ, EnumSet.mem_univ, true_and, and_true, Match.holds,
               decide_eq_true_eq, StatelessPacket.ofPacket]
    omega
  | inIface name wild =>
    simp only [compileMatch, PacketSet.mem_box, BoundedSet.mem_univ, FinCofin.mem_univ, BoundedPrefixSet.mem_univ', LitSet.mem_univ,
      EnumSet.mem_univ, true_and, and_true, Match.holds,
      StatelessPacket.ofPacket]
    exact mem_ifaceSet name wild ⟨p.inIface, hp.2.2.2.2.2.2.2.2.1⟩
  | outIface name wild =>
    simp only [compileMatch, PacketSet.mem_box, BoundedSet.mem_univ, FinCofin.mem_univ, BoundedPrefixSet.mem_univ', LitSet.mem_univ,
      EnumSet.mem_univ, true_and, and_true, Match.holds,
      StatelessPacket.ofPacket]
    exact mem_ifaceSet name wild ⟨p.outIface, hp.2.2.2.2.2.2.2.2.2⟩
  | «opaque» i =>
    simp only [compileMatch, PacketSet.mem_box, BoundedSet.mem_univ, FinCofin.mem_univ, BoundedPrefixSet.mem_univ', LitSet.mem_univ,
      EnumSet.mem_univ, true_and, Match.holds, StatelessPacket.ofPacket]
    exact LitSet.mem_holds i _
  | states ss =>
    simp only [compileMatch, PacketSet.mem_box, BoundedSet.mem_univ, FinCofin.mem_univ, BoundedPrefixSet.mem_univ', LitSet.mem_univ,
               EnumSet.mem_univ, EnumSet.mem_ofList, true_and, and_true, Match.holds,
               List.any_eq_true, decide_eq_true_eq, StatelessPacket.ofPacket]
    constructor
    · intro h; exact ⟨p.connState, h, rfl⟩
    · rintro ⟨s', hs', hEq⟩; rw [hEq]; exact hs'
  | tcpFlags mask comp =>
    simp [compileMatch, PacketSet.mem_box, BoundedSet.mem_univ, FinCofin.mem_univ, BoundedPrefixSet.mem_univ', LitSet.mem_univ,
          EnumSet.mem_univ, EnumSet.mem_ofPred, Match.holds, StatelessPacket.ofPacket]
  | icmp t code =>
    cases code with
    | none =>
      simp only [compileMatch, PacketSet.mem_box, BoundedSet.mem_range, BoundedSet.mem_univ,
                 FinCofin.mem_univ, BoundedPrefixSet.mem_univ', LitSet.mem_univ, EnumSet.mem_univ, true_and, and_true, Match.holds,
                 Option.all_none, Bool.and_true, decide_eq_true_eq, StatelessPacket.ofPacket]
      omega
    | some c =>
      simp only [compileMatch, PacketSet.mem_box, BoundedSet.mem_range, BoundedSet.mem_univ,
                 FinCofin.mem_univ, BoundedPrefixSet.mem_univ', LitSet.mem_univ, EnumSet.mem_univ, true_and, and_true, Match.holds,
                 Option.all_some, Bool.and_eq_true, decide_eq_true_eq, StatelessPacket.ofPacket]
      omega
  | hasSrcMac =>
    simp only [compileMatch, PacketSet.mem_box, BoundedSet.mem_univ, FinCofin.mem_univ, BoundedPrefixSet.mem_univ', LitSet.mem_univ,
               EnumSet.mem_univ, true_and, Match.holds, StatelessPacket.ofPacket]
    cases p.srcMac <;> simp [FinCofin.mem]
  | srcMac a =>
    simp [compileMatch, PacketSet.mem_box, BoundedSet.mem_univ, FinCofin.mem_univ, BoundedPrefixSet.mem_univ', LitSet.mem_univ,
          FinCofin.mem_singleton, EnumSet.mem_univ, Match.holds, StatelessPacket.ofPacket]
  | _ =>
    simp [isStatelessMatch] at hm

theorem cond_after_stateless (c : Cond) (hc : isStatelessCond c = true) (p : Packet) (s : State) :
    c.after p s = s := by
  rcases c with ⟨neg, test⟩
  cases test <;> simp [isStatelessCond, isStatelessMatch] at hc <;> rfl

theorem mem_compileCond (c : Cond) (hc : isStatelessCond c = true)
    (p : Packet) (hp : p.headerValid) (s : State) :
    SymSet.mem (compileCond c) (StatelessPacket.ofPacket p hp) ↔ c.holds p s = true := by
  unfold compileCond Cond.holds
  have hm := mem_compileMatch c.test hc p hp s
  cases c.negated
  · simpa using hm
  · simp [SymSet.mem_compl, hm]

theorem condsAfter_stateless (cs : List Cond) (hcs : cs.all isStatelessCond = true)
    (p : Packet) (s : State) : condsAfter p cs s = s := by
  induction cs generalizing s with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hcs
    unfold condsAfter
    rw [cond_after_stateless c hcs.1 p s]
    split
    · exact ih hcs.2 s
    · rfl

theorem rule_after_stateless (r : Rule) (hr : isStatelessRule r = true) (p : Packet) (s : State) :
    r.after p s = s := by
  simp only [isStatelessRule, Bool.and_eq_true] at hr
  exact condsAfter_stateless r.conds hr.1 p s

theorem mem_foldl_inter (cs : List Cond) (hcs : cs.all isStatelessCond = true)
    (acc : PacketSet) (p : Packet) (hp : p.headerValid) (s : State) :
    SymSet.mem (cs.foldl (fun a c => SymSet.inter a (compileCond c)) acc)
      (StatelessPacket.ofPacket p hp) ↔
      SymSet.mem acc (StatelessPacket.ofPacket p hp) ∧ condsHold p cs s = true := by
  induction cs generalizing acc s with
  | nil => simp [condsHold]
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hcs
    simp only [List.foldl_cons, condsHold, Bool.and_eq_true]
    rw [ih hcs.2 (SymSet.inter acc (compileCond c)) s, SymSet.mem_inter,
        mem_compileCond c hcs.1 p hp s, cond_after_stateless c hcs.1 p s, and_assoc]

theorem mem_compileRule (r : Rule) (hr : isStatelessRule r = true)
    (p : Packet) (hp : p.headerValid) (s : State) :
    SymSet.mem (compileRule r) (StatelessPacket.ofPacket p hp) ↔ r.matches p s = true := by
  simp only [isStatelessRule, Bool.and_eq_true] at hr
  unfold compileRule Rule.matches
  rw [mem_foldl_inter r.conds hr.1 SymSet.univ p hp s]
  simp [SymSet.mem_univ]

/-! ## 3. Symbolic chain execution (flat and user-defined chains) -/

/-- A partition of the packet space into `(PacketSet, Action)` pieces. -/
abbrev Partition : Type := List (PacketSet × Action)

/-- Intermediate result of symbolically evaluating a chain on a domain:
    `decided` are disjoint pieces with verdicts; `fallthrough` is the subset returning `none`. -/
structure SymResult where
  decided     : Partition
  fallthrough : PacketSet
  deriving Repr

/-- Symbolically execute a list of rules on `domain`, using `call` for jumps and gotos. -/
def symEvalRules (call : ChainName → PacketSet → SymResult)
    (rules : List Rule) (domain : PacketSet) : SymResult :=
  if SymSet.isEmpty domain then
    { decided := [], fallthrough := SymSet.empty }
  else
    match rules with
    | [] => { decided := [], fallthrough := domain }
    | r :: rest =>
      match r.target with
      | .accept =>
        let g := compileRule r
        let res := symEvalRules call rest (SymSet.diff domain g)
        { decided := SymSet.piece (SymSet.inter domain g) .accept ++ res.decided
          fallthrough := res.fallthrough }
      | .drop =>
        let g := compileRule r
        let res := symEvalRules call rest (SymSet.diff domain g)
        { decided := SymSet.piece (SymSet.inter domain g) .drop ++ res.decided
          fallthrough := res.fallthrough }
      | .reject =>
        let g := compileRule r
        let res := symEvalRules call rest (SymSet.diff domain g)
        { decided := SymSet.piece (SymSet.inter domain g) .reject ++ res.decided
          fallthrough := res.fallthrough }
      | .continue | .update _ =>
        symEvalRules call rest domain
      | .return =>
        let g := compileRule r
        let matched := SymSet.inter domain g
        let res := symEvalRules call rest (SymSet.diff domain g)
        { decided := res.decided
          fallthrough := SymSet.union matched res.fallthrough }
      | .jump name =>
        let g := compileRule r
        let matched := SymSet.inter domain g
        let unmatched := SymSet.diff domain g
        let sub := call name matched
        let res := symEvalRules call rest (SymSet.union sub.fallthrough unmatched)
        { decided := sub.decided ++ res.decided
          fallthrough := res.fallthrough }
      | .goto name =>
        let g := compileRule r
        let matched := SymSet.inter domain g
        let unmatched := SymSet.diff domain g
        let sub := call name matched
        let res := symEvalRules call rest unmatched
        { decided := sub.decided ++ res.decided
          fallthrough := SymSet.union sub.fallthrough res.fallthrough }

/-- Symbolically execute a named chain with nesting fuel `depth`. -/
def symEvalCalled (chains : Chains) : Nat → ChainName → PacketSet → SymResult
  | 0, _, domain =>
    if SymSet.isEmpty domain then { decided := [], fallthrough := SymSet.empty }
    else { decided := [], fallthrough := domain }
  | depth + 1, name, domain =>
    if SymSet.isEmpty domain then { decided := [], fallthrough := SymSet.empty }
    else symEvalRules (symEvalCalled chains depth) (chains.rules name) domain

/-- Symbolically execute a built-in chain with its policy, returning a partition of `domain`. -/
def symEvalChain (rules : List Rule) (policy : Action) (chains : Chains := [])
    (depth : Nat := 0) (domain : PacketSet := SymSet.univ) : Partition :=
  let res := symEvalRules (symEvalCalled chains depth) rules domain
  res.decided ++ SymSet.piece res.fallthrough policy

/-- Symbolically execute the `main` chain of a ruleset with policy and call-depth fuel. -/
def symEvalRuleset (chains : Chains) (depth : Nat) (main : ChainName) (policy : Action)
    (domain : PacketSet := SymSet.univ) : Partition :=
  symEvalChain (chains.rules main) policy chains depth domain

/-! ### Correctness of symbolic chain execution -/

/-- Exact invariant relating a `SymResult` on `domain` to a concrete evaluator `eval`. -/
structure SymResult.Correct (domain : PacketSet) (res : SymResult)
    (eval : Packet → State → Result) : Prop where
  nonempty : ∀ piece ∈ res.decided, SymSet.isEmpty piece.1 = false
  disjoint : res.decided.Pairwise fun a b => SymSet.Disjoint a.1 b.1
  disjoint_fall : ∀ piece ∈ res.decided, SymSet.Disjoint piece.1 res.fallthrough
  sub_decided : ∀ piece ∈ res.decided, ∀ sp, SymSet.mem piece.1 sp → SymSet.mem domain sp
  sub_fall : ∀ sp, SymSet.mem res.fallthrough sp → SymSet.mem domain sp
  sound_decided : ∀ piece ∈ res.decided, ∀ (p : Packet) (hp : p.headerValid) (s : State),
    SymSet.mem piece.1 (StatelessPacket.ofPacket p hp) → eval p s = (some piece.2, s)
  sound_fall : ∀ (p : Packet) (hp : p.headerValid) (s : State),
    SymSet.mem res.fallthrough (StatelessPacket.ofPacket p hp) → eval p s = (none, s)
  cover : ∀ sp, SymSet.mem domain sp →
    (∃ piece ∈ res.decided, SymSet.mem piece.1 sp) ∨ SymSet.mem res.fallthrough sp

private theorem SymResult.correct_empty {domain : PacketSet} (hempty : SymSet.isEmpty domain = true)
    (eval : Packet → State → Result) :
    SymResult.Correct domain { decided := [], fallthrough := SymSet.empty } eval where
  nonempty := fun _ h => nomatch h
  disjoint := List.Pairwise.nil
  disjoint_fall := fun _ h => nomatch h
  sub_decided := fun _ h => nomatch h
  sub_fall := fun _ h => (SymSet.mem_empty _ h).elim
  sound_decided := fun _ h => nomatch h
  sound_fall := fun _ _ _ h => (SymSet.mem_empty _ h).elim
  cover := fun sp hsp => ((SymSet.isEmpty_iff domain).1 hempty sp hsp).elim

private theorem symEvalRules_verdict_step
    {call : ChainName → PacketSet → SymResult}
    {ccall : Packet → ChainName → State → Result}
    {r : Rule} {rest : List Rule} {domain : PacketSet} {a : Action}
    (hr : isStatelessRule r = true)
    (ht : r.target = match a with | .accept => .accept | .drop => .drop | .reject => .reject)
    (hres : SymResult.Correct (SymSet.diff domain (compileRule r))
      (symEvalRules call rest (SymSet.diff domain (compileRule r)))
      (fun p s => evalTail (ccall p) rest (fun t => (none, t)) p s)) :
    SymResult.Correct domain
      { decided := SymSet.piece (SymSet.inter domain (compileRule r)) a ++
          (symEvalRules call rest (SymSet.diff domain (compileRule r))).decided
        fallthrough := (symEvalRules call rest (SymSet.diff domain (compileRule r))).fallthrough }
      (fun p s => evalTail (ccall p) (r :: rest) (fun t => (none, t)) p s) := by
  let g := compileRule r
  let matched := SymSet.inter domain g
  let unmatched := SymSet.diff domain g
  let res := symEvalRules call rest unmatched
  have hVerdict : ∀ p (hp : p.headerValid) s, SymSet.mem g (StatelessPacket.ofPacket p hp) →
      evalTail (ccall p) (r :: rest) (fun t => (none, t)) p s = (some a, s) := by
    intro p hp s hg
    have hm : r.matches p s = true := (mem_compileRule r hr p hp s).1 hg
    have ha : r.after p s = s := rule_after_stateless r hr p s
    unfold evalTail
    rw [hm, ha]
    cases a <;> simp [ht]
  have hSkip : ∀ p (hp : p.headerValid) s, ¬ SymSet.mem g (StatelessPacket.ofPacket p hp) →
      evalTail (ccall p) (r :: rest) (fun t => (none, t)) p s =
        evalTail (ccall p) rest (fun t => (none, t)) p s := by
    intro p hp s hng
    have hm : r.matches p s = false := by
      cases h : r.matches p s with
      | false => rfl
      | true => exact absurd ((mem_compileRule r hr p hp s).2 h) hng
    have ha : r.after p s = s := rule_after_stateless r hr p s
    simp [evalTail, hm, ha]
  refine
    { nonempty := ?_
      disjoint := ?_
      disjoint_fall := ?_
      sub_decided := ?_
      sub_fall := ?_
      sound_decided := ?_
      sound_fall := ?_
      cover := ?_ }
  · intro piece hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨rfl, hne⟩ := SymSet.mem_piece.1 hp
      exact hne
    · exact hres.nonempty piece hp
  · refine List.pairwise_append.2 ⟨SymSet.pairwise_piece matched a, hres.disjoint, ?_⟩
    intro p1 hp1 p2 hp2 sp ⟨h1, h2⟩
    obtain ⟨rfl, _⟩ := SymSet.mem_piece.1 hp1
    have h1' := (SymSet.mem_inter domain g sp).1 h1
    have h2' := (SymSet.mem_diff domain g sp).1 (hres.sub_decided p2 hp2 sp h2)
    exact h2'.2 h1'.2
  · intro piece hp sp ⟨h1, h2⟩
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨rfl, _⟩ := SymSet.mem_piece.1 hp
      have h1' := (SymSet.mem_inter domain g sp).1 h1
      have h2' := (SymSet.mem_diff domain g sp).1 (hres.sub_fall sp h2)
      exact h2'.2 h1'.2
    · exact hres.disjoint_fall piece hp sp ⟨h1, h2⟩
  · intro piece hp sp hsp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨rfl, _⟩ := SymSet.mem_piece.1 hp
      exact ((SymSet.mem_inter domain g sp).1 hsp).1
    · exact ((SymSet.mem_diff domain g sp).1 (hres.sub_decided piece hp sp hsp)).1
  · intro sp hsp
    exact ((SymSet.mem_diff domain g sp).1 (hres.sub_fall sp hsp)).1
  · intro piece hp p hpv s hsp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨rfl, _⟩ := SymSet.mem_piece.1 hp
      exact hVerdict p hpv s ((SymSet.mem_inter domain g _).1 hsp).2
    · have hu := (SymSet.mem_diff domain g _).1 (hres.sub_decided piece hp _ hsp)
      rw [hSkip p hpv s hu.2]
      exact hres.sound_decided piece hp p hpv s hsp
  · intro p hpv s hsp
    have hu := (SymSet.mem_diff domain g _).1 (hres.sub_fall _ hsp)
    rw [hSkip p hpv s hu.2]
    exact hres.sound_fall p hpv s hsp
  · intro sp hsp
    by_cases hg : SymSet.mem g sp
    · have hm : SymSet.mem matched sp := (SymSet.mem_inter domain g sp).2 ⟨hsp, hg⟩
      refine Or.inl ⟨(matched, a), List.mem_append.2 (Or.inl ?_), hm⟩
      exact SymSet.mem_piece.2 ⟨rfl, (SymSet.isEmpty_false_iff matched).2 ⟨sp, hm⟩⟩
    · have hu : SymSet.mem unmatched sp := (SymSet.mem_diff domain g sp).2 ⟨hsp, hg⟩
      rcases hres.cover sp hu with ⟨piece, hp, hmem⟩ | hfall
      · exact Or.inl ⟨piece, List.mem_append.2 (Or.inr hp), hmem⟩
      · exact Or.inr hfall

theorem symEvalRules_correct
    (call : ChainName → PacketSet → SymResult)
    (ccall : Packet → ChainName → State → Result)
    (hcall : ∀ name dom, SymResult.Correct dom (call name dom) (fun p s => ccall p name s))
    (rules : List Rule) (hrules : isStatelessRules rules = true) (domain : PacketSet) :
    SymResult.Correct domain (symEvalRules call rules domain)
      (fun p s => evalTail (ccall p) rules (fun t => (none, t)) p s) := by
  induction rules generalizing domain with
  | nil =>
    unfold symEvalRules
    split
    · next hempty => exact SymResult.correct_empty hempty _
    · exact
        { nonempty := fun _ h => nomatch h
          disjoint := List.Pairwise.nil
          disjoint_fall := fun _ h => nomatch h
          sub_decided := fun _ h => nomatch h
          sub_fall := fun _ h => h
          sound_decided := fun _ h => nomatch h
          sound_fall := fun _ _ _ _ => rfl
          cover := fun _ h => Or.inr h }
  | cons r rest ih =>
    simp only [isStatelessRules, List.all_cons, Bool.and_eq_true] at hrules
    obtain ⟨hr, hrest⟩ := hrules
    unfold symEvalRules
    split
    · next hempty => exact SymResult.correct_empty hempty _
    · dsimp only
      let g := compileRule r
      cases ht : r.target with
      | accept =>
        exact symEvalRules_verdict_step (a := .accept) hr ht (ih hrest _)
      | drop =>
        exact symEvalRules_verdict_step (a := .drop) hr ht (ih hrest _)
      | reject =>
        exact symEvalRules_verdict_step (a := .reject) hr ht (ih hrest _)
      | update u =>
        simp [isStatelessRule, isStatelessTarget, ht] at hr
      | «continue» =>
        have hres := ih hrest domain
        have hEq : ∀ p s, evalTail (ccall p) (r :: rest) (fun t => (none, t)) p s =
            evalTail (ccall p) rest (fun t => (none, t)) p s := by
          intro p s
          simp only [evalTail, ht, rule_after_stateless r hr p s]
          cases r.matches p s <;> simp
        exact
          { nonempty := hres.nonempty
            disjoint := hres.disjoint
            disjoint_fall := hres.disjoint_fall
            sub_decided := hres.sub_decided
            sub_fall := hres.sub_fall
            sound_decided := fun piece hp p hpv s hsp => by
              rw [hEq]; exact hres.sound_decided piece hp p hpv s hsp
            sound_fall := fun p hpv s hsp => by
              rw [hEq]; exact hres.sound_fall p hpv s hsp
            cover := hres.cover }
      | «return» =>
        let matched := SymSet.inter domain g
        let unmatched := SymSet.diff domain g
        have hres := ih hrest unmatched
        refine
          { nonempty := hres.nonempty
            disjoint := hres.disjoint
            disjoint_fall := ?_
            sub_decided := fun piece hp sp hsp =>
              ((SymSet.mem_diff domain g sp).1 (hres.sub_decided piece hp sp hsp)).1
            sub_fall := ?_
            sound_decided := ?_
            sound_fall := ?_
            cover := ?_ }
        · intro piece hp sp ⟨h1, h2⟩
          rcases (SymSet.mem_union matched _ sp).1 h2 with hm | hf
          · exact ((SymSet.mem_diff domain g sp).1 (hres.sub_decided piece hp sp h1)).2
              ((SymSet.mem_inter domain g sp).1 hm).2
          · exact hres.disjoint_fall piece hp sp ⟨h1, hf⟩
        · intro sp hsp
          rcases (SymSet.mem_union matched _ sp).1 hsp with hm | hf
          · exact ((SymSet.mem_inter domain g sp).1 hm).1
          · exact ((SymSet.mem_diff domain g sp).1 (hres.sub_fall sp hf)).1
        · intro piece hp p hpv s hsp
          have hng := ((SymSet.mem_diff domain g _).1 (hres.sub_decided piece hp _ hsp)).2
          have hmf : r.matches p s = false := by
            cases h : r.matches p s with
            | false => rfl
            | true => exact absurd ((mem_compileRule r hr p hpv s).2 h) hng
          simp only [evalTail, hmf, Bool.false_eq_true, ↓reduceIte, rule_after_stateless r hr p s]
          exact hres.sound_decided piece hp p hpv s hsp
        · intro p hpv s hsp
          rcases (SymSet.mem_union matched _ _).1 hsp with hm | hf
          · have hmt : r.matches p s = true :=
              (mem_compileRule r hr p hpv s).1 ((SymSet.mem_inter domain g _).1 hm).2
            simp only [evalTail, hmt, ht, ↓reduceIte, rule_after_stateless r hr p s]
          · have hng := ((SymSet.mem_diff domain g _).1 (hres.sub_fall _ hf)).2
            have hmf : r.matches p s = false := by
              cases h : r.matches p s with
              | false => rfl
              | true => exact absurd ((mem_compileRule r hr p hpv s).2 h) hng
            simp only [evalTail, hmf, Bool.false_eq_true, ↓reduceIte, rule_after_stateless r hr p s]
            exact hres.sound_fall p hpv s hf
        · intro sp hsp
          by_cases hg : SymSet.mem g sp
          · exact Or.inr ((SymSet.mem_union matched _ sp).2
              (Or.inl ((SymSet.mem_inter domain g sp).2 ⟨hsp, hg⟩)))
          · rcases hres.cover sp ((SymSet.mem_diff domain g sp).2 ⟨hsp, hg⟩) with hdec | hfall
            · exact Or.inl hdec
            · exact Or.inr ((SymSet.mem_union matched _ sp).2 (Or.inr hfall))
      | jump name =>
        let matched := SymSet.inter domain g
        let unmatched := SymSet.diff domain g
        let sub := call name matched
        let nextDom := SymSet.union sub.fallthrough unmatched
        have hsub := hcall name matched
        have hres := ih hrest nextDom
        refine
          { nonempty := ?_
            disjoint := ?_
            disjoint_fall := ?_
            sub_decided := ?_
            sub_fall := ?_
            sound_decided := ?_
            sound_fall := ?_
            cover := ?_ }
        · intro piece hp
          rcases List.mem_append.1 hp with hp | hp
          · exact hsub.nonempty piece hp
          · exact hres.nonempty piece hp
        · refine List.pairwise_append.2 ⟨hsub.disjoint, hres.disjoint, ?_⟩
          intro p1 hp1 p2 hp2 sp ⟨h1, h2⟩
          rcases (SymSet.mem_union sub.fallthrough unmatched sp).1
              (hres.sub_decided p2 hp2 sp h2) with hf | hu
          · exact hsub.disjoint_fall p1 hp1 sp ⟨h1, hf⟩
          · exact ((SymSet.mem_diff domain g sp).1 hu).2
              ((SymSet.mem_inter domain g sp).1 (hsub.sub_decided p1 hp1 sp h1)).2
        · intro piece hp sp ⟨h1, h2⟩
          rcases List.mem_append.1 hp with hp | hp
          · rcases (SymSet.mem_union sub.fallthrough unmatched sp).1 (hres.sub_fall sp h2) with hf | hu
            · exact hsub.disjoint_fall piece hp sp ⟨h1, hf⟩
            · exact ((SymSet.mem_diff domain g sp).1 hu).2
                ((SymSet.mem_inter domain g sp).1 (hsub.sub_decided piece hp sp h1)).2
          · exact hres.disjoint_fall piece hp sp ⟨h1, h2⟩
        · intro piece hp sp hsp
          rcases List.mem_append.1 hp with hp | hp
          · exact ((SymSet.mem_inter domain g sp).1 (hsub.sub_decided piece hp sp hsp)).1
          · rcases (SymSet.mem_union sub.fallthrough unmatched sp).1
                (hres.sub_decided piece hp sp hsp) with hf | hu
            · exact ((SymSet.mem_inter domain g sp).1 (hsub.sub_fall sp hf)).1
            · exact ((SymSet.mem_diff domain g sp).1 hu).1
        · intro sp hsp
          rcases (SymSet.mem_union sub.fallthrough unmatched sp).1 (hres.sub_fall sp hsp) with hf | hu
          · exact ((SymSet.mem_inter domain g sp).1 (hsub.sub_fall sp hf)).1
          · exact ((SymSet.mem_diff domain g sp).1 hu).1
        · intro piece hp p hpv s hsp
          rcases List.mem_append.1 hp with hp | hp
          · have hmt : r.matches p s = true := (mem_compileRule r hr p hpv s).1
              ((SymSet.mem_inter domain g _).1 (hsub.sub_decided piece hp _ hsp)).2
            simp only [evalTail, hmt, ht, ↓reduceIte, rule_after_stateless r hr p s,
                       hsub.sound_decided piece hp p hpv s hsp]
          · rcases (SymSet.mem_union sub.fallthrough unmatched _).1
                (hres.sub_decided piece hp _ hsp) with hf | hu
            · have hmt : r.matches p s = true := (mem_compileRule r hr p hpv s).1
                ((SymSet.mem_inter domain g _).1 (hsub.sub_fall _ hf)).2
              simp only [evalTail, hmt, ht, ↓reduceIte, rule_after_stateless r hr p s,
                         hsub.sound_fall p hpv s hf]
              exact hres.sound_decided piece hp p hpv s hsp
            · have hng := ((SymSet.mem_diff domain g _).1 hu).2
              have hmf : r.matches p s = false := by
                cases h : r.matches p s with
                | false => rfl
                | true => exact absurd ((mem_compileRule r hr p hpv s).2 h) hng
              simp only [evalTail, hmf, Bool.false_eq_true, ↓reduceIte,
                         rule_after_stateless r hr p s]
              exact hres.sound_decided piece hp p hpv s hsp
        · intro p hpv s hsp
          rcases (SymSet.mem_union sub.fallthrough unmatched _).1 (hres.sub_fall _ hsp) with hf | hu
          · have hmt : r.matches p s = true := (mem_compileRule r hr p hpv s).1
              ((SymSet.mem_inter domain g _).1 (hsub.sub_fall _ hf)).2
            simp only [evalTail, hmt, ht, ↓reduceIte, rule_after_stateless r hr p s,
                       hsub.sound_fall p hpv s hf]
            exact hres.sound_fall p hpv s hsp
          · have hng := ((SymSet.mem_diff domain g _).1 hu).2
            have hmf : r.matches p s = false := by
              cases h : r.matches p s with
              | false => rfl
              | true => exact absurd ((mem_compileRule r hr p hpv s).2 h) hng
            simp only [evalTail, hmf, Bool.false_eq_true, ↓reduceIte,
                       rule_after_stateless r hr p s]
            exact hres.sound_fall p hpv s hsp
        · intro sp hsp
          by_cases hg : SymSet.mem g sp
          · rcases hsub.cover sp ((SymSet.mem_inter domain g sp).2 ⟨hsp, hg⟩) with ⟨piece, hp, hmem⟩ | hf
            · exact Or.inl ⟨piece, List.mem_append.2 (Or.inl hp), hmem⟩
            · rcases hres.cover sp ((SymSet.mem_union sub.fallthrough unmatched sp).2 (Or.inl hf)) with
                ⟨piece, hp, hmem⟩ | hfall
              · exact Or.inl ⟨piece, List.mem_append.2 (Or.inr hp), hmem⟩
              · exact Or.inr hfall
          · have hu : SymSet.mem unmatched sp := (SymSet.mem_diff domain g sp).2 ⟨hsp, hg⟩
            rcases hres.cover sp ((SymSet.mem_union sub.fallthrough unmatched sp).2 (Or.inr hu)) with
              ⟨piece, hp, hmem⟩ | hfall
            · exact Or.inl ⟨piece, List.mem_append.2 (Or.inr hp), hmem⟩
            · exact Or.inr hfall
      | goto name =>
        let matched := SymSet.inter domain g
        let unmatched := SymSet.diff domain g
        let sub := call name matched
        have hsub := hcall name matched
        have hres := ih hrest unmatched
        refine
          { nonempty := ?_
            disjoint := ?_
            disjoint_fall := ?_
            sub_decided := ?_
            sub_fall := ?_
            sound_decided := ?_
            sound_fall := ?_
            cover := ?_ }
        · intro piece hp
          rcases List.mem_append.1 hp with hp | hp
          · exact hsub.nonempty piece hp
          · exact hres.nonempty piece hp
        · refine List.pairwise_append.2 ⟨hsub.disjoint, hres.disjoint, ?_⟩
          intro p1 hp1 p2 hp2 sp ⟨h1, h2⟩
          exact ((SymSet.mem_diff domain g sp).1 (hres.sub_decided p2 hp2 sp h2)).2
            ((SymSet.mem_inter domain g sp).1 (hsub.sub_decided p1 hp1 sp h1)).2
        · intro piece hp sp ⟨h1, h2⟩
          rcases List.mem_append.1 hp with hp | hp
          · rcases (SymSet.mem_union sub.fallthrough _ sp).1 h2 with hf | hf
            · exact hsub.disjoint_fall piece hp sp ⟨h1, hf⟩
            · exact ((SymSet.mem_diff domain g sp).1 (hres.sub_fall sp hf)).2
                ((SymSet.mem_inter domain g sp).1 (hsub.sub_decided piece hp sp h1)).2
          · rcases (SymSet.mem_union sub.fallthrough _ sp).1 h2 with hf | hf
            · exact ((SymSet.mem_diff domain g sp).1 (hres.sub_decided piece hp sp h1)).2
                ((SymSet.mem_inter domain g sp).1 (hsub.sub_fall sp hf)).2
            · exact hres.disjoint_fall piece hp sp ⟨h1, hf⟩
        · intro piece hp sp hsp
          rcases List.mem_append.1 hp with hp | hp
          · exact ((SymSet.mem_inter domain g sp).1 (hsub.sub_decided piece hp sp hsp)).1
          · exact ((SymSet.mem_diff domain g sp).1 (hres.sub_decided piece hp sp hsp)).1
        · intro sp hsp
          rcases (SymSet.mem_union sub.fallthrough _ sp).1 hsp with hf | hf
          · exact ((SymSet.mem_inter domain g sp).1 (hsub.sub_fall sp hf)).1
          · exact ((SymSet.mem_diff domain g sp).1 (hres.sub_fall sp hf)).1
        · intro piece hp p hpv s hsp
          rcases List.mem_append.1 hp with hp | hp
          · have hmt : r.matches p s = true := (mem_compileRule r hr p hpv s).1
              ((SymSet.mem_inter domain g _).1 (hsub.sub_decided piece hp _ hsp)).2
            simp only [evalTail, hmt, ht, ↓reduceIte, rule_after_stateless r hr p s]
            exact hsub.sound_decided piece hp p hpv s hsp
          · have hng := ((SymSet.mem_diff domain g _).1 (hres.sub_decided piece hp _ hsp)).2
            have hmf : r.matches p s = false := by
              cases h : r.matches p s with
              | false => rfl
              | true => exact absurd ((mem_compileRule r hr p hpv s).2 h) hng
            simp only [evalTail, hmf, Bool.false_eq_true, ↓reduceIte, rule_after_stateless r hr p s]
            exact hres.sound_decided piece hp p hpv s hsp
        · intro p hpv s hsp
          rcases (SymSet.mem_union sub.fallthrough _ _).1 hsp with hf | hf
          · have hmt : r.matches p s = true := (mem_compileRule r hr p hpv s).1
              ((SymSet.mem_inter domain g _).1 (hsub.sub_fall _ hf)).2
            simp only [evalTail, hmt, ht, ↓reduceIte, rule_after_stateless r hr p s]
            exact hsub.sound_fall p hpv s hf
          · have hng := ((SymSet.mem_diff domain g _).1 (hres.sub_fall _ hf)).2
            have hmf : r.matches p s = false := by
              cases h : r.matches p s with
              | false => rfl
              | true => exact absurd ((mem_compileRule r hr p hpv s).2 h) hng
            simp only [evalTail, hmf, Bool.false_eq_true, ↓reduceIte, rule_after_stateless r hr p s]
            exact hres.sound_fall p hpv s hf
        · intro sp hsp
          by_cases hg : SymSet.mem g sp
          · rcases hsub.cover sp ((SymSet.mem_inter domain g sp).2 ⟨hsp, hg⟩) with ⟨piece, hp, hmem⟩ | hf
            · exact Or.inl ⟨piece, List.mem_append.2 (Or.inl hp), hmem⟩
            · exact Or.inr ((SymSet.mem_union sub.fallthrough _ sp).2 (Or.inl hf))
          · rcases hres.cover sp ((SymSet.mem_diff domain g sp).2 ⟨hsp, hg⟩) with ⟨piece, hp, hmem⟩ | hf
            · exact Or.inl ⟨piece, List.mem_append.2 (Or.inr hp), hmem⟩
            · exact Or.inr ((SymSet.mem_union sub.fallthrough _ sp).2 (Or.inr hf))

theorem isStatelessRules_lookup {chains : Chains} (hcs : isStatelessChains chains = true)
    (name : ChainName) : isStatelessRules (chains.rules name) = true := by
  unfold Chains.rules
  induction chains with
  | nil => rfl
  | cons entry rest ih =>
    simp only [isStatelessChains, List.all_cons, Bool.and_eq_true] at hcs
    simp only [List.lookup]
    split
    · exact hcs.1
    · exact ih hcs.2

theorem symEvalCalled_correct (chains : Chains) (hcs : isStatelessChains chains = true) :
    ∀ (depth : Nat) (name : ChainName) (domain : PacketSet),
      SymResult.Correct domain (symEvalCalled chains depth name domain)
        (fun p s => evalCalled chains p depth name s)
  | 0, name, domain => by
    unfold symEvalCalled
    split
    · next hempty => exact SymResult.correct_empty hempty _
    · exact
        { nonempty := fun _ h => nomatch h
          disjoint := List.Pairwise.nil
          disjoint_fall := fun _ h => nomatch h
          sub_decided := fun _ h => nomatch h
          sub_fall := fun _ h => h
          sound_decided := fun _ h => nomatch h
          sound_fall := fun _ _ _ _ => rfl
          cover := fun _ h => Or.inr h }
  | depth + 1, name, domain => by
    unfold symEvalCalled
    split
    · next hempty => exact SymResult.correct_empty hempty _
    · exact symEvalRules_correct
        (symEvalCalled chains depth)
        (fun p => evalCalled chains p depth)
        (symEvalCalled_correct chains hcs depth)
        (chains.rules name)
        (isStatelessRules_lookup hcs name)
        domain

/-- Specification of a complete partition of `StatelessPacket` for a concrete packet evaluator `f`. -/
structure Partition.Correct (part : Partition) (f : Packet → Action) : Prop where
  nonempty : ∀ piece ∈ part, SymSet.isEmpty piece.1 = false
  disjoint : part.Pairwise fun a b => SymSet.Disjoint a.1 b.1
  cover : ∀ sp : StatelessPacket, ∃ piece ∈ part, SymSet.mem piece.1 sp
  sound : ∀ piece ∈ part, ∀ (p : Packet) (hp : p.headerValid),
    SymSet.mem piece.1 (StatelessPacket.ofPacket p hp) → f p = piece.2

theorem symEvalChain_correct (rules : List Rule) (policy : Action)
    (chains : Chains := []) (depth : Nat := 0)
    (hrules : isStatelessRules rules = true) (hcs : isStatelessChains chains = true) :
    Partition.Correct (symEvalChain rules policy chains depth SymSet.univ)
      (fun p => evalChain rules policy p chains depth) := by
  have hres := symEvalRules_correct
    (symEvalCalled chains depth)
    (fun p => evalCalled chains p depth)
    (symEvalCalled_correct chains hcs depth)
    rules hrules SymSet.univ
  unfold symEvalChain
  refine
    { nonempty := ?_
      disjoint := ?_
      cover := ?_
      sound := ?_ }
  · intro piece hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hres.nonempty piece hp
    · obtain ⟨rfl, hne⟩ := SymSet.mem_piece.1 hp
      exact hne
  · refine List.pairwise_append.2 ⟨hres.disjoint, SymSet.pairwise_piece _ _, ?_⟩
    intro p1 hp1 p2 hp2
    obtain ⟨rfl, _⟩ := SymSet.mem_piece.1 hp2
    exact hres.disjoint_fall p1 hp1
  · intro sp
    rcases hres.cover sp (SymSet.mem_univ sp) with ⟨piece, hp, hmem⟩ | hfall
    · exact ⟨piece, List.mem_append.2 (Or.inl hp), hmem⟩
    · refine ⟨(_, policy), List.mem_append.2 (Or.inr ?_), hfall⟩
      exact SymSet.mem_piece.2 ⟨rfl, (SymSet.isEmpty_false_iff _).2 ⟨sp, hfall⟩⟩
  · intro piece hp p hpv hsp
    unfold evalChain
    rcases List.mem_append.1 hp with hp | hp
    · rw [hres.sound_decided piece hp p hpv p.initial hsp]; rfl
    · obtain ⟨rfl, _⟩ := SymSet.mem_piece.1 hp
      rw [hres.sound_fall p hpv p.initial hsp]; rfl

theorem symEvalRuleset_correct (chains : Chains) (depth : Nat) (main : ChainName)
    (policy : Action) (hcs : isStatelessChains chains = true) :
    Partition.Correct (symEvalRuleset chains depth main policy SymSet.univ)
      (evalRuleset chains depth main policy) :=
  symEvalChain_correct (chains.rules main) policy chains depth
    (isStatelessRules_lookup hcs main) hcs

/-! ## 4. Executable equivalence and differential evolution checkers -/

/-- Find a packet in `region` where partitions `p1` and `p2` assign different actions,
    or `none` if they agree everywhere on `region`. The part of `region` in a piece of `p1` is
    computed once, and the piece is skipped when this part is empty. -/
def findDiff (p1 p2 : Partition) (region : PacketSet := SymSet.univ) : Option StatelessPacket :=
  p1.findSome? fun c1 =>
    let r1 := SymSet.inter region c1.1
    if SymSet.isEmpty r1 then none
    else p2.findSome? fun c2 =>
      if c1.2 == c2.2 then none
      else SymSet.choose (SymSet.inter r1 c2.1)

theorem findDiff_some {p1 p2 : Partition} {f1 f2 : Packet → Action}
    (h1 : Partition.Correct p1 f1) (h2 : Partition.Correct p2 f2)
    (region : PacketSet) {sp : StatelessPacket}
    (h : findDiff p1 p2 region = some sp) :
    SymSet.mem region sp ∧ f1 sp.toPacket ≠ f2 sp.toPacket := by
  obtain ⟨c1, hc1, h'⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at h'
  split at h'
  · cases h'
  obtain ⟨c2, hc2, h''⟩ := List.exists_of_findSome?_eq_some h'
  by_cases hEq : c1.2 == c2.2
  · simp [hEq] at h''
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h''
    have hmem := (SymSet.mem_inter _ _ _).1 (SymSet.choose_mem _ _ h'')
    have hreg := ((SymSet.mem_inter _ _ _).1 hmem.1).1
    have h12 : SymSet.mem c1.1 sp ∧ SymSet.mem c2.1 sp :=
      ⟨((SymSet.mem_inter _ _ _).1 hmem.1).2, hmem.2⟩
    have hv1 : f1 sp.toPacket = c1.2 := by
      have := h1.sound c1 hc1 sp.toPacket sp.toPacket_headerValid
      rw [StatelessPacket.ofPacket_toPacket] at this
      exact this h12.1
    have hv2 : f2 sp.toPacket = c2.2 := by
      have := h2.sound c2 hc2 sp.toPacket sp.toPacket_headerValid
      rw [StatelessPacket.ofPacket_toPacket] at this
      exact this h12.2
    refine ⟨hreg, ?_⟩
    rw [hv1, hv2]
    intro heq
    exact hEq (beq_iff_eq.2 heq)

theorem findDiff_none_iff {p1 p2 : Partition} {f1 f2 : Packet → Action}
    (h1 : Partition.Correct p1 f1) (h2 : Partition.Correct p2 f2)
    (region : PacketSet) :
    findDiff p1 p2 region = none ↔
      ∀ (p : Packet) (hp : p.headerValid),
        SymSet.mem region (StatelessPacket.ofPacket p hp) → f1 p = f2 p := by
  constructor
  · intro hnone p hp hreg
    obtain ⟨c1, hc1, hm1⟩ := h1.cover (StatelessPacket.ofPacket p hp)
    obtain ⟨c2, hc2, hm2⟩ := h2.cover (StatelessPacket.ofPacket p hp)
    rw [h1.sound c1 hc1 p hp hm1, h2.sound c2 hc2 p hp hm2]
    exact Decidable.byContradiction fun hne => by
      have h1' := List.findSome?_eq_none_iff.1 hnone c1 hc1
      have hr1 := (SymSet.mem_inter _ _ _).2 ⟨hreg, hm1⟩
      dsimp only at h1'
      split at h1'
      · next hemp => exact (SymSet.isEmpty_iff _).1 hemp _ hr1
      have h2' := List.findSome?_eq_none_iff.1 h1' c2 hc2
      have hbeq : (c1.2 == c2.2) = false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h2'
      have hemp := (SymSet.choose_none_iff _).1 h2'
      exact (SymSet.isEmpty_iff _).1 hemp (StatelessPacket.ofPacket p hp)
        ((SymSet.mem_inter _ _ _).2 ⟨hr1, hm2⟩)
  · intro hall
    cases h : findDiff p1 p2 region with
    | none => rfl
    | some sp =>
      obtain ⟨hreg, hne⟩ := findDiff_some h1 h2 region h
      have hreg' : SymSet.mem region (StatelessPacket.ofPacket sp.toPacket sp.toPacket_headerValid) := by
        rwa [StatelessPacket.ofPacket_toPacket]
      exact absurd (hall sp.toPacket sp.toPacket_headerValid hreg') hne

/-- Check whether two partitions are equivalent on `region` (default: all packets).
    Returns `none` if equivalent, or `some cex` for a concrete counterexample packet. -/
def checkEquiv (p1 p2 : Partition) (region : PacketSet := SymSet.univ) : Option StatelessPacket :=
  findDiff p1 p2 region

theorem checkEquiv_none_iff {p1 p2 : Partition} {f1 f2 : Packet → Action}
    (h1 : Partition.Correct p1 f1) (h2 : Partition.Correct p2 f2) :
    checkEquiv p1 p2 = none ↔ ∀ (p : Packet), p.headerValid → f1 p = f2 p := by
  unfold checkEquiv
  rw [findDiff_none_iff h1 h2 SymSet.univ]
  exact ⟨fun h p hp => h p hp (SymSet.mem_univ _), fun h p hp _ => h p hp⟩

theorem checkEquiv_some {p1 p2 : Partition} {f1 f2 : Packet → Action}
    (h1 : Partition.Correct p1 f1) (h2 : Partition.Correct p2 f2)
    {sp : StatelessPacket} (h : checkEquiv p1 p2 = some sp) :
    sp.toPacket.valid ∧ f1 sp.toPacket ≠ f2 sp.toPacket :=
  ⟨sp.toPacket_valid, (findDiff_some h1 h2 SymSet.univ h).2⟩

/-- A symbolic safety specification: a conjunction of `(region, allowedAction)` obligations. -/
abbrev SafetySpec : Type := List (PacketSet × (Action → Bool))

/-- Check `Safety`: every valid packet in each obligation's region gets an allowed action.
    Returns `none` if safe, or `some cex` for a violating packet. -/
def checkSafety (p2 : Partition) (valid : PacketSet) (spec : SafetySpec) :
    Option StatelessPacket :=
  spec.findSome? fun (req, allowed) =>
    p2.findSome? fun (piece, act) =>
      if allowed act then none
      else SymSet.choose (SymSet.inter valid (SymSet.inter req piece))

theorem checkSafety_some {p2 : Partition} {f2 : Packet → Action}
    (h2 : Partition.Correct p2 f2) (valid : PacketSet) (spec : SafetySpec)
    {sp : StatelessPacket} (h : checkSafety p2 valid spec = some sp) :
    sp.toPacket.valid ∧ SymSet.mem valid sp ∧
      ∃ r ∈ spec, SymSet.mem r.1 sp ∧ r.2 (f2 sp.toPacket) = false := by
  obtain ⟨r, hr, h'⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨c, hc, h''⟩ := List.exists_of_findSome?_eq_some h'
  cases ha : r.2 c.2 with
  | true => simp [ha] at h''
  | false =>
    simp only [ha, Bool.false_eq_true, ↓reduceIte] at h''
    have hmem := SymSet.choose_mem _ _ h''
    have hval := ((SymSet.mem_inter _ _ _).1 hmem).1
    have hrc := (SymSet.mem_inter _ _ _).1 ((SymSet.mem_inter _ _ _).1 hmem).2
    have hv2 : f2 sp.toPacket = c.2 := by
      have := h2.sound c hc sp.toPacket sp.toPacket_headerValid
      rw [StatelessPacket.ofPacket_toPacket] at this
      exact this hrc.2
    exact ⟨sp.toPacket_valid, hval, r, hr, hrc.1, by rw [hv2]; exact ha⟩

theorem checkSafety_none_iff {p2 : Partition} {f2 : Packet → Action}
    (h2 : Partition.Correct p2 f2) (valid : PacketSet) (spec : SafetySpec) :
    checkSafety p2 valid spec = none ↔
      ∀ (p : Packet) (hp : p.headerValid),
        SymSet.mem valid (StatelessPacket.ofPacket p hp) →
        ∀ r ∈ spec, SymSet.mem r.1 (StatelessPacket.ofPacket p hp) → r.2 (f2 p) = true := by
  constructor
  · intro hnone p hp hval r hr hreq
    obtain ⟨c, hc, hmc⟩ := h2.cover (StatelessPacket.ofPacket p hp)
    rw [h2.sound c hc p hp hmc]
    cases ha : r.2 c.2 with
    | true => rfl
    | false =>
      exfalso
      have h1 := List.findSome?_eq_none_iff.1 hnone r hr
      have h2' := List.findSome?_eq_none_iff.1 h1 c hc
      simp only [ha, Bool.false_eq_true, ↓reduceIte] at h2'
      have hemp := (SymSet.choose_none_iff _).1 h2'
      exact (SymSet.isEmpty_iff _).1 hemp (StatelessPacket.ofPacket p hp)
        ((SymSet.mem_inter _ _ _).2 ⟨hval, (SymSet.mem_inter _ _ _).2 ⟨hreq, hmc⟩⟩)
  · intro hall
    cases h : checkSafety p2 valid spec with
    | none => rfl
    | some sp =>
      obtain ⟨_, hval, r, hr, hreq, hfalse⟩ := checkSafety_some h2 valid spec h
      have htrue := hall sp.toPacket sp.toPacket_headerValid
        (by rwa [StatelessPacket.ofPacket_toPacket]) r hr
        (by rwa [StatelessPacket.ofPacket_toPacket])
      rw [htrue] at hfalse
      cases hfalse

/-- Check `Effectiveness`: find a valid packet in `delta` where `p1` and `p2` differ.
    Returns `some witness` if effective, or `none` if the change has no effect in `delta`. -/
def checkEffectiveness (p1 p2 : Partition) (valid delta : PacketSet) : Option StatelessPacket :=
  findDiff p1 p2 (SymSet.inter valid delta)

/-- Check `NonRegression`: verify `p1` and `p2` agree on all valid packets outside `delta`.
    Returns `none` if non-regressing, or `some cex` for a regression counterexample. -/
def checkNonRegression (p1 p2 : Partition) (valid delta : PacketSet) : Option StatelessPacket :=
  findDiff p1 p2 (SymSet.diff valid delta)

/-- Failure modes of a differential evolution check. -/
inductive EvolutionFailure where
  | safetyViolation (cex : StatelessPacket)
  | ineffective
  | regression (cex : StatelessPacket)
  deriving Repr

/-- Check all three obligations of `DiffProve.Core.CertifiedEvolution` symbolically.
    Returns `none` iff all three hold, or `some failure` with a concrete witness/counterexample. -/
def checkDiffEvolution (p1 p2 : Partition) (valid delta : PacketSet) (spec : SafetySpec) :
    Option EvolutionFailure :=
  match checkSafety p2 valid spec with
  | some cex => some (.safetyViolation cex)
  | none =>
    match checkEffectiveness p1 p2 valid delta with
    | none => some .ineffective
    | some _ =>
      match checkNonRegression p1 p2 valid delta with
      | some cex => some (.regression cex)
      | none => none

/-- Construct the `DiffProve.Core.DiffContract` corresponding to a symbolic firewall evolution. -/
def mkContract (f1 f2 : Packet → Action) (valid delta : PacketSet) (spec : SafetySpec) :
    DiffContract Packet Action where
  v1 := f1
  v2 := f2
  validInput := fun p => ∃ hp : p.headerValid, p.valid ∧
    SymSet.mem valid (StatelessPacket.ofPacket p hp)
  inDelta := fun p => ∃ hp : p.headerValid,
    SymSet.mem delta (StatelessPacket.ofPacket p hp)
  specV2 := fun p act =>
    ∀ hp : p.headerValid, ∀ r ∈ spec,
      SymSet.mem r.1 (StatelessPacket.ofPacket p hp) → r.2 act = true

theorem checkDiffEvolution_none_iff {p1 p2 : Partition} {f1 f2 : Packet → Action}
    (h1 : Partition.Correct p1 f1) (h2 : Partition.Correct p2 f2)
    (valid delta : PacketSet) (spec : SafetySpec) :
    checkDiffEvolution p1 p2 valid delta spec = none ↔
      CertifiedEvolution (mkContract f1 f2 valid delta spec) := by
  unfold checkDiffEvolution
  constructor
  · intro h
    cases hs : checkSafety p2 valid spec with
    | some cex => simp [hs] at h
    | none =>
      simp only [hs] at h
      cases he : checkEffectiveness p1 p2 valid delta with
      | none => simp [he] at h
      | some wit =>
        simp only [he] at h
        cases hn : checkNonRegression p1 p2 valid delta with
        | some cex => simp [hn] at h
        | none =>
          refine ⟨?_, ?_, ?_⟩
          · intro p ⟨hp, _, hval⟩ hp' r hr hreq
            exact (checkSafety_none_iff h2 valid spec).1 hs p hp' hval r hr hreq
          · obtain ⟨hvd, hne⟩ := findDiff_some h1 h2 (SymSet.inter valid delta) he
            obtain ⟨hval, hdel⟩ := (SymSet.mem_inter valid delta wit).1 hvd
            refine ⟨wit.toPacket, ⟨wit.toPacket_headerValid, wit.toPacket_valid, ?_⟩,
              ⟨wit.toPacket_headerValid, ?_⟩, hne⟩
            · rwa [StatelessPacket.ofPacket_toPacket]
            · rwa [StatelessPacket.ofPacket_toPacket]
          · intro p ⟨hp, _, hval⟩ hndel
            have hnd : ¬ SymSet.mem delta (StatelessPacket.ofPacket p hp) :=
              fun hd => hndel ⟨hp, hd⟩
            exact (findDiff_none_iff h1 h2 (SymSet.diff valid delta)).1 hn p hp
              ((SymSet.mem_diff valid delta _).2 ⟨hval, hnd⟩)
  · rintro ⟨hsafe, heff, hnonreg⟩
    have hs : checkSafety p2 valid spec = none := by
      cases h : checkSafety p2 valid spec with
      | none => rfl
      | some cex =>
        obtain ⟨hvalid, hval, r, hr, hreq, hfalse⟩ := checkSafety_some h2 valid spec h
        have htrue : r.2 (f2 cex.toPacket) = true := hsafe cex.toPacket
          ⟨cex.toPacket_headerValid, hvalid, by rwa [StatelessPacket.ofPacket_toPacket]⟩
          cex.toPacket_headerValid r hr (by rwa [StatelessPacket.ofPacket_toPacket])
        rw [htrue] at hfalse; cases hfalse
    have he : ∃ wit, checkEffectiveness p1 p2 valid delta = some wit := by
      cases h : checkEffectiveness p1 p2 valid delta with
      | some wit => exact ⟨wit, rfl⟩
      | none =>
        exfalso
        obtain ⟨p, ⟨hp, _, hval⟩, ⟨_, hdel⟩, hne⟩ := heff
        have heq := (findDiff_none_iff h1 h2 (SymSet.inter valid delta)).1 h p hp
          ((SymSet.mem_inter valid delta _).2 ⟨hval, hdel⟩)
        exact hne heq
    have hn : checkNonRegression p1 p2 valid delta = none := by
      cases h : checkNonRegression p1 p2 valid delta with
      | none => rfl
      | some cex =>
        obtain ⟨hdiff, hne⟩ := findDiff_some h1 h2 (SymSet.diff valid delta) h
        obtain ⟨hval, hndel⟩ := (SymSet.mem_diff valid delta cex).1 hdiff
        have hnd : ¬ (mkContract f1 f2 valid delta spec).inDelta cex.toPacket := by
          rintro ⟨hp, hd⟩
          rw [StatelessPacket.ofPacket_toPacket] at hd
          exact hndel hd
        have heq : f1 cex.toPacket = f2 cex.toPacket := hnonreg cex.toPacket
          ⟨cex.toPacket_headerValid, cex.toPacket_valid, by rwa [StatelessPacket.ofPacket_toPacket]⟩
          hnd
        exact absurd heq hne
    obtain ⟨wit, hwit⟩ := he
    simp [hs, hwit, hn]

theorem checkDiffEvolution_safetyViolation {p1 p2 : Partition} {f2 : Packet → Action}
    (h2 : Partition.Correct p2 f2) (valid delta : PacketSet) (spec : SafetySpec)
    {cex : StatelessPacket}
    (h : checkDiffEvolution p1 p2 valid delta spec = some (.safetyViolation cex)) :
    cex.toPacket.valid ∧ SymSet.mem valid cex ∧
      ∃ r ∈ spec, SymSet.mem r.1 cex ∧ r.2 (f2 cex.toPacket) = false := by
  unfold checkDiffEvolution at h
  cases hs : checkSafety p2 valid spec with
  | none =>
    simp only [hs] at h
    cases he : checkEffectiveness p1 p2 valid delta with
    | none => simp [he] at h
    | some _ =>
      simp only [he] at h
      cases hn : checkNonRegression p1 p2 valid delta <;> simp [hn] at h
  | some c =>
    simp only [hs, Option.some.injEq, EvolutionFailure.safetyViolation.injEq] at h
    subst h
    exact checkSafety_some h2 valid spec hs

theorem checkDiffEvolution_ineffective {p1 p2 : Partition} {f1 f2 : Packet → Action}
    (h1 : Partition.Correct p1 f1) (h2 : Partition.Correct p2 f2)
    (valid delta : PacketSet) (spec : SafetySpec)
    (h : checkDiffEvolution p1 p2 valid delta spec = some .ineffective) :
    ¬ Effectiveness (mkContract f1 f2 valid delta spec) := by
  unfold checkDiffEvolution at h
  cases hs : checkSafety p2 valid spec with
  | some _ => simp [hs] at h
  | none =>
    simp only [hs] at h
    cases he : checkEffectiveness p1 p2 valid delta with
    | some _ =>
      simp only [he] at h
      cases hn : checkNonRegression p1 p2 valid delta <;> simp [hn] at h
    | none =>
      rintro ⟨p, ⟨hp, _, hval⟩, ⟨_, hdel⟩, hne⟩
      exact hne ((findDiff_none_iff h1 h2 (SymSet.inter valid delta)).1 he p hp
        ((SymSet.mem_inter valid delta _).2 ⟨hval, hdel⟩))

theorem checkDiffEvolution_regression {p1 p2 : Partition} {f1 f2 : Packet → Action}
    (h1 : Partition.Correct p1 f1) (h2 : Partition.Correct p2 f2)
    (valid delta : PacketSet) (spec : SafetySpec)
    {cex : StatelessPacket}
    (h : checkDiffEvolution p1 p2 valid delta spec = some (.regression cex)) :
    cex.toPacket.valid ∧ SymSet.mem valid cex ∧ ¬ SymSet.mem delta cex ∧
      f1 cex.toPacket ≠ f2 cex.toPacket := by
  unfold checkDiffEvolution at h
  cases hs : checkSafety p2 valid spec with
  | some _ => simp [hs] at h
  | none =>
    simp only [hs] at h
    cases he : checkEffectiveness p1 p2 valid delta with
    | none => simp [he] at h
    | some _ =>
      simp only [he] at h
      cases hn : checkNonRegression p1 p2 valid delta with
      | none => simp [hn] at h
      | some c =>
        simp only [hn, Option.some.injEq, EvolutionFailure.regression.injEq] at h
        subst h
        obtain ⟨hdiff, hne⟩ := findDiff_some h1 h2 (SymSet.diff valid delta) hn
        obtain ⟨hval, hndel⟩ := (SymSet.mem_diff valid delta c).1 hdiff
        exact ⟨c.toPacket_valid, hval, hndel, hne⟩

/-- Convenience wrapper: check equivalence of two stateless rulesets directly. -/
def checkRulesetEquiv (c1 : Chains) (d1 : Nat) (p1 : Action)
    (c2 : Chains) (d2 : Nat) (p2 : Action) (main : ChainName) : Option StatelessPacket :=
  checkEquiv (symEvalRuleset c1 d1 main p1) (symEvalRuleset c2 d2 main p2)

theorem checkRulesetEquiv_none_iff (c1 : Chains) (d1 : Nat) (p1 : Action)
    (c2 : Chains) (d2 : Nat) (p2 : Action) (main : ChainName)
    (h1 : isStatelessChains c1 = true) (h2 : isStatelessChains c2 = true) :
    checkRulesetEquiv c1 d1 p1 c2 d2 p2 main = none ↔
      ∀ p : Packet, p.headerValid →
        evalRuleset c1 d1 main p1 p = evalRuleset c2 d2 main p2 p :=
  checkEquiv_none_iff
    (symEvalRuleset_correct c1 d1 main p1 h1)
    (symEvalRuleset_correct c2 d2 main p2 h2)

/-- Convenience wrapper: check differential evolution of two stateless rulesets directly. -/
def checkRulesetEvolution (c1 : Chains) (d1 : Nat) (p1 : Action)
    (c2 : Chains) (d2 : Nat) (p2 : Action) (main : ChainName)
    (valid delta : PacketSet) (spec : SafetySpec) : Option EvolutionFailure :=
  checkDiffEvolution (symEvalRuleset c1 d1 main p1) (symEvalRuleset c2 d2 main p2)
    valid delta spec

theorem checkRulesetEvolution_none_iff (c1 : Chains) (d1 : Nat) (p1 : Action)
    (c2 : Chains) (d2 : Nat) (p2 : Action) (main : ChainName)
    (valid delta : PacketSet) (spec : SafetySpec)
    (h1 : isStatelessChains c1 = true) (h2 : isStatelessChains c2 = true) :
    checkRulesetEvolution c1 d1 p1 c2 d2 p2 main valid delta spec = none ↔
      CertifiedEvolution (mkContract
        (evalRuleset c1 d1 main p1) (evalRuleset c2 d2 main p2) valid delta spec) :=
  checkDiffEvolution_none_iff
    (symEvalRuleset_correct c1 d1 main p1 h1)
    (symEvalRuleset_correct c2 d2 main p2 h2)
    valid delta spec

end DiffProve.FirewallSym
