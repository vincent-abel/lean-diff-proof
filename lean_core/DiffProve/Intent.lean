/-
  DiffProve.Intent
  ----------------
  The intents of `docs/firewall-intent.md` and `docs/nginx-intent.md` as Lean data, and what they
  mean. Sections 1 to 6 are about firewalls, section 7 about Nginx.

  An intent states what a change of ruleset is meant to do. `FwIntent.Holds main old new i` is that
  meaning, as a statement about the decisions of the two versions (`Version.eval`) on the valid
  packets of regions (`PacketSet`):
    - `delta`: V2 gives the expected decision in the delta (with `preserve_earlier_rules`, to the
      packets of the delta that reach the change; with `delta.limit`, while the bucket has a token,
      and the decision `over_limit_action` otherwise), the security invariants hold in V2, some
      packet of the delta and of the witness region changes, and no packet outside the delta does;
    - `changes`: in the region of each change, V1 decides `from` and V2 decides `to` (both weakened
      for a `partial` change), each change has an effect, the invariants hold in V2, no packet
      outside the regions changes, and no packet is in two changes that give other decisions.
  With the stateful checker, an intent is also about the persistent state that a packet leaves
  (`Version.evalFull`): `StateKept` on `FwIntent.keptRegion`, every packet that the intent is about, or
  with `state_changes: allowed`, those outside the delta or the regions of the changes.

  The checker states claims about one search each. The claims of `preserve_earlier_rules` and of
  `delta.limit` are not of that form: they become the agreement of V2 with a reference version in
  the delta (`preserve_iff_agrees`, from `evalChain_reached_iff_probe`, and `limit_iff_agrees`).
  `Cli.lean` decodes an intent and answers it; `CliSpec.lean` proves that it certifies exactly when
  `FwIntent.Holds` holds (`firewallIntent_complete`).

  The values of the fields (CIDR blocks, port ranges, protocol and ICMP names) are resolved to
  numbers before the request is written; this file builds the regions from them.
-/

import DiffProve.FirewallSym
import DiffProve.NginxSym

namespace DiffProve.Intent

open DiffProve.Network
open DiffProve.FirewallSym (PacketSet StatelessPacket compileMatch)

set_option autoImplicit false

/-! ## 1. Versions and claims about regions -/

/-- One version of a ruleset: the policy of its built-in chain, the depth of nested calls, and its
    chains. -/
structure Version where
  policy : Action
  depth  : Nat
  chains : Chains
  deriving DecidableEq

/-- The decision of the version for the packets of its built-in chain `main`. -/
def Version.eval (v : Version) (main : ChainName) : Packet → Action :=
  evalRuleset v.chains v.depth main v.policy

/-- A valid packet is in a region. -/
def Mem (region : PacketSet) (p : Packet) (hv : p.valid) : Prop :=
  SymSet.mem region (StatelessPacket.ofPacket p hv.1)

/-- Every valid packet of the region gets a decision of `allowed`. With `[]`, the region has no
    valid packet. -/
def Decides (f : Packet → Action) (region : PacketSet) (allowed : List Action) : Prop :=
  ∀ p (hv : p.valid), Mem region p hv → f p ∈ allowed

/-- Some valid packet of the region gets another decision from `f1` and `f2`. -/
def DiffersIn (f1 f2 : Packet → Action) (region : PacketSet) : Prop :=
  ∃ p, ∃ hv : p.valid, Mem region p hv ∧ f1 p ≠ f2 p

/-- The union of regions. -/
def unionAll (regions : List PacketSet) : PacketSet := regions.foldl SymSet.union SymSet.empty

/-- The intersection of regions. -/
def interAll (regions : List PacketSet) : PacketSet := regions.foldl SymSet.inter SymSet.univ

theorem mem_unionAll (regions : List PacketSet) (x : StatelessPacket) :
    SymSet.mem (unionAll regions) x ↔ ∃ r ∈ regions, SymSet.mem r x := by
  suffices h : ∀ acc : PacketSet, SymSet.mem (regions.foldl SymSet.union acc) x ↔
      SymSet.mem acc x ∨ ∃ r ∈ regions, SymSet.mem r x by
    rw [unionAll, h]
    simp [SymSet.mem_empty]
  induction regions with
  | nil => intro acc; simp
  | cons r rest ih =>
    intro acc
    rw [List.foldl_cons, ih, SymSet.mem_union]
    simp only [List.mem_cons, exists_eq_or_imp]
    exact or_assoc

/-! ## 2. Regions of the intent -/

/-- The packets that the hook of a built-in chain sees: an input interface in INPUT and FORWARD,
    an output interface in FORWARD and OUTPUT, and no other one. -/
def hookRegion (chain : ChainName) : PacketSet :=
  let noInput := compileMatch (.inIface [] false)
  let noOutput := compileMatch (.outIface [] false)
  interAll [if chain = "OUTPUT" then noInput else SymSet.compl noInput,
    if chain = "INPUT" then noOutput else SymSet.compl noOutput]

/-- A field of a change, with its resolved value: the keys of `docs/firewall-intent.md`. -/
inductive Field where
  | sourceCidr (ranges : List Network.Interval)
  | destinationCidr (ranges : List Network.Interval)
  | proto (number : Nat)
  | dstPort (ranges : List Network.Interval)
  | srcPort (ranges : List Network.Interval)
  | inInterface (name : String)
  | outInterface (name : String)
  | state (states : List ConnState)
  | icmpType (type : Nat) (code : Option Nat)
  | tcpFlags (mask comp : Nat)
  /-- `none` for a packet without source MAC address. -/
  | sourceMac (address : Option Nat)

/-- The packets whose field has the value. -/
def Field.region : Field → PacketSet
  | .sourceCidr rs => unionAll (rs.map fun r => compileMatch (.srcRange r))
  | .destinationCidr rs => unionAll (rs.map fun r => compileMatch (.dstRange r))
  | .proto n => compileMatch (.proto n)
  | .dstPort rs => compileMatch (.dstPorts rs)
  | .srcPort rs => compileMatch (.srcPorts rs)
  | .inInterface name => compileMatch (.inIface name.toList false)
  | .outInterface name => compileMatch (.outIface name.toList false)
  | .state ss => compileMatch (.states ss)
  | .icmpType t c => compileMatch (.icmp t c)
  | .tcpFlags mask comp => compileMatch (.tcpFlags mask comp)
  | .sourceMac none => SymSet.compl (compileMatch .hasSrcMac)
  | .sourceMac (some a) => compileMatch (.srcMac a)

/-- The packets that a group of fields describes: a field that is absent may have any value. -/
def headerRegion (fields : List Field) : PacketSet := interAll (fields.map Field.region)

/-- The largest value of an IPv4 address. -/
def maxIp : Nat := 4294967295

/-- A security invariant: the packets of a protocol to a port, from any source outside an optional
    block, get `mustBe` from V2. -/
structure FwInvariant where
  dstPort : Nat
  proto   : Nat
  mustBe  : Action
  except  : Option Network.Interval

def FwInvariant.region (i : FwInvariant) : PacketSet :=
  interAll ([compileMatch (.srcRange ⟨0, maxIp⟩)] ++
    (i.except.map fun r => SymSet.compl (compileMatch (.srcRange r))).toList ++
    [compileMatch (.dstPorts [⟨i.dstPort, i.dstPort⟩]), compileMatch (.proto i.proto)])

/-! ## 3. Firewall intents -/

/-- One change: the packets of `fields`, less those of each group of `excepts`, with the decisions
    of V1 (`from`) and of V2 (`to`). -/
structure FwChange where
  fields    : List Field
  excepts   : List (List Field)
  before    : List Action
  after     : List Action
  isPartial : Bool

def FwChange.region (c : FwChange) : PacketSet :=
  interAll (headerRegion c.fields :: c.excepts.map fun e => SymSet.compl (headerRegion e))

/-- What the expected decision of a `delta` depends on, besides the region. -/
inductive FwReference where
  /-- Nothing: every packet of the delta gets it. -/
  | none
  /-- `preserve_earlier_rules`: only the packets that reach the change in this chain get it. -/
  | preserve (chain : ChainName)
  /-- `delta.limit`: the packets get it while the bucket has a token, and `over` otherwise. -/
  | limit (bucket : Nat) (over : Action)
  deriving DecidableEq

/-- One opening or closing, for one source block, one port and one protocol. -/
structure FwDelta where
  source    : Network.Interval
  dstPort   : Nat
  proto     : Nat
  expected  : Action
  /-- An address that the effect must concern, if any (`witness_ip`). -/
  witnessIp : Option Nat
  reference : FwReference

def FwDelta.region (d : FwDelta) : PacketSet :=
  interAll [compileMatch (.srcRange d.source), compileMatch (.dstPorts [⟨d.dstPort, d.dstPort⟩]),
    compileMatch (.proto d.proto)]

/-- Where the change has to have an effect: the packets that the hook of the chain sees, from the
    witness address if there is one. -/
def FwDelta.witness (d : FwDelta) (chain : ChainName) : PacketSet :=
  interAll (hookRegion chain :: (d.witnessIp.map fun a => compileMatch (.srcRange ⟨a, a⟩)).toList)

inductive FwIntent where
  | delta (d : FwDelta) (invariants : List FwInvariant)
  | changes (changes : List FwChange) (invariants : List FwInvariant)

/-! ## 4. The window of a change, for `preserve_earlier_rules` -/

/-- The length of the common beginning of two lists of rules. -/
def commonPrefix : List Rule → List Rule → Nat
  | a :: as, b :: bs => if a = b then commonPrefix as bs + 1 else 0
  | _, _ => 0

/-- A chain of V1 (`r1`) and of V2 (`r2`) as `pre ++ old ++ post` and `pre ++ new ++ post`, with
    the longest `pre`, then the longest `post`. -/
def patchOf (name : ChainName) (r1 r2 : List Rule) : ChainPatch :=
  let i := commonPrefix r1 r2
  let rest1 := r1.drop i
  let rest2 := r2.drop i
  let j := commonPrefix rest1.reverse rest2.reverse
  { name, pre := r2.take i, old := rest1.take (rest1.length - j),
    new := rest2.take (rest2.length - j), post := rest2.drop (rest2.length - j) }

/-- The chains of V2, each with its window. -/
def patches (old new : Version) : List ChainPatch :=
  new.chains.map fun c => patchOf c.1 (old.chains.rules c.1) c.2

theorem chainsAfter_patches (old new : Version) : chainsAfter (patches old new) = new.chains := by
  unfold chainsAfter chainsWith patches patchOf
  rw [List.map_map]
  conv => rhs; rw [← List.map_id new.chains]
  refine List.map_congr_left fun c _ => ?_
  simp only [Function.comp, List.take_append_drop]
  rfl

/-- The chains whose rules differ between the versions. -/
def changedChains (old new : Version) : List ChainName :=
  ((old.chains.map (·.1)) ++ (new.chains.map (·.1))).eraseDups.filter fun n =>
    !decide (old.chains.rules n = new.chains.rules n)

/-- V2 with one unconditional rule of decision `a` in place of the window of `chain`. -/
def probe (old new : Version) (chain : ChainName) (a : Action) : Version :=
  { new with chains := chainsProbing (patches old new) chain a }

/-- A version with one rule that gives `a` while the bucket has a token, and the policy `over`. -/
def limitVersion (main : ChainName) (bucket : Nat) (a over : Action) : Version where
  policy := over
  depth := 0
  chains := [(main, [{ conds := [{ negated := false, test := .limit bucket }], target := a.target }])]

/-- The reference version of a `delta`, which V2 must agree with in the delta, if any. -/
def FwDelta.referenceVersion (d : FwDelta) (main : ChainName) (old new : Version) : Option Version :=
  match d.reference with
  | .none => none
  | .preserve chain => some (probe old new chain d.expected)
  | .limit bucket over => some (limitVersion main bucket d.expected over)

theorem limitVersion_eval (main : ChainName) (bucket : Nat) (a over : Action) (p : Packet) :
    (limitVersion main bucket a over).eval main p = if 0 < p.tokens bucket then a else over := by
  simp only [Version.eval, limitVersion, evalRuleset, evalChain, Chains.rules, List.lookup,
    beq_self_eq_true, Option.getD_some, evalTail, Rule.matches, condsHold, Cond.holds,
    Bool.false_eq_true, ↓reduceIte, Match.holds, Packet.initial, Bool.and_true]
  by_cases h : 0 < p.tokens bucket <;> cases a <;> simp [h, Action.target]

/-! ## 5. Meaning -/

/-- The claim of a `delta` about the expected decision in the delta. -/
def FwDelta.ExpectedHolds (d : FwDelta) (main : ChainName) (old new : Version) : Prop :=
  match d.reference with
  | .none => Decides (new.eval main) d.region [d.expected]
  | .preserve chain => ∀ p (hv : p.valid), Mem d.region p hv →
      reachesWindow (patches old new) chain new.depth main new.policy p → new.eval main p = d.expected
  | .limit bucket over => ∀ p (hv : p.valid), Mem d.region p hv →
      new.eval main p = if 0 < p.tokens bucket then d.expected else over

/-- Whether no packet can be in both changes: they share no decision of V1, or none of V2. -/
def FwChange.exclusive (a b : FwChange) : Bool :=
  !(a.before.any (b.before.contains ·) && a.after.any (b.after.contains ·))

/-- The packets that are in two changes that give other decisions. -/
def overlaps : List FwChange → PacketSet
  | [] => SymSet.empty
  | c :: rest =>
    SymSet.union (unionAll ((rest.filter c.exclusive).map fun d => SymSet.inter c.region d.region))
      (overlaps rest)

/-- The claims about one change, among the packets of `valid`. -/
def FwChange.Holds (c : FwChange) (f1 f2 : Packet → Action) (valid : PacketSet) : Prop :=
  let r := SymSet.inter valid c.region
  (if c.isPartial then
    (Decides f1 r c.before ∧ Decides f2 r (c.before ++ c.after)) ∨
      (Decides f2 r c.after ∧ Decides f1 r (c.before ++ c.after))
  else Decides f1 r c.before ∧ Decides f2 r c.after) ∧
  DiffersIn f1 f2 r

/-- The meaning of an intent, for the built-in chain `main` of the two versions. -/
def FwIntent.Holds (main : ChainName) (old new : Version) : FwIntent → Prop
  | .delta d invariants =>
    d.ExpectedHolds main old new ∧
    (∀ i ∈ invariants, Decides (new.eval main) i.region [i.mustBe]) ∧
    DiffersIn (old.eval main) (new.eval main) (SymSet.inter d.region (d.witness main)) ∧
    ¬ DiffersIn (old.eval main) (new.eval main) (SymSet.compl d.region)
  | .changes cs invariants =>
    let valid := hookRegion main
    Decides (new.eval main) (SymSet.inter valid (overlaps cs)) [] ∧
    (∀ c ∈ cs, c.Holds (old.eval main) (new.eval main) valid) ∧
    (∀ i ∈ invariants, Decides (new.eval main) (SymSet.inter valid i.region) [i.mustBe]) ∧
    ¬ DiffersIn (old.eval main) (new.eval main)
      (SymSet.diff valid (unionAll (cs.map FwChange.region)))

/-- The decision and the persistent state that the version leaves (`evalRulesetFull`). -/
def Version.evalFull (v : Version) (main : ChainName) : Packet → Action × Persistent :=
  evalRulesetFull v.chains v.depth main v.policy

/-- The packets whose persistent state must stay the same, for the stateful checker: every packet
    that the intent is about, or, with `state_changes: allowed` (`allowed`), those outside the
    delta or the regions of the changes. -/
def FwIntent.keptRegion (main : ChainName) (allowed : Bool) : FwIntent → PacketSet
  | .delta d _ => if allowed then SymSet.compl d.region else SymSet.univ
  | .changes cs _ =>
    let valid := hookRegion main
    if allowed then SymSet.diff valid (unionAll (cs.map FwChange.region)) else valid

/-- Every valid packet of the region leaves the same persistent state in both versions. -/
def StateKept (main : ChainName) (old new : Version) (region : PacketSet) : Prop :=
  ∀ p (hv : p.valid), Mem region p hv → (old.evalFull main p).2 = (new.evalFull main p).2

/-! ## 6. The two-request reduction -/

/-- **`preserve_earlier_rules`.** V2 gives `a` to every packet of the region that reaches the window
    of `chain` exactly when no packet of the region gets another decision from V2 and from the
    probe with `a` in place of that window. -/
theorem preserve_iff_agrees (main : ChainName) (old new : Version) (chain : ChainName) (a : Action)
    (region : PacketSet) :
    (∀ p (hv : p.valid), Mem region p hv →
      reachesWindow (patches old new) chain new.depth main new.policy p → new.eval main p = a) ↔
    ¬ DiffersIn ((probe old new chain a).eval main) (new.eval main) region := by
  have key : ∀ p, (reachesWindow (patches old new) chain new.depth main new.policy p →
      new.eval main p = a) ↔ (probe old new chain a).eval main p = new.eval main p := fun p => by
    have h := evalChain_reached_iff_probe (patches old new) chain new.depth main new.policy a p
    rw [chainsAfter_patches] at h
    exact h.trans eq_comm
  constructor
  · rintro h ⟨p, hv, hm, hne⟩
    exact hne ((key p).1 (h p hv hm))
  · intro h p hv hm
    exact (key p).2 (Classical.byContradiction fun hne => h ⟨p, hv, hm, hne⟩)

/-- **`delta.limit`.** The claim of the limit is the agreement of V2 with `limitVersion`. -/
theorem limit_iff_agrees (main : ChainName) (new : Version) (bucket : Nat) (a over : Action)
    (region : PacketSet) :
    (∀ p (hv : p.valid), Mem region p hv → new.eval main p = if 0 < p.tokens bucket then a else over) ↔
    ¬ DiffersIn ((limitVersion main bucket a over).eval main) (new.eval main) region := by
  constructor
  · rintro h ⟨p, hv, hm, hne⟩
    exact hne (by rw [limitVersion_eval, h p hv hm])
  · intro h p hv hm
    rw [← limitVersion_eval]
    exact (Classical.byContradiction fun hne => h ⟨p, hv, hm, Ne.symm hne⟩)

/-- The claim of a `delta` about its expected decision, as one search: in the delta, V2 decides
    `expected`, or agrees with the reference version. -/
theorem expectedHolds_iff (d : FwDelta) (main : ChainName) (old new : Version) :
    d.ExpectedHolds main old new ↔
      match d.referenceVersion main old new with
      | none => Decides (new.eval main) d.region [d.expected]
      | some ref => ¬ DiffersIn (ref.eval main) (new.eval main) d.region := by
  unfold FwDelta.ExpectedHolds FwDelta.referenceVersion
  cases d.reference with
  | none => exact Iff.rfl
  | preserve chain => exact preserve_iff_agrees main old new chain d.expected d.region
  | limit bucket over => exact limit_iff_agrees main new bucket d.expected over d.region

/-! ## 7. Nginx intents

`NgIntent.Holds valid old new i` is the meaning of `docs/nginx-intent.md`, for the requests of
`valid` (`Cli.Sendable`: every request that a client can send, in every environment) and the
outcomes of `Http.evalServers`:
  - `changes`: in the region of each change, V1 gives an outcome of `from` and V2 one of `to` (or
    one of the three weaker forms of a `partial` change), or both give the same outcome once their
    context ids are renamed by the tables of `directives`; each change has an effect; the security
    invariants hold in V2; outside the union of the regions, V1 and V2 give the same outcome, under
    the same context ids. Only the requests whose path starts with `/`, on a server of the
    configuration, count.
  - `delta`: V2 proxies the requests of the path to the upstream, under the context of its
    location, and answers 413 over the new limit; the invariants hold in V2; a request of the delta
    and of the witness region visibly changes; no request outside the delta changes.

The values are resolved before the request is written: server names to indices, CIDR blocks to
address ranges, sizes to numbers, paths to one character per byte, the location of a `delta` or of
an invariant to its context id and body limit, and the texts of `directives` to tables of context
ids (two contexts get the same number when their texts are equal once the listed directives are
left out). -/

section Nginx

open DiffProve.Http
open DiffProve.NginxSym (HttpReqSet RequestCore namedMethods)

/-- The kind of an outcome that an intent names: an upstream, a status, or a static file whose
    name starts with a text. -/
inductive NgKind where
  | proxy (upstream : String)
  | status (code : Nat)
  | file (dir : String)
  deriving DecidableEq

/-- An outcome of an intent. `redirected`: with (`true`) or without (`false`) an internal redirect,
    `none` if it does not matter. `ctx`: the context id of the outcome, `none` for any. -/
structure NgAnswer where
  kind       : NgKind
  redirected : Option Bool := none
  ctx        : Option Nat := none
  deriving DecidableEq

def outcomeVia : HttpOutcome → List Hop
  | .proxyPass _ _ v | .status _ _ v | .file _ _ v | .unmodeled _ v => v

def outcomeCtx : HttpOutcome → Nat
  | .proxyPass _ c _ | .status _ c _ | .file _ c _ | .unmodeled c _ => c

/-- Whether an outcome with these redirects and this context can be the answer. -/
def NgAnswer.fits (a : NgAnswer) (ctx : Nat) (via : List Hop) : Bool :=
  (match a.redirected with
    | none => true
    | some b => b == !via.isEmpty) &&
  match a.ctx with
  | none => true
  | some c => c == ctx

def NgAnswer.covers (a : NgAnswer) (o : HttpOutcome) : Bool :=
  a.fits (outcomeCtx o) (outcomeVia o) &&
  match a.kind, o with
  | .proxy u, .proxyPass u' _ _ => u == u'
  | .status c, .status c' _ _ => c == c'
  | .file d, .file p _ _ => d.toList.isPrefixOf p.toList
  | _, _ => false

/-- One of the outcomes covers `o`. -/
def coversAny (allowed : List NgAnswer) (o : HttpOutcome) : Bool := allowed.any (·.covers o)

def relabelHop (f : Nat → Nat) (h : Hop) : Hop := { h with ctx := f h.ctx }

/-- The outcome with its context ids renamed by `f`, and the one of `unmodeled` by `g`. -/
def relabel (f g : Nat → Nat) : HttpOutcome → HttpOutcome
  | .proxyPass u c v => .proxyPass u (f c) (v.map (relabelHop f))
  | .status code c v => .status code (f c) (v.map (relabelHop f))
  | .file p c v => .file p (f c) (v.map (relabelHop f))
  | .unmodeled c v => .unmodeled (g c) (v.map (relabelHop f))

/-- The context id that a table gives, the id itself if it has none. -/
def lookupCtx (table : List (Nat × Nat)) (n : Nat) : Nat := (table.lookup n).getD n

/-- The outcome without its directives: only the context of `unmodeled`, which tells the opaque
    location, is kept. -/
def erase (o : HttpOutcome) : HttpOutcome := relabel (fun _ => 0) id o

/-- The intersection and the union of sets of requests. -/
def allOf (sets : List HttpReqSet) : HttpReqSet := sets.foldl SymSet.inter SymSet.univ

def anyOf (sets : List HttpReqSet) : HttpReqSet := sets.foldl SymSet.union SymSet.empty

def onServer (s : Nat) : HttpReqSet := .ofServer (NatSet.singleton s)

/-- An exact path (`false`) or a prefix (`true`). -/
def pathSet (isPrefix : Bool) (path : String) : HttpReqSet :=
  .ofPath (if isPrefix then DFA.prefixPath path else DFA.exactPath path)

/-- The requests that an intent with `changes` is about: a path that starts with `/`, an IPv4
    address, and one of the `n` servers. -/
def possible (n : Nat) : HttpReqSet :=
  allOf [pathSet true "/", .ofAddr (NatSet.range 0 maxIp), anyOf ((List.range n).map onServer)]

/-- The fields of a change or of an exception: a field that is absent may have any value. -/
structure NgHeader where
  servers       : Option (List Nat) := none
  /-- The exact paths and the prefixes, `(is a prefix, path)`: a request matches if its path is
      one of them. Empty when no path is tested. -/
  paths         : List (Bool × String) := []
  methods       : Option (List String) := none
  authenticated : Option Bool := none
  largerThan    : Option Nat := none
  upTo          : Option Nat := none
  clients       : Option (List Network.Interval) := none

def NgHeader.region (n : Nat) (h : NgHeader) : HttpReqSet :=
  allOf ([possible n] ++
    (h.servers.map fun s => anyOf (s.map onServer)).toList ++
    (if h.paths.isEmpty then [] else [anyOf (h.paths.map fun p => pathSet p.1 p.2)]) ++
    (h.methods.map fun m => HttpReqSet.ofMethod (.fin (namedMethods m))).toList ++
    (h.authenticated.map fun b => HttpReqSet.ofHasAuth (EnumSet.ofList [b])).toList ++
    (if h.largerThan.isNone && h.upTo.isNone then []
     else [HttpReqSet.ofBodySize (match h.upTo with
       | none => NatSet.atLeast ((h.largerThan.map (· + 1)).getD 0)
       | some hi => NatSet.range ((h.largerThan.map (· + 1)).getD 0) hi)]) ++
    (h.clients.map fun cs => anyOf (cs.map fun c => HttpReqSet.ofAddr (NatSet.range c.lo c.hi))).toList)

/-- What a change claims besides its effect. -/
inductive NgClaim where
  /-- V1 gives an outcome of `from`, V2 one of `to`. -/
  | outcomes (before after : List NgAnswer)
  /-- V1 and V2 give the same outcome once the context ids of V1 are renamed by `old` and those of
      V2 by `new`: the tables leave the `removed` directives out of V1, and the `added` ones out of
      V2 (each list out of both versions for a `partial` change). -/
  | directives (old new : List (Nat × Nat))

structure NgChange where
  header    : NgHeader
  excepts   : List NgHeader
  claim     : NgClaim
  isPartial : Bool

def NgChange.region (n : Nat) (c : NgChange) : HttpReqSet :=
  allOf (c.header.region n :: c.excepts.map fun e => SymSet.compl (e.region n))

/-- A security invariant: the requests of the server and path without credentials get the status
    from V2, without internal redirect, or 413 over the body limit of the location, if it has one.
    `ctx`: the context id of the location, when the outcome must have it. -/
structure NgInvariant where
  server : Nat
  path   : String
  status : Nat
  limit  : Option Nat
  ctx    : Option Nat

/-- The claims of an invariant: each region with the outcomes that it allows. -/
def NgInvariant.parts (i : NgInvariant) : List (HttpReqSet × List NgAnswer) :=
  let base := [pathSet true "/", onServer i.server, pathSet false i.path,
    HttpReqSet.ofHasAuth (EnumSet.ofList [false])]
  let refused : NgAnswer := { kind := .status i.status, redirected := some false, ctx := i.ctx }
  match i.limit with
  | none => [(allOf base, [refused])]
  | some l =>
    [(allOf (base ++ [HttpReqSet.ofBodySize (NatSet.range 0 l)]), [refused]),
     (allOf (base ++ [HttpReqSet.ofBodySize (NatSet.atLeast (l + 1))]),
       [refused, { kind := .status 413, redirected := some false, ctx := i.ctx }])]

/-- Another body limit for one path: the requests of the path, and of `redirected` if the path is
    also answered there, with a body size in `(lower, upper]`. V2 must proxy them to `upstream`,
    under the context `ctx` of the location, up to `newMax`, and answer 413 over it. -/
structure NgDelta where
  server     : Nat
  path       : String
  isPrefix   : Bool
  redirected : Option String
  lower      : Nat
  upper      : Option Nat
  newMax     : Option Nat
  upstream   : String
  ctx        : Nat
  /-- The body size of the upload that must show the change. -/
  witness    : Nat

def NgDelta.region (d : NgDelta) : HttpReqSet :=
  allOf [onServer d.server,
    anyOf (pathSet d.isPrefix d.path :: (d.redirected.map (pathSet false ·)).toList),
    HttpReqSet.ofBodySize (match d.upper with
      | none => NatSet.atLeast (d.lower + 1)
      | some hi => NatSet.range (d.lower + 1) hi)]

/-- The upload of the witness size to the path, with credentials. -/
def NgDelta.witnessRegion (d : NgDelta) : HttpReqSet :=
  allOf [onServer d.server, pathSet false d.path, .ofMethod (.fin [.POST]),
    .ofHasAuth (EnumSet.ofList [true]), .ofHasCL (EnumSet.ofList [true]),
    .ofBodySize (NatSet.range d.witness d.witness)]

def NgDelta.parts (d : NgDelta) : List (HttpReqSet × List NgAnswer) :=
  let target := allOf [onServer d.server, pathSet false d.path]
  let proxied : NgAnswer := { kind := .proxy d.upstream, redirected := some false, ctx := some d.ctx }
  match d.newMax with
  | none => [(target, [proxied])]
  | some l =>
    [(SymSet.inter target (.ofBodySize (NatSet.range 0 l)), [proxied]),
     (SymSet.inter target (.ofBodySize (NatSet.atLeast (l + 1))),
       [{ kind := .status 413, redirected := some false, ctx := some d.ctx }])]

inductive NgIntent where
  | delta (d : NgDelta) (invariants : List NgInvariant)
  | changes (changes : List NgChange) (invariants : List NgInvariant)

/-- The outcomes from and to which the requests of a partial change may go, when the change only
    replaces one upstream or status by another one. -/
def replacement : List NgAnswer → List NgAnswer → Option (NgAnswer × NgAnswer)
  | [a], [b] =>
    let simple (x : NgAnswer) : Bool := x.redirected.isNone && x.ctx.isNone &&
      match x.kind with
      | .file _ => false
      | _ => true
    if simple a && simple b then some (a, b) else none
  | _, _ => none

section Meaning

variable (valid : HttpRequest → Prop)

/-- A request is in a set. -/
def ReqMem (set : HttpReqSet) (r : HttpRequest) : Prop := SymSet.mem set (RequestCore.of r)

/-- Every valid request of the set gets an outcome of `allowed` from `f`. -/
def NgDecides (f : HttpRequest → HttpOutcome) (set : HttpReqSet) (allowed : List NgAnswer) : Prop :=
  ∀ r, valid r → ReqMem set r → coversAny allowed (f r) = true

/-- Some valid request of the set gets other outcomes from `f1` and `f2`. -/
def NgDiffersIn (f1 f2 : HttpRequest → HttpOutcome) (set : HttpReqSet) : Prop :=
  ∃ r, valid r ∧ ReqMem set r ∧ f1 r ≠ f2 r

/-- Two outcomes differ by more than context ids and redirects, and neither is `unmodeled`. -/
def VisiblyDiffer : HttpOutcome → HttpOutcome → Prop
  | .unmodeled .., _ | _, .unmodeled .. => False
  | .proxyPass u _ _, .proxyPass u' _ _ => u ≠ u'
  | .status c _ _, .status c' _ _ => c ≠ c'
  | .file p _ _, .file p' _ _ => p ≠ p'
  | _, _ => True

/-- Every request that changes goes from `a` to `b`: the others keep their outcome, possibly under
    other directives. -/
def Replaces (f1 f2 : HttpRequest → HttpOutcome) (set : HttpReqSet) : Option (NgAnswer × NgAnswer) → Prop
  | none => False
  | some (a, b) => ∀ r, valid r → ReqMem set r →
      (a.covers (f1 r) && b.covers (f2 r)) = true ∨ erase (f1 r) = erase (f2 r)

/-- The claims of one change, for the `n` servers. -/
def NgChange.Holds (n : Nat) (f1 f2 : HttpRequest → HttpOutcome) (c : NgChange) : Prop :=
  let r := c.region n
  (match c.claim with
    | .outcomes before after =>
      if c.isPartial then
        (NgDecides valid f1 r before ∧ NgDecides valid f2 r (before ++ after)) ∨
        (NgDecides valid f2 r after ∧ NgDecides valid f1 r (before ++ after)) ∨
        Replaces valid f1 f2 r (replacement before after)
      else NgDecides valid f1 r before ∧ NgDecides valid f2 r after
    | .directives t1 t2 => ∀ x, valid x → ReqMem r x →
      relabel (lookupCtx t1) (lookupCtx t1) (f1 x) = relabel (lookupCtx t2) (lookupCtx t2) (f2 x)) ∧
  NgDiffersIn valid f1 f2 r

/-- The meaning of an Nginx intent for the servers `old` (V1) and `new` (V2). -/
def NgIntent.Holds (old new : List (List LocationBlock)) : NgIntent → Prop
  | .delta d invariants =>
    (∀ p ∈ d.parts ++ invariants.flatMap NgInvariant.parts, NgDecides valid (evalServers new) p.1 p.2) ∧
    (∃ r, valid r ∧ ReqMem (SymSet.inter d.region d.witnessRegion) r ∧
      VisiblyDiffer (evalServers old r) (evalServers new r)) ∧
    ¬ NgDiffersIn valid (evalServers old) (evalServers new) (SymSet.compl d.region)
  | .changes cs invariants =>
    let n := old.length
    (∀ c ∈ cs, c.Holds valid n (evalServers old) (evalServers new)) ∧
    (∀ i ∈ invariants, ∀ p ∈ i.parts,
      NgDecides valid (evalServers new) (SymSet.inter (possible n) p.1) p.2) ∧
    ¬ NgDiffersIn valid (evalServers old) (evalServers new)
      (SymSet.diff (possible n) (anyOf (cs.map (NgChange.region n))))

/- ### The region of a change, read per field -/

theorem foldl_mem : ∀ (sets : List HttpReqSet),
    ∀ (init : HttpReqSet) (rc : RequestCore),
      SymSet.mem (sets.foldl SymSet.inter init) rc ↔
        (SymSet.mem init rc ∧ ∀ s ∈ sets, SymSet.mem s rc) := by
  intro sets
  induction sets with
  | nil =>
    intro init rc
    constructor
    · intro h; exact ⟨h, fun x hx => absurd hx (by simp)⟩
    · intro h; exact h.1
  | cons s rest ih =>
    intro init rc
    simp only [List.foldl_cons]
    rw [ih, SymSet.mem_inter]
    constructor
    · intro h
      refine ⟨h.1.1, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h.1.2
      · exact h.2 x hx
    · intro h
      refine ⟨⟨h.1, h.2 s (List.mem_cons_self ..)⟩, fun x hx => h.2 x (List.mem_cons_of_mem _ hx)⟩

theorem allOf_mem (sets : List HttpReqSet) (rc : RequestCore) :
    SymSet.mem (allOf sets) rc ↔ ∀ s ∈ sets, SymSet.mem s rc := by
  have hf := foldl_mem sets SymSet.univ rc
  simp only [allOf] at hf ⊢
  rw [hf]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨SymSet.mem_univ rc, h⟩

theorem foldl_union_mem : ∀ (sets : List HttpReqSet),
    ∀ (init : HttpReqSet) (rc : RequestCore),
      SymSet.mem (sets.foldl SymSet.union init) rc ↔
        (SymSet.mem init rc ∨ ∃ s ∈ sets, SymSet.mem s rc) := by
  intro sets
  induction sets with
  | nil =>
    intro init rc
    constructor
    · intro h; exact Or.inl h
    · intro h
      cases h with
      | inl h => exact h
      | inr h =>
        obtain ⟨x, hx, _⟩ := h
        cases hx
  | cons s rest ih =>
    intro init rc
    have hfold : (s :: rest).foldl SymSet.union init
        = rest.foldl SymSet.union (SymSet.union init s) := rfl
    rw [hfold, ih, SymSet.mem_union]
    constructor
    · intro h
      rcases h with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Exists.intro s (And.intro (List.mem_cons_self ..) h))
      · obtain ⟨x, hx, hmx⟩ := h
        exact Or.inr (Exists.intro x (And.intro (List.mem_cons_of_mem _ hx) hmx))
    · intro h
      rcases h with h | hx
      · exact Or.inl (Or.inl h)
      · obtain ⟨x, hxm, hmx⟩ := hx
        rcases List.mem_cons.1 hxm with hxeq | hx'
        · subst hxeq
          exact Or.inl (Or.inr hmx)
        · exact Or.inr (Exists.intro x (And.intro hx' hmx))

theorem anyOf_mem (sets : List HttpReqSet) (rc : RequestCore) :
    SymSet.mem (anyOf sets) rc ↔ ∃ s ∈ sets, SymSet.mem s rc := by
  have hf := foldl_union_mem sets SymSet.empty rc
  simp only [anyOf] at hf ⊢
  rw [hf]
  constructor
  · intro h
    cases h with
    | inl h => exact absurd h (SymSet.mem_empty rc)
    | inr h => exact h
  · intro h; exact Or.inr h

private theorem forall_mem_singleton {α : Type} {p : α → Prop} {x : α} :
    ((∀ s ∈ [x], p s)) ↔ p x := by
  constructor
  · intro h; exact h x (List.mem_cons_self ..)
  · intro h s hs
    rcases List.mem_cons.1 hs with rfl | hs'
    · exact h
    · exact absurd hs' (by simp)

private theorem forall_mem_append {α : Type} (p : α → Prop) {l₁ l₂ : List α} :
    ((∀ s ∈ l₁ ++ l₂, p s)) ↔ ((∀ s ∈ l₁, p s) ∧ (∀ s ∈ l₂, p s)) := by
  constructor
  · intro h
    exact ⟨fun s hs => h s (List.mem_append.2 (Or.inl hs)),
      fun s hs => h s (List.mem_append.2 (Or.inr hs))⟩
  · intro h s hs
    rcases List.mem_append.1 hs with h1 | h2
    · exact h.1 s h1
    · exact h.2 s h2

private theorem mem_nil_iff {α : Type} {p : α → Prop} :
    ((∀ s ∈ ([] : List α), p s)) ↔ True := by
  constructor
  · intro _; trivial
  · intro _ s hs; cases hs

/-- Whether a path field of a header holds for the path of the request. -/
def pathIn (p : Bool × String) (r : HttpRequest) : Bool :=
  match p.1 with
  | true => p.2.toList.isPrefixOf r.path.toList
  | false => decide (r.path.toList = p.2.toList)

private theorem pathIn_eq (p : Bool × String) (r : HttpRequest) :
    pathIn p r = true ↔
      (match p.1 with
       | true => SymSet.mem (pathSet true p.2) (RequestCore.of r)
       | false => SymSet.mem (pathSet false p.2) (RequestCore.of r)) := by
  cases p with
  | mk isPre path =>
    cases isPre with
    | true =>
      show path.toList.isPrefixOf r.path.toList = true ↔
        SymSet.mem (pathSet true path) (RequestCore.of r)
      have hps : pathSet true path = HttpReqSet.ofPath (DFA.prefixPath path) := rfl
      rw [hps, HttpReqSet.mem_ofPath, DFA.accepts_prefixPath]
      simp only [RequestCore.of]
    | false =>
      show decide (r.path.toList = path.toList) = true ↔
        SymSet.mem (pathSet false path) (RequestCore.of r)
      have hps : pathSet false path = HttpReqSet.ofPath (DFA.exactPath path) := rfl
      rw [hps, HttpReqSet.mem_ofPath, DFA.accepts_exactPath]
      simp only [decide_eq_true_eq, RequestCore.of]

def serversIn (ss : Option (List Nat)) (r : HttpRequest) : Bool :=
  match ss with
  | none => true
  | some ss => decide (r.server ∈ ss)

def methodsIn (ms : Option (List String)) (r : HttpRequest) : Bool :=
  match ms with
  | none => true
  | some ms => decide (r.method ∈ namedMethods ms)

def authIn (b : Option Bool) (r : HttpRequest) : Bool :=
  match b with
  | none => true
  | some b => decide (r.hasAuth = b)

def bodyIn (lrg : Option Nat) (upt : Option Nat) (r : HttpRequest) : Bool :=
  if lrg.isNone && upt.isNone then true
  else
    match upt with
    | none => decide ((lrg.map (· + 1)).getD 0 ≤ r.bodySize)
    | some hi =>
        decide ((lrg.map (· + 1)).getD 0 ≤ r.bodySize ∧ r.bodySize ≤ hi)

def clientsIn (cs : Option (List Network.Interval)) (r : HttpRequest) : Bool :=
  match cs with
  | none => true
  | some cs => cs.any fun c =>
      decide (c.lo ≤ r.world.clientAddr ∧ r.world.clientAddr ≤ c.hi)

def NgHeader.regionIn (n : Nat) (h : NgHeader) (r : HttpRequest) : Bool :=
  (strStartsWith r.path "/" && decide (r.world.clientAddr ≤ maxIp) && decide (r.server < n)) &&
    serversIn h.servers r &&
    (if h.paths.isEmpty then true else h.paths.any (fun p => pathIn p r)) &&
    methodsIn h.methods r &&
    authIn h.authenticated r &&
    bodyIn h.largerThan h.upTo r &&
    clientsIn h.clients r

/- #### The membership of each field -/

private theorem possibleIn_eq (n : Nat) (r : HttpRequest) :
    (∀ s ∈ [possible n], SymSet.mem s (RequestCore.of r)) ↔
      (strStartsWith r.path "/" && decide (r.world.clientAddr ≤ maxIp) &&
        decide (r.server < n)) = true := by
  rw [forall_mem_singleton]
  have hp : possible n =
      allOf [pathSet true "/", HttpReqSet.ofAddr (NatSet.range 0 maxIp),
        anyOf ((List.range n).map onServer)] := rfl
  rw [hp, allOf_mem]
  have h1 : ([pathSet true "/", HttpReqSet.ofAddr (NatSet.range 0 maxIp),
        anyOf ((List.range n).map onServer)] : List HttpReqSet)
      = [pathSet true "/"] ++ [HttpReqSet.ofAddr (NatSet.range 0 maxIp)]
        ++ [anyOf ((List.range n).map onServer)] := rfl
  rw [h1, forall_mem_append, forall_mem_append, forall_mem_singleton, forall_mem_singleton,
    forall_mem_singleton]
  have hpa : SymSet.mem (pathSet true "/") (RequestCore.of r) ↔
      strStartsWith r.path "/" = true := by
    have hps : pathSet true "/" = HttpReqSet.ofPath (DFA.prefixPath "/") := rfl
    rw [hps, HttpReqSet.mem_ofPath, DFA.accepts_prefixPath]
    show ("/".toList.isPrefixOf r.path.toList) = true ↔ strStartsWith r.path "/" = true
    rfl
  have hadr : SymSet.mem (HttpReqSet.ofAddr (NatSet.range 0 maxIp)) (RequestCore.of r) ↔
      decide (r.world.clientAddr ≤ maxIp) = true := by
    rw [HttpReqSet.mem_ofAddr, NatSet.mem_range]
    simp only [decide_eq_true_eq, RequestCore.of]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨Nat.zero_le _, h⟩
  have hsrv : SymSet.mem (anyOf ((List.range n).map onServer)) (RequestCore.of r) ↔
      decide (r.server < n) = true := by
    rw [anyOf_mem]
    constructor
    · rintro ⟨x, hx, hmx⟩
      obtain ⟨s, hs, hseq⟩ := List.mem_map.1 hx
      subst hseq
      simp only [onServer, HttpReqSet.mem_ofServer, NatSet.mem_singleton,
        List.mem_range, RequestCore.of] at hmx hs
      simp only [decide_eq_true_eq]
      omega
    · intro h
      have hlt : r.server < n := by
        simp only [decide_eq_true_eq] at h
        exact h
      refine ⟨onServer r.server, List.mem_map.2 ⟨r.server, List.mem_range.2 hlt, rfl⟩, ?_⟩
      simp only [onServer, HttpReqSet.mem_ofServer, NatSet.mem_singleton,
        RequestCore.of]

  rw [hpa, hadr, hsrv]
  simp only [Bool.and_eq_true]

private theorem serversList_mem (ss : Option (List Nat)) (r : HttpRequest) :
    (∀ s ∈ (ss.map fun s => anyOf (s.map onServer)).toList,
      SymSet.mem s (RequestCore.of r)) ↔
      serversIn ss r = true := by
  cases ss with
  | none =>
    have hnil : ((none : Option (List Nat)).map
        (fun s => anyOf (s.map onServer))).toList = ([] : List HttpReqSet) := rfl
    rw [hnil, mem_nil_iff]
    simp [serversIn]
  | some ss =>
    have hcons : ((some ss).map
        (fun s => anyOf (s.map onServer))).toList
        = [anyOf (ss.map onServer)] := rfl
    rw [hcons, forall_mem_singleton, anyOf_mem]
    simp only [serversIn, decide_eq_true_eq]
    constructor
    · rintro ⟨x, hx, hmx⟩
      obtain ⟨s, hs, hseq⟩ := List.mem_map.1 hx
      subst hseq
      simp only [onServer, HttpReqSet.mem_ofServer, NatSet.mem_singleton,
        RequestCore.of] at hmx
      rw [hmx]
      exact hs
    · intro h
      refine ⟨onServer r.server, List.mem_map.2 ⟨r.server, h, rfl⟩, ?_⟩
      simp only [onServer, HttpReqSet.mem_ofServer, NatSet.mem_singleton,
        RequestCore.of]

private theorem pathsList_mem (pth : List (Bool × String)) (r : HttpRequest) :
    (∀ s ∈ (if pth.isEmpty then [] else [anyOf (pth.map fun p => pathSet p.1 p.2)]),
      SymSet.mem s (RequestCore.of r)) ↔
      (if pth.isEmpty then true else pth.any (fun p => pathIn p r)) = true := by
  by_cases hip : pth.isEmpty = true
  · have hnil : (if pth.isEmpty then []
        else [anyOf (pth.map fun p => pathSet p.1 p.2)]) = [] := by simp [hip]
    have htrue : (if pth.isEmpty then true else pth.any (fun p => pathIn p r)) = true :=
      by simp [hip]
    rw [hnil, htrue, mem_nil_iff]
    simp
  · have hcons : (if pth.isEmpty then []
        else [anyOf (pth.map fun p => pathSet p.1 p.2)])
        = [anyOf (pth.map fun p => pathSet p.1 p.2)] := by simp [hip]
    have hany : (if pth.isEmpty then true else pth.any (fun p => pathIn p r))
        = pth.any (fun p => pathIn p r) := by simp [hip]
    rw [hcons, hany, forall_mem_singleton, anyOf_mem, List.any_eq_true]
    constructor
    · rintro ⟨x, hx, hmx⟩
      obtain ⟨⟨isPre, path⟩, hp, hseq⟩ := List.mem_map.1 hx
      subst hseq
      cases isPre with
      | true => exact ⟨(true, path), hp, (pathIn_eq (true, path) r).mpr hmx⟩
      | false => exact ⟨(false, path), hp, (pathIn_eq (false, path) r).mpr hmx⟩
    · rintro ⟨⟨isPre, path⟩, hp, hpin⟩
      cases isPre with
      | true =>
        refine ⟨pathSet true path, List.mem_map.2 ⟨(true, path), hp, rfl⟩, ?_⟩
        exact (pathIn_eq (true, path) r).mp hpin
      | false =>
        refine ⟨pathSet false path, List.mem_map.2 ⟨(false, path), hp, rfl⟩, ?_⟩
        exact (pathIn_eq (false, path) r).mp hpin

private theorem methodsList_mem (ms : Option (List String)) (r : HttpRequest) :
    (∀ s ∈ (ms.map fun m => HttpReqSet.ofMethod (.fin (namedMethods m))).toList,
      SymSet.mem s (RequestCore.of r)) ↔
      methodsIn ms r = true := by
  cases ms with
  | none =>
    have hnil : ((none : Option (List String)).map
        (fun m => HttpReqSet.ofMethod (.fin (namedMethods m)))).toList
        = ([] : List HttpReqSet) := rfl
    rw [hnil, mem_nil_iff]
    simp [methodsIn]
  | some ms =>
    have hcons : ((some ms).map
        (fun m => HttpReqSet.ofMethod (.fin (namedMethods m)))).toList
        = [HttpReqSet.ofMethod (.fin (namedMethods ms))] := rfl
    rw [hcons, forall_mem_singleton, HttpReqSet.mem_ofMethod]
    simp only [methodsIn, decide_eq_true_eq, FinCofin.mem, RequestCore.of]

private theorem authList_mem (b : Option Bool) (r : HttpRequest) :
    (∀ s ∈ (b.map fun b => HttpReqSet.ofHasAuth (EnumSet.ofList [b])).toList,
      SymSet.mem s (RequestCore.of r)) ↔
      authIn b r = true := by
  cases b with
  | none =>
    have hnil : ((none : Option Bool).map
        (fun b => HttpReqSet.ofHasAuth (EnumSet.ofList [b]))).toList
        = ([] : List HttpReqSet) := rfl
    rw [hnil, mem_nil_iff]
    simp [authIn]
  | some b =>
    have hcons : ((some b).map
        (fun b => HttpReqSet.ofHasAuth (EnumSet.ofList [b]))).toList
        = [HttpReqSet.ofHasAuth (EnumSet.ofList [b])] := rfl
    rw [hcons, forall_mem_singleton, HttpReqSet.mem_ofHasAuth, EnumSet.mem_ofList]
    simp only [authIn, decide_eq_true_eq, RequestCore.of, List.mem_singleton]

private theorem bodyList_mem (lrg : Option Nat) (upt : Option Nat) (r : HttpRequest) :
    (∀ s ∈ (if lrg.isNone && upt.isNone then []
        else [HttpReqSet.ofBodySize (match upt with
          | none => NatSet.atLeast ((lrg.map (· + 1)).getD 0)
          | some hi => NatSet.range ((lrg.map (· + 1)).getD 0) hi)]),
      SymSet.mem s (RequestCore.of r)) ↔
      bodyIn lrg upt r = true := by
  by_cases hcond : (lrg.isNone && upt.isNone) = true
  · simp [hcond, bodyIn]
  · simp [hcond]
    simp [bodyIn, hcond]
    rw [HttpReqSet.mem_ofBodySize]
    cases upt with
    | none =>
      rw [NatSet.mem_atLeast]
      simp only [decide_eq_true_eq, RequestCore.of]
    | some hi =>
      rw [NatSet.mem_range]
      simp only [decide_eq_true_eq, RequestCore.of, Bool.and_eq_true]

private theorem clientsList_mem (cs : Option (List Network.Interval)) (r : HttpRequest) :
    (∀ s ∈ (cs.map fun cs =>
        anyOf (cs.map fun c => HttpReqSet.ofAddr (NatSet.range c.lo c.hi))).toList,
      SymSet.mem s (RequestCore.of r)) ↔
      clientsIn cs r = true := by
  cases cs with
  | none =>
    have hnil : ((none : Option (List Network.Interval)).map
        (fun cs => anyOf (cs.map fun c => HttpReqSet.ofAddr (NatSet.range c.lo c.hi)))).toList
        = ([] : List HttpReqSet) := rfl
    rw [hnil, mem_nil_iff]
    simp [clientsIn]
  | some cs =>
    have hcons : ((some cs).map
        (fun cs => anyOf (cs.map fun c => HttpReqSet.ofAddr (NatSet.range c.lo c.hi)))).toList
        = [anyOf (cs.map fun c => HttpReqSet.ofAddr (NatSet.range c.lo c.hi))] := rfl
    rw [hcons, forall_mem_singleton, anyOf_mem]
    simp only [clientsIn]
    rw [List.any_eq_true]
    constructor
    · rintro ⟨x, hx, hmx⟩
      obtain ⟨c, hc, hseq⟩ := List.mem_map.1 hx
      subst hseq
      rw [HttpReqSet.mem_ofAddr, NatSet.mem_range] at hmx
      simp only [RequestCore.of] at hmx
      refine ⟨c, hc, ?_⟩
      simp only [decide_eq_true_eq]
      exact hmx
    · rintro ⟨c, hc, hmc⟩
      simp only [decide_eq_true_eq] at hmc
      refine ⟨HttpReqSet.ofAddr (NatSet.range c.lo c.hi),
        List.mem_map.2 ⟨c, hc, rfl⟩, ?_⟩
      rw [HttpReqSet.mem_ofAddr, NatSet.mem_range]
      simp only [RequestCore.of]
      exact hmc

private theorem forall_mem_cons {α : Type} {p : α → Prop} {x : α} {l : List α} :
    ((∀ s ∈ x :: l, p s)) ↔ (p x ∧ ∀ s ∈ l, p s) := by
  constructor
  · intro h
    exact ⟨h x (List.mem_cons_self ..), fun s hs => h s (List.mem_cons_of_mem _ hs)⟩
  · intro h s hs
    rcases List.mem_cons.1 hs with rfl | hs'
    · exact h.1
    · exact h.2 s hs'

private theorem forall_mem_map {α β : Type} (f : α → β) (l : List α) (p : β → Prop) :
    ((∀ b ∈ l.map f, p b)) ↔ ∀ a ∈ l, p (f a) := by
  constructor
  · intro h a ha
    exact h (f a) (List.mem_map.2 ⟨a, ha, rfl⟩)
  · intro h b hb
    obtain ⟨a, ha, heq⟩ := List.mem_map.1 hb
    rw [← heq]
    exact h a ha

theorem NgHeader.regionIn_eq (n : Nat) (h : NgHeader) (r : HttpRequest) :
    ReqMem (h.region n) r ↔ h.regionIn n r = true := by
  have hreg : h.region n =
      allOf ([possible n] ++
        (h.servers.map fun s => anyOf (s.map onServer)).toList ++
        (if h.paths.isEmpty then [] else [anyOf (h.paths.map fun p => pathSet p.1 p.2)]) ++
        (h.methods.map fun m => HttpReqSet.ofMethod (.fin (namedMethods m))).toList ++
        (h.authenticated.map fun b => HttpReqSet.ofHasAuth (EnumSet.ofList [b])).toList ++
        (if h.largerThan.isNone && h.upTo.isNone then []
         else [HttpReqSet.ofBodySize (match h.upTo with
           | none => NatSet.atLeast ((h.largerThan.map (· + 1)).getD 0)
           | some hi => NatSet.range ((h.largerThan.map (· + 1)).getD 0) hi)]) ++
        (h.clients.map fun cs => anyOf (cs.map fun c => HttpReqSet.ofAddr (NatSet.range c.lo c.hi))).toList) := rfl
  simp only [ReqMem, hreg, allOf_mem]
  rw [forall_mem_append, forall_mem_append, forall_mem_append, forall_mem_append,
    forall_mem_append, forall_mem_append]
  rw [possibleIn_eq, serversList_mem h.servers r, pathsList_mem h.paths r,
    methodsList_mem h.methods r, authList_mem h.authenticated r,
    bodyList_mem h.largerThan h.upTo r, clientsList_mem h.clients r]
  simp only [NgHeader.regionIn, Bool.and_eq_true]

theorem NgChange.regionIn_eq (n : Nat) (c : NgChange) (r : HttpRequest) :
    ReqMem (c.region n) r ↔
      c.header.regionIn n r = true ∧ ∀ e ∈ c.excepts, e.regionIn n r = false := by
  have hreg : c.region n =
      allOf (c.header.region n :: c.excepts.map
        (fun e => SymSet.compl (e.region n))) := rfl
  simp only [ReqMem]
  rw [hreg, allOf_mem, forall_mem_cons, forall_mem_map]
  constructor
  · rintro ⟨hin, hout⟩
    refine ⟨(NgHeader.regionIn_eq n c.header r).mp hin, fun e he => ?_⟩
    have h1 := hout e he
    rw [SymSet.mem_compl] at h1
    have h2 : ¬(e.regionIn n r = true) := fun ht => h1 ((NgHeader.regionIn_eq n e r).mpr ht)
    simp only [Bool.not_eq_true] at h2 ⊢
    exact h2
  · rintro ⟨hin, hout⟩
    refine ⟨(NgHeader.regionIn_eq n c.header r).mpr hin, ?_⟩
    intro e he
    rw [SymSet.mem_compl]
    intro hmem
    have htrue := (NgHeader.regionIn_eq n e r).mp hmem
    rw [hout e he] at htrue
    cases htrue

end Meaning

end Nginx

end DiffProve.Intent
