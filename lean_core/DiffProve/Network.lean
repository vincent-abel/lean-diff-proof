/-
  DiffProve.Network
  -----------------
  Formal semantics of IPv4 packet filtering for one built-in chain and the user-defined chains it
  calls (iptables), or for one flat chain (nftables).

  A rule is a list of possibly negated conditions and a target. The kernel state that a packet
  finds when it arrives (marks, token buckets, `recent` lists, connection counts, socket owner,
  address classes) is an unknown environment, held by `Packet`. Theorems quantify over all valid
  packets, hence over all environments. The environment is the same for V1 and V2.

  Evaluation threads a `State` through the traversal: a `limit` match takes a token, `recent --set`
  records the address, a MARK target changes the mark, and later rules see the result. Conditions
  are evaluated in order, and evaluation of a rule stops at its first false condition, as in the
  kernel: the conditions after it have no effect on the state.

  A match that the frontend does not know is opaque: it reads one bit of `Packet.oracle`. When its
  result may change during the traversal, it reads the bit of the current version of a counter.

  Assumptions:
    - packets are whole datagrams (connection tracking reassembles fragments before the chain);
    - no time passes during the traversal: no bucket is refilled, and no hit leaves a time window;
    - a `recent` list has one entry for each address, and no bound on the recorded hits. The kernel
      keeps at least `hitcount` of them, so the bound changes no match.

  Termination: the evaluation takes the maximum depth of nested calls as fuel. `callsOk` checks
  that every called chain exists and that the fuel covers every path of calls, and
  `evalRuleset_depth` proves that the decision then does not depend on the fuel. Every generated
  file that has user-defined chains proves `callsOk` for V1 and V2. The frontend computes the
  depth, and rejects loops, which have none; nothing here relies on that check.

  Contents:
    1. Packets and the environment
    2. Conditions, and their effect on the state
    3. Rules and chain evaluation
    4. The fuel does not matter for an acyclic ruleset
    5. States that agree except on some cells
    6. Rules without effect, and calls to equal chains
    7. Regions of packets, and the conservative checks "cannot match" and "always matches"
    8. Linear-time decidable check that a ruleset gives one action on a whole region
    9. Changes confined to a window of some chains
   10. Decidable checks of non-regression outside a region: a linear-time one, and one that follows
       the order of the traversal, for changes of the state that earlier rules read
   11. Packets that reach the window, and packets that an earlier rule keeps away from it
   12. Concrete environments
-/

namespace DiffProve.Network

/-! ## 1. Packets and the environment -/

/-- The decision of the chain for a packet. -/
inductive Action where
  | accept
  | drop
  | reject
  deriving DecidableEq, Repr

inductive ConnState where
  | new
  | established
  | related
  | invalid
  | untracked
  deriving DecidableEq, Repr

/-- Numeric attributes of the packet, of its connection and of its socket that no rule changes. -/
inductive Field where
  /-- Length of the IP datagram, header included. -/
  | length
  | ttl
  /-- The whole TOS byte; the DSCP is its upper 6 bits. -/
  | tos
  /-- 0 unicast to this host, 1 broadcast, 2 multicast, 3 other host, 4 outgoing, 5 loopback. -/
  | pktType
  /-- Route type of the addresses (1 unicast, 2 local, 3 broadcast, ...), over all the interfaces,
      then only over the input interface, then only over the output interface. -/
  | srcType | dstType
  | srcTypeIn | dstTypeIn
  | srcTypeOut | dstTypeOut
  /-- 1 if the packet belongs to a local socket, else 0. -/
  | socket
  /-- Owner of the socket; 4294967296 when there is none. -/
  | uid | gid
  /-- 1 if the packet goes in the reply direction of its connection, else 0. -/
  | ctReply
  /-- EXPECTED 1, SEEN_REPLY 2, ASSURED 4, CONFIRMED 8, source NAT 16, destination NAT 32. -/
  | ctStatus
  | ctProto
  | ctOrigSrc | ctOrigDst | ctOrigSrcPort | ctOrigDstPort
  | ctReplSrc | ctReplDst | ctReplSrcPort | ctReplDstPort
  /-- Seconds before the connection expires. -/
  | ctExpire
  /-- Connections from the network of the source address, or to that of the destination address,
      for a prefix length. -/
  | connsFrom (prefixLength : Nat)
  | connsTo (prefixLength : Nat)
  deriving DecidableEq, Repr

/-- The bounded attributes, with their largest value. -/
def Field.bounds : List (Field × Nat) := [
  (.length, 65535), (.ttl, 255), (.tos, 255), (.pktType, 7),
  (.srcType, 11), (.dstType, 11), (.srcTypeIn, 11), (.dstTypeIn, 11), (.srcTypeOut, 11), (.dstTypeOut, 11),
  (.socket, 1), (.uid, 4294967296), (.gid, 4294967296),
  (.ctReply, 1), (.ctStatus, 4294967295), (.ctProto, 255),
  (.ctOrigSrc, 4294967295), (.ctOrigDst, 4294967295), (.ctOrigSrcPort, 65535), (.ctOrigDstPort, 65535),
  (.ctReplSrc, 4294967295), (.ctReplDst, 4294967295), (.ctReplSrcPort, 65535), (.ctReplDstPort, 65535),
  (.ctExpire, 4294967295)]

/-- Values of an ordinary packet without a local socket. -/
def Field.default : Field → Nat
  | .length => 60
  | .ttl => 64
  | .srcType | .dstType | .srcTypeIn | .dstTypeIn | .srcTypeOut | .dstTypeOut => 1
  | .uid | .gid => 4294967296
  | _ => 0

/-- What a `recent` list holds for one address. -/
structure RecentEntry where
  /-- Number of hits in the last seconds; `none` stands for all the recorded hits. -/
  hits    : Option Nat → Nat := fun _ => 0
  /-- Whether the entry was recorded with the TTL of the packet. -/
  sameTtl : Bool := false

/-- An IPv4 packet as a filter chain sees it, and the kernel state that it finds. Numbers are
    unsigned (see `Packet.valid`). -/
structure Packet where
  srcIp     : Nat
  dstIp     : Nat
  srcPort   : Nat
  dstPort   : Nat
  /-- IP protocol number: 1 is icmp, 6 is tcp, 17 is udp. -/
  proto     : Nat
  /-- Interface names; an empty name means that there is no such interface. -/
  inIface   : List Char := []
  outIface  : List Char := []
  connState : ConnState := ConnState.new
  /-- FIN 1, SYN 2, RST 4, PSH 8, ACK 16, URG 32. -/
  tcpFlags  : Nat := 0
  icmpType  : Nat := 0
  icmpCode  : Nat := 0
  /-- `none` when the packet did not come from an Ethernet device. -/
  srcMac    : Option Nat := none
  attr      : Field → Nat := Field.default
  /-- Marks of the packet and of its connection when the packet enters the chain. -/
  mark      : Nat := 0
  connmark  : Nat := 0
  /-- How many times each token bucket can be charged for this packet. -/
  tokens    : Nat → Nat := fun _ => 0
  /-- The `recent` lists: list, then address. -/
  recent    : Nat → Nat → RecentEntry := fun _ _ => {}
  /-- The ip sets: set, then element. -/
  sets      : Nat → List Nat → Bool := fun _ _ => false
  /-- The kind of each dimension of the elements of a set, which its type gives (`ipset create`,
      outside the ruleset): `true` for a port, `false` for an address. -/
  setPorts  : Nat → List Bool := fun _ => [false]
  /-- Truth value of each opaque condition, for each version of what it reads. -/
  oracle    : Nat → Nat → Bool := fun _ _ => false

/-- Whether the packet belongs to a connection that the kernel tracks. -/
def Packet.tracked (p : Packet) : Bool :=
  !(decide (p.connState = .invalid) || decide (p.connState = .untracked))

/-- Bounds of the header fields (including Linux `IFNAMSIZ - 1 = 15` for interface names). -/
def Packet.headerValid (p : Packet) : Prop :=
  p.srcIp < 4294967296 ∧ p.dstIp < 4294967296 ∧ p.srcPort < 65536 ∧ p.dstPort < 65536 ∧
  p.proto < 256 ∧ p.tcpFlags < 64 ∧ p.icmpType < 256 ∧ p.icmpCode < 256 ∧
  p.inIface.length ≤ 15 ∧ p.outIface.length ≤ 15

instance (p : Packet) : Decidable p.headerValid := by unfold Packet.headerValid; infer_instance

/-- Bounds and relations of the attributes: marks have 32 bits, a socket has a user and a group or
    neither, an owner implies a socket, and the first packet of a connection is not a reply. -/
def Packet.attrValid (p : Packet) : Prop :=
  (p.mark < 4294967296 ∧ p.connmark < 4294967296) ∧
  (∀ b ∈ Field.bounds, p.attr b.1 ≤ b.2) ∧
  (p.attr .uid = 4294967296 ↔ p.attr .gid = 4294967296) ∧
  (p.attr .uid ≠ 4294967296 → p.attr .socket = 1) ∧
  (p.connState = .new → p.attr .ctReply = 0)

instance (p : Packet) : Decidable p.attrValid := by unfold Packet.attrValid; infer_instance

/-- A longer window of a `recent` list never has fewer hits than a shorter one. -/
def RecentEntry.valid (e : RecentEntry) : Prop :=
  (∀ short long, short ≤ long → e.hits (some short) ≤ e.hits (some long)) ∧
  ∀ window, e.hits (some window) ≤ e.hits none

/-- The packets and environments that theorems are about. -/
def Packet.valid (p : Packet) : Prop :=
  p.headerValid ∧ p.attrValid ∧ ∀ list address, (p.recent list address).valid

theorem Packet.valid.attr_le {p : Packet} (h : p.valid) (f : Field) (bound : Nat)
    (hBound : (f, bound) ∈ Field.bounds) : p.attr f ≤ bound :=
  h.2.1.2.1 (f, bound) hBound

theorem Packet.valid.owner {p : Packet} (h : p.valid) :
    (p.attr .uid = 4294967296 ↔ p.attr .gid = 4294967296) ∧
      (p.attr .uid ≠ 4294967296 → p.attr .socket = 1) :=
  ⟨h.2.1.2.2.1, h.2.1.2.2.2.1⟩

theorem Packet.valid.direction {p : Packet} (h : p.valid) :
    p.connState = .new → p.attr .ctReply = 0 :=
  h.2.1.2.2.2.2

theorem Packet.valid.hits_le {p : Packet} (h : p.valid) (list address short long : Nat)
    (hWindow : short ≤ long) :
    (p.recent list address).hits (some short) ≤ (p.recent list address).hits (some long) :=
  (h.2.2 list address).1 short long hWindow

theorem Packet.valid.hits_le_all {p : Packet} (h : p.valid) (list address window : Nat) :
    (p.recent list address).hits (some window) ≤ (p.recent list address).hits none :=
  (h.2.2 list address).2 window

/-- What the rules can change during the traversal. -/
structure State where
  mark     : Nat
  connmark : Nat
  tokens   : Nat → Nat
  recent   : Nat → Nat → RecentEntry
  /-- Version of what an opaque condition reads. -/
  version  : Nat → Nat
  /-- The ip sets: set, then element. -/
  sets     : Nat → List Nat → Bool

/-- The state that the packet finds. -/
def Packet.initial (p : Packet) : State where
  mark     := p.mark
  connmark := p.connmark
  tokens   := p.tokens
  recent   := p.recent
  version  := fun _ => 0
  sets     := p.sets

/-- A part of the state. -/
inductive Cell where
  | mark
  | connmark
  | tokens (bucket : Nat)
  | recent (list : Nat)
  | version (id : Nat)
  | set (id : Nat)
  deriving DecidableEq, Repr

/-! ## 2. Conditions, and their effect on the state -/

/-- An inclusive interval `[lo, hi]` of addresses, ports or other numbers. -/
structure Interval where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def Interval.contains (r : Interval) (n : Nat) : Bool :=
  decide (r.lo ≤ n ∧ n ≤ r.hi)

/-- `name` alone is an exact interface name; with `wildcard` it is a prefix (`eth+`). -/
def ifaceMatches (name : List Char) (wildcard : Bool) (iface : List Char) : Bool :=
  if wildcard then name.isPrefixOf iface else iface == name

/-- The options of a `recent` match: `--rcheck`, `--set`, `--update` and `--remove`. -/
inductive RecentOp where
  | check
  | set
  | update
  | remove
  deriving DecidableEq, Repr

inductive Match where
  | srcRange (range : Interval)
  | dstRange (range : Interval)
  | srcPorts (ranges : List Interval)
  | dstPorts (ranges : List Interval)
  /-- The source port or the destination port is in one of the ranges. -/
  | eitherPorts (ranges : List Interval)
  | proto (number : Nat)
  | inIface (name : List Char) (wildcard : Bool)
  | outIface (name : List Char) (wildcard : Bool)
  | states (states : List ConnState)
  /-- The state is in the list, or the connection has one of the status bits (SNAT and DNAT). -/
  | statesOrStatus (states : List ConnState) (bits : Nat)
  /-- Among the flags of `mask`, exactly those of `comp` are set. -/
  | tcpFlags (mask comp : Nat)
  | icmp (type : Nat) (code : Option Nat)
  | hasSrcMac
  | srcMac (address : Nat)
  /-- The attribute is in one of the ranges. -/
  | attrIn (field : Field) (ranges : List Interval)
  /-- The attribute has `value` under `mask`. -/
  | attrBits (field : Field) (mask value : Nat)
  /-- The attribute has one of the bits of `mask`. -/
  | attrAnyBit (field : Field) (mask : Nat)
  | mark (mask value : Nat)
  | connmark (mask value : Nat)
  /-- The bucket has a token; the match takes it. Two matches with one number share a bucket. -/
  | limit (bucket : Nat)
  /-- The address, source or destination, under `mask`, has at least `count` hits in the window
      of the list, with the TTL of the packet if `ttl`. `set` always holds. -/
  | recent (op : RecentOp) (list : Nat) (dst : Bool) (mask : Nat) (window : Option Nat) (count : Nat)
      (ttl : Bool)
  /-- The element of the packet is in the ip set. `dims` says, for each dimension of the element,
      whether it is taken from the source (`true`) or the destination (`false`) of the packet, as
      the flags `src,dst,...` of `--match-set`. With fewer flags than the set has dimensions, the
      test fails, as in the kernel (`Packet.setDimsOk`). -/
  | inSet (set : Nat) (dims : List Bool)
  /-- An unknown match with one result for the whole traversal. -/
  | opaque (id : Nat)
  /-- An unknown match whose result depends on the version of `source`. -/
  | opaqueAt (id source : Nat)
  /-- An unknown match with a new result each time it is evaluated. -/
  | opaqueEach (id : Nat)
  deriving DecidableEq, Repr

/-- The key of the packet in a `recent` list. -/
def Packet.recentKey (p : Packet) (dst : Bool) (mask : Nat) : Nat :=
  (if dst then p.dstIp else p.srcIp) &&& mask

/-- The port part of an element of an ip set, as `ipset` takes it from the packet: the protocol,
    then the port for TCP, UDP, SCTP and UDP-Lite, the type and code for ICMP, and 0 otherwise. -/
def Packet.setPort (p : Packet) (src : Bool) : Nat :=
  p.proto * 65536 +
    if p.proto = 1 then p.icmpType * 256 + p.icmpCode
    else if p.proto = 6 ∨ p.proto = 17 ∨ p.proto = 132 ∨ p.proto = 136 then
      (if src then p.srcPort else p.dstPort)
    else 0

/-- The element of the packet for the kinds of dimensions `kinds` and the flags `dims`. -/
def Packet.setKeyOf (p : Packet) : List Bool → List Bool → List Nat
  | [], _ => []
  | port :: kinds, dims =>
    (if port then p.setPort (dims.headD false) else if dims.headD false then p.srcIp else p.dstIp) ::
      p.setKeyOf kinds dims.tail

/-- Whether the flags `dims` give at least as many dimensions as the set has. The kernel
    (`ip_set_test`, `ip_set_add` and `ip_set_del` in `ip_set_core.c`) ignores a set that has more
    dimensions than flags: its test fails and SET leaves it unchanged. The flags count here as at
    least 1 and at most `IPSET_DIM_MAX = 6`, the numbers that iptables accepts. -/
def Packet.setDimsOk (p : Packet) (set : Nat) (dims : List Bool) : Bool :=
  decide ((p.setPorts set).length ≤ min (max dims.length 1) 6)

/-- The element of the packet in an ip set, read with the flags `dims`. -/
def Packet.setKey (p : Packet) (set : Nat) (dims : List Bool) : List Nat :=
  p.setKeyOf (p.setPorts set) dims

def Match.holds (m : Match) (p : Packet) (s : State) : Bool :=
  match m with
  | .srcRange r => r.contains p.srcIp
  | .dstRange r => r.contains p.dstIp
  | .srcPorts rs => rs.any (fun r => r.contains p.srcPort)
  | .dstPorts rs => rs.any (fun r => r.contains p.dstPort)
  | .eitherPorts rs => rs.any (fun r => r.contains p.srcPort || r.contains p.dstPort)
  | .proto n => decide (p.proto = n)
  | .inIface name wildcard => ifaceMatches name wildcard p.inIface
  | .outIface name wildcard => ifaceMatches name wildcard p.outIface
  | .states ss => ss.any (fun s => decide (p.connState = s))
  | .statesOrStatus ss bits =>
    ss.any (fun s => decide (p.connState = s)) || (p.tracked && !decide (p.attr .ctStatus &&& bits = 0))
  | .tcpFlags mask comp => decide (p.tcpFlags &&& mask = comp)
  | .icmp t code => decide (p.icmpType = t) && code.all (fun c => decide (p.icmpCode = c))
  | .hasSrcMac => p.srcMac.isSome
  | .srcMac a => decide (p.srcMac = some a)
  | .attrIn f rs => rs.any (fun r => r.contains (p.attr f))
  | .attrBits f mask value => decide (p.attr f &&& mask = value)
  | .attrAnyBit f mask => !decide (p.attr f &&& mask = 0)
  | .mark mask value => decide (s.mark &&& mask = value)
  | .connmark mask value => decide (s.connmark &&& mask = value)
  | .limit b => decide (0 < s.tokens b)
  | .recent .set .. => true
  | .recent _ l dst mask window count ttl =>
    decide (count ≤ (s.recent l (p.recentKey dst mask)).hits window) &&
      (!ttl || (s.recent l (p.recentKey dst mask)).sameTtl)
  | .inSet n dims => p.setDimsOk n dims && s.sets n (p.setKey n dims)
  | .opaque i => p.oracle i 0
  | .opaqueAt i source => p.oracle i (s.version source)
  | .opaqueEach i => p.oracle i (s.version i)

structure Cond where
  negated : Bool
  test    : Match
  deriving DecidableEq, Repr

def Cond.holds (c : Cond) (p : Packet) (s : State) : Bool :=
  if c.negated then !c.test.holds p s else c.test.holds p s

def Cond.negate (c : Cond) : Cond := { c with negated := !c.negated }

/-- One more hit now, which counts in every window. -/
def RecentEntry.touch (e : RecentEntry) : RecentEntry where
  hits    := fun window => e.hits window + 1
  sameTtl := true

/-- Replace the entry of one address in one list, if `when`. -/
def State.setRecent (s : State) (list address : Nat) (when : Bool) (entry : RecentEntry) : State :=
  { s with recent := fun l a => if l = list ∧ a = address ∧ when = true then entry else s.recent l a }

/-- Whether the address has an entry in the list, recorded with the TTL of the packet if `ttl`. -/
def State.hasEntry (s : State) (list address : Nat) (ttl : Bool) : Bool :=
  decide (1 ≤ (s.recent list address).hits none) && (!ttl || (s.recent list address).sameTtl)

/-- The state after the evaluation of a condition, whether it holds or not. -/
def Cond.after (c : Cond) (p : Packet) (s : State) : State :=
  match c.test with
  | .limit b => { s with tokens := fun i => if i = b then s.tokens i - 1 else s.tokens i }
  | .recent .set l dst mask _ _ _ =>
    s.setRecent l (p.recentKey dst mask) true (s.recent l (p.recentKey dst mask)).touch
  | .recent .update l dst mask _ _ ttl =>
    -- As in the kernel, `! --update` records the address when the negated match holds
    s.setRecent l (p.recentKey dst mask) (c.holds p s && s.hasEntry l (p.recentKey dst mask) ttl)
      (s.recent l (p.recentKey dst mask)).touch
  | .recent .remove l dst mask _ _ ttl =>
    s.setRecent l (p.recentKey dst mask) (s.hasEntry l (p.recentKey dst mask) ttl) {}
  | .opaqueEach i => { s with version := fun k => if k = i then s.version k + 1 else s.version k }
  | _ => s

/-- The part of the state that decides whether the condition holds. -/
def Cond.reads (c : Cond) : List Cell :=
  match c.test with
  | .mark .. => [.mark]
  | .connmark .. => [.connmark]
  | .limit b => [.tokens b]
  | .recent .set .. => []
  | .recent _ l .. => [.recent l]
  | .inSet n _ => [.set n]
  | .opaqueAt _ source => [.version source]
  | .opaqueEach i => [.version i]
  | _ => []

/-- The part of the state that the evaluation of the condition may change. -/
def Cond.writes (c : Cond) : List Cell :=
  match c.test with
  | .limit b => [.tokens b]
  | .recent .check .. => []
  | .recent _ l .. => [.recent l]
  | .opaqueEach i => [.version i]
  | _ => []

/-- The effect of a target on the state. `keep` holds the bits of the old mark that stay. -/
inductive Update where
  | mark (keep value : Nat)
  /-- No effect on a packet without a connection, like the two next ones. -/
  | connmark (keep value : Nat)
  /-- Copy the bits `mask` of the mark of the packet to its connection. -/
  | saveMark (keep mask : Nat)
  /-- Copy the bits `mask` of the mark of the connection to the packet. -/
  | restoreMark (keep mask : Nat)
  /-- A change, numbered `change`, of what the opaque conditions of `source` read. The version
      encodes the sequence of the changes. -/
  | bump (source change : Nat)
  /-- Add the element of the packet to an ip set (`SET --add-set`), or delete it (`--del-set`).
      `dims` are the flags, as in `Match.inSet`. -/
  | setMember (set : Nat) (dims : List Bool) (add : Bool)
  deriving DecidableEq, Repr

def Update.apply (u : Update) (p : Packet) (s : State) : State :=
  match u with
  | .mark keep value => { s with mark := s.mark &&& keep ^^^ value }
  | .connmark keep value =>
    { s with connmark := if p.tracked then s.connmark &&& keep ^^^ value else s.connmark }
  | .saveMark keep mask =>
    { s with connmark := if p.tracked then s.connmark &&& keep ^^^ (s.mark &&& mask) else s.connmark }
  | .restoreMark keep mask =>
    { s with mark := if p.tracked then s.mark &&& keep ^^^ (s.connmark &&& mask) else s.mark }
  | .bump source change =>
    { s with version := fun k => if k = source then s.version k * 1000000 + change + 1 else s.version k }
  | .setMember set dims add =>
    { s with sets := fun n k =>
        if p.setDimsOk set dims = true ∧ n = set ∧ k = p.setKey set dims then add else s.sets n k }

/-- The cell that the update reads to write another one. -/
def Update.reads : Update → List Cell
  | .saveMark .. => [.mark]
  | .restoreMark .. => [.connmark]
  | _ => []

def Update.writes : Update → List Cell
  | .mark .. | .restoreMark .. => [.mark]
  | .connmark .. | .saveMark .. => [.connmark]
  | .bump source _ => [.version source]
  | .setMember set _ _ => [.set set]

/-! ## 3. Rules and chain evaluation -/

abbrev ChainName := String

inductive Target where
  | accept
  | drop
  | reject
  /-- No verdict (LOG, or a rule without a target): evaluation goes on with the next rule. -/
  | continue
  /-- Change the state (MARK, CONNMARK, SET), then go on with the next rule. -/
  | update (effect : Update)
  /-- Leave the chain: evaluation goes on in the calling chain, or the policy applies. -/
  | return
  /-- Evaluate a user-defined chain, then go on with the next rule if it gave no verdict. -/
  | jump (chain : ChainName)
  /-- Evaluate a user-defined chain in place of the rest of this one. -/
  | goto (chain : ChainName)
  deriving DecidableEq, Repr

/-- A rule matches when all its conditions hold; a rule without condition matches any packet. -/
structure Rule where
  conds  : List Cond := []
  target : Target
  deriving DecidableEq, Repr

/-- Whether the conditions hold, each one in the state that the previous ones leave. -/
def condsHold (p : Packet) : List Cond → State → Bool
  | [], _ => true
  | c :: rest, s => c.holds p s && condsHold p rest (c.after p s)

/-- The state after the conditions; those after the first false one are not evaluated. -/
def condsAfter (p : Packet) : List Cond → State → State
  | [], s => s
  | c :: rest, s => if c.holds p s then condsAfter p rest (c.after p s) else c.after p s

def Rule.matches (r : Rule) (p : Packet) (s : State) : Bool := condsHold p r.conds s

/-- The state after the conditions of the rule, whether it matches or not. -/
def Rule.after (r : Rule) (p : Packet) (s : State) : State := condsAfter p r.conds s

/-- The chains of a ruleset, by name. -/
abbrev Chains := List (ChainName × List Rule)

/-- The rules of a chain. A chain that is not defined has none (`callsOk` excludes this case). -/
def Chains.rules (chains : Chains) (name : ChainName) : List Rule :=
  (chains.lookup name).getD []

/-- The verdict, if any, and the state that evaluation leaves. -/
abbrev Result := Option Action × State

/-- First-match evaluation of rules in one chain; `none` means that the chain gives no verdict.
    `call` gives the result of the other chains, and `tail` is the result when evaluation goes
    past the last rule, which makes evaluation compositional. -/
def evalTail (call : ChainName → State → Result) (rules : List Rule) (tail : State → Result)
    (p : Packet) (s : State) : Result :=
  match rules with
  | [] => tail s
  | r :: rest =>
    if r.matches p s then
      match r.target with
      | .accept => (some .accept, r.after p s)
      | .drop => (some .drop, r.after p s)
      | .reject => (some .reject, r.after p s)
      | .continue => evalTail call rest tail p (r.after p s)
      | .update u => evalTail call rest tail p (u.apply p (r.after p s))
      | .return => (none, r.after p s)
      | .jump name =>
        match call name (r.after p s) with
        | (some a, t) => (some a, t)
        | (none, t) => evalTail call rest tail p t
      | .goto name => call name (r.after p s)
    else evalTail call rest tail p (r.after p s)

/-- The result of a chain that may nest `depth - 1` further calls. -/
def evalCalled (chains : Chains) (p : Packet) : Nat → ChainName → State → Result
  | 0, _, s => (none, s)
  | depth + 1, name, s =>
    evalTail (evalCalled chains p depth) (chains.rules name) (fun t => (none, t)) p s

/-- Evaluation of a built-in chain with its policy. Without `chains`, the chain is flat. -/
def evalChain (rules : List Rule) (policy : Action) (p : Packet) (chains : Chains := [])
    (depth : Nat := 0) : Action :=
  (evalTail (evalCalled chains p depth) rules (fun t => (none, t)) p p.initial).1.getD policy

/-- Evaluation of the built-in chain `main` of a ruleset with at most `depth` nested calls. -/
def evalRuleset (chains : Chains) (depth : Nat) (main : ChainName) (policy : Action) (p : Packet) :
    Action :=
  evalChain (chains.rules main) policy p chains depth

theorem evalRuleset_eq (chains : Chains) (depth : Nat) (main : ChainName) (policy : Action)
    (p : Packet) :
    evalRuleset chains depth main policy p =
      (evalCalled chains p (depth + 1) main p.initial).1.getD policy :=
  rfl

/-- The part of the state that outlives the packet, as the kernel keeps it:
    - `connmark` is the mark of the conntrack entry (`ct->mark`). `CONNMARK --set-mark` and
      `--save-mark` write it, and every later packet of the connection finds it.
    - `tokens` are the buckets of `limit` and `hashlimit`. Each match keeps its bucket in the
      private data of the rule (`xt_limit`) or in its hash table (`xt_hashlimit`), not in the
      packet, so a token taken by one packet is missing for the next one.
    - `recent` are the tables of `xt_recent` (`/proc/net/xt_recent`), shared by every rule that
      names the list and kept across packets.
    - `sets` are the ip sets (`ipset list`), which SET targets change and every rule that names
      the set reads.
    The packet `mark` (`skb->mark`) is not kept: it belongs to the packet buffer, which is freed
    or sent on after the chain, and the next packet starts with its own mark (it only gets the old
    one through `--restore-mark`, from `connmark`). `version` is not kernel state: it numbers the
    changes of what an opaque match reads during one traversal. -/
structure Persistent where
  connmark : Nat
  tokens   : Nat → Nat
  recent   : Nat → Nat → RecentEntry
  sets     : Nat → List Nat → Bool

/-- The persistent part of a state. -/
def State.persistent (s : State) : Persistent where
  connmark := s.connmark
  tokens   := s.tokens
  recent   := s.recent
  sets     := s.sets

/-- Evaluation of the built-in chain `main` of a ruleset, with the persistent state it leaves: the
    decision of `evalRuleset` and what the next packets find. -/
def evalRulesetFull (chains : Chains) (depth : Nat) (main : ChainName) (policy : Action)
    (p : Packet) : Action × Persistent :=
  let r := evalCalled chains p (depth + 1) main p.initial
  (r.1.getD policy, r.2.persistent)

theorem evalRulesetFull_fst (chains : Chains) (depth : Nat) (main : ChainName) (policy : Action)
    (p : Packet) :
    (evalRulesetFull chains depth main policy p).1 = evalRuleset chains depth main policy p :=
  rfl

/-- Whether evaluation goes on with the next rule when the target gives no verdict. -/
def Target.resumes : Target → Bool
  | .continue | .update _ | .jump _ => true
  | _ => false

/-- The verdict of the target, if any, and the state that it leaves. -/
def Target.result (call : ChainName → State → Result) (p : Packet) : Target → State → Result
  | .accept, s => (some .accept, s)
  | .drop, s => (some .drop, s)
  | .reject, s => (some .reject, s)
  | .continue, s | .return, s => (none, s)
  | .update u, s => (none, u.apply p s)
  | .jump name, s | .goto name, s => call name s

/-- The chain that the target calls, if any. -/
def Target.callee : Target → Option ChainName
  | .jump name | .goto name => some name
  | _ => none

theorem Target.result_congr {call1 call2 : ChainName → State → Result} (p : Packet) (t : Target)
    (h : ∀ n, t.callee = some n → call1 n = call2 n) : t.result call1 p = t.result call2 p := by
  funext s
  cases t <;> first | rfl | exact congrFun (h _ rfl) s

theorem evalTail_nil (call : ChainName → State → Result) (tail : State → Result) (p : Packet)
    (s : State) : evalTail call [] tail p s = tail s := rfl

theorem evalTail_cons (call : ChainName → State → Result) (r : Rule) (rest : List Rule)
    (tail : State → Result) (p : Packet) (s : State) :
    evalTail call (r :: rest) tail p s =
      if r.matches p s then
        if r.target.resumes && (r.target.result call p (r.after p s)).1.isNone then
          evalTail call rest tail p (r.target.result call p (r.after p s)).2
        else r.target.result call p (r.after p s)
      else evalTail call rest tail p (r.after p s) := by
  simp only [evalTail]
  cases r.target <;> cases r.matches p s <;> simp [Target.resumes, Target.result]
  rename_i name
  rcases call name (r.after p s) with ⟨_ | a, t⟩ <;> rfl

/-- The verdict, without a second copy of the rules that follow. -/
theorem evalTail_verdict_cons (call : ChainName → State → Result) (r : Rule) (rest : List Rule)
    (tail : State → Result) (p : Packet) (s : State) :
    (evalTail call (r :: rest) tail p s).1 =
      if r.target.resumes then
        (if r.matches p s then (r.target.result call p (r.after p s)).1 else none).or
          (evalTail call rest tail p
            (if r.matches p s then (r.target.result call p (r.after p s)).2 else r.after p s)).1
      else if r.matches p s then (r.target.result call p (r.after p s)).1
      else (evalTail call rest tail p (r.after p s)).1 := by
  rw [evalTail_cons]
  cases r.matches p s <;> cases r.target.resumes <;> simp
  rcases r.target.result call p (r.after p s) with ⟨_ | a, t⟩ <;> simp

/-- The state, without a second copy of the rules that follow. -/
theorem evalTail_state_cons (call : ChainName → State → Result) (r : Rule) (rest : List Rule)
    (tail : State → Result) (p : Packet) (s : State) :
    (evalTail call (r :: rest) tail p s).2 =
      if r.target.resumes then
        if (if r.matches p s then (r.target.result call p (r.after p s)).1 else none).isSome then
          (r.target.result call p (r.after p s)).2
        else (evalTail call rest tail p
          (if r.matches p s then (r.target.result call p (r.after p s)).2 else r.after p s)).2
      else if r.matches p s then (r.target.result call p (r.after p s)).2
      else (evalTail call rest tail p (r.after p s)).2 := by
  rw [evalTail_cons]
  cases r.matches p s <;> cases r.target.resumes <;> simp
  rcases r.target.result call p (r.after p s) with ⟨_ | a, t⟩ <;> simp

theorem evalTail_append (call : ChainName → State → Result) (a b : List Rule)
    (tail : State → Result) (p : Packet) (s : State) :
    evalTail call (a ++ b) tail p s = evalTail call a (evalTail call b tail p) p s := by
  induction a generalizing s with
  | nil => rfl
  | cons r rest ih => simp only [List.cons_append, evalTail_cons, ih]

theorem evalTail_append_fun (call : ChainName → State → Result) (a b : List Rule)
    (tail : State → Result) (p : Packet) :
    evalTail call (a ++ b) tail p = evalTail call a (evalTail call b tail p) p :=
  funext fun s => evalTail_append call a b tail p s

/-- A verdict does not depend on what comes after the rules. -/
theorem evalTail_verdict {call : ChainName → State → Result} {rules : List Rule} {p : Packet}
    {a : Action} {s : State} (h : (evalTail call rules (fun t => (none, t)) p s).1 = some a)
    (tail : State → Result) : (evalTail call rules tail p s).1 = some a := by
  induction rules generalizing s with
  | nil => simp [evalTail] at h
  | cons r rest ih =>
    rw [evalTail_cons] at h ⊢
    split at h
    · rename_i hMatch
      simp only [hMatch, ↓reduceIte]
      split at h
      · rename_i hGo
        simp only [hGo, ↓reduceIte]
        exact ih h
      · rename_i hStop
        simpa only [hStop, Bool.false_eq_true, ↓reduceIte] using h
    · rename_i hMatch
      simp only [hMatch, Bool.false_eq_true, ↓reduceIte]
      exact ih h

/-! Projections of a conditional state, for the proofs that unfold literal rules. -/

theorem State.mark_ite (c : Prop) [Decidable c] (s t : State) :
    (if c then s else t).mark = if c then s.mark else t.mark := by split <;> rfl

theorem State.connmark_ite (c : Prop) [Decidable c] (s t : State) :
    (if c then s else t).connmark = if c then s.connmark else t.connmark := by split <;> rfl

theorem State.tokens_ite (c : Prop) [Decidable c] (s t : State) (b : Nat) :
    (if c then s else t).tokens b = if c then s.tokens b else t.tokens b := by split <;> rfl

theorem State.recent_ite (c : Prop) [Decidable c] (s t : State) (l a : Nat) :
    (if c then s else t).recent l a = if c then s.recent l a else t.recent l a := by split <;> rfl

theorem State.version_ite (c : Prop) [Decidable c] (s t : State) (k : Nat) :
    (if c then s else t).version k = if c then s.version k else t.version k := by split <;> rfl

theorem RecentEntry.hits_ite (c : Prop) [Decidable c] (d e : RecentEntry) (w : Option Nat) :
    (if c then d else e).hits w = if c then d.hits w else e.hits w := by split <;> rfl

theorem RecentEntry.sameTtl_ite (c : Prop) [Decidable c] (d e : RecentEntry) :
    (if c then d else e).sameTtl = if c then d.sameTtl else e.sameTtl := by split <;> rfl

/-! ## 4. The fuel does not matter for an acyclic ruleset -/

/-- Every chain called from `rules` exists, and no path of calls is longer than `depth`. A chain
    that can call itself satisfies this for no `depth`. -/
def callsOk (chains : Chains) : Nat → List Rule → Bool
  | 0, rules => rules.all fun r => r.target.callee.isNone
  | depth + 1, rules => rules.all fun r =>
    match r.target.callee with
    | none => true
    | some name =>
      match chains.lookup name with
      | none => false
      | some callee => callsOk chains depth callee

/-- Rules evaluate alike if the chains they call do. -/
theorem evalTail_call_congr {call1 call2 : ChainName → State → Result} {rules : List Rule}
    (tail : State → Result) {p : Packet}
    (h : ∀ r ∈ rules, r.target.result call1 p = r.target.result call2 p) (s : State) :
    evalTail call1 rules tail p s = evalTail call2 rules tail p s := by
  induction rules generalizing s with
  | nil => rfl
  | cons r rest ih =>
    simp only [evalTail_cons, ih (fun r hr => h r (List.mem_cons_of_mem _ hr)), h r List.mem_cons_self]

theorem evalTail_depth (chains : Chains) (p : Packet) (extra : Nat) :
    ∀ (depth : Nat) (rules : List Rule), callsOk chains depth rules = true → ∀ tail s,
      evalTail (evalCalled chains p (depth + extra)) rules tail p s =
        evalTail (evalCalled chains p depth) rules tail p s := by
  intro depth
  induction depth with
  | zero =>
    intro rules h tail
    simp only [callsOk, List.all_eq_true] at h
    refine evalTail_call_congr tail fun r hr => Target.result_congr _ _ fun n hn => ?_
    have := h r hr
    simp [hn] at this
  | succ depth ih =>
    intro rules h tail
    simp only [callsOk, List.all_eq_true] at h
    refine evalTail_call_congr tail fun r hr => Target.result_congr _ _ fun n hn => ?_
    have hCallee := h r hr
    rw [hn] at hCallee
    rw [Nat.add_right_comm]
    funext s
    simp only [evalCalled, Chains.rules]
    cases hLookup : chains.lookup n with
    | none => simp [hLookup] at hCallee
    | some callee =>
      simp only [hLookup] at hCallee
      exact ih callee hCallee _ s

/-- Once `depth` covers every path of calls, more fuel does not change the decision. -/
theorem evalRuleset_depth (chains : Chains) (depth extra : Nat) (main : ChainName)
    (policy : Action) (p : Packet) (h : callsOk chains depth (chains.rules main) = true) :
    evalRuleset chains (depth + extra) main policy p = evalRuleset chains depth main policy p := by
  simp only [evalRuleset, evalChain, evalTail_depth chains p extra depth _ h]

/-! ## 5. States that agree except on some cells -/

/-- The states differ at most on the cells of `D`. -/
structure Agree (D : List Cell) (s t : State) : Prop where
  mark     : Cell.mark ∉ D → s.mark = t.mark
  connmark : Cell.connmark ∉ D → s.connmark = t.connmark
  tokens   : ∀ b, Cell.tokens b ∉ D → s.tokens b = t.tokens b
  recent   : ∀ l, Cell.recent l ∉ D → s.recent l = t.recent l
  version  : ∀ k, Cell.version k ∉ D → s.version k = t.version k
  sets     : ∀ n, Cell.set n ∉ D → s.sets n = t.sets n

theorem Agree.refl (D : List Cell) (s : State) : Agree D s s :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Agree.symm {D : List Cell} {s t : State} (h : Agree D s t) : Agree D t s :=
  ⟨fun hD => (h.mark hD).symm, fun hD => (h.connmark hD).symm, fun b hD => (h.tokens b hD).symm,
    fun l hD => (h.recent l hD).symm, fun k hD => (h.version k hD).symm, fun n hD => (h.sets n hD).symm⟩

theorem Agree.trans {D : List Cell} {s t u : State} (h : Agree D s t) (h' : Agree D t u) :
    Agree D s u :=
  ⟨fun hD => (h.mark hD).trans (h'.mark hD), fun hD => (h.connmark hD).trans (h'.connmark hD),
    fun b hD => (h.tokens b hD).trans (h'.tokens b hD),
    fun l hD => (h.recent l hD).trans (h'.recent l hD),
    fun k hD => (h.version k hD).trans (h'.version k hD),
    fun n hD => (h.sets n hD).trans (h'.sets n hD)⟩

def disjoint (cells D : List Cell) : Bool := cells.all fun c => !D.contains c

def within (cells D : List Cell) : Bool := cells.all fun c => D.contains c

/-- A condition that reads no cell of `D` has the same result in states that agree. -/
theorem Cond.holds_agree {c : Cond} {D : List Cell} {p : Packet} {s t : State}
    (hReads : disjoint c.reads D = true) (h : Agree D s t) : c.holds p s = c.holds p t := by
  rcases c with ⟨negated, test⟩
  have key : test.holds p s = test.holds p t := by
    cases test <;> try rfl
    case recent op _ _ _ _ _ _ =>
      cases op <;> first
        | rfl
        | (simp only [Cond.reads, disjoint, List.all_cons, List.all_nil, Bool.and_true,
            Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hReads
           simp only [Match.holds, h.recent _ hReads])
    all_goals
      simp only [Cond.reads, disjoint, List.all_cons, List.all_nil, Bool.and_true,
        Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hReads
      first
        | simp only [Match.holds, h.mark hReads]
        | simp only [Match.holds, h.connmark hReads]
        | simp only [Match.holds, h.tokens _ hReads]
        | simp only [Match.holds, h.version _ hReads]
        | simp only [Match.holds, h.sets _ hReads]
  simp only [Cond.holds, key]

theorem State.setRecent_agree {D : List Cell} {s t : State} (h : Agree D s t) (l a : Nat)
    (when1 when2 : Bool) (e1 e2 : RecentEntry)
    (hSame : Cell.recent l ∉ D → when1 = when2 ∧ e1 = e2) :
    Agree D (s.setRecent l a when1 e1) (t.setRecent l a when2 e2) := by
  refine ⟨h.mark, h.connmark, h.tokens, fun l' hD => ?_, h.version, h.sets⟩
  funext a'
  simp only [State.setRecent, h.recent l' hD]
  by_cases hl : l' = l
  · obtain ⟨h1, h2⟩ := hSame (hl ▸ hD)
    rw [h1, h2]
  · simp [hl]

/-- Such a condition keeps the states in agreement. -/
theorem Cond.after_agree {c : Cond} {D : List Cell} {p : Packet} {s t : State}
    (hReads : disjoint c.reads D = true) (h : Agree D s t) : Agree D (c.after p s) (c.after p t) := by
  have hHolds := Cond.holds_agree (p := p) hReads h
  rcases c with ⟨negated, test⟩
  cases test <;> try exact h
  case limit b =>
    refine ⟨h.mark, h.connmark, fun i hD => ?_, h.recent, h.version, h.sets⟩
    simp only [Cond.after, h.tokens i hD]
  case recent op l dst mask window count ttl =>
    cases op
    · exact h
    · exact State.setRecent_agree h _ _ _ _ _ _ fun hD => ⟨rfl, by rw [h.recent l hD]⟩
    · refine State.setRecent_agree h _ _ _ _ _ _ fun hD => ⟨?_, by rw [h.recent l hD]⟩
      simp only [hHolds, State.hasEntry, h.recent l hD]
    · refine State.setRecent_agree h _ _ _ _ _ _ fun hD => ⟨?_, rfl⟩
      simp only [State.hasEntry, h.recent l hD]
  case opaqueEach i =>
    refine ⟨h.mark, h.connmark, h.tokens, h.recent, fun k hD => ?_, h.sets⟩
    simp only [Cond.after, h.version k hD]

/-- A condition changes only the cells that it writes. -/
theorem Cond.after_within {c : Cond} {D : List Cell} (p : Packet) (s : State)
    (hWrites : within c.writes D = true) : Agree D (c.after p s) s := by
  have hRecent : ∀ l a w e, Cell.recent l ∈ D → Agree D (s.setRecent l a w e) s := by
    intro l a w e hl
    refine ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun l' hD => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    have : l' ≠ l := fun hEq => hD (hEq ▸ hl)
    funext a'
    simp [State.setRecent, this]
  rcases c with ⟨negated, test⟩
  cases test <;> try exact Agree.refl D s
  case limit b =>
    simp only [Cond.writes, within, List.all_cons, List.all_nil, Bool.and_true, List.contains_eq_mem,
      decide_eq_true_eq] at hWrites
    refine ⟨fun _ => rfl, fun _ => rfl, fun i hD => ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    have : i ≠ b := fun hEq => hD (hEq ▸ hWrites)
    simp [Cond.after, this]
  case recent op l dst mask window count ttl =>
    cases op <;> first
      | exact Agree.refl D s
      | (simp only [Cond.writes, within, List.all_cons, List.all_nil, Bool.and_true,
          List.contains_eq_mem, decide_eq_true_eq] at hWrites
         exact hRecent _ _ _ _ hWrites)
  case opaqueEach i =>
    simp only [Cond.writes, within, List.all_cons, List.all_nil, Bool.and_true, List.contains_eq_mem,
      decide_eq_true_eq] at hWrites
    refine ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun k hD => ?_, fun _ _ => rfl⟩
    have : k ≠ i := fun hEq => hD (hEq ▸ hWrites)
    simp [Cond.after, this]

/-- The update writes only to `D`, or reads nothing there. -/
def Update.clean (u : Update) (D : List Cell) : Bool := within u.writes D || disjoint u.reads D

theorem Update.apply_agree {u : Update} {D : List Cell} {p : Packet} {s t : State}
    (hClean : u.clean D = true) (h : Agree D s t) : Agree D (u.apply p s) (u.apply p t) := by
  cases u <;>
    simp only [Update.clean, Update.writes, Update.reads, within, disjoint, List.all_cons, List.all_nil,
      Bool.and_true, Bool.or_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_true_eq, decide_eq_false_iff_not] at hClean
  case mark => exact ⟨fun hD => by simp only [Update.apply, h.mark hD], h.connmark, h.tokens, h.recent, h.version, h.sets⟩
  case connmark =>
    exact ⟨h.mark, fun hD => by simp only [Update.apply, h.connmark hD], h.tokens, h.recent, h.version, h.sets⟩
  case saveMark =>
    refine ⟨h.mark, fun hD => ?_, h.tokens, h.recent, h.version, h.sets⟩
    simp only [Update.apply, h.connmark hD, h.mark (hClean.resolve_left hD)]
  case restoreMark =>
    refine ⟨fun hD => ?_, h.connmark, h.tokens, h.recent, h.version, h.sets⟩
    simp only [Update.apply, h.mark hD, h.connmark (hClean.resolve_left hD)]
  case bump =>
    exact ⟨h.mark, h.connmark, h.tokens, h.recent, fun k hD => by simp only [Update.apply, h.version k hD], h.sets⟩
  case setMember =>
    exact ⟨h.mark, h.connmark, h.tokens, h.recent, h.version, fun n hD => by
      funext k; simp only [Update.apply, h.sets n hD]⟩

theorem Update.apply_within {u : Update} {D : List Cell} (p : Packet) (s : State)
    (hWrites : within u.writes D = true) : Agree D (u.apply p s) s := by
  cases u <;>
    simp only [Update.writes, within, List.all_cons, List.all_nil, Bool.and_true, List.contains_eq_mem,
      decide_eq_true_eq] at hWrites
  case mark | restoreMark =>
    exact ⟨fun hD => absurd hWrites hD, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl⟩
  case connmark | saveMark =>
    exact ⟨fun _ => rfl, fun hD => absurd hWrites hD, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl⟩
  case setMember set dims add =>
    refine ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun n hD => ?_⟩
    have : n ≠ set := fun hEq => hD (hEq ▸ hWrites)
    funext k
    simp [Update.apply, this]
  case bump source change =>
    refine ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun k hD => ?_, fun _ _ => rfl⟩
    have : k ≠ source := fun hEq => hD (hEq ▸ hWrites)
    simp [Update.apply, this]

/-! ## 6. Rules without effect, and calls to equal chains -/

/-- The conditions of the rule, and the update of its target, do not read `D`. -/
def Rule.clean (r : Rule) (D : List Cell) : Bool :=
  r.conds.all (fun c => disjoint c.reads D) &&
    match r.target with
    | .update u => u.clean D
    | _ => true

/-- The cells that the rule itself may change; those that a called chain changes are not listed. -/
def Rule.writes (r : Rule) : List Cell :=
  r.conds.flatMap Cond.writes ++
    match r.target with
    | .update u => u.writes
    | _ => []

theorem Rule.matches_agree {r : Rule} {D : List Cell} {p : Packet} {s t : State}
    (hClean : r.clean D = true) (h : Agree D s t) :
    r.matches p s = r.matches p t ∧ Agree D (r.after p s) (r.after p t) := by
  simp only [Rule.clean, Bool.and_eq_true, List.all_eq_true] at hClean
  obtain ⟨hConds, -⟩ := hClean
  unfold Rule.matches Rule.after
  generalize r.conds = conds at hConds
  induction conds generalizing s t with
  | nil => exact ⟨rfl, h⟩
  | cons c rest ih =>
    have hc := hConds c List.mem_cons_self
    have hHolds := Cond.holds_agree (p := p) hc h
    have hAfter := Cond.after_agree (p := p) hc h
    have hRest := ih hAfter fun d hd => hConds d (List.mem_cons_of_mem _ hd)
    simp only [condsHold, condsAfter, hHolds, hRest.1, true_and]
    split
    · exact hRest.2
    · exact hAfter

theorem condsAfter_within {D : List Cell} (p : Packet) {conds : List Cond}
    (h : ∀ c ∈ conds, within c.writes D = true) (s : State) : Agree D (condsAfter p conds s) s := by
  induction conds generalizing s with
  | nil => exact Agree.refl D s
  | cons c rest ih =>
    have hc := Cond.after_within p s (h c List.mem_cons_self)
    simp only [condsAfter]
    split
    · exact (ih (fun d hd => h d (List.mem_cons_of_mem _ hd)) _).trans hc
    · exact hc

theorem Rule.writes_within {r : Rule} {D : List Cell} (h : within r.writes D = true) :
    (∀ c ∈ r.conds, within c.writes D = true) ∧ ∀ u, r.target = .update u → within u.writes D = true := by
  simp only [Rule.writes, within, List.all_append, Bool.and_eq_true] at h
  refine ⟨fun c hc => List.all_eq_true.2 fun x hx =>
    List.all_eq_true.1 h.1 x (List.mem_flatMap.2 ⟨c, hc, hx⟩), fun u hu => ?_⟩
  simpa only [hu, within] using h.2

/-- A condition that never holds keeps the rule from matching. -/
theorem condsHold_false {p : Packet} {conds : List Cond} {c : Cond} (hc : c ∈ conds)
    (h : ∀ s, c.holds p s = false) (s : State) : condsHold p conds s = false := by
  induction conds generalizing s with
  | nil => simp at hc
  | cons d rest ih =>
    rcases List.mem_cons.1 hc with hEq | hMem
    · simp [condsHold, ← hEq, h]
    · simp [condsHold, ih hMem]

theorem condsHold_true {p : Packet} {conds : List Cond} (h : ∀ c ∈ conds, ∀ s, c.holds p s = true)
    (s : State) : condsHold p conds s = true := by
  induction conds generalizing s with
  | nil => rfl
  | cons c rest ih =>
    simp [condsHold, h c List.mem_cons_self, ih fun d hd => h d (List.mem_cons_of_mem _ hd)]

/-- The conditions ahead of the first one that may change the state. -/
def Rule.guard (r : Rule) : List Cond := r.conds.takeWhile fun c => c.writes.isEmpty

theorem Cond.after_of_no_writes {c : Cond} (h : c.writes = []) (p : Packet) (s : State) :
    c.after p s = s := by
  rcases c with ⟨negated, test⟩
  cases test <;> try rfl
  case recent op _ _ _ _ _ _ => cases op <;> first | rfl | simp [Cond.writes] at h
  all_goals simp [Cond.writes] at h

/-- A condition of the guard that never holds keeps the rule from changing the state. -/
theorem Rule.after_of_guard {r : Rule} {p : Packet} {c : Cond} (hc : c ∈ r.guard)
    (h : ∀ s, c.holds p s = false) (s : State) : r.after p s = s := by
  unfold Rule.guard at hc
  unfold Rule.after
  generalize r.conds = conds at hc
  induction conds generalizing s with
  | nil => simp at hc
  | cons d rest ih =>
    rw [List.takeWhile_cons] at hc
    split at hc
    · rename_i hd
      have hAfter : d.after p s = s := Cond.after_of_no_writes (List.isEmpty_iff.1 hd) p s
      simp only [condsAfter, hAfter]
      rcases List.mem_cons.1 hc with hEq | hMem
      · simp [← hEq, h]
      · simp [ih _ hMem]
    · simp at hc

theorem Rule.mem_of_guard {r : Rule} {c : Cond} (hc : c ∈ r.guard) : c ∈ r.conds :=
  (List.takeWhile_prefix _).subset hc

/-- The results have the same verdict, and states that agree. -/
def Result.agree (D : List Cell) (x y : Result) : Prop := x.1 = y.1 ∧ Agree D x.2 y.2

theorem Agree.mono {D E : List Cell} (hSub : ∀ c ∈ D, c ∈ E) {s t : State} (h : Agree D s t) :
    Agree E s t :=
  ⟨fun hE => h.mark fun hD => hE (hSub _ hD), fun hE => h.connmark fun hD => hE (hSub _ hD),
    fun b hE => h.tokens b fun hD => hE (hSub _ hD), fun l hE => h.recent l fun hD => hE (hSub _ hD),
    fun k hE => h.version k fun hD => hE (hSub _ hD), fun n hE => h.sets n fun hD => hE (hSub _ hD)⟩

/-- From states that agree except on `D`, the two evaluations give the same verdict, and states
    that agree except on `E`. -/
def Similar (D E : List Cell) (f g : State → Result) : Prop :=
  ∀ s t, Agree D s t → Result.agree E (f s) (g t)

theorem Similar.symm {D E : List Cell} {f g : State → Result} (h : Similar D E f g) :
    Similar D E g f :=
  fun s t hst => ⟨(h t s hst.symm).1.symm, (h t s hst.symm).2.symm⟩

theorem Similar.trans {D E : List Cell} {f g k : State → Result} (h : Similar D E f g)
    (h' : Similar D E g k) : Similar D E f k :=
  fun s t hst =>
    ⟨(h s t hst).1.trans (h' t t (Agree.refl D t)).1, (h s t hst).2.trans (h' t t (Agree.refl D t)).2⟩

theorem Similar.mono {D D' E E' : List Cell} {f g : State → Result} (h : Similar D E f g)
    (hD : ∀ c ∈ D', c ∈ D) (hE : ∀ c ∈ E, c ∈ E') : Similar D' E' f g :=
  fun s t hst => ⟨(h s t (hst.mono hD)).1, (h s t (hst.mono hD)).2.mono hE⟩

theorem Similar.none (D : List Cell) : Similar D D (fun t => (none, t)) (fun t => (none, t)) :=
  fun _ _ h => ⟨rfl, h⟩

/-- The rule has no effect on `p`, except on the cells of `D`: evaluation goes on with the next
    rule. -/
def Rule.passes (r : Rule) (D : List Cell) (call : ChainName → State → Result) (p : Packet) : Prop :=
  ∀ s, if r.matches p s = true then
      r.target.resumes = true ∧ (r.target.result call p (r.after p s)).1 = none ∧
        Agree D (r.target.result call p (r.after p s)).2 s
    else Agree D (r.after p s) s

theorem evalTail_pass {D F : List Cell} {call : ChainName → State → Result} {r : Rule} {p : Packet}
    (h : r.passes D call p) {rest : List Rule} {tail g : State → Result}
    (hRest : Similar D F (evalTail call rest tail p) g) :
    Similar D F (evalTail call (r :: rest) tail p) g := by
  intro s t hst
  have hs := h s
  rw [evalTail_cons]
  split at hs
  · rename_i hMatch
    obtain ⟨hResumes, hNone, hState⟩ := hs
    simp only [hMatch, hResumes, hNone, Option.isNone_none, Bool.and_true, ↓reduceIte]
    exact hRest _ _ (hState.trans hst)
  · rename_i hMatch
    simp only [hMatch, Bool.false_eq_true, ↓reduceIte]
    exact hRest _ _ (hs.trans hst)

theorem evalTail_all_pass {D : List Cell} {call : ChainName → State → Result} {rules : List Rule}
    {p : Packet} (h : ∀ r ∈ rules, r.passes D call p) :
    Similar D D (evalTail call rules (fun t => (none, t)) p) (fun t => (none, t)) := by
  induction rules with
  | nil => exact Similar.none D
  | cons r rest ih =>
    exact evalTail_pass (h r List.mem_cons_self) (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

/-- A rule that does not read `D` acts alike in states that agree except on `D`, if the chain that
    it calls does, or if it never matches. The called chains may extend `D` to `E`. -/
theorem evalTail_cons_similar {D E F : List Cell} {call1 call2 : ChainName → State → Result}
    {r : Rule} {p : Packet} (hDE : ∀ c ∈ D, c ∈ E) (hEF : ∀ c ∈ E, c ∈ F) (hClean : r.clean D = true)
    (hCall : (∀ n, r.target.callee = some n → Similar D E (call1 n) (call2 n)) ∨
      ∀ s, r.matches p s = false)
    {rest1 rest2 : List Rule} {tail1 tail2 : State → Result}
    (hRest : Similar E F (evalTail call1 rest1 tail1 p) (evalTail call2 rest2 tail2 p)) :
    Similar D F (evalTail call1 (r :: rest1) tail1 p) (evalTail call2 (r :: rest2) tail2 p) := by
  intro s t hst
  obtain ⟨hMatch, hAfter⟩ := Rule.matches_agree (p := p) hClean hst
  rw [evalTail_cons, evalTail_cons, hMatch]
  rcases hCall with hCall | hNever
  · have hResult : Result.agree E (r.target.result call1 p (r.after p s))
        (r.target.result call2 p (r.after p t)) := by
      cases hTarget : r.target <;> first
        | exact ⟨rfl, hAfter.mono hDE⟩
        | exact hCall _ (by rw [hTarget]; rfl) _ _ hAfter
        | (simp only [Rule.clean, hTarget, Bool.and_eq_true] at hClean
           exact ⟨rfl, (Update.apply_agree hClean.2 hAfter).mono hDE⟩)
    rw [hResult.1]
    split
    · split
      · exact hRest _ _ hResult.2
      · exact ⟨hResult.1, hResult.2.mono hEF⟩
    · exact hRest _ _ (hAfter.mono hDE)
  · simp only [hNever, Bool.false_eq_true, ↓reduceIte]
    exact hRest _ _ (hAfter.mono hDE)

theorem evalTail_similar {D : List Cell} {call1 call2 : ChainName → State → Result}
    {rules : List Rule} {p : Packet}
    (h : ∀ r ∈ rules, r.clean D = true ∧
      ((∀ n, r.target.callee = some n → Similar D D (call1 n) (call2 n)) ∨ ∀ s, r.matches p s = false))
    {tail1 tail2 : State → Result} (hTail : Similar D D tail1 tail2) :
    Similar D D (evalTail call1 rules tail1 p) (evalTail call2 rules tail2 p) := by
  induction rules with
  | nil => exact hTail
  | cons r rest ih =>
    obtain ⟨hClean, hCall⟩ := h r List.mem_cons_self
    exact evalTail_cons_similar (fun _ h => h) (fun _ h => h) hClean hCall
      (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

/-- Rules without effect can be left out, if the other ones do not read what they change. -/
theorem evalTail_filter {D F : List Cell} {call1 call2 : ChainName → State → Result}
    (hDF : ∀ c ∈ D, c ∈ F) (keep : Rule → Bool) {rules : List Rule} {p : Packet}
    (hDrop : ∀ r ∈ rules, keep r = false → r.passes D call1 p)
    (hKeep : ∀ r ∈ rules, keep r = true → r.clean D = true ∧
      ((∀ n, r.target.callee = some n → Similar D D (call1 n) (call2 n)) ∨ ∀ s, r.matches p s = false))
    {tail1 tail2 : State → Result} (hTail : Similar D F tail1 tail2) :
    Similar D F (evalTail call1 rules tail1 p) (evalTail call2 (rules.filter keep) tail2 p) := by
  induction rules with
  | nil => exact hTail
  | cons r rest ih =>
    have ih := ih (fun r hr => hDrop r (List.mem_cons_of_mem _ hr))
      (fun r hr => hKeep r (List.mem_cons_of_mem _ hr))
    cases hr : keep r with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hr])]
      exact evalTail_pass (hDrop r List.mem_cons_self hr) ih
    | true =>
      rw [List.filter_cons_of_pos hr]
      obtain ⟨hClean, hCall⟩ := hKeep r List.mem_cons_self hr
      exact evalTail_cons_similar (fun _ h => h) hDF hClean hCall ih

/-- The target gives no verdict and calls no chain. -/
def Target.silent : Target → Bool
  | .continue | .update _ => true
  | _ => false

/-- A rule with a silent target passes, if what it writes is in `D`. -/
theorem Rule.passes_of_silent {r : Rule} {D : List Cell} (call : ChainName → State → Result)
    (p : Packet) (hTarget : r.target.silent = true) (hWrites : within r.writes D = true) :
    r.passes D call p := by
  intro s
  obtain ⟨hConds, hUpdate⟩ := Rule.writes_within hWrites
  have hAfter : Agree D (r.after p s) s := condsAfter_within p hConds s
  split
  · cases hEq : r.target <;> simp only [hEq, Target.silent, Bool.false_eq_true] at hTarget
    · exact ⟨rfl, rfl, hAfter⟩
    · exact ⟨rfl, rfl, (Update.apply_within p _ (hUpdate _ hEq)).trans hAfter⟩
  · exact hAfter

/-- A rule that never matches passes, if what it writes is in `D`. -/
theorem Rule.passes_of_never {r : Rule} {D : List Cell} (call : ChainName → State → Result)
    {p : Packet} (hNever : ∀ s, r.matches p s = false) (hWrites : within r.writes D = true) :
    r.passes D call p := by
  intro s
  simp only [hNever, Bool.false_eq_true, ↓reduceIte]
  exact condsAfter_within p (Rule.writes_within hWrites).1 s

/-- A rule stopped by its guard passes, whatever it writes. -/
theorem Rule.passes_of_guard {r : Rule} (D : List Cell) (call : ChainName → State → Result)
    {p : Packet} (h : ∃ c ∈ r.guard, ∀ s, c.holds p s = false) : r.passes D call p := by
  obtain ⟨c, hc, hFalse⟩ := h
  intro s
  have hNever : r.matches p s = false := condsHold_false (Rule.mem_of_guard hc) hFalse s
  simp only [hNever, Bool.false_eq_true, ↓reduceIte, Rule.after_of_guard hc hFalse s]
  exact Agree.refl D s

/-! ## 7. Regions of packets -/

/-- The packets of one protocol, to one destination port, from the source range `src` minus the
    range `except`. -/
structure Region where
  src    : Interval
  except : Option Interval := none
  port   : Nat
  proto  : Nat

def Region.mem (g : Region) (p : Packet) : Prop :=
  (g.src.lo ≤ p.srcIp ∧ p.srcIp ≤ g.src.hi) ∧
  (∀ e, g.except = some e → ¬ (e.lo ≤ p.srcIp ∧ p.srcIp ≤ e.hi)) ∧
  p.dstPort = g.port ∧ p.proto = g.proto

/-- Sufficient test that `c` is false for every packet of the region, in every state. A kind of
    condition that the region says nothing about gives `false`, which concludes nothing. -/
def Cond.cannotHold (c : Cond) (g : Region) : Bool :=
  match c.negated, c.test with
  | false, .srcRange r =>
    decide (r.hi < g.src.lo ∨ g.src.hi < r.lo ∨ r.hi < r.lo) ||
      g.except.any (fun e => decide (e.lo ≤ r.lo ∧ r.hi ≤ e.hi))
  | true, .srcRange r => decide (r.lo ≤ g.src.lo ∧ g.src.hi ≤ r.hi)
  | false, .dstPorts rs => !rs.any (fun r => r.contains g.port)
  | true, .dstPorts rs => rs.any (fun r => r.contains g.port)
  | true, .eitherPorts rs => rs.any (fun r => r.contains g.port)
  | false, .proto n => decide (g.proto ≠ n)
  | true, .proto n => decide (g.proto = n)
  | true, .recent .set .. => true
  | _, _ => false

theorem Cond.cannotHold_sound (c : Cond) (g : Region) (p : Packet)
    (h : c.cannotHold g = true) (hMem : g.mem p) (s : State) : c.holds p s = false := by
  obtain ⟨⟨hLo, hHi⟩, hExcept, hPort, hProto⟩ := hMem
  rcases c with ⟨negated, test⟩
  cases negated <;> cases test <;> try (simp [Cond.cannotHold] at h; done)
  case true.recent op _ _ _ _ _ _ =>
    cases op <;> first | rfl | (simp [Cond.cannotHold] at h; done)
  all_goals simp only [Cond.cannotHold] at h
  all_goals simp only [Cond.holds, Match.holds, Bool.false_eq_true, ↓reduceIte, hPort, hProto]
  · simp only [Bool.or_eq_true, decide_eq_true_eq, Option.any_eq_true] at h
    simp only [Interval.contains, decide_eq_false_iff_not]
    rcases h with h | ⟨e, hEq, hIn⟩
    · omega
    · have := hExcept e hEq
      omega
  · exact Bool.not_eq_true' _ ▸ h
  · simpa using h
  · simp only [decide_eq_true_eq] at h
    simp only [Interval.contains, Bool.not_eq_false', decide_eq_true_eq]
    omega
  · simpa using h
  · simp only [List.any_eq_true] at h
    obtain ⟨r, hr, hc⟩ := h
    simp only [Bool.not_eq_false', List.any_eq_true, Bool.or_eq_true]
    exact ⟨r, hr, .inr hc⟩
  · simpa using h

theorem Cond.negate_holds (c : Cond) (p : Packet) (s : State) : c.negate.holds p s = !c.holds p s := by
  rcases c with ⟨negated, test⟩
  cases negated <;> simp [Cond.negate, Cond.holds]

/-- Sufficient test that the rule matches no packet of the region. -/
def Rule.cannotMatch (r : Rule) (g : Region) : Bool :=
  r.conds.any (fun c => c.cannotHold g)

theorem Rule.cannotMatch_sound (r : Rule) (g : Region) (p : Packet)
    (h : r.cannotMatch g = true) (hMem : g.mem p) (s : State) : r.matches p s = false := by
  simp only [Rule.cannotMatch, List.any_eq_true] at h
  obtain ⟨c, hc, hFalse⟩ := h
  exact condsHold_false hc (Cond.cannotHold_sound c g p hFalse hMem) s

/-- Sufficient test that the rule matches every packet of the region. -/
def Rule.alwaysMatches (r : Rule) (g : Region) : Bool :=
  r.conds.all (fun c => c.negate.cannotHold g)

theorem Rule.alwaysMatches_sound (r : Rule) (g : Region) (p : Packet)
    (h : r.alwaysMatches g = true) (hMem : g.mem p) (s : State) : r.matches p s = true := by
  simp only [Rule.alwaysMatches, List.all_eq_true] at h
  refine condsHold_true (fun c hc s => ?_) s
  have := Cond.cannotHold_sound _ g p (h c hc) hMem s
  simpa [Cond.negate_holds] using this

/-- A rule without effect inside the region, except on the cells of `D`: its guard stops it, or it
    cannot decide and writes only to `D`. -/
def Rule.inertOn (r : Rule) (g : Region) (D : List Cell) : Bool :=
  r.guard.any (fun c => c.cannotHold g) ||
    ((r.target.silent || r.cannotMatch g) && within r.writes D)

theorem Rule.inertOn_sound {r : Rule} {g : Region} {D : List Cell} {p : Packet}
    (h : r.inertOn g D = true) (hMem : g.mem p) (call : ChainName → State → Result) :
    r.passes D call p := by
  simp only [Rule.inertOn, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h
  rcases h with ⟨c, hc, hFalse⟩ | ⟨hSilent | hCannot, hWrites⟩
  · exact Rule.passes_of_guard D call ⟨c, hc, Cond.cannotHold_sound c g p hFalse hMem⟩
  · exact Rule.passes_of_silent call p hSilent hWrites
  · exact Rule.passes_of_never call (Rule.cannotMatch_sound r g p hCannot hMem) hWrites

/-- The ruleset without the rules that have no effect inside the region, except on `D`. -/
def Chains.relevant (chains : Chains) (g : Region) (D : List Cell) : Chains :=
  chains.map fun c => (c.1, c.2.filter fun r => !r.inertOn g D)

theorem Chains.rules_relevant (chains : Chains) (g : Region) (D : List Cell) (n : ChainName) :
    (chains.relevant g D).rules n = (chains.rules n).filter fun r => !r.inertOn g D := by
  induction chains with
  | nil => rfl
  | cons c rest ih =>
    obtain ⟨name, rules⟩ := c
    simp only [Chains.relevant, Chains.rules, List.map_cons, List.lookup_cons] at ih ⊢
    cases n == name with
    | true => rfl
    | false => exact ih

/-- No rule reads the cells of `D`. -/
def Chains.clean (chains : Chains) (D : List Cell) : Bool :=
  chains.all fun c => c.2.all fun r => r.clean D

theorem Chains.clean_rules {chains : Chains} {D : List Cell} (h : chains.clean D = true)
    (n : ChainName) : ∀ r ∈ chains.rules n, r.clean D = true := by
  induction chains with
  | nil => intro r hr; simp [Chains.rules] at hr
  | cons c rest ih =>
    obtain ⟨name, rules⟩ := c
    simp only [Chains.clean, List.all_cons, Bool.and_eq_true] at h ih
    simp only [Chains.rules, List.lookup_cons] at ih ⊢
    cases n == name with
    | true => exact List.all_eq_true.1 h.1
    | false => exact ih h.2

/-- Inside the region, the rules without effect there can be left out of every chain, if those
    that remain do not read what they change. -/
theorem evalRuleset_relevant (chains : Chains) (depth : Nat) (main : ChainName) (policy : Action)
    (g : Region) (D : List Cell) (p : Packet) (hMem : g.mem p)
    (hClean : (chains.relevant g D).clean D = true) :
    evalRuleset chains depth main policy p =
      evalRuleset (chains.relevant g D) depth main policy p := by
  have key : ∀ fuel n,
      Similar D D (evalCalled chains p fuel n) (evalCalled (chains.relevant g D) p fuel n) := by
    intro fuel
    induction fuel with
    | zero => intro n; exact Similar.none D
    | succ fuel ih =>
      intro n
      have hRules := Chains.clean_rules hClean n
      show Similar D D (evalTail _ (chains.rules n) _ p) (evalTail _ ((chains.relevant g D).rules n) _ p)
      rw [Chains.rules_relevant] at hRules ⊢
      refine evalTail_filter (fun _ h => h) _ (fun r _ hDrop => ?_) (fun r hr hKeep => ?_) (Similar.none D)
      · exact Rule.inertOn_sound (by simpa using hDrop) hMem _
      · exact ⟨hRules r (List.mem_filter.2 ⟨hr, hKeep⟩), .inl fun m _ => ih m⟩
  rw [evalRuleset_eq, evalRuleset_eq, (key _ _ _ _ (Agree.refl D _)).1]

/-! ## 8. One action on a whole region -/

/-- What is known of the result of some rules for the packets of a region, given an action:
    every packet gets the action, every packet gets the action or no verdict, or nothing. -/
inductive Coverage where
  | always
  | orNone
  | unknown
  deriving DecidableEq, Repr

def Coverage.sound (c : Coverage) (action : Action) (result : Option Action) : Prop :=
  match c with
  | .always => result = some action
  | .orNone => result = none ∨ result = some action
  | .unknown => True

theorem Coverage.sound_action (c : Coverage) (action : Action) : c.sound action (some action) := by
  cases c <;> simp [Coverage.sound]

def Target.coverage (call : ChainName → Coverage) (action : Action) : Target → Coverage
  | .accept => if action = .accept then .always else .unknown
  | .drop => if action = .drop then .always else .unknown
  | .reject => if action = .reject then .always else .unknown
  | .continue | .update _ | .return => .orNone
  | .jump name | .goto name => call name

/-- Linear-time abstract evaluation of rules on a region; each rule is visited once. Conditions
    that read the state count as unknown, so the result holds in every state. -/
def coverage (call : ChainName → Coverage) (action : Action) (g : Region) :
    List Rule → Coverage
  | [] => .orNone
  | r :: rest =>
    if r.cannotMatch g then coverage call action g rest
    else
      match r.target.coverage call action with
      | .unknown => .unknown
      | .always => if r.alwaysMatches g then .always else coverage call action g rest
      | .orNone =>
        if r.target.resumes then coverage call action g rest
        else if r.alwaysMatches g then .orNone
        else
          match coverage call action g rest with
          | .unknown => .unknown
          | _ => .orNone

def coverageCalled (chains : Chains) (action : Action) (g : Region) : Nat → ChainName → Coverage
  | 0, _ => .orNone
  | depth + 1, name => coverage (coverageCalled chains action g depth) action g (chains.rules name)

theorem Target.coverage_sound {callC : ChainName → Coverage} {call : ChainName → State → Result}
    {action : Action} (hCall : ∀ n s, (callC n).sound action (call n s).1) (t : Target) (p : Packet)
    (s : State) : (t.coverage callC action).sound action (t.result call p s).1 := by
  cases t <;> first
    | exact hCall _ _
    | exact .inl rfl
    | (cases action <;> simp [Target.coverage, Target.result, Coverage.sound])

theorem coverage_sound {callC : ChainName → Coverage} {call : ChainName → State → Result}
    {action : Action} {g : Region} {p : Packet} (hCall : ∀ n s, (callC n).sound action (call n s).1)
    (hMem : g.mem p) (rules : List Rule) : ∀ s,
    (coverage callC action g rules).sound action (evalTail call rules (fun t => (none, t)) p s).1 := by
  induction rules with
  | nil => intro s; exact .inl rfl
  | cons r rest ih =>
    intro s
    have hTarget := Target.coverage_sound hCall r.target p (r.after p s)
    rw [evalTail_verdict_cons]
    unfold coverage
    by_cases hCannot : r.cannotMatch g = true
    · simpa [hCannot, Rule.cannotMatch_sound r g p hCannot hMem s] using ih _
    simp only [hCannot, Bool.false_eq_true, ↓reduceIte]
    cases hC : r.target.coverage callC action with
    | unknown => trivial
    | always =>
      rw [hC] at hTarget
      have hResult : (r.target.result call p (r.after p s)).1 = some action := hTarget
      by_cases hAlways : r.alwaysMatches g = true
      · simp [hAlways, Rule.alwaysMatches_sound r g p hAlways hMem s, hResult, Coverage.sound]
      · simp only [hAlways, Bool.false_eq_true, ↓reduceIte, hResult]
        cases r.matches p s <;> cases r.target.resumes <;>
          simp [ih, Coverage.sound_action]
    | orNone =>
      rw [hC] at hTarget
      cases hResumes : r.target.resumes with
      | true =>
        simp only [↓reduceIte]
        rcases hTarget with h | h <;> rw [h] <;> cases r.matches p s <;>
          simp [ih, Coverage.sound_action]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hAlways : r.alwaysMatches g = true
        · simp only [hAlways, Rule.alwaysMatches_sound r g p hAlways hMem s, ↓reduceIte]
          exact hTarget
        · simp only [hAlways, Bool.false_eq_true, ↓reduceIte]
          have ih := ih (r.after p s)
          cases hRest : coverage callC action g rest with
          | unknown => trivial
          | always =>
            rw [hRest] at ih
            cases r.matches p s
            · exact .inr ih
            · exact hTarget
          | orNone =>
            rw [hRest] at ih
            cases r.matches p s
            · exact ih
            · exact hTarget

theorem coverageCalled_sound (chains : Chains) (action : Action) (g : Region) (p : Packet)
    (hMem : g.mem p) : ∀ depth n s,
    (coverageCalled chains action g depth n).sound action (evalCalled chains p depth n s).1 := by
  intro depth
  induction depth with
  | zero => intro n s; exact .inl rfl
  | succ depth ih => intro n s; exact coverage_sound ih hMem _ s

/-- Sufficient test that the ruleset gives `action` to every packet of the region. -/
def rulesetAlways (chains : Chains) (depth : Nat) (main : ChainName) (policy action : Action)
    (g : Region) : Bool :=
  match coverageCalled chains action g (depth + 1) main with
  | .always => true
  | .orNone => decide (policy = action)
  | .unknown => false

theorem evalChain_always (chains : Chains) (depth : Nat) (main : ChainName)
    (policy action : Action) (g : Region) (p : Packet)
    (h : rulesetAlways chains depth main policy action g = true) (hMem : g.mem p) :
    evalRuleset chains depth main policy p = action := by
  have hSound := coverageCalled_sound chains action g p hMem (depth + 1) main p.initial
  rw [evalRuleset_eq]
  unfold rulesetAlways at h
  cases hC : coverageCalled chains action g (depth + 1) main with
  | always =>
    rw [hC] at hSound
    rw [show (evalCalled chains p (depth + 1) main p.initial).1 = some action from hSound]
    rfl
  | orNone =>
    rw [hC] at hSound h
    have hPolicy : policy = action := by simpa using h
    rcases hSound with hNone | hSome
    · rw [hNone]; exact hPolicy
    · rw [hSome]; rfl
  | unknown => simp [hC] at h

/-- Security invariant: every valid packet to `(port, proto)` from outside `except` gets `action`. -/
theorem evalChain_invariant_decide (chains : Chains) (depth : Nat) (main : ChainName)
    (policy action : Action) (port proto : Nat) (except : Option Interval) (p : Packet)
    (hValid : p.valid) (hPort : p.dstPort = port) (hProto : p.proto = proto)
    (hExcept : ∀ e, except = some e → ¬ (e.lo ≤ p.srcIp ∧ p.srcIp ≤ e.hi))
    (h : rulesetAlways chains depth main policy action
      { src := ⟨0, 4294967295⟩, except := except, port := port, proto := proto } = true) :
    evalRuleset chains depth main policy p = action :=
  evalChain_always chains depth main policy action _ p h
    ⟨⟨Nat.zero_le _, Nat.le_of_lt_succ hValid.1.1⟩, hExcept, hPort, hProto⟩

/-! ## 9. Changes confined to a window of some chains -/

/-- A chain in V1 and V2: `pre ++ old ++ post` becomes `pre ++ new ++ post`. In a chain that does
    not change, both windows are empty. A chain missing from one version is empty there. -/
structure ChainPatch where
  name : ChainName
  pre  : List Rule := []
  old  : List Rule := []
  new  : List Rule := []
  post : List Rule := []

/-- The ruleset in which the window of each chain holds the rules that `window` gives. -/
def chainsWith (patches : List ChainPatch) (window : ChainPatch → List Rule) : Chains :=
  patches.map fun c => (c.name, c.pre ++ (window c ++ c.post))

def chainsBefore (patches : List ChainPatch) : Chains := chainsWith patches ChainPatch.old

def chainsAfter (patches : List ChainPatch) : Chains := chainsWith patches ChainPatch.new

theorem rules_chainsWith (patches : List ChainPatch) (n : ChainName) :
    (∀ window, (chainsWith patches window).rules n = []) ∨
    (∃ c ∈ patches, c.name = n ∧
      ∀ window, (chainsWith patches window).rules n = c.pre ++ (window c ++ c.post)) := by
  induction patches with
  | nil => exact .inl fun _ => rfl
  | cons c rest ih =>
    simp only [chainsWith, Chains.rules, List.map_cons, List.lookup_cons] at ih ⊢
    cases hName : n == c.name with
    | true => exact .inr ⟨c, List.mem_cons_self, (beq_iff_eq.1 hName).symm, fun _ => rfl⟩
    | false =>
      rcases ih with h | ⟨d, hd, h⟩
      · exact .inl h
      · exact .inr ⟨d, List.mem_cons_of_mem _ hd, h⟩

/-- Two versions give similar results to the chains that satisfy `Q`, if each of these chains
    does whenever the chains that satisfy `Q` are similar with less fuel. -/
theorem evalCalled_similar (patches : List ChainPatch) (D : List Cell) (Q : ChainName → Prop)
    (p : Packet)
    (h : ∀ c ∈ patches, Q c.name → ∀ fuel,
      (∀ n, Q n → Similar D D (evalCalled (chainsBefore patches) p fuel n)
        (evalCalled (chainsAfter patches) p fuel n)) →
      Similar D D
        (evalTail (evalCalled (chainsBefore patches) p fuel) (c.pre ++ (c.old ++ c.post))
          (fun t => (none, t)) p)
        (evalTail (evalCalled (chainsAfter patches) p fuel) (c.pre ++ (c.new ++ c.post))
          (fun t => (none, t)) p)) :
    ∀ fuel n, Q n → Similar D D (evalCalled (chainsBefore patches) p fuel n)
      (evalCalled (chainsAfter patches) p fuel n) := by
  intro fuel
  induction fuel with
  | zero => intro n _; exact Similar.none D
  | succ fuel ih =>
    intro n hn
    show Similar D D (evalTail _ ((chainsBefore patches).rules n) _ p)
      (evalTail _ ((chainsAfter patches).rules n) _ p)
    rcases rules_chainsWith patches n with hNone | ⟨c, hc, hName, hRules⟩
    · rw [chainsBefore, chainsAfter, hNone, hNone]; exact Similar.none D
    · rw [show (chainsBefore patches).rules n = _ from hRules _,
        show (chainsAfter patches).rules n = _ from hRules _]
      exact h c hc (hName ▸ hn) fuel ih

/-- Changed windows that evaluate alike, with the same effect on the state, whatever the called
    chains and the later rules give, preserve the decision. The rules around the windows are never
    unfolded. A window that changes the state in another way needs `evalChain_same_outside`, which
    checks who reads it, or the evaluation of the whole chains. -/
theorem evalChain_window_congr (patches : List ChainPatch) (depth : Nat) (main : ChainName)
    (policy : Action) (p : Packet)
    (h : ∀ c ∈ patches, ∀ call tail s, evalTail call c.old tail p s = evalTail call c.new tail p s) :
    evalRuleset (chainsBefore patches) depth main policy p =
      evalRuleset (chainsAfter patches) depth main policy p := by
  have key : ∀ fuel n, evalCalled (chainsBefore patches) p fuel n =
      evalCalled (chainsAfter patches) p fuel n := by
    intro fuel
    induction fuel with
    | zero => intro n; rfl
    | succ fuel ih =>
      intro n
      funext s
      simp only [evalCalled]
      rw [show evalCalled (chainsBefore patches) p fuel = evalCalled (chainsAfter patches) p fuel from
        funext ih]
      rcases rules_chainsWith patches n with hNone | ⟨c, hc, -, hRules⟩
      · rw [chainsBefore, chainsAfter, hNone, hNone]
      · rw [show (chainsBefore patches).rules n = _ from hRules _,
          show (chainsAfter patches).rules n = _ from hRules _]
        simp only [evalTail_append_fun]
        exact congrArg (fun tail => evalTail _ c.pre tail p s) (funext (h c hc _ _))
  rw [evalRuleset_eq, evalRuleset_eq, key]

/-! ## 10. Non-regression outside a region -/

/-- Sufficient test that no packet outside the region, given by a source range, a destination port
    and a protocol, satisfies all the conditions. -/
def onlyInside (conds : List Cond) (src : Interval) (port proto : Nat) : Bool :=
  conds.any (fun c => match c.negated, c.test with
    | false, .srcRange s => decide (src.lo ≤ s.lo ∧ s.hi ≤ src.hi)
    | _, _ => false) &&
  conds.any (fun c => match c.negated, c.test with
    | false, .dstPorts rs => rs.all (fun s => decide (s.lo = port ∧ s.hi = port))
    | _, _ => false) &&
  conds.any (fun c => match c.negated, c.test with
    | false, .proto n => decide (n = proto)
    | _, _ => false)

theorem onlyInside_sound {conds : List Cond} {src : Interval} {port proto : Nat} {p : Packet}
    (h : onlyInside conds src port proto = true)
    (hOut : ¬ (src.lo ≤ p.srcIp ∧ p.srcIp ≤ src.hi ∧ p.dstPort = port ∧ p.proto = proto)) :
    ∃ c ∈ conds, ∀ s, c.holds p s = false := by
  simp only [onlyInside, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨n1, t1⟩, hm1, h1⟩, ⟨n2, t2⟩, hm2, h2⟩, ⟨n3, t3⟩, hm3, h3⟩ := h
  cases n1 <;> cases t1 <;> try (simp at h1; done)
  cases n2 <;> cases t2 <;> try (simp at h2; done)
  cases n3 <;> cases t3 <;> try (simp at h3; done)
  simp only [decide_eq_true_eq, List.all_eq_true] at h1 h2 h3
  by_cases hSrc : src.lo ≤ p.srcIp ∧ p.srcIp ≤ src.hi
  · by_cases hPort : p.dstPort = port
    · refine ⟨_, hm3, fun s => ?_⟩
      simp only [Cond.holds, Match.holds, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
      omega
    · refine ⟨_, hm2, fun s => ?_⟩
      simp only [Cond.holds, Match.holds, Bool.false_eq_true, ↓reduceIte, List.any_eq_false,
        Interval.contains, decide_eq_true_eq]
      intro r hr
      have := h2 r hr
      omega
  · refine ⟨_, hm1, fun s => ?_⟩
    simp only [Cond.holds, Match.holds, Interval.contains, Bool.false_eq_true, ↓reduceIte,
      decide_eq_false_iff_not]
    omega

theorem Rule.never_outside {r : Rule} {src : Interval} {port proto : Nat} {p : Packet}
    (h : onlyInside r.conds src port proto = true)
    (hOut : ¬ (src.lo ≤ p.srcIp ∧ p.srcIp ≤ src.hi ∧ p.dstPort = port ∧ p.proto = proto))
    (s : State) : r.matches p s = false := by
  obtain ⟨c, hc, hFalse⟩ := onlyInside_sound h hOut
  exact condsHold_false hc hFalse s

/-- Sufficient test that the rule has no effect outside the region, except on the cells of `D`: its
    guard holds only inside, or it writes only to `D` and its target never decides, it matches only
    inside, or it jumps to a chain whose rules all have no effect outside. -/
def Rule.quietOutside (chains : Chains) (src : Interval) (port proto : Nat) (D : List Cell) :
    Nat → Rule → Bool
  | 0, r =>
    onlyInside r.guard src port proto ||
      (within r.writes D && (r.target.silent || onlyInside r.conds src port proto))
  | depth + 1, r =>
    onlyInside r.guard src port proto ||
      (within r.writes D && (r.target.silent || onlyInside r.conds src port proto ||
        match r.target with
        | .jump name => (chains.rules name).all (Rule.quietOutside chains src port proto D depth)
        | _ => false))

theorem Rule.quietOutside_sound (chains : Chains) (src : Interval) (port proto : Nat)
    (D : List Cell) (p : Packet)
    (hOut : ¬ (src.lo ≤ p.srcIp ∧ p.srcIp ≤ src.hi ∧ p.dstPort = port ∧ p.proto = proto)) :
    ∀ depth r, Rule.quietOutside chains src port proto D depth r = true →
      ∀ fuel, r.passes D (evalCalled chains p fuel) p := by
  intro depth
  induction depth with
  | zero =>
    intro r h fuel
    simp only [Rule.quietOutside, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hWrites, h | h⟩
    · exact Rule.passes_of_guard D _ (onlyInside_sound h hOut)
    · exact Rule.passes_of_silent _ p h hWrites
    · exact Rule.passes_of_never _ (Rule.never_outside h hOut) hWrites
  | succ depth ih =>
    intro r h fuel
    simp only [Rule.quietOutside, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hWrites, (h | h) | h⟩
    · exact Rule.passes_of_guard D _ (onlyInside_sound h hOut)
    · exact Rule.passes_of_silent _ p h hWrites
    · exact Rule.passes_of_never _ (Rule.never_outside h hOut) hWrites
    · cases hTarget : r.target <;> simp only [hTarget, Bool.false_eq_true] at h
      rename_i name
      intro s
      have hAfter : Agree D (r.after p s) s :=
        condsAfter_within p (Rule.writes_within hWrites).1 s
      have hCall : Similar D D (evalCalled chains p fuel name) (fun t => (none, t)) := by
        cases fuel with
        | zero => exact Similar.none D
        | succ fuel => exact evalTail_all_pass fun r hr => ih r (List.all_eq_true.1 h r hr) fuel
      split
      · rw [hTarget]
        exact ⟨rfl, hCall _ _ hAfter⟩
      · exact hAfter

/-- Sufficient test that V1 and V2 decide alike outside the region: the windows of every chain
    hold the same rules once those without effect outside, except on the cells of `D`, are left
    out, and no other rule reads these cells. The chains of `skip` may differ, if every rule that
    calls them, in any other chain, matches only inside the region. -/
def windowsAgree (patches : List ChainPatch) (skip : List ChainName) (D : List Cell) (depth : Nat)
    (src : Interval) (port proto : Nat) : Bool :=
  patches.all fun c =>
    skip.contains c.name ||
      (decide (c.old.filter (fun r => !r.quietOutside (chainsBefore patches) src port proto D depth) =
          c.new.filter (fun r => !r.quietOutside (chainsAfter patches) src port proto D depth)) &&
        ((c.pre ++ (c.old.filter (fun r =>
            !r.quietOutside (chainsBefore patches) src port proto D depth) ++ c.post)).all fun r =>
          r.clean D) &&
        (skip.isEmpty || (c.pre ++ (c.old ++ (c.new ++ c.post))).all fun r =>
          r.target.callee.all (fun n => !skip.contains n) || onlyInside r.conds src port proto))

theorem evalChain_same_outside (patches : List ChainPatch) (skip : List ChainName) (D : List Cell)
    (checkDepth depth : Nat) (main : ChainName) (policy : Action) (src : Interval)
    (port proto : Nat) (p : Packet)
    (hOut : ¬ (src.lo ≤ p.srcIp ∧ p.srcIp ≤ src.hi ∧ p.dstPort = port ∧ p.proto = proto))
    (hMain : skip.contains main = false)
    (h : windowsAgree patches skip D checkDepth src port proto = true) :
    evalRuleset (chainsBefore patches) depth main policy p =
      evalRuleset (chainsAfter patches) depth main policy p := by
  have key := evalCalled_similar patches D (fun n => skip.contains n = false) p ?_ (depth + 1) main hMain
  · rw [evalRuleset_eq, evalRuleset_eq, (key _ _ (Agree.refl D _)).1]
  intro c hc hSkip fuel ih
  have hCheck := List.all_eq_true.1 h c hc
  simp only [hSkip, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hCheck
  obtain ⟨⟨hWindow, hClean⟩, hCalls⟩ := hCheck
  have hCall : ∀ r ∈ c.pre ++ (c.old ++ (c.new ++ c.post)),
      (∀ n, r.target.callee = some n → Similar D D (evalCalled (chainsBefore patches) p fuel n)
        (evalCalled (chainsAfter patches) p fuel n)) ∨ ∀ s, r.matches p s = false := by
    intro r hr
    rw [Bool.or_eq_true] at hCalls
    rcases hCalls with hEmpty | hCalls
    · exact .inl fun n _ => ih n (by simp [List.isEmpty_iff.1 hEmpty])
    · have hRule := List.all_eq_true.1 hCalls r hr
      rw [Bool.or_eq_true] at hRule
      rcases hRule with hRule | hInside
      · refine .inl fun n hn => ih n ?_
        rw [hn] at hRule
        simpa using hRule
      · exact .inr (Rule.never_outside hInside hOut)
  simp only [List.forall_mem_append] at hCall
  obtain ⟨hPre, hOld, hNew, hPost⟩ := hCall
  simp only [List.all_append, Bool.and_eq_true, List.all_eq_true] at hClean
  obtain ⟨hCleanPre, hCleanOld, hCleanPost⟩ := hClean
  have quiet : ∀ chains r, (!Rule.quietOutside chains src port proto D checkDepth r) = false →
      r.passes D (evalCalled chains p fuel) p := fun chains r hr =>
    Rule.quietOutside_sound chains src port proto D p hOut checkDepth r (by simpa using hr) fuel
  simp only [evalTail_append_fun]
  refine evalTail_similar (fun r hr => ⟨hCleanPre r hr, hPre r hr⟩) ?_
  have hTail := evalTail_similar (fun r hr => ⟨hCleanPost r hr, hPost r hr⟩) (Similar.none D)
  have hFirst := evalTail_filter (fun _ h => h) _ (fun r _ hr => quiet (chainsBefore patches) r hr)
    (fun r hr hKeep => ⟨hCleanOld r (List.mem_filter.2 ⟨hr, hKeep⟩), hOld r hr⟩) hTail
  rw [hWindow] at hFirst hCleanOld
  refine hFirst.trans (evalTail_filter (fun _ h => h) _
    (fun r _ hr => quiet (chainsAfter patches) r hr)
    (fun r hr hKeep => ⟨hCleanOld r (List.mem_filter.2 ⟨hr, hKeep⟩), ?_⟩)
    (hTail.symm.trans hTail)).symm
  exact (hNew r hr).imp (fun hSimilar n hn => (hSimilar n hn).symm.trans (hSimilar n hn)) id

/-! The check above refuses a rule that reads `D` wherever it stands. The next one follows the
    traversal: the rules evaluated before the change may read `D`, since V1 and V2 find the same
    state there. A level says whether the states may already differ on `D`. The check visits a chain
    once for each path of calls that leads to it. -/

/-- The cells on which the states may differ at this level. -/
def cellsAt (D : List Cell) : Bool → List Cell
  | false => []
  | true => D

theorem cellsAt_mono (D : List Cell) {d e : Bool} (h : d = true → e = true) :
    ∀ c ∈ cellsAt D d, c ∈ cellsAt D e := by
  cases d with
  | false => intro c hc; simp [cellsAt] at hc
  | true => rw [h rfl]; exact fun _ hc => hc

/-- The level after rules that V1 and V2 share, or `none` if one may act differently. -/
def orderedRules (call : ChainName → Bool → Option Bool) (D : List Cell) (src : Interval)
    (port proto : Nat) : List Rule → Bool → Option Bool
  | [], d => some d
  | r :: rest, d =>
    if r.clean (cellsAt D d) then
      if onlyInside r.conds src port proto then orderedRules call D src port proto rest d
      else
        match r.target.callee with
        | none => orderedRules call D src port proto rest d
        | some n =>
          match call n d with
          | none => none
          | some e => orderedRules call D src port proto rest (d || e)
    else none

/-- Whether the windows of a chain act alike at this level, once the rules that have no effect
    outside the region, except on the cells of the level, are left out. -/
def windowAt (patches : List ChainPatch) (call : ChainName → Bool → Option Bool) (D : List Cell)
    (src : Interval) (port proto depth : Nat) (c : ChainPatch) (d : Bool) : Bool :=
  decide (c.old.filter (fun r =>
      !r.quietOutside (chainsBefore patches) src port proto (cellsAt D d) depth) =
    c.new.filter (fun r => !r.quietOutside (chainsAfter patches) src port proto (cellsAt D d) depth)) &&
  (c.old.filter (fun r =>
      !r.quietOutside (chainsBefore patches) src port proto (cellsAt D d) depth)).all fun r =>
    r.clean (cellsAt D d) &&
      (onlyInside r.conds src port proto || r.target.callee.all fun n => decide (call n d = some d))

/-- The level after a chain that packets enter at the level `d`, or `none` if V1 and V2 may give it
    different results. -/
def orderedChain (patches : List ChainPatch) (D : List Cell) (src : Interval) (port proto : Nat) :
    Nat → ChainName → Bool → Option Bool
  | 0, _, _ => none
  | depth + 1, n, d =>
    match patches.find? fun c => n == c.name with
    | none => some d
    | some c =>
      match orderedRules (orderedChain patches D src port proto depth) D src port proto c.pre d with
      | none => none
      | some d =>
        if windowAt patches (orderedChain patches D src port proto depth) D src port proto depth c d then
          orderedRules (orderedChain patches D src port proto depth) D src port proto c.post d
        else if windowAt patches (orderedChain patches D src port proto depth) D src port proto depth c true
        then orderedRules (orderedChain patches D src port proto depth) D src port proto c.post true
        else none

theorem rules_chainsWith_find (patches : List ChainPatch) (window : ChainPatch → List Rule)
    (n : ChainName) : (chainsWith patches window).rules n =
      match patches.find? fun c => n == c.name with
      | none => []
      | some c => c.pre ++ (window c ++ c.post) := by
  induction patches with
  | nil => rfl
  | cons c rest ih =>
    simp only [chainsWith, Chains.rules, List.map_cons, List.lookup_cons, List.find?_cons] at ih ⊢
    cases n == c.name with
    | true => rfl
    | false => exact ih

section Ordered

variable {call : ChainName → Bool → Option Bool} {call1 call2 : ChainName → State → Result}
  {D : List Cell} {src : Interval} {port proto : Nat} {p : Packet}

theorem orderedRules_sound
    (hOut : ¬ (src.lo ≤ p.srcIp ∧ p.srcIp ≤ src.hi ∧ p.dstPort = port ∧ p.proto = proto))
    (hCall : ∀ n d e, call n d = some e →
      Similar (cellsAt D d) (cellsAt D (d || e)) (call1 n) (call2 n))
    {tail1 tail2 : State → Result} : ∀ (rules : List Rule) (d e : Bool),
      orderedRules call D src port proto rules d = some e → (d = true → e = true) ∧
        ∀ f : Bool, (e = true → f = true) → Similar (cellsAt D e) (cellsAt D f) tail1 tail2 →
          Similar (cellsAt D d) (cellsAt D f) (evalTail call1 rules tail1 p)
            (evalTail call2 rules tail2 p) := by
  intro rules
  induction rules with
  | nil =>
    intro d e h
    simp only [orderedRules, Option.some.injEq] at h
    subst h
    exact ⟨id, fun _ _ hTail => hTail⟩
  | cons r rest ih =>
    intro d e h
    unfold orderedRules at h
    split at h
    · rename_i hClean
      -- A rule that calls no chain, or never matches, keeps the level
      have step : orderedRules call D src port proto rest d = some e →
          ((∀ n, r.target.callee = some n → Similar (cellsAt D d) (cellsAt D d) (call1 n) (call2 n)) ∨
            ∀ s, r.matches p s = false) →
          (d = true → e = true) ∧ ∀ f : Bool, (e = true → f = true) →
            Similar (cellsAt D e) (cellsAt D f) tail1 tail2 →
              Similar (cellsAt D d) (cellsAt D f) (evalTail call1 (r :: rest) tail1 p)
                (evalTail call2 (r :: rest) tail2 p) := by
        intro hRest hRule
        obtain ⟨hMono, hSimilar⟩ := ih d e hRest
        exact ⟨hMono, fun f hf hTail => evalTail_cons_similar (fun _ h => h)
          (cellsAt_mono D fun hd => hf (hMono hd)) hClean hRule (hSimilar f hf hTail)⟩
      split at h
      · rename_i hInside
        exact step h (.inr (Rule.never_outside hInside hOut))
      · split at h
        · rename_i hNone
          exact step h (.inl fun n hn => by rw [hNone] at hn; cases hn)
        · rename_i n hSome
          split at h
          · cases h
          · rename_i e' hLevel
            obtain ⟨hMono, hSimilar⟩ := ih _ e h
            refine ⟨fun hd => hMono (by simp [hd]), fun f hf hTail => ?_⟩
            refine evalTail_cons_similar (cellsAt_mono D fun hd => by simp [hd])
              (cellsAt_mono D fun hd => hf (hMono hd)) hClean (.inl fun m hm => ?_) (hSimilar f hf hTail)
            rw [hSome] at hm
            cases hm
            exact hCall n d e' hLevel
    · cases h

theorem windowAt_sound (patches : List ChainPatch) {depth fuel : Nat} {c : ChainPatch} {d f : Bool}
    (hOut : ¬ (src.lo ≤ p.srcIp ∧ p.srcIp ≤ src.hi ∧ p.dstPort = port ∧ p.proto = proto))
    (hCall : ∀ n d e, call n d = some e → Similar (cellsAt D d) (cellsAt D (d || e))
      (evalCalled (chainsBefore patches) p fuel n) (evalCalled (chainsAfter patches) p fuel n))
    (h : windowAt patches call D src port proto depth c d = true) (hdf : d = true → f = true)
    {tail1 tail2 : State → Result} (hTail : Similar (cellsAt D d) (cellsAt D f) tail1 tail2) :
    Similar (cellsAt D d) (cellsAt D f)
      (evalTail (evalCalled (chainsBefore patches) p fuel) c.old tail1 p)
      (evalTail (evalCalled (chainsAfter patches) p fuel) c.new tail2 p) := by
  simp only [windowAt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hWindow, hKept⟩ := h
  have kept : ∀ r ∈ c.old.filter (fun r =>
      !r.quietOutside (chainsBefore patches) src port proto (cellsAt D d) depth),
      r.clean (cellsAt D d) = true ∧
        ((∀ n, r.target.callee = some n → Similar (cellsAt D d) (cellsAt D d)
          (evalCalled (chainsBefore patches) p fuel n) (evalCalled (chainsAfter patches) p fuel n)) ∨
        ∀ s, r.matches p s = false) := by
    intro r hr
    have hRule := List.all_eq_true.1 hKept r hr
    rw [Bool.and_eq_true, Bool.or_eq_true] at hRule
    refine ⟨hRule.1, ?_⟩
    rcases hRule.2 with hInside | hCallee
    · exact .inr (Rule.never_outside hInside hOut)
    · refine .inl fun n hn => ?_
      rw [hn] at hCallee
      have hLevel : call n d = some d := by simpa using hCallee
      simpa using hCall n d d hLevel
  have quiet : ∀ chains r,
      (!Rule.quietOutside chains src port proto (cellsAt D d) depth r) = false →
      r.passes (cellsAt D d) (evalCalled chains p fuel) p := fun chains r hr =>
    Rule.quietOutside_sound chains src port proto _ p hOut depth r (by simpa using hr) fuel
  have hFirst := evalTail_filter (cellsAt_mono D hdf) _
    (fun r _ hr => quiet (chainsBefore patches) r hr)
    (fun r hr hKeep => kept r (List.mem_filter.2 ⟨hr, hKeep⟩)) hTail
  rw [hWindow] at hFirst kept
  refine hFirst.trans (evalTail_filter (cellsAt_mono D hdf) _
    (fun r _ hr => quiet (chainsAfter patches) r hr) (fun r hr hKeep => ?_)
    (hTail.symm.trans hTail)).symm
  obtain ⟨hClean, hRule⟩ := kept r (List.mem_filter.2 ⟨hr, hKeep⟩)
  exact ⟨hClean, hRule.imp (fun hSimilar n hn => (hSimilar n hn).symm.trans (hSimilar n hn)) id⟩

theorem orderedChain_sound (patches : List ChainPatch)
    (hOut : ¬ (src.lo ≤ p.srcIp ∧ p.srcIp ≤ src.hi ∧ p.dstPort = port ∧ p.proto = proto)) :
    ∀ depth n d e, orderedChain patches D src port proto depth n d = some e → ∀ fuel,
      Similar (cellsAt D d) (cellsAt D (d || e)) (evalCalled (chainsBefore patches) p fuel n)
        (evalCalled (chainsAfter patches) p fuel n) := by
  intro depth
  induction depth with
  | zero => intro n d e h; simp [orderedChain] at h
  | succ depth ih =>
    intro n d e h fuel
    have widen : ∀ c ∈ cellsAt D d, c ∈ cellsAt D (d || e) := cellsAt_mono D fun hd => by simp [hd]
    cases fuel with
    | zero => exact (Similar.none _).mono (fun _ h => h) widen
    | succ fuel =>
      show Similar _ _ (evalTail _ ((chainsWith patches ChainPatch.old).rules n) _ p)
        (evalTail _ ((chainsWith patches ChainPatch.new).rules n) _ p)
      rw [rules_chainsWith_find, rules_chainsWith_find]
      unfold orderedChain at h
      split at h
      · exact (Similar.none _).mono (fun _ h => h) widen
      · rename_i c _
        simp only [evalTail_append_fun]
        have hCalled := fun n d e h => ih n d e h fuel
        split at h
        · cases h
        · rename_i d1 hPre
          have hPre := orderedRules_sound hOut hCalled
            (tail1 := evalTail (evalCalled (chainsBefore patches) p fuel) c.old
              (evalTail (evalCalled (chainsBefore patches) p fuel) c.post (fun t => (none, t)) p) p)
            (tail2 := evalTail (evalCalled (chainsAfter patches) p fuel) c.new
              (evalTail (evalCalled (chainsAfter patches) p fuel) c.post (fun t => (none, t)) p) p)
            c.pre d d1 hPre
          -- The window acts alike at a level `d2`, and the rules after it lead to the level `e`
          have finish : ∀ d2 : Bool, (d1 = true → d2 = true) →
              windowAt patches (orderedChain patches D src port proto depth) D src port proto depth c d2
                = true →
              orderedRules (orderedChain patches D src port proto depth) D src port proto c.post d2
                = some e →
              Similar (cellsAt D d) (cellsAt D (d || e))
                (evalTail (evalCalled (chainsBefore patches) p fuel) c.pre
                  (evalTail (evalCalled (chainsBefore patches) p fuel) c.old
                    (evalTail (evalCalled (chainsBefore patches) p fuel) c.post (fun t => (none, t)) p) p) p)
                (evalTail (evalCalled (chainsAfter patches) p fuel) c.pre
                  (evalTail (evalCalled (chainsAfter patches) p fuel) c.new
                    (evalTail (evalCalled (chainsAfter patches) p fuel) c.post (fun t => (none, t)) p) p) p) := by
            intro d2 hLevel hWindow hPost
            obtain ⟨hMono, hSimilar⟩ := orderedRules_sound hOut hCalled
              (tail1 := fun t => (none, t)) (tail2 := fun t => (none, t)) c.post d2 e hPost
            have he : (d || e) = e := by
              cases d with
              | false => rfl
              | true => simp [hMono (hLevel (hPre.1 rfl))]
            rw [he]
            have hTail := hSimilar e id (Similar.none _)
            have hMiddle := windowAt_sound patches hOut hCalled hWindow hMono hTail
            exact hPre.2 e (fun h1 => hMono (hLevel h1))
              (hMiddle.mono (cellsAt_mono D hLevel) (fun _ h => h))
          split at h
          · rename_i hWindow
            exact finish d1 id hWindow h
          · split at h
            · rename_i hWindow
              exact finish true (fun _ => rfl) hWindow h
            · cases h

end Ordered

/-- V1 and V2 decide alike outside the region if the changed rules have no effect there, except on
    cells of `D` that no rule reads later in the traversal. -/
theorem evalChain_same_outside_ordered (patches : List ChainPatch) (D : List Cell)
    (checkDepth depth : Nat) (main : ChainName) (policy : Action) (src : Interval)
    (port proto : Nat) (p : Packet)
    (hOut : ¬ (src.lo ≤ p.srcIp ∧ p.srcIp ≤ src.hi ∧ p.dstPort = port ∧ p.proto = proto))
    (h : (orderedChain patches D src port proto checkDepth main false).isSome = true) :
    evalRuleset (chainsBefore patches) depth main policy p =
      evalRuleset (chainsAfter patches) depth main policy p := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h
  rw [evalRuleset_eq, evalRuleset_eq,
    (orderedChain_sound patches hOut checkDepth main false e he (depth + 1) _ _ (Agree.refl _ _)).1]

/-! ## 11. Packets that reach the window -/

/-- The target that gives the verdict `a`. -/
def Action.target : Action → Target
  | .accept => .accept
  | .drop => .drop
  | .reject => .reject

/-- V2 with one unconditional rule, with the verdict `a`, in place of the window of `chain`. -/
def chainsProbing (patches : List ChainPatch) (chain : ChainName) (a : Action) : Chains :=
  chainsWith patches fun c => if c.name = chain then [{ target := a.target }] else c.new

/-- The packet reaches the window of `chain`: an unconditional rule there would decide for it,
    whatever its verdict. It does not when an earlier rule decides, leaves the chain, or does not
    call it. -/
def reachesWindow (patches : List ChainPatch) (chain : ChainName) (depth : Nat) (main : ChainName)
    (policy : Action) (p : Packet) : Prop :=
  ∀ a, evalRuleset (chainsProbing patches chain a) depth main policy p = a

/-- `x i` is the same for every `i`, or its verdict is the one that `i` decides, if any. -/
def FixedOrDecided {ι : Type} (decides : ι → Action → Prop) (x : ι → Result) : Prop :=
  (∀ i j, x i = x j) ∨ (∀ i a, decides i a → (x i).1 = some a)

theorem evalTail_fixedOrDecided {ι : Type} {decides : ι → Action → Prop}
    {call : ι → ChainName → State → Result} {p : Packet}
    (hCall : ∀ n s, FixedOrDecided decides fun i => call i n s) (rules : List Rule)
    {tail : ι → State → Result} (hTail : ∀ s, FixedOrDecided decides fun i => tail i s) :
    ∀ s, FixedOrDecided decides fun i => evalTail (call i) rules (tail i) p s := by
  induction rules with
  | nil => exact hTail
  | cons r rest ih =>
    intro s
    have hResult : FixedOrDecided decides fun i => r.target.result (call i) p (r.after p s) := by
      cases r.target <;> first | exact hCall _ _ | exact .inl fun _ _ => rfl
    simp only [evalTail_cons]
    cases r.matches p s with
    | false => simpa using ih _
    | true =>
      simp only [↓reduceIte]
      rcases hResult with hFixed | hDecided
      · by_cases hIndex : Nonempty ι
        · obtain ⟨i⟩ := hIndex
          obtain ⟨x, hx⟩ : ∃ x, ∀ j, r.target.result (call j) p (r.after p s) = x :=
            ⟨_, fun j => hFixed j i⟩
          simp only [hx]
          split
          · exact ih _
          · exact .inl fun _ _ => rfl
        · exact .inl fun i => absurd ⟨i⟩ hIndex
      · refine .inr fun i a hi => ?_
        have hVerdict : (r.target.result (call i) p (r.after p s)).1 = some a := hDecided i a hi
        simp only [hVerdict, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- Windows that differ from V2 only in `chain`. -/
def OnlyWindow (patches : List ChainPatch) (chain : ChainName) : Type :=
  { window : ChainPatch → List Rule // ∀ c ∈ patches, c.name ≠ chain → window c = c.new }

/-- The window of `chain` gives the verdict `a` to the packet, in every state. -/
def windowDecides (patches : List ChainPatch) (chain : ChainName) (window : ChainPatch → List Rule)
    (p : Packet) (a : Action) : Prop :=
  ∀ c ∈ patches, c.name = chain → ∀ call tail s, (evalTail call (window c) tail p s).1 = some a

/-- Whatever the window holds, either it does not matter or it decides. -/
theorem evalCalled_fixedOrDecided (patches : List ChainPatch) (chain : ChainName) (p : Packet) :
    ∀ fuel n s, FixedOrDecided
      (fun (w : OnlyWindow patches chain) a => windowDecides patches chain w.1 p a)
      (fun w => evalCalled (chainsWith patches w.1) p fuel n s) := by
  intro fuel
  induction fuel with
  | zero => intro n s; exact .inl fun _ _ => rfl
  | succ fuel ih =>
    intro n s
    simp only [evalCalled]
    rcases rules_chainsWith patches n with hNone | ⟨c, hc, -, hRules⟩
    · simp only [hNone]
      exact .inl fun _ _ => rfl
    · simp only [hRules, evalTail_append_fun]
      refine evalTail_fixedOrDecided ih c.pre (fun s => ?_) s
      by_cases hChain : c.name = chain
      · exact .inr fun w a hw => hw c hc hChain _ _ _
      · have hSame : ∀ w : OnlyWindow patches chain, w.1 c = c.new := fun w => w.2 c hc hChain
        simp only [hSame]
        exact evalTail_fixedOrDecided ih c.new
          (evalTail_fixedOrDecided ih c.post fun _ => .inl fun _ _ => rfl) s

def probeWindow (patches : List ChainPatch) (chain : ChainName) (a : Action) :
    OnlyWindow patches chain :=
  ⟨fun c => if c.name = chain then [{ target := a.target }] else c.new,
    fun _ _ h => by simp only [h, ↓reduceIte]⟩

theorem probeWindow_decides (patches : List ChainPatch) (chain : ChainName) (p : Packet)
    (a : Action) : windowDecides patches chain (probeWindow patches chain a).1 p a := by
  intro c _ hName call tail s
  simp only [probeWindow, hName, ↓reduceIte]
  cases a <;> rfl

/-- If no earlier rule keeps the packet away from the window, the window decides. -/
theorem evalChain_skip_unmatched_prefix (patches : List ChainPatch) (chain : ChainName)
    (depth : Nat) (main : ChainName) (policy action : Action) (p : Packet)
    (hReach : reachesWindow patches chain depth main policy p)
    (hWindow : windowDecides patches chain ChainPatch.new p action) :
    evalRuleset (chainsAfter patches) depth main policy p = action := by
  let v2 : OnlyWindow patches chain := ⟨ChainPatch.new, fun _ _ _ => rfl⟩
  rcases evalCalled_fixedOrDecided patches chain p (depth + 1) main p.initial with hFixed | hDecided
  · have h := hReach action
    rw [evalRuleset_eq] at h ⊢
    rw [← h]
    exact congrArg (fun x : Result => x.1.getD policy) (hFixed v2 (probeWindow patches chain action))
  · rw [evalRuleset_eq]
    exact congrArg (Option.getD · policy) (hDecided v2 action hWindow)

/-- If an earlier rule keeps the packet away from the window, and no other window changes, the
    decision of V1 is kept. -/
theorem evalChain_prefix_matched_preserved (patches : List ChainPatch) (chain : ChainName)
    (depth : Nat) (main : ChainName) (policy : Action) (p : Packet)
    (hReach : ¬ reachesWindow patches chain depth main policy p)
    (hOthers : (patches.all fun c => decide (c.name = chain) || decide (c.old = c.new)) = true) :
    evalRuleset (chainsAfter patches) depth main policy p =
      evalRuleset (chainsBefore patches) depth main policy p := by
  let v1 : OnlyWindow patches chain := ⟨ChainPatch.old, fun c hc hName => by
    simpa [hName] using List.all_eq_true.1 hOthers c hc⟩
  let v2 : OnlyWindow patches chain := ⟨ChainPatch.new, fun _ _ _ => rfl⟩
  rcases evalCalled_fixedOrDecided patches chain p (depth + 1) main p.initial with hFixed | hDecided
  · rw [evalRuleset_eq, evalRuleset_eq]
    exact congrArg (fun x : Result => x.1.getD policy) (hFixed v2 v1)
  · refine absurd (fun a => ?_) hReach
    rw [evalRuleset_eq]
    exact congrArg (Option.getD · policy)
      (hDecided (probeWindow patches chain a) a (probeWindow_decides patches chain p a))

/-- The safety statement of `preserve_earlier_rules` as an agreement of two rulesets: V2 gives
    `action` to the packet if it reaches the window of `chain` exactly when V2 decides as the probe
    with `action` in place of that window. The symbolic engine checks the right side for every
    packet of the delta, with the probe as V1 (`docs/diffprove-check.md`). -/
theorem evalChain_reached_iff_probe (patches : List ChainPatch) (chain : ChainName)
    (depth : Nat) (main : ChainName) (policy action : Action) (p : Packet) :
    (reachesWindow patches chain depth main policy p →
        evalRuleset (chainsAfter patches) depth main policy p = action) ↔
      evalRuleset (chainsAfter patches) depth main policy p =
        evalRuleset (chainsProbing patches chain action) depth main policy p := by
  let v2 : OnlyWindow patches chain := ⟨ChainPatch.new, fun _ _ _ => rfl⟩
  have hProbe : ∀ a, evalRuleset (chainsProbing patches chain a) depth main policy p =
      ((evalCalled (chainsWith patches (probeWindow patches chain a).1) p (depth + 1) main
        p.initial).1).getD policy := fun a => by
    rw [evalRuleset_eq]; rfl
  rcases evalCalled_fixedOrDecided patches chain p (depth + 1) main p.initial with hFixed | hDecided
  · have hSame : evalRuleset (chainsAfter patches) depth main policy p =
        evalRuleset (chainsProbing patches chain action) depth main policy p := by
      rw [hProbe, evalRuleset_eq]
      exact congrArg (fun x : Result => x.1.getD policy) (hFixed v2 (probeWindow patches chain action))
    refine ⟨fun _ => hSame, fun _ hReach => ?_⟩
    rw [hSame]
    exact hReach action
  · have hDecides : ∀ a, evalRuleset (chainsProbing patches chain a) depth main policy p = a :=
      fun a => by
        rw [hProbe]
        exact congrArg (Option.getD · policy)
          (hDecided (probeWindow patches chain a) a (probeWindow_decides patches chain p a))
    rw [hDecides action]
    exact ⟨fun h => h hDecides, fun h _ => h⟩

/-- Sufficient test that the new window of `chain` gives `action` to every packet of the region. -/
def windowAlways (patches : List ChainPatch) (chain : ChainName) (action : Action) (g : Region) :
    Bool :=
  patches.all fun c =>
    !decide (c.name = chain) || decide (coverage (fun _ => .unknown) action g c.new = .always)

theorem windowAlways_sound (patches : List ChainPatch) (chain : ChainName) (action : Action)
    (g : Region) (p : Packet) (h : windowAlways patches chain action g = true) (hMem : g.mem p) :
    windowDecides patches chain ChainPatch.new p action := by
  intro c hc hName call tail s
  have hCover := List.all_eq_true.1 h c hc
  simp only [hName, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hCover
  have hSound := coverage_sound (callC := fun _ => .unknown) (call := call) (action := action)
    (fun _ _ => trivial) hMem c.new s
  rw [hCover] at hSound
  exact evalTail_verdict hSound tail

/-! ## 12. Concrete environments -/

/-- Values given by a table, and the default value of the other attributes. -/
def attrsOf (table : List (Field × Nat)) (f : Field) : Nat := (table.lookup f).getD f.default

/-- Values given by a table, and 0 elsewhere. -/
def valuesOf (table : List (Nat × Nat)) (i : Nat) : Nat := (table.lookup i).getD 0

/-- The number of hits in each window, from the age of each hit in seconds. -/
def hitsOf (ages : List Nat) : Option Nat → Nat
  | none => ages.length
  | some window => ages.countP fun age => decide (age ≤ window)

/-- The `recent` lists given by a table: (list, address) with the age of the hits, and whether the
    entry has the TTL of the packet. -/
def recentOf (table : List ((Nat × Nat) × (List Nat × Bool))) (list address : Nat) : RecentEntry :=
  match table.lookup (list, address) with
  | none => {}
  | some (ages, sameTtl) => { hits := hitsOf ages, sameTtl := sameTtl }

theorem recentOf_valid (table : List ((Nat × Nat) × (List Nat × Bool))) (list address : Nat) :
    (recentOf table list address).valid := by
  unfold recentOf
  cases table.lookup (list, address) with
  | none => exact ⟨fun _ _ _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | some entry =>
    refine ⟨fun short long hWindow => ?_, fun window => List.countP_le_length⟩
    refine List.countP_mono_left fun age _ hAge => ?_
    simp only [decide_eq_true_eq] at hAge ⊢
    exact Nat.le_trans hAge hWindow

/-! ## 13. Traces: packets processed in order against a persistent store -/

/-- What the kernel keeps between packets: the mark of each connection, by a key that names the
    connection, the token buckets, the `recent` lists and the ip sets. -/
structure Store where
  connmark : Nat → Nat
  tokens   : Nat → Nat
  recent   : Nat → Nat → RecentEntry
  sets     : Nat → List Nat → Bool

/-- One step of a trace. `env` is what happens before the packet and does not depend on the
    ruleset: tokens refilled with time, hits that leave a time window, connections that expire.
    The same steps are applied to both versions. The fields of `packet` that the store holds are
    replaced by the store; the other fields are free. -/
structure TraceStep where
  env    : Store → Store
  conn   : Nat
  packet : Packet

/-- The packet as the chain sees it: its persistent fields come from the store. -/
def Store.load (s : Store) (conn : Nat) (p : Packet) : Packet :=
  { p with connmark := s.connmark conn, tokens := s.tokens, recent := s.recent, sets := s.sets }

/-- The store after a packet of connection `conn` left the persistent state `q`. -/
def Store.save (s : Store) (conn : Nat) (q : Persistent) : Store where
  connmark := fun k => if k = conn then q.connmark else s.connmark k
  tokens   := q.tokens
  recent   := q.recent
  sets     := q.sets

/-- The packets of a trace as the chain sees them, with their decisions, for an evaluation `f`
    that gives the decision and the persistent state (`evalRulesetFull`). -/
def runTrace (f : Packet → Action × Persistent) : Store → List TraceStep → List (Packet × Action)
  | _, [] => []
  | s, st :: rest =>
    let q := (st.env s).load st.conn st.packet
    (q, (f q).1) :: runTrace f ((st.env s).save st.conn (f q).2) rest

/-- Every packet that the trace gives to `f` is valid: the store holds 32-bit connection marks
    and monotone `recent` entries, and the free fields are in their bounds. -/
def TraceValid (f : Packet → Action × Persistent) : Store → List TraceStep → Prop
  | _, [] => True
  | s, st :: rest =>
    let q := (st.env s).load st.conn st.packet
    q.valid ∧ TraceValid f ((st.env s).save st.conn (f q).2) rest

/-- The two lists have the same packets, step by step, and the same decision at every step whose
    packet is outside `Δ`. -/
def StepsAgree (Δ : Packet → Prop) : List (Packet × Action) → List (Packet × Action) → Prop
  | [], [] => True
  | x :: xs, y :: ys => (x.1 = y.1 ∧ (¬ Δ x.1 → x.2 = y.2)) ∧ StepsAgree Δ xs ys
  | _, _ => False

/-- Evolution on traces: if `f1` and `f2` give the same decision and persistent state to the valid
    packets outside `Δ`, and the same persistent state to those inside `Δ` (their decisions may
    differ), then on every trace both see the same packets, and give the same decision to every
    packet outside `Δ`. -/
theorem runTrace_evolution {f1 f2 : Packet → Action × Persistent} (Δ : Packet → Prop)
    (hOut : ∀ p, p.valid → ¬ Δ p → f1 p = f2 p)
    (hIn : ∀ p, p.valid → Δ p → (f1 p).2 = (f2 p).2) :
    ∀ (s : Store) (trace : List TraceStep), TraceValid f1 s trace →
      StepsAgree Δ (runTrace f1 s trace) (runTrace f2 s trace)
  | _, [], _ => trivial
  | s, st :: rest, ⟨hv, hrest⟩ => by
    simp only [runTrace]
    have hState : (f1 ((st.env s).load st.conn st.packet)).2 =
        (f2 ((st.env s).load st.conn st.packet)).2 := by
      by_cases hd : Δ ((st.env s).load st.conn st.packet)
      · exact hIn _ hv hd
      · rw [hOut _ hv hd]
    refine ⟨⟨rfl, fun hd => by rw [hOut _ hv hd]⟩, ?_⟩
    rw [← hState]
    exact runTrace_evolution Δ hOut hIn _ rest hrest

/-- Equivalence on traces: if `f1` and `f2` give the same decision and persistent state to every
    valid packet, they give the same decision at every step of every trace. -/
theorem runTrace_eq {f1 f2 : Packet → Action × Persistent}
    (h : ∀ p, p.valid → f1 p = f2 p) (s : Store) (trace : List TraceStep)
    (hv : TraceValid f1 s trace) : runTrace f1 s trace = runTrace f2 s trace := by
  have hf := runTrace_evolution (fun _ => False) (fun p hp _ => h p hp)
    (fun p hp _ => by rw [h p hp]) s trace hv
  generalize runTrace f1 s trace = xs at hf
  generalize runTrace f2 s trace = ys at hf
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [StepsAgree]
  | cons x xs ih =>
    cases ys with
    | nil => exact hf.elim
    | cons y ys =>
      obtain ⟨⟨h1, h2⟩, hrest⟩ := hf
      rw [ih ys hrest, Prod.ext h1 (h2 id)]

/-- `runTrace_eq` for two rulesets: per-packet equality of `evalRulesetFull` (decision and
    persistent state) gives equal decisions at every step of every trace. -/
theorem evalRulesetFull_trace_eq {c1 c2 : Chains} {d1 d2 : Nat} {main : ChainName}
    {a1 a2 : Action}
    (h : ∀ p, p.valid → evalRulesetFull c1 d1 main a1 p = evalRulesetFull c2 d2 main a2 p)
    (s : Store) (trace : List TraceStep) (hv : TraceValid (evalRulesetFull c1 d1 main a1) s trace) :
    runTrace (evalRulesetFull c1 d1 main a1) s trace = runTrace (evalRulesetFull c2 d2 main a2) s trace :=
  runTrace_eq h s trace hv

/-- `runTrace_evolution` for two rulesets. -/
theorem evalRulesetFull_trace_evolution {c1 c2 : Chains} {d1 d2 : Nat} {main : ChainName}
    {a1 a2 : Action} (Δ : Packet → Prop)
    (hOut : ∀ p, p.valid → ¬ Δ p →
      evalRulesetFull c1 d1 main a1 p = evalRulesetFull c2 d2 main a2 p)
    (hIn : ∀ p, p.valid → Δ p →
      (evalRulesetFull c1 d1 main a1 p).2 = (evalRulesetFull c2 d2 main a2 p).2)
    (s : Store) (trace : List TraceStep) (hv : TraceValid (evalRulesetFull c1 d1 main a1) s trace) :
    StepsAgree Δ (runTrace (evalRulesetFull c1 d1 main a1) s trace)
      (runTrace (evalRulesetFull c2 d2 main a2) s trace) :=
  runTrace_evolution Δ hOut hIn s trace hv

end DiffProve.Network
