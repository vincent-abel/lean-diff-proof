"""Tests for DiffProve.FirewallStatefulSym: build, axiom audit, mark/connmark propagation,
token consumption across jumps, recent window monotonicity, owner/attribute coupling,
and concrete valid counterexample extraction."""

from __future__ import annotations

import os
import re
import subprocess
import unittest
from pathlib import Path
from lean_diff_proof.runner import capped_lean_command

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_CORE = REPO_ROOT / "lean_core"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _lean_env() -> dict[str, str]:
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    return env


def run_lean_snippet(code: str, timeout: int = 120) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        capped_lean_command(["--stdin"]),
        input=code,
        cwd=LEAN_CORE,
        env=_lean_env(),
        text=True,
        capture_output=True,
        timeout=timeout,
    )


class TestFirewallStatefulBuildAndAxioms(unittest.TestCase):
    def test_lake_build_firewall_stateful_sym(self) -> None:
        proc = subprocess.run(
            ["lake", "build", "DiffProve.FirewallStatefulSym"],
            cwd=LEAN_CORE,
            env=_lean_env(),
            text=True,
            capture_output=True,
            timeout=180,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_axiom_audit(self) -> None:
        theorems = [
            "MarkSym.applyUpdate_correct",
            "MarkSym.mem_constrainEq",
            "MarkSym.mem_constrainNe",
            "MarkSym.isEmpty_iff",
            "MarkSym.choose_mem",
            "TokenSym.mem_stepLimit",
            "TokenSym.evalTokens_stepLimit",
            "TokenSym.isEmpty_iff",
            "TokenSym.choose_mem",
            "RecentListSym.isEmpty_iff",
            "RecentListSym.choose_mem",
            "RecentListSym.splitCheck_correct",
            "AttrSym.chooseOwner_some",
            "AttrSym.chooseWithCtReply_some",
            "AttrSym.chooseWithCtReply_none",
            "AttrSym.chooseStatus_none",
            "AttrSym.mem_restrictNat",
            "AttrSym.mem_interInit",
            "natHolds_iff",
            "natFails_iff",
            "evalCondSymRaw_correct",
            "SymBranch.choose_mem",
            "SymBranch.choose_none_iff",
            "evalCondSym_correct",
            "evalCondsSym_correct",
            "applyUpdateSym_correct",
            "applyUpdateSym_setMember",
            "SetBitSym.mem_require",
            "SetBitSym.isEmpty_iff",
            "SetSym.choose_mem",
            "SetSym.isEmpty_of_none",
            "SetSym.mem_interInit",
            "SetSym.mem_setEntry",
            "SetSym.evalSets_setEntry",
            "symEvalStatefulRules_correct",
            "symEvalStatefulCalled_correct",
            "symEvalStatefulChain_correct",
            "symEvalStatefulRuleset_correct",
            "checkStatefulEquiv_none_iff",
            "checkStatefulEquiv_some",
            "checkStatefulSafety_none_iff",
            "checkStatefulEvolution_none_iff",
            "checkStatefulRulesetEquiv_none_iff",
            "checkStatefulRulesetEvolution_none_iff",
            "symEvalStatefulRuleset_fullCorrect",
            "mem_persistDiffs",
            "samePersist_sound",
            "findStatefulFullDiff_some",
            "findStatefulFullDiff_none_iff",
            "checkStatefulFullEquiv_none_iff",
            "checkStatefulFullEquiv_some",
            "checkStatefulRulesetFullEquiv_none_iff",
            "checkStatefulRulesetFullEquiv_trace",
            "stateRegression_none_iff",
            "checkStatefulFullEvolution_none_iff",
            "checkStatefulRulesetFullEvolution_none_iff",
        ]
        lines = ["import DiffProve.FirewallStatefulSym", "open DiffProve.FirewallStatefulSym"]
        lines.extend(f"#print axioms {t}" for t in theorems)
        proc = run_lean_snippet("\n".join(lines) + "\n")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

        # Collapse multi-line `#print axioms` output into single lines per theorem.
        found: dict[str, set[str]] = {}
        for m in re.finditer(
            r"'DiffProve\.FirewallStatefulSym\.([\w.]+)' depends on axioms: \[([^\]]*)\]",
            proc.stdout,
            re.DOTALL,
        ):
            ax = {a.strip() for a in m.group(2).split(",") if a.strip()}
            found[m.group(1)] = ax
        for m in re.finditer(
            r"'DiffProve\.FirewallStatefulSym\.([\w.]+)' does not depend on any axioms",
            proc.stdout,
        ):
            found[m.group(1)] = set()

        for t in theorems:
            self.assertIn(t, found, f"Missing axiom report for {t}:\n{proc.stdout}")
            extra = found[t] - ALLOWED_AXIOMS
            self.assertEqual(extra, set(), f"Unexpected axioms for {t}: {extra}")


class TestFirewallStatefulSemantics(unittest.TestCase):
    def test_mark_and_connmark_propagation(self) -> None:
        """Test MARK -> save-mark -> clear mark -> restore-mark -> mark match,
        and tracked vs untracked counterexample extraction."""
        code = """
import DiffProve.FirewallStatefulSym
open DiffProve DiffProve.Network DiffProve.FirewallSym DiffProve.FirewallStatefulSym

-- Chain A (for tracked packets):
--   1. if dstPort=443 -> MARK --set-mark 0x10 (keep=0, value=0x10)
--   2. CONNMARK --save-mark (keep=0, mask=0xffffffff)
--   3. MARK --set-mark 0x0 (keep=0, value=0)
--   4. CONNMARK --restore-mark (keep=0, mask=0xffffffff)
--   5. if mark & 0x10 == 0x10 -> accept
--   policy: drop
def chainsMarkRoundtrip : Chains := [
  ("INPUT", [
    { conds := [{ negated := false, test := .dstPorts [⟨443, 443⟩] }],
      target := .update (.mark 0 16) },
    { conds := [], target := .update (.saveMark 0 4294967295) },
    { conds := [], target := .update (.mark 0 0) },
    { conds := [], target := .update (.restoreMark 0 4294967295) },
    { conds := [{ negated := false, test := .mark 16 16 }], target := .accept }
  ])
]

-- Chain B: directly accepts tracked packets with (dstPort=443) or (dstPort!=443 && init mark & 0x10 == 0x10)
def chainsDirect : Chains := [
  ("INPUT", [
    { conds := [{ negated := false, test := .states [.new, .established, .related] },
                { negated := false, test := .dstPorts [⟨443, 443⟩] }],
      target := .accept },
    { conds := [{ negated := false, test := .states [.new, .established, .related] },
                { negated := false, test := .mark 16 16 }],
      target := .accept }
  ])
]

-- Chain C: ignores trackedness (incorrectly assumes save/restore works for untracked packets too)
def chainsNaive : Chains := [
  ("INPUT", [
    { conds := [{ negated := false, test := .dstPorts [⟨443, 443⟩] }], target := .accept },
    { conds := [{ negated := false, test := .mark 16 16 }], target := .accept }
  ])
]

def equivExact : Bool :=
  (checkStatefulRulesetEquiv chainsMarkRoundtrip 0 .drop chainsDirect 0 .drop "INPUT").isNone

def cexUntracked : Bool :=
  match checkStatefulRulesetEquiv chainsMarkRoundtrip 0 .drop chainsNaive 0 .drop "INPUT" with
  | none => false
  | some p =>
    let a1 := evalRuleset chainsMarkRoundtrip 0 "INPUT" .drop p
    let a2 := evalRuleset chainsNaive 0 "INPUT" .drop p
    (!p.tracked) && a1 == .drop && a2 == .accept

#eval (isStatefulChains {} chainsMarkRoundtrip, equivExact, cexUntracked)
"""
        proc = run_lean_snippet(code)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("(true, true, true)", proc.stdout)

    def test_token_consumption_across_jumps(self) -> None:
        """Evaluating the same token bucket twice via jumps consumes 2 tokens;
        counterexample extracts a concrete packet with `p.tokens 0 = 1`."""
        code = """
import DiffProve.FirewallStatefulSym
open DiffProve DiffProve.Network DiffProve.FirewallSym DiffProve.FirewallStatefulSym

-- Subchain CHECK_LIMIT: if !limit(0) -> drop; else return
def limitChain : List Rule := [
  { conds := [{ negated := true, test := .limit 0 }], target := .drop }
]

-- Two jumps to CHECK_LIMIT: accepts iff initial tokens 0 >= 2
def chainsTwoJumps : Chains := [
  ("INPUT", [
    { conds := [], target := .jump "LIMIT" },
    { conds := [], target := .jump "LIMIT" }
  ]),
  ("LIMIT", limitChain)
]

-- One jump to CHECK_LIMIT: accepts iff initial tokens 0 >= 1
def chainsOneJump : Chains := [
  ("INPUT", [
    { conds := [], target := .jump "LIMIT" }
  ]),
  ("LIMIT", limitChain)
]

-- Equivalent flat chain for chainsTwoJumps: two consecutive limit(0) conditions on one rule
def chainsFlatTwo : Chains := [
  ("INPUT", [
    { conds := [{ negated := false, test := .limit 0 },
                { negated := false, test := .limit 0 }],
      target := .accept }
  ])
]

def equivTwo : Bool :=
  (checkStatefulRulesetEquiv chainsTwoJumps 2 .accept chainsFlatTwo 0 .drop "INPUT").isNone

def diffOneVsTwo : Bool :=
  match checkStatefulRulesetEquiv chainsOneJump 2 .accept chainsTwoJumps 2 .accept "INPUT" with
  | none => false
  | some p =>
    let a1 := evalRuleset chainsOneJump 2 "INPUT" .accept p
    let a2 := evalRuleset chainsTwoJumps 2 "INPUT" .accept p
    p.tokens 0 == 1 && a1 == .accept && a2 == .drop

#eval (equivTwo, diffOneVsTwo)
"""
        proc = run_lean_snippet(code)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("(true, true)", proc.stdout)

    def test_recent_window_monotonicity_and_updates(self) -> None:
        """Test recent window monotonicity (60s <= 120s):
        1. Contradictory (hits 60s >= 5 && hits 120s < 4) is proved unreachable.
        2. Consistent (hits 60s >= 2 && hits 120s < 5) extracts a valid monotone witness.
        3. --set increments hits before a subsequent --rcheck."""
        code = """
import DiffProve.FirewallStatefulSym
open DiffProve DiffProve.Network DiffProve.FirewallSym DiffProve.FirewallStatefulSym

def km : RecentKeyMap := [(0, (false, 4294967295))]

-- Rule with impossible monotonicity guard: hits(60s) >= 5 AND NOT(hits(120s) >= 4)
def chainsImpossible : Chains := [
  ("INPUT", [
    { conds := [
        { negated := false, test := .recent .check 0 false 4294967295 (some 60) 5 false },
        { negated := true,  test := .recent .check 0 false 4294967295 (some 120) 4 false }
      ],
      target := .accept }
  ])
]

def chainsAlwaysDrop : Chains := [("INPUT", [])]

-- Rule with satisfiable guard: hits(60s) >= 2 AND NOT(hits(120s) >= 5)
def chainsPossible : Chains := [
  ("INPUT", [
    { conds := [
        { negated := false, test := .recent .check 0 false 4294967295 (some 60) 2 false },
        { negated := true,  test := .recent .check 0 false 4294967295 (some 120) 5 false }
      ],
      target := .accept }
  ])
]

-- Chain using --set then --rcheck hitcount 1: always accepts because --set adds 1 hit!
def chainsSetThenCheck : Chains := [
  ("INPUT", [
    { conds := [{ negated := false, test := .recent .set 0 false 4294967295 none 0 false }],
      target := .continue },
    { conds := [{ negated := false, test := .recent .check 0 false 4294967295 (some 60) 1 false }],
      target := .accept }
  ])
]

def chainsAlwaysAccept : Chains := [("INPUT", [{ conds := [], target := .accept }])]

def monoPruned : Bool :=
  (checkStatefulRulesetEquiv chainsImpossible 0 .drop chainsAlwaysDrop 0 .drop "INPUT").isNone

def monoWitness : Bool :=
  match checkStatefulRulesetEquiv chainsPossible 0 .drop chainsAlwaysDrop 0 .drop "INPUT" with
  | none => false
  | some p =>
    let e := p.recent 0 (p.recentKey false 4294967295)
    let h60 := e.hits (some 60)
    let h120 := e.hits (some 120)
    let hAll := e.hits none
    h60 >= 2 && h120 < 5 && h60 <= h120 && h120 <= hAll &&
    evalRuleset chainsPossible 0 "INPUT" .drop p == .accept &&
    evalRuleset chainsAlwaysDrop 0 "INPUT" .drop p == .drop

def setThenCheckEquiv : Bool :=
  (checkStatefulRulesetEquiv chainsSetThenCheck 0 .drop chainsAlwaysAccept 0 .drop "INPUT").isNone

#eval (isStatefulChains km chainsImpossible, monoPruned, monoWitness, setThenCheckEquiv)
"""
        proc = run_lean_snippet(code)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("(true, true, true, true)", proc.stdout)

    def test_ip_sets(self) -> None:
        """Membership tests and SET writes: a write is seen by the later matches of the traversal,
        a counterexample has the membership that it needs, the full check sees a missing write,
        and the flags of every use of a set must be those of the key map."""
        code = """
import DiffProve.FirewallStatefulSym
open DiffProve DiffProve.Network DiffProve.FirewallSym DiffProve.FirewallStatefulSym

def km : RecentKeyMap := { sets := [(0, [true])] }
def inSrc (neg : Bool) : Cond := { negated := neg, test := .inSet 0 [true] }
def acceptAll : Chains := [("INPUT", [{ conds := [], target := .accept }])]
def dropAll : Chains := [("INPUT", [])]
-- Add the source, then accept the members: every packet is accepted, but for a set with more
-- dimensions than flags, which the kernel never matches nor changes
def addThenMatch : Chains := [("INPUT", [
  { conds := [], target := .update (.setMember 0 [true] true) },
  { conds := [inSrc false], target := .accept }])]
-- Delete the source, then accept the members: no packet is accepted
def delThenMatch : Chains := [("INPUT", [
  { conds := [], target := .update (.setMember 0 [true] false) },
  { conds := [inSrc false], target := .accept }])]
def matchOnly : Chains := [("INPUT", [{ conds := [inSrc false], target := .accept }])]
-- The members are accepted, and the others are added to the set
def matchOrAdd : Chains := [("INPUT", [
  { conds := [inSrc false], target := .accept },
  { conds := [], target := .update (.setMember 0 [true] true) }])]

def cexMember : Bool :=
  match checkStatefulRulesetEquiv matchOnly 0 .drop dropAll 0 .drop "INPUT" with
  | none => false
  | some p => p.sets 0 (p.setKey 0 [true]) && evalRuleset matchOnly 0 "INPUT" .drop p == .accept

def cexState : Bool :=
  match checkStatefulRulesetFullEquiv matchOrAdd 0 .drop matchOnly 0 .drop "INPUT" with
  | none => false
  | some p =>
    let r1 := evalRulesetFull matchOrAdd 0 "INPUT" .drop p
    let r2 := evalRulesetFull matchOnly 0 "INPUT" .drop p
    !p.sets 0 (p.setKey 0 [true]) && r1.1 == r2.1 &&
      r1.2.sets 0 (p.setKey 0 [true]) && !r2.2.sets 0 (p.setKey 0 [true])

#eval (isStatefulChains km addThenMatch, isStatefulChains {} addThenMatch,
  (match checkStatefulRulesetEquiv addThenMatch 0 .drop acceptAll 0 .drop "INPUT" with
    | some p => (p.setPorts 0).length == 7 && evalRuleset addThenMatch 0 "INPUT" .drop p == Action.drop
    | none => false),
  (checkStatefulRulesetEquiv delThenMatch 0 .drop acceptAll 0 .drop "INPUT").isSome,
  (checkStatefulRulesetEquiv delThenMatch 0 .drop dropAll 0 .drop "INPUT").isNone,
  cexMember, cexState,
  (checkStatefulRulesetFullEquiv matchOrAdd 0 .drop matchOrAdd 0 .drop "INPUT").isNone)
"""
        proc = run_lean_snippet(code)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("(true, false, true, true, true, true, true, true)", proc.stdout)

    def test_owner_ctreply_coupling_and_evolution(self) -> None:
        """Test owner (uid/gid/socket) and ctReply coupling, plus checkStatefulRulesetEvolution."""
        code = """
import DiffProve.FirewallStatefulSym
open DiffProve DiffProve.Network DiffProve.FirewallSym DiffProve.FirewallStatefulSym

-- Impossible owner rule: uid = 1000 AND socket = 0 (violates uid != 4294967296 -> socket = 1)
def chainsBadOwner : Chains := [
  ("INPUT", [
    { conds := [
        { negated := false, test := .attrIn .uid [⟨1000, 1000⟩] },
        { negated := false, test := .attrIn .socket [⟨0, 0⟩] }
      ],
      target := .accept }
  ])
]

-- Impossible direction rule: connState = new AND ctReply = 1
def chainsBadCtReply : Chains := [
  ("INPUT", [
    { conds := [
        { negated := false, test := .states [.new] },
        { negated := false, test := .attrIn .ctReply [⟨1, 1⟩] }
      ],
      target := .accept }
  ])
]

def chainsDrop : Chains := [("INPUT", [])]

-- Stateful evolution: V1 drops TCP 443; V2 rate-limits TCP 443 via bucket 0 (accepts if limit 0)
def v1 : Chains := [
  ("INPUT", [
    { conds := [{ negated := false, test := .proto 6 },
                { negated := false, test := .dstPorts [⟨80, 80⟩] }], target := .accept }
  ])
]

def v2Good : Chains := [
  ("INPUT", [
    { conds := [{ negated := false, test := .proto 6 },
                { negated := false, test := .dstPorts [⟨80, 80⟩] }], target := .accept },
    { conds := [{ negated := false, test := .proto 6 },
                { negated := false, test := .dstPorts [⟨443, 443⟩] },
                { negated := false, test := .limit 0 }], target := .accept }
  ])
]

def v2Regress : Chains := [
  ("INPUT", [
    { conds := [{ negated := false, test := .proto 6 },
                { negated := false, test := .dstPorts [⟨80, 80⟩] },
                { negated := false, test := .limit 0 }], target := .accept },
    { conds := [{ negated := false, test := .proto 6 },
                { negated := false, test := .dstPorts [⟨443, 443⟩] },
                { negated := false, test := .limit 0 }], target := .accept }
  ])
]

def tcpPort (port : Nat) : PacketSet :=
  PacketSet.box (proto := BoundedSet.range 6 6) (dstPort := BoundedSet.range port port)

def deltaHttps : PacketSet := tcpPort 443
def sshSpec : SafetySpec := [(tcpPort 22, fun a => a == .drop)]

def ownerPruned : Bool :=
  (checkStatefulRulesetEquiv chainsBadOwner 0 .drop chainsDrop 0 .drop "INPUT").isNone

def ctReplyPruned : Bool :=
  (checkStatefulRulesetEquiv chainsBadCtReply 0 .drop chainsDrop 0 .drop "INPUT").isNone

def evoCertified : Bool :=
  (checkStatefulRulesetEvolution v1 0 .drop v2Good 0 .drop "INPUT" SymSet.univ deltaHttps sshSpec).isNone

def evoRegressionCex : Bool :=
  match checkStatefulRulesetEvolution v1 0 .drop v2Regress 0 .drop "INPUT" SymSet.univ deltaHttps sshSpec with
  | some (.regression p) =>
    p.proto == 6 && p.dstPort == 80 && p.tokens 0 == 0 &&
    evalRuleset v1 0 "INPUT" .drop p == .accept &&
    evalRuleset v2Regress 0 "INPUT" .drop p == .drop
  | _ => false

#eval (ownerPruned, ctReplyPruned, evoCertified, evoRegressionCex)
"""
        proc = run_lean_snippet(code)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("(true, true, true, true)", proc.stdout)


def _axioms_of(stdout: str, prefix: str) -> dict[str, set[str]]:
    """The axioms of each theorem in the output of `#print axioms`, by name after `prefix`."""
    found: dict[str, set[str]] = {}
    pat = re.escape(prefix)
    for m in re.finditer(rf"'{pat}\.([\w.]+)' depends on axioms: \[([^\]]*)\]", stdout, re.DOTALL):
        found[m.group(1)] = {a.strip() for a in m.group(2).split(",") if a.strip()}
    for m in re.finditer(rf"'{pat}\.([\w.]+)' does not depend on any axioms", stdout):
        found[m.group(1)] = set()
    return found


# A V1 that records the source in `recent` list 0 and a V2 that does not. Every packet gets the
# same decision from both when they start from the same state, but V2 leaves the list unchanged.
RECENT_PAIR = """
import DiffProve.FirewallStatefulSym
open DiffProve DiffProve.Network DiffProve.FirewallSym DiffProve.FirewallStatefulSym

def chk : Cond := { negated := false, test := .recent .check 0 false 4294967295 none 1 false }
def setC : Cond := { negated := false, test := .recent .set 0 false 4294967295 none 0 false }
def v1 : Chains := [("INPUT", [{ conds := [chk], target := .drop }, { conds := [setC], target := .accept }])]
def v2 : Chains := [("INPUT", [{ conds := [chk], target := .drop }, { conds := [], target := .accept }])]
def pkt : Packet := { srcIp := 167772161, dstIp := 167772162, srcPort := 40000, dstPort := 22, proto := 6 }
def store0 : Store := { connmark := fun _ => 0, tokens := fun _ => 0, recent := fun _ _ => {}, sets := fun _ _ => false }
def trace2 : List TraceStep := [{ env := id, conn := 0, packet := pkt }, { env := id, conn := 0, packet := pkt }]
"""


class TestStatefulTraces(unittest.TestCase):
    def test_trace_axiom_audit(self) -> None:
        theorems = [
            "evalRulesetFull_fst",
            "runTrace_evolution",
            "runTrace_eq",
            "evalRulesetFull_trace_eq",
            "evalRulesetFull_trace_evolution",
        ]
        lines = ["import DiffProve.Network", "open DiffProve.Network"]
        lines.extend(f"#print axioms {t}" for t in theorems)
        proc = run_lean_snippet("\n".join(lines) + "\n")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        found = _axioms_of(proc.stdout, "DiffProve.Network")
        for t in theorems:
            self.assertIn(t, found, f"Missing axiom report for {t}:\n{proc.stdout}")
            self.assertEqual(found[t] - ALLOWED_AXIOMS, set(), t)

    def test_two_packet_trace_of_old_certified_pair(self) -> None:
        """The per-decision checker certifies the pair, but on a trace of two packets of one source
        the second packet is dropped by V1 and accepted by V2."""
        code = RECENT_PAIR + """
#eval (checkStatefulRulesetEquiv v1 0 .accept v2 0 .accept "INPUT").isNone
#eval (runTrace (evalRulesetFull v1 0 "INPUT" .accept) store0 trace2).map (·.2)
#eval (runTrace (evalRulesetFull v2 0 "INPUT" .accept) store0 trace2).map (·.2)
"""
        proc = run_lean_snippet(code)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        out = proc.stdout.split("\n")
        self.assertEqual(out[0].strip(), "true", proc.stdout)
        self.assertIn("[DiffProve.Network.Action.accept, DiffProve.Network.Action.drop]", proc.stdout)
        self.assertIn("[DiffProve.Network.Action.accept, DiffProve.Network.Action.accept]", proc.stdout)

    def test_full_check_rejects_missing_recent_set(self) -> None:
        """The full checker finds a packet for which V2 leaves list 0 without the hit of V1."""
        code = RECENT_PAIR + """
def cex : Bool :=
  match checkStatefulRulesetFullEquiv v1 0 .accept v2 0 .accept "INPUT" with
  | none => false
  | some p =>
    let r1 := evalRulesetFull v1 0 "INPUT" .accept p
    let r2 := evalRulesetFull v2 0 "INPUT" .accept p
    r1.1 == r2.1 && (r1.2.recent 0 p.srcIp).hits none != (r2.2.recent 0 p.srcIp).hits none
#eval (cex, (checkStatefulRulesetFullEquiv v1 0 .accept v1 0 .accept "INPUT").isNone)
"""
        proc = run_lean_snippet(code)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("(true, true)", proc.stdout)

    def test_full_check_rejects_missing_save_mark_and_limit(self) -> None:
        code = """
import DiffProve.FirewallStatefulSym
open DiffProve DiffProve.Network DiffProve.FirewallSym DiffProve.FirewallStatefulSym

def saveV1 : Chains := [("INPUT", [
  { conds := [], target := .update (.mark 0 16) },
  { conds := [], target := .update (.saveMark 0 4294967295) },
  { conds := [], target := .accept }])]
def saveV2 : Chains := [("INPUT", [
  { conds := [], target := .update (.mark 0 16) },
  { conds := [], target := .accept }])]
def limitV1 : Chains := [("INPUT", [
  { conds := [{ negated := false, test := .limit 0 }], target := .accept },
  { conds := [], target := .accept }])]
def limitV2 : Chains := [("INPUT", [{ conds := [], target := .accept }])]

def saveCex : Bool :=
  match checkStatefulRulesetFullEquiv saveV1 0 .drop saveV2 0 .drop "INPUT" with
  | none => false
  | some p =>
    let r1 := evalRulesetFull saveV1 0 "INPUT" .drop p
    let r2 := evalRulesetFull saveV2 0 "INPUT" .drop p
    p.tracked && r1.1 == r2.1 && r1.2.connmark != r2.2.connmark

def limitCex : Bool :=
  match checkStatefulRulesetFullEquiv limitV1 0 .drop limitV2 0 .drop "INPUT" with
  | none => false
  | some p =>
    let r1 := evalRulesetFull limitV1 0 "INPUT" .drop p
    let r2 := evalRulesetFull limitV2 0 "INPUT" .drop p
    r1.1 == r2.1 && r1.2.tokens 0 != r2.2.tokens 0

#eval ((checkStatefulRulesetEquiv saveV1 0 .drop saveV2 0 .drop "INPUT").isNone,
  (checkStatefulRulesetEquiv limitV1 0 .drop limitV2 0 .drop "INPUT").isNone, saveCex, limitCex)
"""
        proc = run_lean_snippet(code)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("(true, true, true, true)", proc.stdout)

    def test_full_evolution_state_changes(self) -> None:
        """With the whole space as delta, the pair is an effective change; it is a regression of
        the persistent state unless state changes are allowed."""
        code = RECENT_PAIR + """
def verdict (allowed : Bool) : String :=
  match checkStatefulRulesetFullEvolution v1 0 .accept v2 0 .accept "INPUT" SymSet.univ SymSet.univ []
      allowed with
  | none => "certified"
  | some (.regression _) => "regression"
  | some .ineffective => "ineffective"
  | some (.safetyViolation _) => "safety"
#eval (verdict false, verdict true)
"""
        proc = run_lean_snippet(code)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn('("regression", "certified")', proc.stdout)



class TestStateChangesThroughTheIntent(unittest.TestCase):
    """
    End to end, from iptables files and an intent: a V2 that opens the delta and drops a write of the
    persistent state there (a `recent --set`, a `CONNMARK --save-mark`, a `limit` token) is a
    regression naming the cell, and is certified with `state_changes: allowed`. A write dropped
    outside the delta stays a regression.
    """

    INTENT = (
        "delta:\n  source_cidr: '0.0.0.0/0'\n  dst_port: 443\n  proto: tcp\n  expected_action: accept\n"
    )
    OPEN = "-A INPUT -p tcp -m tcp --dport 443 -j ACCEPT"
    WRITES = (
        ("-A INPUT -p tcp -m tcp --dport 443 -m recent --set --name WEB", "no longer updates `recent` list"),
        ("-A INPUT -p tcp -m tcp --dport 443 -j CONNMARK --save-mark", "no longer updates the connection mark"),
        ("-A INPUT -p tcp -m tcp --dport 443 -m limit --limit 5/min -j LOG", "no longer updates token bucket"),
    )

    def report(  # type: ignore[no-untyped-def]
        self, tmp: Path, v1: list[str], v2: list[str], intent: str, kernel: bool = False, **options: object
    ):
        from lean_diff_proof import symbolic

        paths = []
        for name, text in (("v1.ipt", "\n".join(["-P INPUT DROP", *v1])), ("v2.ipt", "\n".join(["-P INPUT DROP", *v2])),
                           ("intent.yaml", intent)):  # fmt: skip
            path = tmp / name
            path.write_text(text + "\n", encoding="utf-8")
            paths.append(path)
        problem = symbolic.load("firewall", *paths)
        check = symbolic.check_in_kernel if kernel else symbolic.check
        report = check(problem, **options)  # type: ignore[arg-type]
        self.assertEqual(report.unsupported, "")
        return {o.name: o for o in report.obligations}

    def test_kernel_proves_the_state_claim(self) -> None:
        """The checker evaluated by the kernel proves the claim on the persistent state with the full checker."""
        import tempfile

        write, _ = self.WRITES[0]
        for intent in (self.INTENT + "state_changes: allowed\n", self.INTENT):
            with self.subTest(intent=intent), tempfile.TemporaryDirectory() as tmp:
                lean = Path(tmp) / "kept.lean"
                v2 = [write, self.OPEN] if intent == self.INTENT else [self.OPEN]
                found = self.report(Path(tmp), [write], v2, intent, kernel=True, keep_lean=lean)
                self.assertTrue(all(o.passed for o in found.values()), found)
                source = lean.read_text(encoding="utf-8")
                self.assertIn("NonRegression evolution ∧ NonRegression fullEvolution ∧", source)
                self.assertIn(f"SymSet.univ delta [] {'true' if 'allowed' in intent else 'false'}", source)

    def test_dropped_write_in_the_delta(self) -> None:
        import tempfile

        for write, text in self.WRITES:
            with self.subTest(write=write), tempfile.TemporaryDirectory() as tmp:
                found = self.report(Path(tmp), [write], [self.OPEN], self.INTENT)
                self.assertEqual([name for name, o in found.items() if not o.passed], ["firewall_non_regression"])
                self.assertIn(text, found["firewall_non_regression"].counterexample)
                self.assertIn("V1=DROP, V2=ACCEPT, and it", found["firewall_non_regression"].counterexample)
                found = self.report(Path(tmp), [write], [self.OPEN], self.INTENT + "state_changes: allowed\n")
                self.assertTrue(all(o.passed for o in found.values()), found)

    def test_dropped_write_outside_the_delta(self) -> None:
        import tempfile

        outside = "-A INPUT -p udp -m recent --set --name DNS"
        with tempfile.TemporaryDirectory() as tmp:
            found = self.report(Path(tmp), [outside], [self.OPEN], self.INTENT + "state_changes: allowed\n")
            self.assertEqual([name for name, o in found.items() if not o.passed], ["firewall_non_regression"])
            self.assertIn(
                "DROP in V1 and V2, and it no longer updates `recent` list `recent --name DNS`",
                found["firewall_non_regression"].counterexample,
            )


if __name__ == "__main__":
    unittest.main()
