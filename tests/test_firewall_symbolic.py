"""Tests for DiffProve.FirewallSym: build, axiom audit, brute-force agreement,
user-defined chains (jump/goto/RETURN/continue), and counterexample extraction."""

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


class TestFirewallSymBuildAndAxioms(unittest.TestCase):
    def test_lake_build_firewall_sym(self) -> None:
        proc = subprocess.run(
            ["lake", "build", "DiffProve.FirewallSym"],
            cwd=LEAN_CORE,
            env=_lean_env(),
            text=True,
            capture_output=True,
            timeout=180,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_axiom_audit(self) -> None:
        theorems = [
            "mem_compileMatch",
            "mem_compileCond",
            "mem_compileRule",
            "symEvalRules_correct",
            "symEvalCalled_correct",
            "symEvalChain_correct",
            "symEvalRuleset_correct",
            "checkEquiv_none_iff",
            "checkEquiv_some",
            "checkSafety_none_iff",
            "checkSafety_some",
            "checkDiffEvolution_none_iff",
            "checkDiffEvolution_safetyViolation",
            "checkDiffEvolution_ineffective",
            "checkDiffEvolution_regression",
            "checkRulesetEquiv_none_iff",
            "checkRulesetEvolution_none_iff",
        ]
        lines = ["import DiffProve.FirewallSym", "open DiffProve.FirewallSym"]
        lines.extend(f"#print axioms {t}" for t in theorems)
        proc = run_lean_snippet("\n".join(lines) + "\n")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

        found: dict[str, set[str]] = {}
        for line in proc.stdout.splitlines():
            m = re.match(r"'DiffProve\.FirewallSym\.(\w+)' depends on axioms: \[([^\]]*)\]", line)
            if m:
                ax = {a.strip() for a in m.group(2).split(",") if a.strip()}
                found[m.group(1)] = ax
            elif "does not depend on any axioms" in line:
                m2 = re.match(r"'DiffProve\.FirewallSym\.(\w+)' does not depend on any axioms", line)
                if m2:
                    found[m2.group(1)] = set()

        for t in theorems:
            self.assertIn(t, found, f"Missing axiom report for {t}:\n{proc.stdout}")
            extra = found[t] - ALLOWED_AXIOMS
            self.assertEqual(extra, set(), f"Unexpected axioms for {t}: {extra}")


class TestFirewallSymExecution(unittest.TestCase):
    def test_bruteforce_agreement_small_universe(self) -> None:
        """Symbolic partition matches Network.evalChain on every packet in a small universe
        covering all supported stateless match types and negated conditions."""
        code = """
import DiffProve.FirewallSym
open DiffProve DiffProve.Network DiffProve.FirewallSym

def mkPkt (sip dip sp dp pr : Nat) (iface : List Char) (cs : ConnState)
    (flags itype icode : Nat) (mac : Option Nat) : Packet :=
  { srcIp := sip, dstIp := dip, srcPort := sp, dstPort := dp, proto := pr,
    inIface := iface, outIface := "eth1".toList, connState := cs,
    tcpFlags := flags, icmpType := itype, icmpCode := icode, srcMac := mac }

def sampleRules : List Rule := [
  -- Rule 1: accept established/related
  { conds := [{ negated := false, test := .states [.established, .related] }],
    target := .accept },
  -- Rule 2: log (continue) all packets on eth0
  { conds := [{ negated := false, test := .inIface "eth0".toList false }],
    target := .continue },
  -- Rule 3: drop TCP SYN+RST invalid flag combo
  { conds := [
      { negated := false, test := .proto 6 },
      { negated := false, test := .tcpFlags 6 6 }
    ],
    target := .drop },
  -- Rule 4: accept ICMP echo request (type 8, code 0) with a source MAC
  { conds := [
      { negated := false, test := .proto 1 },
      { negated := false, test := .icmp 8 (some 0) },
      { negated := false, test := .hasSrcMac }
    ],
    target := .accept },
  -- Rule 5: reject eitherPort 22 from 10.0.0.1..10.0.0.2 unless negated inIface lo
  { conds := [
      { negated := false, test := .srcRange ⟨10, 11⟩ },
      { negated := false, test := .eitherPorts [⟨22, 22⟩] },
      { negated := true,  test := .inIface "lo".toList false }
    ],
    target := .reject },
  -- Rule 6: accept TCP to ports 80 or 443
  { conds := [
      { negated := false, test := .proto 6 },
      { negated := false, test := .dstPorts [⟨80, 80⟩, ⟨443, 443⟩] }
    ],
    target := .accept }
]

def lookupPartition (part : Partition) (sp : StatelessPacket) : List Action :=
  (part.filter fun c => SymSet.contains c.1 sp).map Prod.snd

def testUniverse : List Packet := Id.run do
  let mut out : List Packet := []
  for sip in [10, 12] do
    for dp in [22, 80, 443, 8080] do
      for sp in [22, 12345] do
        for pr in [1, 6] do
          for iface in ["eth0".toList, "lo".toList] do
            for cs in [ConnState.new, ConnState.established] do
              for flags in [2, 6] do
                for mac in [none, some 42] do
                  out := mkPkt sip 100 sp dp pr iface cs flags 8 0 mac :: out
  return out

def runBruteforce : Bool :=
  let part := symEvalChain sampleRules .drop
  testUniverse.all fun p =>
    if hp : p.headerValid then
      let sp := StatelessPacket.ofPacket p hp
      let acts := lookupPartition part sp
      let concrete := evalChain sampleRules .drop p
      acts == [concrete]
    else false

#eval (isStatelessRules sampleRules, runBruteforce)
"""
        proc = run_lean_snippet(code)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("(true, true)", proc.stdout)

    def test_jumps_goto_return_continue_chains(self) -> None:
        """Multi-chain rulesets with jump, goto, RETURN, and continue:
        1. Symbolic evaluation agrees with concrete evalRuleset on a test grid.
        2. Flattening equivalence is certified (`checkRulesetEquiv = none`).
        3. Subtle jump-vs-goto semantic difference is caught with a real counterexample."""
        code = """
import DiffProve.FirewallSym
open DiffProve DiffProve.Network DiffProve.FirewallSym

-- Subchain WEB:
--   if dstPort = 80 -> accept
--   if srcIp = 10   -> return (back to caller!)
--   if dstPort = 443 -> accept
--   (implicit fallthrough -> return)
def webChain : List Rule := [
  { conds := [{ negated := false, test := .dstPorts [⟨80, 80⟩] }], target := .accept },
  { conds := [{ negated := false, test := .srcRange ⟨10, 10⟩ }], target := .return },
  { conds := [{ negated := false, test := .dstPorts [⟨443, 443⟩] }], target := .accept }
]

-- Subchain AUDIT:
--   continue (log)
--   goto WEB
def auditChain : List Rule := [
  { conds := [], target := .continue },
  { conds := [], target := .goto "WEB" }
]

-- Ruleset with jump:
--   INPUT: if proto = 6 -> jump AUDIT; if dstPort = 443 -> reject; policy = drop
-- For srcIp=10, proto=6, dstPort=443:
--   INPUT jumps to AUDIT -> goto WEB -> srcIp=10 hits RETURN -> returns from AUDIT to INPUT
--   -> INPUT continues to next rule (dstPort=443 -> reject)!
def chainsJump : Chains := [
  ("INPUT", [
    { conds := [{ negated := false, test := .proto 6 }], target := .jump "AUDIT" },
    { conds := [{ negated := false, test := .dstPorts [⟨443, 443⟩] }], target := .reject }
  ]),
  ("AUDIT", auditChain),
  ("WEB", webChain)
]

-- Equivalent flat chain for chainsJump (policy drop):
def chainsFlatEquiv : Chains := [
  ("INPUT", [
    { conds := [{ negated := false, test := .proto 6 },
                { negated := false, test := .dstPorts [⟨80, 80⟩] }], target := .accept },
    { conds := [{ negated := false, test := .proto 6 },
                { negated := true,  test := .srcRange ⟨10, 10⟩ },
                { negated := false, test := .dstPorts [⟨443, 443⟩] }], target := .accept },
    { conds := [{ negated := false, test := .dstPorts [⟨443, 443⟩] }], target := .reject }
  ])
]

-- Ruleset with goto instead of jump in INPUT:
-- For srcIp=10, proto=6, dstPort=443:
--   INPUT gotos AUDIT -> goto WEB -> srcIp=10 hits RETURN -> returns directly to INPUT policy (drop)!
--   Unlike jump, it does NOT run the trailing reject rule in INPUT!
def chainsGoto : Chains := [
  ("INPUT", [
    { conds := [{ negated := false, test := .proto 6 }], target := .goto "AUDIT" },
    { conds := [{ negated := false, test := .dstPorts [⟨443, 443⟩] }], target := .reject }
  ]),
  ("AUDIT", auditChain),
  ("WEB", webChain)
]

def checkFlatEquiv : Bool :=
  (checkRulesetEquiv chainsJump 3 .drop chainsFlatEquiv 0 .drop "INPUT").isNone

def checkJumpVsGoto : Bool :=
  match checkRulesetEquiv chainsJump 3 .drop chainsGoto 3 .drop "INPUT" with
  | none => false
  | some cex =>
    let p := cex.toPacket
    let a1 := evalRuleset chainsJump 3 "INPUT" .drop p
    let a2 := evalRuleset chainsGoto 3 "INPUT" .drop p
    a1 == .reject && a2 == .drop && p.srcIp == 10 && p.proto == 6 && p.dstPort == 443

#eval (isStatelessChains chainsJump, checkFlatEquiv, checkJumpVsGoto)
"""
        proc = run_lean_snippet(code)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("(true, true, true)", proc.stdout)

    def test_diff_evolution_and_counterexamples(self) -> None:
        """Test checkDiffEvolution across all 4 outcomes:
        1. Certified (none)
        2. Safety violation (some (.safetyViolation cex))
        3. Ineffective / shadowed rule (some .ineffective)
        4. Regression outside delta (some (.regression cex))"""
        code = """
import DiffProve.FirewallSym
open DiffProve DiffProve.Network DiffProve.FirewallSym

-- Base firewall V1: allow TCP 80, drop everything else.
def v1 : Chains := [
  ("INPUT", [
    { conds := [{ negated := false, test := .proto 6 },
                { negated := false, test := .dstPorts [⟨80, 80⟩] }], target := .accept }
  ])
]

-- Good evolution V2: also allow TCP 443 (HTTPS).
def v2Good : Chains := [
  ("INPUT", [
    { conds := [{ negated := false, test := .proto 6 },
                { negated := false, test := .dstPorts [⟨80, 80⟩] }], target := .accept },
    { conds := [{ negated := false, test := .proto 6 },
                { negated := false, test := .dstPorts [⟨443, 443⟩] }], target := .accept }
  ])
]

-- Unsafe V2: allows TCP 22 (SSH) too, violating safety spec "SSH must be dropped".
def v2Unsafe : Chains := [
  ("INPUT", [
    { conds := [{ negated := false, test := .proto 6 },
                { negated := false, test := .dstPorts [⟨80, 80⟩, ⟨443, 443⟩, ⟨22, 22⟩] }],
      target := .accept }
  ])
]

-- Shadowed V2: adds TCP 443 allow rule AFTER a catch-all drop rule!
def v2Shadowed : Chains := [
  ("INPUT", [
    { conds := [{ negated := false, test := .proto 6 },
                { negated := false, test := .dstPorts [⟨80, 80⟩] }], target := .accept },
    { conds := [], target := .drop },
    { conds := [{ negated := false, test := .proto 6 },
                { negated := false, test := .dstPorts [⟨443, 443⟩] }], target := .accept }
  ])
]

-- Regressing V2: allows TCP 443 (in delta) BUT accidentally breaks TCP 80 (outside delta)!
def v2Regress : Chains := [
  ("INPUT", [
    { conds := [{ negated := false, test := .proto 6 },
                { negated := false, test := .dstPorts [⟨443, 443⟩] }], target := .accept }
  ])
]

def tcpPort (port : Nat) : PacketSet :=
  PacketSet.box (proto := BoundedSet.range 6 6) (dstPort := BoundedSet.range port port)

def deltaHttps : PacketSet := tcpPort 443
def sshSpec : SafetySpec := [(tcpPort 22, fun a => a == .drop)]

def resGood : Bool :=
  (checkRulesetEvolution v1 0 .drop v2Good 0 .drop "INPUT" SymSet.univ deltaHttps sshSpec).isNone

def resUnsafe : Bool :=
  match checkRulesetEvolution v1 0 .drop v2Unsafe 0 .drop "INPUT" SymSet.univ deltaHttps sshSpec with
  | some (.safetyViolation cex) =>
    let p := cex.toPacket
    p.proto == 6 && p.dstPort == 22 && evalRuleset v2Unsafe 0 "INPUT" .drop p == .accept
  | _ => false

def resShadowed : Bool :=
  match checkRulesetEvolution v1 0 .drop v2Shadowed 0 .drop "INPUT" SymSet.univ deltaHttps sshSpec with
  | some .ineffective => true
  | _ => false

def resRegress : Bool :=
  match checkRulesetEvolution v1 0 .drop v2Regress 0 .drop "INPUT" SymSet.univ deltaHttps sshSpec with
  | some (.regression cex) =>
    let p := cex.toPacket
    p.proto == 6 && p.dstPort == 80 &&
    evalRuleset v1 0 "INPUT" .drop p == .accept &&
    evalRuleset v2Regress 0 "INPUT" .drop p == .drop
  | _ => false

#eval (resGood, resUnsafe, resShadowed, resRegress)
"""
        proc = run_lean_snippet(code)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("(true, true, true, true)", proc.stdout)


if __name__ == "__main__":
    unittest.main()
