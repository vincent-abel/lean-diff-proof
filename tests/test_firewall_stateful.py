"""Matches and targets that read or change the kernel state: semantics, parsing, evolutions, coverage."""

from __future__ import annotations

from collections.abc import Callable

import yaml
from corpus import corpus_file
from test_firewall_model import INTENT, LIMIT, NEW_RULE, TCP, UDP, EvolutionTestCase, ModelTestCase, ip

from lean_diff_proof.frontends import firewall
from lean_diff_proof.frontends.firewall import Condition, Packet, UnsupportedFirewallRuleError
from lean_diff_proof.runner import run_lean_verification

SRC, DST = ip(192, 0, 2, 7), ip(198, 51, 100, 1)
BASE = Packet(SRC, 443, TCP, dst_ip=DST)
BUCKET = ("limit --limit 5/min", 1)
TABLE = ("hashlimit --hashlimit-upto 1/sec --hashlimit-name h", 1)
LIST = ("recent --name A", 1)
UPTO = "-m hashlimit --hashlimit-upto 1/sec --hashlimit-name h"
ABOVE = "-m hashlimit --hashlimit-above 1/sec --hashlimit-name h"
PRESERVING = "  preserve_earlier_rules: true\n"

Change = Callable[[Packet], Packet]


def having(**fields: object) -> Change:
    return lambda p: firewall.replace(p, **fields)


def attribute(*pairs: tuple[str, int], **fields: object) -> Change:
    def change(p: Packet) -> Packet:
        p = firewall.replace(p, **fields)
        for name, value in pairs:
            p = p.with_attribute(name, value)
        return p

    return change


def tokens(count: int, bucket: firewall.MatchKey = BUCKET) -> Change:
    return lambda p: p.with_tokens(bucket, count)


def seen(*ages: int, address: int = SRC, same_ttl: bool = True, key: firewall.MatchKey = LIST) -> Change:
    """The list holds the address, with hits that have these ages in seconds."""
    return lambda p: p.with_recent(key, address, ages, same_ttl)


def true_at(text: str, *histories: firewall.History) -> Change:
    return having(true_opaque=frozenset(((text, 1), history) for history in histories))


def unchanged(p: Packet) -> Packet:
    return p


def holding(*element: int, ports: tuple[bool, ...] = (False,)) -> Change:
    """The set `s`, whose elements have these kinds of dimensions, holds the element."""
    key = ("ip set s", 1)
    return lambda p: firewall.replace(p.with_set_member(key, element, True), set_ports=((key, ports),))


def ports_only(*ports: bool) -> Change:
    """The set `s` has these kinds of dimensions, and holds nothing."""
    return lambda p: firewall.replace(p, set_ports=((("ip set s", 1), ports),))


MARK_CASES: tuple[tuple[str, Change, str], ...] = (
    # (rules separated by `;`, change of BASE, decision with policy DROP)
    ("INPUT -m mark --mark 0x10/0xf0 -j ACCEPT", having(mark=0x21F), "accept"),
    ("INPUT -m mark --mark 0x10/0xf0 -j ACCEPT", having(mark=0x2F), "drop"),
    ("INPUT -m mark ! --mark 0x10/0xf0 -j ACCEPT", having(mark=0x2F), "accept"),
    ("INPUT -m mark --mark 7 -j ACCEPT", having(mark=0x107), "drop"),
    ("INPUT -j MARK --set-mark 5; INPUT -m mark --mark 5 -j ACCEPT", having(mark=0xFF), "accept"),
    ("INPUT -p udp -j MARK --set-mark 5; INPUT -m mark --mark 5 -j ACCEPT", unchanged, "drop"),
    ("INPUT -m mark --mark 5 -j ACCEPT; INPUT -j MARK --set-mark 5", unchanged, "drop"),
    ("INPUT -j MARK --set-xmark 0x3/0x1; INPUT -m mark --mark 5 -j ACCEPT", having(mark=7), "accept"),
    ("INPUT -j MARK --set-mark 0x2/0x1; INPUT -m mark --mark 6 -j ACCEPT", having(mark=7), "accept"),
    ("INPUT -j MARK --and-mark 0x3; INPUT -m mark --mark 3 -j ACCEPT", having(mark=7), "accept"),
    ("INPUT -j MARK --or-mark 0x8; INPUT -m mark --mark 9 -j ACCEPT", having(mark=1), "accept"),
    ("INPUT -j MARK --xor-mark 0x3; INPUT -m mark --mark 2 -j ACCEPT", having(mark=1), "accept"),
    # The mark set in a called chain is read by the calling one
    ("INPUT -j a; INPUT -m mark --mark 5 -j ACCEPT; a -j MARK --set-mark 5", unchanged, "accept"),
    ("INPUT -j CONNMARK --set-mark 9; INPUT -m connmark --mark 9 -j ACCEPT", unchanged, "accept"),
    # Without a connection there is no mark to set or to read, even for a negated match
    ("INPUT -j CONNMARK --set-mark 9; INPUT -m connmark --mark 9 -j ACCEPT", having(conn_state="untracked"), "drop"),
    ("INPUT -m connmark ! --mark 9 -j ACCEPT", having(conn_state="invalid"), "drop"),
    ("INPUT -m connmark ! --mark 9 -j ACCEPT", unchanged, "accept"),
    (
        "INPUT -j CONNMARK --save-mark --nfmask 0xf --ctmask 0xff; INPUT -m connmark --mark 0x102 -j ACCEPT",
        having(mark=0x12, connmark=0x105), "accept",
    ),
    (
        "INPUT -j CONNMARK --restore-mark --mask 0x3; INPUT -m mark --mark 0x13 -j ACCEPT",
        having(mark=0x10, connmark=0x7), "accept",
    ),
    ("INPUT -j CONNMARK --restore-mark; INPUT -m mark --mark 7 -j ACCEPT", having(connmark=7, conn_state="invalid"), "drop"),
)  # fmt: skip

TWICE = "INPUT -j a; INPUT -j a"
BUCKET_CASES: tuple[tuple[str, Change, str], ...] = (
    (f"INPUT {LIMIT} -j ACCEPT", tokens(1), "accept"),
    (f"INPUT {LIMIT} -j ACCEPT", unchanged, "drop"),
    # Two jumps evaluate one rule twice: the second evaluation sees the token taken by the first
    (f"{TWICE}; a {LIMIT} -j RETURN; a -j ACCEPT", tokens(0), "accept"),
    (f"{TWICE}; a {LIMIT} -j RETURN; a -j ACCEPT", tokens(1), "accept"),
    (f"{TWICE}; a {LIMIT} -j RETURN; a -j ACCEPT", tokens(2), "drop"),
    # Two rules with the same text have two buckets
    (f"INPUT {LIMIT} -j LOG; INPUT {LIMIT} -j ACCEPT", tokens(2), "drop"),
    (f"INPUT {LIMIT} -j LOG; INPUT {LIMIT} -j ACCEPT", tokens(1, (BUCKET[0], 2)), "accept"),
    # A token is taken even when a later condition of the rule is false, but not when an earlier one is
    (f"INPUT -j a; INPUT -j MARK --set-mark 1; INPUT -j a; a {LIMIT} -m mark --mark 1 -j ACCEPT", tokens(1), "drop"),
    (f"INPUT -j a; INPUT -j MARK --set-mark 1; INPUT -j a; a {LIMIT} -m mark --mark 1 -j ACCEPT", tokens(2), "accept"),
    (f"INPUT -j a; INPUT -j MARK --set-mark 1; INPUT -j a; a -m mark --mark 1 {LIMIT} -j ACCEPT", tokens(1), "accept"),
    (f"{TWICE}; a {LIMIT} -p udp -j REJECT; a {LIMIT} -p tcp -j ACCEPT", tokens(1, (BUCKET[0], 2)), "accept"),
    # Two matches on one hashlimit table share its buckets
    (f"INPUT {UPTO} -j ACCEPT", tokens(1, TABLE), "accept"),
    (f"INPUT {ABOVE} -j ACCEPT", tokens(1, TABLE), "drop"),
    (f"INPUT {ABOVE} -j ACCEPT", tokens(0, TABLE), "accept"),
    (f"INPUT {UPTO} -j LOG; INPUT {ABOVE} -j REJECT; INPUT -j ACCEPT", tokens(1, TABLE), "reject"),
    (f"INPUT {UPTO} -j LOG; INPUT {ABOVE} -j REJECT; INPUT -j ACCEPT", tokens(2, TABLE), "accept"),
)

SET, CHECK = "INPUT -m recent --set --name A", "INPUT -m recent --rcheck --name A"
RECENT_CASES: tuple[tuple[str, Change, str], ...] = (
    (f"{CHECK} -j ACCEPT", unchanged, "drop"),
    (f"{CHECK} -j ACCEPT", seen(500), "accept"),
    (f"{SET}; {CHECK} -j ACCEPT", unchanged, "accept"),
    (f"{CHECK} -j ACCEPT; {SET}", unchanged, "drop"),
    (f"{SET} -j ACCEPT", unchanged, "accept"),
    (f"{SET}; {CHECK} --seconds 60 --hitcount 2 -j ACCEPT", unchanged, "drop"),
    (f"{SET}; {CHECK} --seconds 60 --hitcount 2 -j ACCEPT", seen(60), "accept"),
    (f"{SET}; {CHECK} --seconds 60 --hitcount 2 -j ACCEPT", seen(61), "drop"),
    (f"{SET}; {CHECK} --hitcount 3 -j ACCEPT", seen(61, 900), "accept"),
    (f"{TWICE}; {CHECK} --hitcount 2 -j ACCEPT; a -m recent --set --name A", unchanged, "accept"),
    ("INPUT -m recent --set --name B; INPUT -m recent --rcheck --name A -j ACCEPT", unchanged, "drop"),
    # `--update` records the address when it matches, and only then
    (f"INPUT -m recent --update --seconds 60 --name A; {CHECK} --hitcount 2 -j ACCEPT", seen(10), "accept"),
    (f"INPUT -m recent --update --seconds 60 --name A; {CHECK} --hitcount 2 -j ACCEPT", seen(70), "drop"),
    (f"INPUT -m recent ! --update --seconds 60 --name A; {CHECK} --seconds 5 -j ACCEPT", seen(70), "accept"),
    (f"INPUT -m recent ! --update --seconds 60 --name A; {CHECK} -j ACCEPT", unchanged, "drop"),
    (f"INPUT -m recent --remove --name A; {CHECK} -j REJECT; INPUT -j ACCEPT", seen(1, 2), "accept"),
    ("INPUT -m recent --remove --name A -j ACCEPT", unchanged, "drop"),
    (f"INPUT -m recent ! --set --name A -j REJECT; {CHECK} -j ACCEPT", unchanged, "accept"),
    # The key is the source or the destination address, under the mask of the list
    (f"INPUT -m recent --set --name A --rdest; {CHECK} -j ACCEPT", unchanged, "drop"),
    (f"INPUT -m recent --set --name A --rdest; {CHECK} -j ACCEPT", having(dst_ip=SRC), "accept"),
    (f"{CHECK} --rdest -j ACCEPT", seen(1, address=DST), "accept"),
    (
        f"{CHECK} --mask 255.255.255.0 -j ACCEPT",
        seen(1, address=ip(192, 0, 2, 0), key=("recent --name A --mask 255.255.255.0", 1)), "accept",
    ),
    (f"{CHECK} --rttl -j ACCEPT", seen(1, same_ttl=False), "drop"),
    (f"{CHECK} --rttl -j ACCEPT", seen(1), "accept"),
    (f"{SET}; {CHECK} --rttl -j ACCEPT", seen(1, same_ttl=False), "accept"),
)  # fmt: skip

ATTRIBUTE_CASES: tuple[tuple[str, Change, str], ...] = (
    ("INPUT -m owner --uid-owner 1000-1005 -j ACCEPT", attribute(("uid", 1005)), "accept"),
    ("INPUT -m owner --uid-owner 1000-1005 -j ACCEPT", attribute(("uid", 1006)), "drop"),
    ("INPUT -m owner --gid-owner 10 -j ACCEPT", attribute(("gid", 10)), "accept"),
    ("INPUT -m owner --uid-owner root -j ACCEPT", unchanged, "drop"),
    ("INPUT -m owner ! --uid-owner 0 -j ACCEPT", unchanged, "accept"),
    ("INPUT -m owner --socket-exists -j ACCEPT", attribute(("uid", 0)), "accept"),
    ("INPUT -m owner ! --socket-exists -j ACCEPT", unchanged, "accept"),
    ("INPUT -m connlimit --connlimit-above 3 -j ACCEPT", attribute(("connsFrom 32", 4)), "accept"),
    ("INPUT -m connlimit --connlimit-above 3 -j ACCEPT", attribute(("connsFrom 32", 3)), "drop"),
    ("INPUT -m connlimit --connlimit-upto 3 --connlimit-mask 24 -j ACCEPT", attribute(("connsFrom 24", 3)), "accept"),
    ("INPUT -m connlimit --connlimit-upto 3 --connlimit-daddr -j ACCEPT", attribute(("connsTo 32", 4)), "drop"),
    ("INPUT -m connlimit ! --connlimit-above 3 -j ACCEPT", attribute(("connsFrom 32", 4)), "drop"),
    ("INPUT -m length --length 100:200 -j ACCEPT", attribute(("length", 200)), "accept"),
    ("INPUT -m length ! --length 100: -j ACCEPT", attribute(("length", 99)), "accept"),
    ("INPUT -m ttl --ttl-lt 5 -j ACCEPT", attribute(("ttl", 5)), "drop"),
    ("INPUT -m ttl --ttl-gt 5 -j ACCEPT", attribute(("ttl", 6)), "accept"),
    ("INPUT -m ttl ! --ttl-eq 64 -j ACCEPT", unchanged, "drop"),
    ("INPUT -m ttl --ttl-gt 255 -j ACCEPT", attribute(("ttl", 255)), "drop"),
    ("INPUT -m hl --hl-eq 64 -j ACCEPT", unchanged, "accept"),
    ("INPUT -m dscp --dscp-class EF -j ACCEPT", attribute(("tos", 0xBB)), "accept"),
    ("INPUT -m dscp --dscp 0x2e -j ACCEPT", attribute(("tos", 0x2E)), "drop"),
    ("INPUT -m tos --tos 0x10/0x3f -j ACCEPT", attribute(("tos", 0xD0)), "accept"),
    ("INPUT -m tos --tos Minimize-Delay -j ACCEPT", attribute(("tos", 0x18)), "drop"),
    ("INPUT -m addrtype --dst-type LOCAL,BROADCAST -j ACCEPT", attribute(("dstType", 3)), "accept"),
    ("INPUT -m addrtype --src-type LOCAL --dst-type LOCAL -j ACCEPT", attribute(("dstType", 2)), "drop"),
    ("INPUT -m addrtype ! --dst-type LOCAL --limit-iface-in -j ACCEPT", attribute(("dstType", 2)), "accept"),
    ("INPUT -m pkttype --pkt-type multicast -j ACCEPT", attribute(("pktType", 2)), "accept"),
    ("INPUT -m pkttype ! --pkt-type broadcast -j ACCEPT", attribute(("pktType", 1)), "drop"),
    ("INPUT -m conntrack --ctstate DNAT -j ACCEPT", attribute(("ctStatus", 32 | 2)), "accept"),
    ("INPUT -m conntrack --ctstate DNAT -j ACCEPT", attribute(("ctStatus", 16)), "drop"),
    ("INPUT -m conntrack --ctstate RELATED,SNAT -j ACCEPT", having(conn_state="related"), "accept"),
    ("INPUT -m conntrack --ctstatus ASSURED,EXPECTED -j ACCEPT", attribute(("ctStatus", 4)), "accept"),
    ("INPUT -m conntrack ! --ctstatus ASSURED -j ACCEPT", attribute(("ctStatus", 4)), "drop"),
    ("INPUT -m conntrack --ctdir REPLY -j ACCEPT", attribute(("ctReply", 1)), "accept"),
    ("INPUT -m conntrack --ctdir ORIGINAL -j ACCEPT", unchanged, "accept"),
    ("INPUT -m conntrack --ctproto udp -j ACCEPT", attribute(("ctProto", 17)), "accept"),
    ("INPUT -m conntrack ! --ctproto udp -j ACCEPT", having(conn_state="untracked"), "drop"),
    ("INPUT -m conntrack --ctorigsrc 10.0.0.0/8 -j ACCEPT", attribute(("ctOrigSrc", ip(10, 9, 0, 0))), "accept"),
    ("INPUT -m conntrack --ctorigdst 10.0.0.0/8 -j ACCEPT", attribute(("ctOrigSrc", ip(10, 9, 0, 0))), "drop"),
    ("INPUT -m conntrack --ctorigdstport 80:90 -j ACCEPT", attribute(("ctOrigDstPort", 90)), "accept"),
    ("INPUT -m conntrack --ctorigsrcport 80 -j ACCEPT", attribute(("ctOrigDstPort", 80)), "drop"),
    ("INPUT -m conntrack --ctreplsrc 10.0.0.1 -j ACCEPT", attribute(("ctReplSrc", ip(10, 0, 0, 1))), "accept"),
    ("INPUT -m conntrack --ctexpire 10:20 -j ACCEPT", attribute(("ctExpire", 15)), "accept"),
    ("INPUT -m conntrack --ctstate NEW,ESTABLISHED --ctdir ORIGINAL -j ACCEPT", having(conn_state="invalid"), "drop"),
)

NTH, IN_SET = "statistic --mode nth --every 2", "set --match-set s src"
ADD = "SET --add-set s src"
COUNTED = "set --match-set s src --packets-gt 5"
OPAQUE_CASES: tuple[tuple[str, Change, str], ...] = (
    # A match that changes by itself has a new result each time it is evaluated
    (f"{TWICE}; a -m {NTH} -j ACCEPT", true_at(NTH, ("",)), "accept"),
    (f"INPUT -j a; a -m {NTH} -j ACCEPT", true_at(NTH, ("",)), "drop"),
    ("INPUT -m owner --uid-owner alice -j ACCEPT", true_at("owner --uid-owner alice", ()), "accept"),
    # The counters of an element are not modeled
    (f"INPUT -m {COUNTED} -j ACCEPT", true_at(COUNTED, ()), "accept"),
)
SET_CASES: tuple[tuple[str, Change, str], ...] = (
    # A `set` match reads the element of the packet; a SET target adds or deletes it
    (f"INPUT -m {IN_SET} -j REJECT; INPUT -j {ADD}; INPUT -m {IN_SET} -j ACCEPT", unchanged, "accept"),
    (f"INPUT -m {IN_SET} -j DROP; INPUT -j {ADD}; INPUT -m {IN_SET} -j ACCEPT", holding(SRC), "drop"),
    (f"INPUT -j SET --del-set s src; INPUT -m {IN_SET} -j ACCEPT", holding(SRC), "drop"),
    (f"INPUT -j SET --add-set s dst; INPUT -m {IN_SET} -j ACCEPT", unchanged, "drop"),
    (f"INPUT -j SET --add-set s dst; INPUT -m set --match-set s dst -j ACCEPT", unchanged, "accept"),
    ("INPUT -m set --match-set s dst -j ACCEPT", holding(SRC), "drop"),
    ("INPUT -m set ! --match-set s dst -j ACCEPT", holding(SRC), "accept"),
    # The element has the dimensions of the set, and the flags say where each one comes from
    ("INPUT -m set --match-set s src,dst -j ACCEPT", holding(SRC, 6 * 65536 + 443, ports=(False, True)), "accept"),
    ("INPUT -m set --match-set s src,src -j ACCEPT", holding(SRC, 6 * 65536 + 443, ports=(False, True)), "drop"),
    # With fewer flags than dimensions, the kernel never matches the set and SET changes nothing
    ("INPUT -m set --match-set s src -j ACCEPT", holding(SRC, DST, ports=(False, False)), "drop"),
    ("INPUT -m set ! --match-set s src -j ACCEPT", holding(SRC, DST, ports=(False, False)), "accept"),
    ("INPUT -m set --match-set s dst -j ACCEPT", holding(SRC, DST, ports=(False, False)), "drop"),
    ("INPUT -m set --match-set s src,dst -j ACCEPT", holding(SRC, DST, ports=(False, False)), "accept"),
    ("INPUT -j SET --add-set s src; INPUT -m set --match-set s src -j ACCEPT", ports_only(False, False), "drop"),
    ("INPUT -j SET --add-set s src; INPUT -m set --match-set s src -j ACCEPT", unchanged, "accept"),
)


class StatefulTestCase(EvolutionTestCase):
    def ruleset(self, rules: str) -> firewall.FirewallIR:
        lines = [f"-A {rule.strip()}" for rule in rules.split(";")]
        chains = [chain for chain in dict.fromkeys(line.split()[1] for line in lines) if chain != "INPUT"]
        return self.parse(*(f"-N {chain}" for chain in chains), *lines)


class TestLeanAgreement(StatefulTestCase):
    """The Python evaluator and `evalRuleset` give the same decision, for an environment valid in Lean."""

    def check(self, cases: tuple[tuple[str, Change, str], ...]) -> None:
        source = ["import DiffProve.Network", "open DiffProve.Network"]
        obligations = []
        for index, (rules, change, decision) in enumerate(cases):
            ir, packet = self.ruleset(rules), change(BASE)
            with self.subTest(rules=rules, packet=packet.describe()):
                self.assertTrue(packet.is_valid())
                self.assertEqual(ir.evaluate(packet)[0], decision)
            ids = firewall.environment_table(ir)
            chains = ",\n  ".join(
                f'("{name}", [{", ".join(firewall._rule_to_lean(rule, ids) for rule in chain)}])'
                for name, chain in ir.modeled_chains.items()
            )
            source += [
                f"def chains{index} : Chains := [\n  {chains}\n]",
                f"def packet{index} : Packet :=\n    {firewall._packet_to_lean(packet, ids)}",
                f"theorem valid{index} : packet{index}.valid := {firewall._witness_is_valid(packet)}",
                f'theorem case{index} : evalRuleset chains{index} {ir.depth} "INPUT" Action.drop packet{index} =',
                f"    Action.{decision} := by",
                "  decide +kernel",
            ]
            obligations += [(f"{kind}{index}", "Agreement", rules) for kind in ("valid", "case")]
        report = run_lean_verification("firewall", "\n".join(source) + "\n", obligations)
        self.assertTrue(report.passed, report.raw_output)

    def test_marks(self) -> None:
        self.check(MARK_CASES)

    def test_token_buckets(self) -> None:
        self.check(BUCKET_CASES)

    def test_recent_lists(self) -> None:
        self.check(RECENT_CASES)

    def test_attributes(self) -> None:
        self.check(ATTRIBUTE_CASES)

    def test_opaque_matches_that_change(self) -> None:
        self.check(OPAQUE_CASES)

    def test_ip_sets(self) -> None:
        self.check(SET_CASES)

    def test_random_ip_sets(self) -> None:
        """Random chains that read and change two sets: the decision and the content of the sets after it."""
        import random

        rng = random.Random(31)
        matches = ("", "-p udp ", f"-m {IN_SET} ", "-m set ! --match-set s dst ", "-m set --match-set t dst,src ")
        targets = ("ACCEPT", "DROP", "RETURN", "a", f"{ADD}", "SET --del-set s dst", "SET --add-set t dst,src")
        reads = ((("ip set s", 1), (True,)), (("ip set s", 1), (False,)), (("ip set t", 1), (False, True)))
        source = ["import DiffProve.Network", "open DiffProve.Network"]
        obligations = []
        for index in range(12):
            rules = "; ".join(
                f"{chain} {rng.choice(matches)}-j {rng.choice(targets[:3] if chain == 'a' else targets)}"
                for chain in ("INPUT", "a", "INPUT", "a", "INPUT", "INPUT") if rng.random() < 0.8
            ) or "INPUT -j ACCEPT"
            ir = self.ruleset(rules)
            packet = firewall.replace(BASE, src_port=rng.choice((53, 443)), proto=rng.choice((6, 17)))
            packet = firewall.replace(packet, set_ports=((reads[2][0], (False, True)),))
            for key, dims in reads:
                packet = packet.with_set_member(key, packet.set_key(key, dims), rng.random() < 0.5)
            decision, persistent = ir.evaluate_full(packet)
            ids = firewall.environment_table(ir)
            chains = ",\n  ".join(
                f'("{name}", [{", ".join(firewall._rule_to_lean(rule, ids) for rule in chain)}])'
                for name, chain in ir.modeled_chains.items()
            )
            members = [
                f"(evalRulesetFull chains{index} {ir.depth} \"INPUT\" Action.drop packet{index}).2.sets {ids[key]} "
                f"{list(packet.set_key(key, dims))} = {str((key, packet.set_key(key, dims)) in persistent[3]).lower()}"
                for key, dims in reads if key in ids
            ]
            source += [
                f"def chains{index} : Chains := [\n  {chains}\n]",
                f"def packet{index} : Packet :=\n    {firewall._packet_to_lean(packet, ids)}",
                f'theorem case{index} : evalRuleset chains{index} {ir.depth} "INPUT" Action.drop packet{index} =',
                f"    Action.{decision} := by",
                "  decide +kernel",
                *(f"theorem member{index}_{n} : {text} := by decide +kernel" for n, text in enumerate(members)),
            ]
            obligations += [(f"case{index}", "Agreement", rules)]
            obligations += [(f"member{index}_{n}", "Agreement", rules) for n in range(len(members))]
        report = run_lean_verification("firewall", "\n".join(source) + "\n", obligations)
        self.assertTrue(report.passed, report.raw_output)

    def test_bounds_of_the_attributes(self) -> None:
        """The bounds and default values of the frontend are those of the Lean model."""
        bounds = ", ".join(f"(.{name}, {largest})" for name, (largest, _) in firewall.ATTRIBUTES.items())
        defaults = ", ".join(str(BASE.attribute(name)) for name in firewall.ATTRIBUTES)
        source = (
            "import DiffProve.Network\nopen DiffProve.Network\n"
            f"theorem bounds : Field.bounds = [{bounds}] := by decide +kernel\n"
            f"theorem defaults : Field.bounds.map (fun b => b.1.default) = [{defaults}] := by decide +kernel\n"
        )
        report = run_lean_verification("firewall", source, [(name, "", "") for name in ("bounds", "defaults")])
        self.assertTrue(report.passed, report.raw_output)


class TestParsing(ModelTestCase):
    def test_token_buckets(self) -> None:
        for options, text in (
            ("-m limit", "limit --limit 3/hour"),
            ("-m limit --limit 5/minute --limit-burst 5", "limit --limit 5/min"),
            ("-m limit --limit 2 --limit-burst 9", "limit --limit 2/sec --limit-burst 9"),
        ):
            self.assert_parsed(options, Condition("limit", (text, 1)))
        upto, above = self.conditions(UPTO), self.conditions(ABOVE)
        self.assertEqual((upto, above), ([Condition("limit", TABLE)], [Condition("limit", TABLE, negated=True)]))
        self.assert_rejected("-A INPUT -m limit ! --limit 5/min -j DROP", "negation")
        self.assert_rejected("-A INPUT -m limit --limit 5/week -j DROP", "rate `5/week`")
        self.assert_rejected("-A INPUT -m hashlimit --hashlimit-upto 1/sec -j DROP", "--hashlimit-name")

    def test_conditions_keep_their_order_around_a_token(self) -> None:
        limit, proto = Condition("limit", BUCKET), Condition("proto", (TCP,))
        port, mark = Condition("dport", (((22, 22),),)), Condition("mark", (0xFFFFFFFF, 1))
        self.assert_parsed(f"{LIMIT} -p tcp --dport 22", proto, limit, port)
        self.assert_parsed(f"-p tcp -m mark --mark 1 --dport 22 {LIMIT}", proto, port, mark, limit)
        # The module is where its `-m` is, even if its options come later
        self.assert_parsed("-p tcp -m tcp -m limit --limit 5/min --dport 22", proto, port, limit)

    def test_shared_names_need_the_same_settings(self) -> None:
        for rules, reason in (
            ([f"-A INPUT {UPTO} -j LOG", f"-A INPUT {UPTO.replace('1/sec', '2/sec')} -j DROP"], "hashlimit.*`h`"),
            (["-A INPUT -m recent --set", "-A INPUT -m recent --set --mask 255.0.0.0"], "recent.*`DEFAULT`"),
        ):
            for allow_skip in (False, True):
                with self.subTest(rules=rules, allow_skip=allow_skip):
                    with self.assertRaisesRegex(UnsupportedFirewallRuleError, reason):
                        self.parse(*rules, allow_skip=allow_skip)

    def test_refused_options(self) -> None:
        for options, reason in (
            ("-m recent --set --rttl", "--rttl"),
            ("-m recent --update --seconds 60 --reap", "unmodeled flag `--reap`"),
            ("-m recent --set --update", "exactly one of"),
            ("-m recent --name A", "exactly one of"),
            ("-m recent --set --seconds 60", "--seconds"),
            ("-m mark --mark 0x1FFFFFFFF", "0x1FFFFFFFF"),
            ("-m length --length 20:10", "20:10"),
            ("-m ttl --ttl-eq 1 --ttl-gt 2", "exactly one of"),
            ("-m addrtype --dst-type EVERYWHERE", "EVERYWHERE"),
            ("-m conntrack --ctstate INVALID --ctdir REPLY", "without a connection"),
            ("-m conntrack --ctstatus MAYBE", "MAYBE"),
            ("-m conntrack --ctorigsrc 2001:db8::1", "IPv6 address 2001:db8::1"),
            ("-m owner --uid-owner 1 --uid-owner 2", "repeated `--uid-owner`"),
        ):
            self.assert_rejected(f"-A INPUT {options} -j DROP", reason)
        for target, reason in (
            ("MARK", "exactly one operation"),
            ("MARK --set-mark 1 --or-mark 2", "exactly one operation"),
            ("CONNMARK --set-mark 1 --nfmask 2", "--nfmask"),
        ):
            self.assert_rejected(f"-A INPUT -j {target}", reason)

    def test_rules_without_a_target(self) -> None:
        ir = self.parse("-A INPUT -p tcp --dport 22 -m recent --set --name A", "-A INPUT", "-A INPUT -j ACCEPT")
        self.assertEqual([rule.action for rule in ir.rules], ["continue", "continue", "accept"])
        _, _, state = ir.traverse(firewall.replace(BASE, dst_port=22))
        self.assertEqual(state.recent, {(LIST, SRC): ((0,), True)})

    def test_specification(self) -> None:
        path = self.write(
            "-P INPUT DROP\n-A INPUT -m recent --set --name A\n"
            "-A INPUT -m recent --update --seconds 60 --hitcount 4 --name A -j MARK --set-xmark 0x1/0x3\n"
            "-A INPUT -m owner --uid-owner 1000 -m addrtype --dst-type LOCAL -m ttl --ttl-lt 5 -j DROP\n"
            "-A INPUT -m connlimit --connlimit-above 9 --connlimit-mask 24 -j CONNMARK --save-mark\n"
        )
        spec = firewall.extract_human_spec(path)
        self.assertEqual(yaml.safe_load(yaml.safe_dump(spec)), spec)
        counter, mark, owner, save = spec["rules"]
        self.assertEqual((counter["action"], counter["verdict"]), ("(no target)", "none"))
        self.assertEqual(counter["recent"], "set source in `recent --name A`")
        self.assertEqual(mark["recent"], "update source in `recent --name A`, 4 hits or more in 60 s")
        self.assertEqual(mark["effect"], "mark = (mark & 0xfffffffc) ^ 0x1")
        self.assertEqual((owner["uid_owner"], owner["destination_type"], owner["ttl"]), ("1000", "LOCAL", "0-4"))
        self.assertEqual(save["connections_from_the_same_/24"], "!0-9")
        self.assertEqual(save["effect"], "connmark = (mark & 0xffffffff)")
        self.assertEqual(spec["environment"], {0: "recent --name A"})


class TestLimitEvolutions(EvolutionTestCase):
    RULE = NEW_RULE.replace("-j", "-m limit --limit 5/min -j")
    RAISED = RULE.replace("5/min", "10/min")
    DECLARED = INTENT + "  limit: 10/min\n  over_limit_action: drop\n"

    def test_raised_limit(self) -> None:
        """The new rate is declared: packets with a token are accepted, the other ones dropped."""
        files = self.files([self.RULE], [self.RAISED], self.DECLARED)
        self.assert_proved(*files)
        self.assertIn("(0 < p.tokens 1 → a = Action.accept) ∧ (p.tokens 1 = 0 → a = Action.drop)", self.source)
        self.assertIn("has a token, else DROP", firewall.generate_lean_proof(*files)[1][0][2])
        self.assert_proved(*files, compositional=False)

    def test_raised_limit_that_is_not_declared(self) -> None:
        added = NEW_RULE.replace("443", "8443")
        intent = INTENT.replace("443", "8443")
        cex = self.assert_fails(self.files([self.RULE], [self.RAISED, added], intent), "non_regression")
        self.assertRegex(cex["firewall_non_regression"], r"`limit --limit (5|10)/min` has 1 token")
        self.assertRegex(cex["firewall_non_regression"], r"`limit --limit (5|10)/min` has 0 tokens")

    def test_plain_safety_claim_fails_without_a_token(self) -> None:
        cex = self.assert_fails(self.files([self.RULE], [self.RAISED]), "delta_safety")
        self.assertIn("`limit --limit 10/min` has 0 tokens", cex["firewall_delta_safety"])

    def test_wrong_action_over_the_limit(self) -> None:
        reject = "-A INPUT -p tcp -j REJECT"
        cex = self.assert_fails(self.files([self.RULE, reject], [self.RAISED, reject], self.DECLARED), "delta_safety")
        self.assertIn("V2=REJECT (expected DROP)", cex["firewall_delta_safety"])

    def test_invalid_declarations(self) -> None:
        for extra, reason in (
            ("  limit: 100/min\n  over_limit_action: drop\n", "`delta.limit`.*got 100/min.*10/min"),
            ("  limit: often\n  over_limit_action: drop\n", "`delta.limit` must be a rate"),
            ("  limit: 10/min\n", "`delta.over_limit_action`"),
            ("  over_limit_action: drop\n", "`delta.limit`"),
            (f"  limit: 10/min\n  over_limit_action: drop\n{PRESERVING}", "`preserve_earlier_rules`"),
        ):
            with self.subTest(extra=extra):
                with self.assertRaisesRegex(ValueError, reason):
                    firewall.generate_lean_proof(*self.files([self.RULE], [self.RAISED], INTENT + extra))

    def test_limit_evaluated_twice(self) -> None:
        """The second call of the chain sees the token taken by the first one."""
        before = ["-N a", "-A INPUT -p udp -j a", "-A INPUT -p udp -j a", f"-A a {LIMIT} -j RETURN", "-A a -j ACCEPT"]
        self.assert_proved(*self.files(before, [*before, NEW_RULE]))
        once = [before[0], before[1], *before[3:]]
        cex = self.assert_fails(self.files(before, [*once, NEW_RULE]), "non_regression")
        self.assertIn("`limit --limit 5/min` has 1 token", cex["firewall_non_regression"])


class TestStateEvolutions(EvolutionTestCase):
    COUNTER = "-A INPUT -p tcp --dport 22 -m recent --set --name SSH"
    BLOCK = "-A INPUT -p tcp --dport 22 -m recent --update --seconds 60 --hitcount 4 --name SSH -j DROP"

    def test_rules_around_a_counter(self) -> None:
        ssh = "-A INPUT -p tcp --dport 22 -j ACCEPT"
        before = [self.COUNTER, self.BLOCK, ssh]
        self.assert_proved(*self.files(before, [*before, NEW_RULE]))
        self.assertIn(".recent .set 0 false 4294967295 none 1 false", self.source)

    def test_added_counter(self) -> None:
        """The state may change if nothing reads it, or if what reads it comes before."""
        counter = "-A INPUT -m recent --set --name SEEN"
        self.assert_proved(*self.files(["-A INPUT -p udp -j ACCEPT"], [counter, "-A INPUT -p udp -j ACCEPT", NEW_RULE]))
        self.assertIn("evalChain_same_outside patches [] [.recent 0]", self.source)

        reader = "-A INPUT -m recent --rcheck --name SEEN -j REJECT"
        self.assert_proved(*self.files([reader], [reader, counter, NEW_RULE], INTENT + PRESERVING))
        cex = self.assert_fails(self.files([reader], [NEW_RULE, counter, reader]), "non_regression")
        self.assertIn("V1=DROP, V2=REJECT", cex["firewall_non_regression"])

    def test_conflict_in_a_longer_ruleset(self) -> None:
        """A rule ahead of the change may read what the change writes, in the same chain or in a called one."""
        kept = [f"-A INPUT -p tcp -s 10.1.{i}.0/24 --dport {9000 + i} -j ACCEPT" for i in range(40)]
        counter = "-A INPUT -p udp -m recent --set --name SEEN"
        for head in (
            ["-A INPUT -m recent --rcheck --name SEEN -j REJECT"],
            ["-N a", "-A a -m recent --rcheck --name SEEN -j REJECT", "-A INPUT -j a"],
        ):
            with self.subTest(head=head):
                before = [*head, *kept]
                self.assert_proved(*self.files(before, [*before, counter, NEW_RULE], INTENT + PRESERVING))
                # The same chain called again after the change reads the new state
                after = [head[-1]]
                cex = self.assert_fails(
                    self.files([*before, *after], [*before, NEW_RULE, counter, *after], INTENT + PRESERVING),
                    "non_regression",
                )
                self.assertIn("V1=DROP, V2=REJECT", cex["firewall_non_regression"])

    def test_removed_counter(self) -> None:
        before = [self.COUNTER, self.BLOCK, "-A INPUT -p tcp --dport 22 -j ACCEPT"]
        cex = self.assert_fails(self.files(before, [*before[1:], NEW_RULE]), "non_regression")
        self.assertIn("`recent --name SSH` has", cex["firewall_non_regression"])
        self.assertIn("3 hits", cex["firewall_non_regression"])

    def test_longer_window_covers_a_shorter_one(self) -> None:
        """The proof uses the constraint on environments: hits in 60 s are hits in 120 s."""
        short, long = (f"-A INPUT -m recent --rcheck --seconds {n} --name A -j REJECT" for n in (60, 120))
        self.assert_proved(*self.files([long], [NEW_RULE, long, short]))
        self.assertIn("hValid.hits_le 0 (p.srcIp &&& 4294967295) 60 120", self.source)
        self.assert_fails(self.files([short], [NEW_RULE, short, long]), "non_regression")

    def test_marks(self) -> None:
        mark, drop = "-A INPUT -i eth1 -j MARK --set-mark 1", "-A INPUT -m mark --mark 1 -j REJECT"
        accept = "-A INPUT -p udp -j ACCEPT"
        self.assert_proved(*self.files([mark, drop, accept], [mark, drop, accept, NEW_RULE], INTENT + PRESERVING))
        other = mark.replace("--set-mark 1", "--set-mark 2")
        cex = self.assert_fails(
            self.files([mark, drop, accept], [other, drop, accept, NEW_RULE]), "delta_safety", "non_regression"
        )
        self.assertIn("in=eth1", cex["firewall_non_regression"])

    def test_rule_that_relies_on_a_mark(self) -> None:
        """The safety proof follows the mark from the target that sets it to the rule that reads it."""
        mark = "-A INPUT -j MARK --set-mark 7"
        added = NEW_RULE.replace("-j", "-m mark --mark 7 -j")
        self.assert_proved(*self.files(["-A INPUT -p udp -j ACCEPT"], ["-A INPUT -p udp -j ACCEPT", mark, added]))
        self.assertIn(".update (.mark 0 7)", self.source)
        self.assert_fails(self.files([], [added, mark]), "delta_safety")

    def test_connection_mark(self) -> None:
        restore = "-A INPUT -j CONNMARK --restore-mark"
        reader = "-A INPUT -m mark --mark 0x1/0x1 -j ACCEPT"
        direct = "-A INPUT -m connmark --mark 0x1/0x1 -j ACCEPT"
        self.assert_proved(*self.files([restore, reader], [restore, reader, NEW_RULE]))
        # Without a connection, the mark of the packet stays as it was
        self.assert_fails(self.files([restore, reader], [direct, NEW_RULE]), "non_regression")
        tracked = reader.replace("-j", "-m state ! --state INVALID,UNTRACKED -j")
        self.assert_proved(*self.files([restore, tracked], [direct, NEW_RULE]))

    def test_attributes(self) -> None:
        """Splitting a rule by the owner or the length changes nothing; `grind` closes these proofs."""
        log = "-A INPUT -m length --length 0:100 -j ACCEPT"
        split = [log.replace("0:100", "0:50"), log.replace("0:100", "51:100")]
        self.assert_proved(*self.files([log], [*split, NEW_RULE]))
        owned = "-A INPUT -m owner --uid-owner 1000 -j ACCEPT"
        self.assert_proved(*self.files([owned], [owned.replace("-j", "--socket-exists -j"), NEW_RULE]))
        cex = self.assert_fails(self.files([owned], [owned.replace("1000", "1000-1001"), NEW_RULE]), "non_regression")
        self.assertIn("uid_owner=1001", cex["firewall_non_regression"])

    def test_connection_count(self) -> None:
        rule = "-A INPUT -p tcp --dport 80 -m connlimit --connlimit-upto 10 -j ACCEPT"
        cex = self.assert_fails(self.files([rule], [rule.replace("10", "20"), NEW_RULE]), "non_regression")
        self.assertIn("connections_from_the_same_/32=", cex["firewall_non_regression"])

    def test_set_target(self) -> None:
        add, match = f"-A INPUT -p udp -j {ADD}", f"-A INPUT -m {IN_SET} -j ACCEPT"
        self.assert_proved(*self.files([add, match], [add, match, NEW_RULE]))
        cex = self.assert_fails(self.files([add, match], [match, add, NEW_RULE]), "non_regression")
        self.assertIn("V1=ACCEPT, V2=DROP", cex["firewall_non_regression"])
        # A packet whose address the set holds already is accepted by both
        self.assertNotIn("`ip set s` holds", cex["firewall_non_regression"])

    def test_security_invariant_with_a_limit(self) -> None:
        intent = INTENT + "security_invariants:\n  - {dst_port: 3306, proto: tcp, must_be: drop}\n"
        before = [f"-A INPUT -p tcp --dport 3306 {LIMIT} -j {target}" for target in ("LOG", "DROP")]
        self.assert_proved(*self.files(before, [*before, NEW_RULE], intent))
        broken = [f"-A INPUT -p tcp --dport 3306 {LIMIT} -j ACCEPT"]
        cex = self.assert_fails(self.files(broken, [*broken, NEW_RULE], intent), "invariant_1")
        self.assertIn("`limit --limit 5/min` has 1 token", cex["firewall_invariant_1"])


class TestRealRulesets(ModelTestCase):
    PATHS = (
        "config_private_root/iptables-save",
        "config_random_srv/iptables-save",
        "config_veroneau.net/iptables-save",
        "config_vsrv/iptables-save.txt",
    )

    def test_every_rule_is_modeled(self) -> None:
        import tempfile

        paths = [corpus_file(relative) for relative in self.PATHS]
        with tempfile.TemporaryDirectory() as tmp:
            for path in paths:
                text = path.read_text(encoding="utf-8")
                target = path
                if "<private_ip>" in text:
                    # Replace anonymization placeholder with RFC 5737 documentation address
                    target = path.__class__(tmp) / path.name
                    target.write_text(text.replace("<private_ip>", "192.0.2.1"), encoding="utf-8")
                for chain in firewall.BUILTIN_CHAINS:
                    with self.subTest(path=path.parent.name, chain=chain):
                        self.assertEqual(firewall.parse_iptables(target, chain=chain).skipped_rules, [])


class TestCoverage(ModelTestCase):
    def test_every_handled_name_is_listed(self) -> None:
        listed = firewall.supported_matches()
        modules = {*firewall._MODELED_MODULES, *firewall._STABLE_MODULES, *firewall._OPTIONLESS_MODULES, "set"}
        targets = {"ACCEPT", "DROP", "REJECT", "RETURN", *firewall.CONTINUE_TARGETS}
        self.assertEqual({name for name, entry in listed.items() if entry.kind == "match"}, modules)
        self.assertEqual({name for name, entry in listed.items() if entry.kind == "target"}, targets)
        for name, entry in listed.items():
            with self.subTest(name=name):
                self.assertIn(entry.status, ("exact", "environment", "opaque"))
                self.assertTrue(entry.description and "\n" not in entry.description)

    def test_the_status_is_the_one_of_the_parser(self) -> None:
        examples = {
            "exact": ("-m owner --uid-owner 1", "-m length --length 1", "-m conntrack --ctdir REPLY", "-m state --state NEW"),
            "environment": (LIMIT, UPTO, "-m recent --set", "-m connlimit --connlimit-upto 1", "-m mark --mark 1", f"-m {IN_SET}"),
            "opaque": ("-m policy --pol none", "-m time", "-m realm --realm 1"),
        }
        for status, options in examples.items():
            for text in options:
                with self.subTest(options=text):
                    self.assertEqual(firewall.supported_matches()[text.split()[1]].status, status)
                    kinds = {cond.kind for cond in self.conditions(text)}
                    self.assertEqual("opaque" in kinds, status == "opaque")

    def test_protocol_modules_accept_udp(self) -> None:
        self.assertEqual(self.conditions("-p udp -m udp --dport 53")[0], Condition("proto", (UDP,)))


if __name__ == "__main__":
    import unittest

    unittest.main()
