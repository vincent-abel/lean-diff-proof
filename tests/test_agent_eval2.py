"""Tests of the agent experiment (`benchmarks/agent_eval2/`), without root, Docker or a model.

Ticket mining, probe generation, the scoring logic on canned answers, the report statistics and the
workspaces are tested on small synthetic histories; the tickets of `tickets.json` itself are
checked for shape and for the absence of local paths. What needs the real kernel, the real nginx or
the model is the smoke test of the documentation, not the default suite.
"""

from __future__ import annotations

import json
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT / "benchmarks") not in sys.path:
    sys.path.insert(0, str(ROOT / "benchmarks"))

from agent_eval2 import driver, probes as probes_mod, report, score, tickets, workspace  # noqa: E402

# --- Synthetic histories ----------------------------------------------------------------------------

FW_V1 = """\
*filter
:INPUT DROP [0:0]
:FORWARD DROP [0:0]
:OUTPUT ACCEPT [0:0]
:TCP_GUARD - [0:0]
-A INPUT -i lo -j ACCEPT
-A INPUT -p tcp -s 10.0.0.0/24 --dport 22 -j ACCEPT
-A INPUT -p tcp -j TCP_GUARD
-A INPUT -j DROP
-A TCP_GUARD -p tcp --tcp-flags SYN,FIN SYN,FIN -j DROP
-A TCP_GUARD -p tcp -s 10.0.0.0/24 --dport 443 -j ACCEPT
-A TCP_GUARD -j DROP
COMMIT
"""

FW_V2 = FW_V1.replace(
    "-A TCP_GUARD -j DROP\n",
    "-A TCP_GUARD -p tcp -s 172.16.5.0/24 --dport 9100 -j ACCEPT\n-A TCP_GUARD -j DROP\n",
)

NG_V1 = """\
server {
    location /a/ {
        proxy_pass http://backend_a;
    }
    location / {
        proxy_pass http://backend_b;
    }
}
"""

NG_V2 = NG_V1.replace("http://backend_a;", "http://backend_c;")


def _write(directory: Path, name: str, text: str) -> Path:
    path = directory / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    return path


def _fw_ticket(tmp: Path) -> tickets.Ticket:
    _write(tmp / "fw", "v1.iptables", FW_V1)
    _write(tmp / "fw", "v2.iptables", FW_V2)
    found = tickets.mine_firewall(tmp / "fw", histories={"test-history": ["v1.iptables", "v2.iptables"]},
                                  say=lambda message: None)
    assert len(found) == 1, f"the synthetic pair gave {len(found)} tickets"
    return found[0]


class TestFirewallMining(unittest.TestCase):
    """A pair whose reference changes a decision gives one ticket per chain that changes."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.dir = Path(cls.tmp.name)
        cls.ticket = _fw_ticket(cls.dir)

    def test_the_ticket(self) -> None:
        self.assertEqual(self.ticket.domain, "firewall")
        self.assertEqual(self.ticket.chain, "INPUT")
        self.assertIn("9100", self.ticket.request)
        self.assertIn("ACCEPT", self.ticket.request)
        self.assertTrue(self.ticket.data["changes"])
        # The guard chain of the pair is a hidden trap: it is tagged, and the request does not name it
        self.assertIn("guard:TCP_GUARD", self.ticket.traps)
        self.assertNotIn("TCP_GUARD", self.ticket.request)

    def test_a_pair_without_a_change_gives_no_ticket(self) -> None:
        found = tickets.mine_firewall(self.dir / "fw", histories={"same": ["v1.iptables", "v1.iptables"]},
                                      say=lambda message: None)
        self.assertEqual(found, [])

    def test_the_other_chains_of_this_pair(self) -> None:
        # FORWARD and OUTPUT of the synthetic pair do not change: only INPUT is a ticket
        self.assertEqual(self.ticket.chain, "INPUT")


# A pair of two independent changes: a new chain with its rules and its jump, and a rule moved
FW_SPLIT_V1 = """\
*filter
:INPUT DROP [10:20]
:FORWARD DROP [0:0]
:OUTPUT ACCEPT [0:0]
-A INPUT -i lo -j ACCEPT
-A INPUT -p tcp --dport 25 -j DROP
-A INPUT -p tcp -s 10.0.0.0/24 -j ACCEPT
-A INPUT -p icmp -j ACCEPT
-A FORWARD -d 192.168.7.0/24 -o eth1.7 -j ACCEPT
COMMIT
"""

FW_SPLIT_V2 = """\
*filter
:INPUT DROP [99:99]
:FORWARD DROP [0:0]
:OUTPUT ACCEPT [0:0]
:WEB - [0:0]
-A INPUT -p tcp --dport 443 -j WEB
-A INPUT -i lo -j ACCEPT
-A INPUT -p tcp -s 10.0.0.0/24 -j ACCEPT
-A INPUT -p tcp --dport 25 -j DROP
-A INPUT -p icmp -j ACCEPT
-A WEB -s 172.16.0.0/12 -j ACCEPT
-A FORWARD -d 192.168.7.0/24 -o eth1.7 -j ACCEPT
COMMIT
"""


class TestSplittingPairs(unittest.TestCase):
    """A real diff of several independent changes gives one plausible partial V2 per change."""

    def test_the_parts_of_a_pair(self) -> None:
        ops, parts = tickets.diff_parts(FW_SPLIT_V1, FW_SPLIT_V2)
        self.assertEqual(len(parts), 2, parts)
        texts = [tickets.apply_part(FW_SPLIT_V1, FW_SPLIT_V2, part) for part in parts]
        moved = next(t for t in texts if "WEB" not in t)
        added = next(t for t in texts if "WEB" in t)
        # The move is one change: the rule leaves its place and arrives at the other one
        self.assertLess(moved.index("-s 10.0.0.0/24"), moved.index("--dport 25"))
        self.assertEqual(moved.count("-s 10.0.0.0/24"), 1)
        # The new chain comes with its declaration, its rule and its jump
        self.assertIn(":WEB - [0:0]", added)
        self.assertIn("-j WEB", added)
        self.assertIn("-A WEB -s 172.16.0.0/12 -j ACCEPT", added)
        self.assertLess(added.index("--dport 25"), added.index("-s 10.0.0.0/24"))
        known = {"INPUT", "FORWARD", "OUTPUT", "WEB"}
        for text in texts:
            self.assertIsNone(tickets.implausible(text, known))

    def test_a_jump_without_its_chain_is_not_plausible(self) -> None:
        broken = FW_SPLIT_V1.replace("-A INPUT -i lo -j ACCEPT", "-A INPUT -i lo -j WEB")
        self.assertIn("WEB", tickets.implausible(broken, {"WEB"}) or "")
        orphan = FW_SPLIT_V1.replace("COMMIT", "-A WEB -j ACCEPT\nCOMMIT")
        self.assertIn("WEB", tickets.implausible(orphan, {"WEB"}) or "")

    def test_the_counters_and_comments_are_no_change(self) -> None:
        noisy = "# Generated by iptables-save\n" + FW_SPLIT_V1.replace("[10:20]", "[5:5]")
        self.assertEqual(tickets.diff_parts(FW_SPLIT_V1, noisy)[1], [])

    def test_split_tickets(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_name:
            tmp = Path(tmp_name)
            _write(tmp, "v1.iptables", FW_SPLIT_V1)
            _write(tmp, "v2.iptables", FW_SPLIT_V2)
            with mock.patch.object(tickets, "MAX_FULL_GROUPS", 0):
                found = tickets.mine_firewall(tmp, histories={"h": ["v1.iptables", "v2.iptables"]},
                                              chains=("INPUT",), say=lambda message: None)
            self.assertEqual(len(found), 2, [t.ticket_id for t in found])
            for ticket in found:
                self.assertEqual(ticket.source["way"], "split")
                self.assertIn("independent changes", ticket.request)
                self.assertTrue(ticket.data["changes"])
                with mock.patch("agent_eval2.corpus.corpus_root", return_value=tmp):
                    versions = tickets.materialize(ticket, tmp / "out" / ticket.ticket_id)
                reference = versions["reference"].read_text(encoding="utf-8")
                self.assertEqual(reference, tickets.apply_part(FW_SPLIT_V1, FW_SPLIT_V2, ticket.source["hunks"]))
            self.assertEqual(found[0].data.get("ifaces"), {"eth1.7": ["192.168.7.0/24"]})

    def test_the_fixes_of_a_history(self) -> None:
        text = "-A mac_1 -s 10.1.1.1/32 -m mac --mac-source XX:XX:XX:XX:XX:XX -j RETURN"
        fixed = tickets.prepare_text(text, tickets.REPLACEMENTS["chair"])
        self.assertIn(f"--mac-source {tickets.HOST_MAC}", fixed)
        self.assertEqual(tickets.prepare_text(text, None), text)

    def test_the_topology_of_a_table(self) -> None:
        text = FW_SPLIT_V1.replace("COMMIT", "\n".join([
            "-A FORWARD -s 192.168.8.0/24 -i eth1.8 -j ACCEPT",
            "-A FORWARD -d 224.0.0.0/4 -o eth1.8 -j ACCEPT",          # multicast: no route
            "-A FORWARD -d 192.168.7.0/24 -o eth1.8 -j DROP",         # held by eth1.7 already
            "-A FORWARD ! -o eth1.9 -d 192.168.9.0/24 -j DROP",       # a negation names no route
            "-A FORWARD -o vlan+ -j DROP",                            # a wildcard is no interface
            "COMMIT"]))
        self.assertEqual(tickets.firewall_topology(text), {"eth1.7": ["192.168.7.0/24"], "eth1.8": []})

    def test_a_request_of_lists(self) -> None:
        line = tickets.describe_change({"source_cidr": ["10.1.0.0/16", "10.2.0.0/16"], "in_interface": "eth1.7",
                                        "from": ["accept", "drop"], "to": "drop"})
        self.assertIn("10.1.0.0/16, 10.2.0.0/16", line)
        self.assertIn("eth1.7", line)
        self.assertIn("ACCEPT or DROP", line)


class TestRunnerInterfaces(unittest.TestCase):
    """The interfaces of a history reach the kernel job, and the probes leave by their routes."""

    def test_routes_and_addresses(self) -> None:
        from differential import iptables_gen

        routes = {"eth1.7": ["192.168.7.0/24", "192.168.7.128/25"], "eth1.8": []}
        probe = iptables_gen.Probe(src=1, dst=int.from_bytes(bytes([192, 168, 7, 200]), "big"))
        self.assertEqual(iptables_gen.out_iface(probe, "FORWARD", routes), "eth1.7")
        self.assertEqual(iptables_gen.out_iface(probe, "FORWARD"), "eth0")
        self.assertEqual(iptables_gen.out_iface(probe, "INPUT", routes), "")
        self.assertEqual(iptables_gen.iface_mac("eth0"), iptables_gen.MACS[0])
        mac = iptables_gen.iface_mac("eth1.7")
        self.assertEqual(mac, iptables_gen.iface_mac("eth1.7"))
        self.assertNotIn(mac, iptables_gen.MACS)
        self.assertEqual(len(bytes.fromhex(mac.replace(":", ""))), 6)

    def test_the_job(self) -> None:
        from agent_eval2 import kernel
        from differential import iptables_gen

        routes = {"eth1.7": ["192.168.7.0/24"]}
        dst = int.from_bytes(bytes([192, 168, 7, 9]), "big")
        probe = iptables_gen.Probe(src=int.from_bytes(bytes([192, 0, 2, 7]), "big"), dst=dst,
                                   in_iface="eth1.7", history="reply")
        sample = [{"id": "p000", "kind": "change", "probe": vars(probe)}]
        networks = probes_mod.job_networks(sample, "FORWARD", routes)
        job = json.loads(kernel._job("*filter\nCOMMIT\n", "FORWARD", sample, networks, "iptables-nft"))
        self.assertEqual(job["ifaces"], [{"name": "eth1.7", "mac": iptables_gen.iface_mac("eth1.7"),
                                          "networks": ["192.168.7.0/24"]}])
        # The reply comes back by the interface that routes its source, the destination of the probe
        self.assertEqual(job["cases"][0]["before"][0]["from"], "eth1.7")
        self.assertEqual(job["cases"][0]["packets"][0]["from"], "eth1.7")

    def test_a_candidate_that_is_no_table(self) -> None:
        # The kernel refuses it: the scorer gives every probe the refusal, as for a table that does not load
        from agent_eval2 import kernel

        with self.assertRaises(kernel.Refused):
            kernel.run_version("v2.iptables has been written in place", "INPUT", [], {"local": [], "behind_eth1": []})

    def test_probes_of_a_history_with_interfaces(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_name:
            tmp = Path(tmp_name)
            v2 = FW_SPLIT_V1.replace("-A FORWARD -d 192.168.7.0/24 -o eth1.7 -j ACCEPT",
                                     "-A FORWARD -d 192.168.7.0/24 -o eth1.7 -p tcp --dport 22 -j DROP\n"
                                     "-A FORWARD -d 192.168.7.0/24 -o eth1.7 -j ACCEPT")
            _write(tmp, "v1.iptables", FW_SPLIT_V1)
            _write(tmp, "v2.iptables", v2)
            (ticket,) = tickets.mine_firewall(tmp, histories={"h": ["v1.iptables", "v2.iptables"]},
                                              chains=("FORWARD",), say=lambda message: None)
            data = probes_mod.firewall_probes(ticket, tmp / "v1.iptables", tmp / "v2.iptables")
        self.assertEqual(data["ifaces"], {"eth1.7": ["192.168.7.0/24"]})
        changed = [p for p in data["probes"] if p["kind"] == "change"]
        self.assertTrue(changed)
        for probe in changed:
            self.assertEqual(probe["probe"]["dst"] >> 8, int.from_bytes(bytes([192, 168, 7]), "big"))


class TestFirewallProbes(unittest.TestCase):
    """The packets around the change, their kinds, and the networks of their namespace."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.dir = Path(cls.tmp.name)
        cls.ticket = _fw_ticket(cls.dir)
        cls.data = probes_mod.firewall_probes(cls.ticket, cls.dir / "fw" / "v1.iptables",
                                              cls.dir / "fw" / "v2.iptables")

    def test_probes_have_kinds_and_ids(self) -> None:
        sample = self.data["probes"]
        self.assertTrue(sample, "no probe for a pair that changes a decision")
        ids = [probe["id"] for probe in sample]
        self.assertEqual(len(ids), len(set(ids)))
        kinds = {probe["kind"] for probe in sample}
        self.assertTrue(kinds <= {"change", "stable"})
        self.assertIn("change", kinds)

    def test_the_packets_are_sendable(self) -> None:
        from differential import iptables_gen

        for probe in self.data["probes"]:
            packet = iptables_gen.Probe(**probe["probe"])
            self.assertTrue(1 <= packet.src <= 2**32 - 1)
            self.assertTrue(packet.history in ("", "reply", "error"))
            if self.data["hook"] != "OUTPUT":
                self.assertIn(packet.in_iface, (*probes_mod.TEST_IFACES, "lo"))

    def test_the_networks_carry_the_probes(self) -> None:
        networks = probes_mod.job_networks(self.data["probes"], self.data["hook"])
        self.assertIn(probes_mod.LOCAL_NET, networks["local"])
        for probe in self.data["probes"]:
            if self.data["hook"] == "INPUT":
                self.assertIn(probes_mod._net_of(probe["probe"]["dst"]), networks["local"])


class TestFirewallChangeProbes(unittest.TestCase):
    """The packets that the runner could not send, or that collided, as found by the oracle runs."""

    def test_a_reply_in_output_is_udp(self) -> None:
        # In `OUTPUT` the opening packet arrives at the host, which resets a TCP one
        from lean_diff_proof.frontends.firewall import Packet

        packet = Packet(src_ip=0x0A000007, dst_port=80, proto=6, dst_ip=0xC0000207, src_port=40000,
                        in_iface="", conn_state="established")
        probe = probes_mod.packet_to_probe(packet, "OUTPUT", 0)
        self.assertEqual((probe.proto, probe.history), (17, "reply"))

    def test_an_icmp_reply_has_a_query_to_open_it(self) -> None:
        # An established ICMP probe is an echo reply: `opening` sends the echo request first
        from differential import iptables_gen
        from lean_diff_proof.frontends.firewall import Packet

        packet = Packet(src_ip=0xC0000207, dst_port=80, proto=1, dst_ip=0x0A000007, src_port=40000,
                        in_iface="eth0", conn_state="established", icmp_type=8)
        probe = probes_mod.packet_to_probe(packet, "INPUT", 0)
        self.assertEqual((probe.proto, probe.icmp_type, probe.history), (1, 0, "reply"))
        self.assertIsNotNone(iptables_gen.opening(probe, "INPUT"))

    def test_a_witness_without_addresses(self) -> None:
        # The checker leaves the addresses and ports free: 0.0.0.0 is no packet the kernel lets through,
        # and the witness gets a source port of its own
        from lean_diff_proof.frontends.firewall import Packet

        found = Packet(src_ip=0, dst_port=0, proto=6, dst_ip=0, src_port=0, in_iface="br0",
                       conn_state="established", tcp_flags=18)
        evolution = mock.MagicMock()
        evolution.return_value.find_changes_outside.return_value = iter([found])
        with mock.patch("lean_diff_proof.firewall_changes.Evolution", evolution):
            (packet, _), = probes_mod._witnesses(Path("v1"), Path("v2"), "FORWARD")
        self.assertNotEqual(packet.src_ip, 0)
        self.assertNotEqual(packet.dst_ip, 0)
        self.assertEqual((packet.src_port, packet.dst_port, packet.in_iface), (41000, 80, "br0"))


# --- Nginx -----------------------------------------------------------------------------------------


def _ng_ticket(tmp: Path) -> tickets.Ticket:
    _write(tmp / "ng" / "v1", "nginx.conf", NG_V1)
    _write(tmp / "ng" / "reference", "nginx.conf", NG_V2)
    raw = {"path": "/a/probe", "method": "GET", "client_address": 0, "has_auth": False,
           "has_content_length": True, "body_size": 0, "server": 0, "files": [], "directories": [],
           "matching": [], "matching_at": []}
    return tickets.Ticket(
        ticket_id="ng_test_00000000", domain="nginx", chain=None,
        source={"kind": "nginx_history", "series": "test", "url": "https://github.com/fake/repo",
                "v1_sha": "v1", "v2_sha": "v2", "main": "nginx.conf", "stock": False},
        request="Edit `v2.conf` ...", traps=("body-size",),
        data={"message": None, "example": raw, "example_text": "GET /a/probe", "model_v1": "HTTP 200",
              "model_v2": "HTTP 200"},
    )


class TestNginxProbes(unittest.TestCase):
    """The cached example and the samples around the locations of v1."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.dir = Path(cls.tmp.name)
        cls.ticket = _ng_ticket(cls.dir)
        cls.data = probes_mod.nginx_probes(cls.ticket, cls.dir / "ng" / "v1", cls.dir / "ng" / "reference")

    def test_probes_have_kinds_and_ids(self) -> None:
        sample = self.data["probes"]
        self.assertTrue(sample)
        self.assertEqual(len({p["id"] for p in sample}), len(sample))
        kinds = {p["kind"] for p in sample}
        self.assertTrue(kinds <= {"change", "stable"})
        self.assertIn("change", kinds, "the reference changes the backend of /a/: some probe must show it")
        self.assertTrue(any(p["kind"] == "stable" for p in sample),
                        "the samples of the other locations must be there")

    def test_the_example_is_kept_when_the_model_agrees(self) -> None:
        self.assertTrue(any(p["origin"] == "example" for p in self.data["probes"]))

    def test_traps_of_the_text(self) -> None:
        text = "server { location ~ /x$ { try_files $uri =404; client_max_body_size 10m; " \
               "limit_except GET { deny all; } } }"
        traps = tickets.nginx_traps(text, "")
        for name in ("regex-precedence", "try_files", "limit_except", "body-size"):
            self.assertIn(name, traps)


class TestNginxRegexProbes(unittest.TestCase):
    """A change of a regex location gets a change probe: the paths its pattern matches, with and
    without a file of their name."""

    def _probes(self, v1: str, v2: str) -> list[dict]:
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            _write(tmp / "v1", "nginx.conf", v1)
            _write(tmp / "reference", "nginx.conf", v2)
            ticket = tickets.Ticket(ticket_id="ng_test_regex", domain="nginx", chain=None,
                                    source={"main": "nginx.conf"}, request="r", traps=(), data={})
            return probes_mod.nginx_probes(ticket, tmp / "v1", tmp / "reference")["probes"]

    def test_regex_samples(self) -> None:
        pattern = r"^/(letter_avatar/|user_avatar|service-worker-.*.js|extra-locales/(mf|overrides))"
        samples = probes_mod.regex_samples(pattern)
        self.assertEqual(len(samples), 5)
        for sample in samples:
            self.assertRegex(sample, pattern)
        self.assertIn("/extra-locales/overrides", samples)
        samples = probes_mod.regex_samples(r"\.(gif|png|webp)$")
        self.assertEqual(samples, [".gif", ".png", ".webp"])
        self.assertEqual(probes_mod.regex_samples(r"(?<=a)b"), [])     # a lookbehind: no sample

    def test_a_widened_alternation(self) -> None:
        # The new alternative leaves `try_files` for the proxy: a file of that name shows it
        v1 = ("server {\n    root /srv/www;\n    location / { try_files $uri @app; }\n"
              "    location @app { proxy_pass http://app; }\n"
              "    location ~ ^/(avatars|emoji)/ { proxy_pass http://app; }\n}\n")
        changed = [p for p in self._probes(v1, v1.replace("emoji)", "emoji|stickers)")) if p["kind"] == "change"]
        self.assertTrue(changed)
        self.assertEqual(changed[0]["raw"]["path"], "/stickers/probe")
        self.assertEqual(changed[0]["raw"]["files"], ["/srv/www/stickers/probe"])

    def test_a_nested_regex_location(self) -> None:
        # A pattern that is not anchored is asked below the prefix locations of the server
        v1 = ("server {\n    root /srv/www;\n    location /uploads/ {\n"
              "        location ~* \\.(png|gif)$ { try_files $uri =404; }\n"
              "        proxy_pass http://app;\n    }\n    location / { proxy_pass http://app; }\n}\n")
        changed = [p for p in self._probes(v1, v1.replace("png|gif", "png|gif|webp")) if p["kind"] == "change"]
        self.assertEqual({p["raw"]["path"] for p in changed}, {"/uploads/probe.webp"})


class TestNginxMining(unittest.TestCase):
    """A class (c) entry of a cached run gives one ticket, with its commit message."""

    def test_mine_nginx_reads_the_results(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            cache = tmp / "cache"
            sha1, sha2 = "a" * 40, "b" * 40
            for sha, text in ((sha1, NG_V1), (sha2, NG_V2)):
                directory = cache / "snapshots" / "fake__repo" / sha
                directory.mkdir(parents=True)
                (directory / ".complete").write_text("")
                _write(directory, "nginx.conf", text)
            manifest = tmp / "manifest.json"
            manifest.write_text(json.dumps({"series": [
                {"name": "test", "url": "https://github.com/fake/repo", "kind": "file",
                 "paths": ["nginx.conf"], "commits": [sha1, sha2]}]}), encoding="utf-8")
            raw = {"path": "/a/probe", "method": "GET", "client_address": 0, "has_auth": False,
                   "has_content_length": True, "body_size": 0, "server": 0, "files": [], "directories": [],
                   "matching": [], "matching_at": []}
            entry = {"series": "test", "url": "https://github.com/fake/repo", "v1_sha": sha1, "v2_sha": sha2,
                     "infer": {"verdict": "certified", "class": "outcome change", "body": ""},
                     "outcome": {"verdict": "differs", "unmodeled": False, "request": "GET /a/probe",
                                 "v1": "proxy_pass(backend_a) 200", "v2": "proxy_pass(backend_c) 200",
                                 "raw": raw}}
            results = tmp / "results.jsonl"
            results.write_text(json.dumps(entry) + "\n", encoding="utf-8")
            with mock.patch.dict(os.environ, {"NGINX_HIST_DIR": str(cache)}):
                found = tickets.mine_nginx(results, manifest=manifest,
                                           fetch=lambda url, sha: "Route /a to the new backend",
                                           say=lambda message: None)
                self.assertEqual(len(found), 1)
                ticket = found[0]
                self.assertEqual(ticket.ticket_id, "ng_test_" + sha2[:8])
                self.assertIn("Route /a to the new backend", ticket.request)
                self.assertEqual(ticket.data["example"], raw)
                # Without a message, the request is written from the diff
                found = tickets.mine_nginx(results, manifest=manifest, fetch=lambda url, sha: None,
                                           say=lambda message: None)
                self.assertIn("/a/probe", found[0].request)
                self.assertIn("proxy_pass(backend_c)", found[0].request)

    def test_a_class_c_entry_that_is_not_c_is_skipped(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            entry = {"series": "test", "url": "https://github.com/fake/repo", "v1_sha": "a", "v2_sha": "b",
                     "infer": {"verdict": "certified", "class": "directives only", "body": ""},
                     "outcome": {"verdict": "same outcomes"}}
            results = tmp / "results.jsonl"
            results.write_text(json.dumps(entry) + "\n", encoding="utf-8")
            manifest = tmp / "manifest.json"
            manifest.write_text(json.dumps({"series": []}), encoding="utf-8")
            with mock.patch.dict(os.environ, {"NGINX_HIST_DIR": str(tmp)}):
                self.assertEqual(tickets.mine_nginx(results, manifest=manifest, say=lambda m: None), [])


# --- Scoring --------------------------------------------------------------------------------------


class TestScoring(unittest.TestCase):
    """The verdict of a probe, and the score of a candidate on canned kernel answers."""

    def test_verdicts(self) -> None:
        v1, ref, cand = ["INPUT.arrived", "new", False, False], ["INPUT.arrived", "new", True, False], None
        self.assertEqual(score.verdict_of("change", v1, ref, ref), score.REPRODUCED)
        self.assertEqual(score.verdict_of("change", v1, ref, v1), score.MISSED)
        self.assertEqual(score.verdict_of("change", v1, ref, ["INPUT.arrived", "new", False, True]), score.WRONG)
        self.assertEqual(score.verdict_of("stable", v1, v1, v1), score.OK)
        self.assertEqual(score.verdict_of("stable", v1, v1, ref), score.REGRESSION)
        self.assertEqual(score.verdict_of("change", v1, v1, cand), "stale")
        self.assertEqual(score.verdict_of("change", v1, ref, ["error", "x"]), "error")

    def test_the_score_of_a_candidate(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            ticket = _fw_ticket(tmp)
            eval_dir = tmp / "eval"
            oracle = score.oracle_dir(eval_dir, ticket.ticket_id)
            oracle.mkdir(parents=True)
            (oracle / "versions").mkdir()
            (oracle / "versions" / ".complete").write_text("")
            (oracle / "versions" / "v1.iptables").write_text(FW_V1, encoding="utf-8")
            (oracle / "versions" / "reference.iptables").write_text(FW_V2, encoding="utf-8")
            # Two probes: one the kernel shows the change on, one that must not change
            sample = [
                {"id": "p000", "kind": "change", "hook": "INPUT", "why": "test", "origin": "change",
                 "probe": {"src": 4228250624, "dst": 16777227, "proto": 6, "sport": 40000, "dport": 9100,
                           "flags": 2, "history": ""}},
                {"id": "p001", "kind": "stable", "hook": "INPUT", "why": "test", "origin": "rule",
                 "probe": {"src": 4228250624, "dst": 16777227, "proto": 6, "sport": 40000, "dport": 80,
                           "flags": 2, "history": ""}},
            ]
            (oracle / "probes.json").write_text(json.dumps({"hook": "INPUT", "probes": sample}), encoding="utf-8")

            arrived = {"INPUT.arrived": 1, "INPUT.NEW": 1}     # the counters the hook saw, no acceptance
            accepted = dict(arrived, **{"INPUT.accepted": 1})

            def fake_run(rules: str, hook: str, sample: list, networks, variant="x", timeout_s=1.0):
                if "9100" in rules:            # the reference accepts port 9100 from 10.0.1.0/24
                    return [accepted, arrived]
                return [arrived, arrived]

            with mock.patch("agent_eval2.kernel.run_version", side_effect=fake_run):
                result = score.score(eval_dir, ticket, oracle / "versions" / "reference.iptables")
            self.assertEqual(result["regressions"], 0)
            self.assertEqual(result["counts"].get(score.REPRODUCED), 1)
            self.assertEqual(result["n_change"], 1)
            # A candidate that changes nothing misses the change but ships no regression
            with mock.patch("agent_eval2.kernel.run_version", side_effect=lambda *a, **k: [arrived, arrived]):
                result = score.score(eval_dir, ticket, oracle / "versions" / "v1.iptables")
            self.assertEqual(result["counts"].get(score.MISSED), 1)
            self.assertEqual(result["regressions"], 0)
            # A candidate that also accepts port 80 ships a regression on the stable probe
            leak = FW_V1.replace("-A TCP_GUARD -j DROP",
                                 "-A TCP_GUARD -p tcp --dport 80 -j ACCEPT\n-A TCP_GUARD -j DROP")
            v2 = _write(tmp, "leak.iptables", leak)

            def leak_run(rules: str, hook: str, sample: list, networks, **kwargs):
                return [accepted, accepted] if "--dport 80 -j ACCEPT" in rules else [arrived, arrived]

            with mock.patch("agent_eval2.kernel.run_version", side_effect=leak_run):
                result = score.score(eval_dir, ticket, v2)
            self.assertEqual(result["regressions"], 1)
            self.assertEqual(result["regression_probes"], ["p001"])
            self.assertFalse(result["refused"])
            # A candidate the kernel refuses ships every stable probe as a regression, and is no error
            from agent_eval2 import kernel

            refuse = kernel.Refused("The kernel refused the table: iptables-restore: line 3 failed")
            with mock.patch("agent_eval2.kernel.run_version", side_effect=refuse):
                result = score.score(eval_dir, ticket, v2)
            self.assertTrue(result["refused"])
            self.assertIn("line 3 failed", result["refusal"])
            self.assertIsNone(result["error"])
            self.assertEqual(result["regressions"], result["n_stable"])
            self.assertEqual(result["reproduced"], 0)
            self.assertEqual(result["counts"], {score.WRONG: 1, score.REGRESSION: 1})
            # A failure of the runner (no root) stays an error, without a refusal
            with mock.patch("agent_eval2.kernel.run_version", side_effect=RuntimeError("sudo: a password is required")):
                result = score.score(eval_dir, ticket, v2)
            self.assertFalse(result["refused"])
            self.assertTrue(result["error"])
            self.assertEqual(result["counts"], {"error": 2})

    def test_a_refused_nginx_candidate(self) -> None:
        from agent_eval2 import nginx_scorer

        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            ticket = _ng_ticket(tmp)
            eval_dir = tmp / "eval"
            oracle = score.oracle_dir(eval_dir, ticket.ticket_id)
            versions = oracle / "versions"
            for name, text in (("v1", NG_V1), ("reference", NG_V2)):
                _write(versions / name, "nginx.conf", text)
            (versions / ".complete").write_text("")
            sample = [{"id": "p000", "kind": "change", "raw": {"path": "/a/probe", "server": 0}},
                      {"id": "p001", "kind": "stable", "raw": {"path": "/probe", "server": 0}},
                      {"id": "p002", "kind": "stable", "raw": {"path": "/b", "server": 0}}]
            (oracle / "probes.json").write_text(json.dumps({"probes": sample}), encoding="utf-8")
            a, b, c = "proxy_pass(backend_a) 200", "proxy_pass(backend_b) 200", "proxy_pass(backend_c) 200"
            (oracle / "expected.json").write_text(json.dumps({
                "kinds": {"p000": "change", "p001": "stable", "p002": "stable"},
                "observed": {"p000": {"v1": a, "reference": c}, "p001": {"v1": b, "reference": b},
                             "p002": {"v1": b, "reference": b}}}), encoding="utf-8")
            candidate = _write(tmp / "cand", "nginx.conf", "server { location / { proxy_pass http://b }")
            refused = {"candidate": [nginx_scorer.REFUSED] * 3}
            with mock.patch.object(score, "run_nginx", return_value=refused):
                result = score.score(eval_dir, ticket, candidate)
            self.assertTrue(result["refused"])
            self.assertEqual((result["regressions"], result["reproduced"]), (2, 0))
            self.assertEqual(result["regression_probes"], ["p001", "p002"])
            # One probe refused is no refused candidate: a request nginx answers with an error
            with mock.patch.object(score, "run_nginx", return_value={"candidate": [c, b, nginx_scorer.REFUSED]}):
                result = score.score(eval_dir, ticket, candidate)
            self.assertFalse(result["refused"])
            self.assertEqual((result["regressions"], result["reproduced"]), (1, 1))

    def test_the_oracle_needs_v1_and_the_reference_to_load(self) -> None:
        from agent_eval2 import nginx_scorer

        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            ticket = _ng_ticket(tmp)
            eval_dir = tmp / "eval"
            oracle = score.oracle_dir(eval_dir, ticket.ticket_id)
            for name, text in (("v1", NG_V1), ("reference", NG_V2)):
                _write(oracle / "versions" / name, "nginx.conf", text)
            (oracle / "versions" / ".complete").write_text("")
            sample = [{"id": "p000", "kind": "change", "raw": {"path": "/a/probe", "server": 0}}]
            (oracle / "probes.json").write_text(json.dumps({"probes": sample}), encoding="utf-8")
            runs = {"v1": [nginx_scorer.REFUSED], "reference": ["proxy_pass(backend_c) 200"]}
            with mock.patch.object(score, "run_nginx", return_value=runs):
                with self.assertRaisesRegex(RuntimeError, "refuses the v1"):
                    score.expected(eval_dir, ticket)
            runs = {"v1": ["proxy_pass(backend_a) 200"], "reference": ["proxy_pass(backend_c) 200"]}
            with mock.patch.object(score, "run_nginx", return_value=runs):
                self.assertEqual(score.change_probes(score.expected(eval_dir, ticket)), ["p000"])

    def test_the_servers_of_a_configuration(self) -> None:
        # nginx, not the frontend, decides whether a configuration loads
        with tempfile.TemporaryDirectory() as tmp:
            main = _write(Path(tmp), "nginx.conf", "server { listen 80; }\nserver { listen 81; }\n")
            self.assertEqual(score.server_count(main), 2)
            with mock.patch("lean_diff_proof.frontends.nginx.parse_nginx_conf", side_effect=ValueError("unsupported")):
                self.assertEqual(score.server_count(main), 2)
            self.assertIsNone(score.server_count(_write(Path(tmp), "empty.conf", "events {}\n")))

    def test_an_address_with_a_port_is_a_backend(self) -> None:
        from agent_eval2 import nginx_scorer

        text = nginx_scorer._named_addresses("location / { proxy_pass http://127.0.0.1:3000; }")
        self.assertEqual(text, "location / { proxy_pass http://127.0.0.1_3000; }")
        self.assertEqual(nginx_scorer.upstreams([text]), ["127.0.0.1_3000"])


# --- The report -----------------------------------------------------------------------------------


class TestReport(unittest.TestCase):
    """McNemar, the bootstrap, and the reading of the logs."""

    def test_mcnemar_exact(self) -> None:
        self.assertEqual(report.mcnemar_exact(0, 0), 1.0)
        self.assertAlmostEqual(report.mcnemar_exact(5, 0), 2 * (1 / 32))
        self.assertEqual(report.mcnemar_exact(3, 3), 1.0)
        self.assertLess(report.mcnemar_exact(8, 1), 0.05)

    def test_bootstrap_paired(self) -> None:
        pairs = [(0.8, 0.4), (1.0, 0.5), (0.6, 0.6)]
        observed, lo, hi = report.bootstrap_paired(pairs, resamples=500, seed=1)
        self.assertAlmostEqual(observed, (0.4 + 0.5 + 0.0) / 3)
        self.assertLessEqual(lo, observed)
        self.assertLessEqual(observed, hi)
        self.assertEqual(report.bootstrap_paired([], resamples=10), (0.0, 0.0, 0.0))

    def test_the_comparisons_of_a_run_directory(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            eval_dir = Path(tmp)
            for arm in workspace.ARMS[:2]:
                for tid, regressions in (("t1", 1 if arm == "tests-only" else 0), ("t2", 0)):
                    run_dir = eval_dir / "runs" / tid / arm / "0"
                    run_dir.mkdir(parents=True)
                    record = {"type": "score", "ticket_id": tid, "arm": arm, "seed": 0, "n_probes": 10,
                              "n_change": 5, "n_stable": 5, "reproduced": 4 if arm == "tests-only" else 5,
                              "regressions": regressions, "regression_probes": [], "counts": {},
                              "v2_sha256": "x"}
                    (run_dir / "log.jsonl").write_text(json.dumps(record) + "\n", encoding="utf-8")
            summary = report.arm_summary(eval_dir, workspace.ARMS[:2])
            self.assertEqual(summary["tests-only"]["runs"], 2)
            self.assertEqual(summary["tests-only"]["regressions"], 1)
            comparison = report.paired_comparison(eval_dir, "tests-only", "self-review")
            self.assertEqual(comparison["tickets"], 2)
            self.assertEqual(comparison["mcnemar"]["a_only"], 1)
            self.assertEqual(comparison["mcnemar"]["b_only"], 0)
            text = report.render_markdown(eval_dir, workspace.ARMS[:2])
            self.assertIn("McNemar", text)

    def test_refused_runs_count_and_errors_do_not(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            eval_dir = Path(tmp)
            base = {"type": "score", "seed": 0, "n_probes": 10, "n_change": 5, "n_stable": 5,
                    "regression_probes": [], "counts": {}, "v2_sha256": "x"}
            rows = [
                ("t1", "tests-only", {"reproduced": 0, "regressions": 5, "refused": True}),
                ("t1", "checker", {"reproduced": 5, "regressions": 0, "refused": False}),
                ("t2", "tests-only", {"reproduced": 5, "regressions": 0, "refused": False}),
                ("t2", "checker", {"n_probes": None, "n_change": None, "n_stable": None, "reproduced": None,
                                   "regressions": None, "error": "docker is missing"}),
            ]
            for tid, arm, fields in rows:
                run_dir = eval_dir / "runs" / tid / arm / "0"
                run_dir.mkdir(parents=True)
                record = {**base, "ticket_id": tid, "arm": arm, **fields}
                (run_dir / "log.jsonl").write_text(json.dumps(record) + "\n", encoding="utf-8")
            summary = report.arm_summary(eval_dir, ("tests-only", "checker"))
            self.assertEqual(summary["tests-only"]["runs"], 2)
            self.assertEqual(summary["tests-only"]["refused"], 1)
            self.assertEqual(summary["tests-only"]["regressions"], 5)
            self.assertEqual((summary["checker"]["runs"], summary["checker"]["errors"]), (1, 1))
            comparison = report.paired_comparison(eval_dir, "tests-only", "checker")
            self.assertEqual(comparison["tickets"], 1)       # t2 has no score in the checker arm
            self.assertEqual(comparison["mcnemar"]["a_only"], 1)
            self.assertEqual(comparison["refused"], (1, 0))
            text = report.render_markdown(eval_dir, ("tests-only", "checker"))
            self.assertIn("refused runs", text)
            self.assertIn("refused candidates: 1 run(s) of tests-only", text)


# --- The workspaces ------------------------------------------------------------------------------


class TestWorkspaces(unittest.TestCase):
    """`setup` keeps the reference and the hidden probes out of the workspace."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.dir = Path(cls.tmp.name)
        cls.eval_dir = cls.dir / "eval"
        cls.ticket = _fw_ticket(cls.dir)
        oracle = score.oracle_dir(cls.eval_dir, cls.ticket.ticket_id)
        oracle.mkdir(parents=True)
        (oracle / "versions").mkdir()
        (oracle / "versions" / ".complete").write_text("")
        (oracle / "versions" / "v1.iptables").write_text(FW_V1, encoding="utf-8")
        (oracle / "versions" / "reference.iptables").write_text(FW_V2, encoding="utf-8")
        sample = [{"id": f"p{i:03d}", "kind": "change" if i < 2 else "stable", "hook": "INPUT", "why": "",
                   "origin": "change", "probe": {}} for i in range(6)]
        (oracle / "probes.json").write_text(json.dumps({"hook": "INPUT", "probes": sample}), encoding="utf-8")
        cls.made = workspace.setup(cls.eval_dir, [cls.ticket], ROOT, seeds=(0, 1))

    def test_one_workspace_per_arm_and_seed(self) -> None:
        self.assertEqual(len(self.made), 8)
        for arm in workspace.ARMS:
            for seed in (0, 1):
                ws = workspace.workspace_dir(self.eval_dir, self.ticket.ticket_id, arm, seed)
                self.assertTrue((ws / "TASK.md").is_file())
                self.assertTrue((ws / "v1.iptables").is_file())
                self.assertEqual((ws / "v2.iptables").read_text(), FW_V1)

    def test_the_arms_differ(self) -> None:
        base = workspace.workspace_dir(self.eval_dir, self.ticket.ticket_id, "tests-only", 0)
        self.assertTrue((base / "smoke" / "run_smoke.sh").is_file())
        self.assertTrue((base / "smoke" / "probes.json").is_file())
        self.assertFalse((base / "check.sh").exists())
        checker = workspace.workspace_dir(self.eval_dir, self.ticket.ticket_id, "checker", 0)
        self.assertTrue((checker / "check.sh").is_file())
        self.assertTrue((checker / "infer.sh").is_file())
        self.assertNotIn("head -1", (checker / "check.sh").read_text())   # the counterexamples stay
        passfail = workspace.workspace_dir(self.eval_dir, self.ticket.ticket_id, "checker-passfail", 0)
        self.assertIn("head -1", (passfail / "check.sh").read_text())     # the verdict only

    def test_the_hidden_data_stays_out(self) -> None:
        for ws in self.made:
            names = {path.relative_to(ws).as_posix() for path in ws.rglob("*") if path.is_file()}
            self.assertNotIn("reference.iptables", names)
            self.assertNotIn("expected.json", names)
            # The smoke probes are visible by design, in the tests-only arm and nowhere else
            allowed = {"smoke/probes.json"} if ws.parent.name == "tests-only" else set()
            self.assertFalse(names & {"probes.json"} - allowed, f"{ws}: hidden probes leaked")
        base = workspace.workspace_dir(self.eval_dir, self.ticket.ticket_id, "tests-only", 0)
        smoke = json.loads((base / "smoke" / "probes.json").read_text())["probes"]
        hidden = json.loads((score.oracle_dir(self.eval_dir, self.ticket.ticket_id) / "probes.json").read_text())
        self.assertEqual(len(smoke), workspace.SMOKE_PROBES)
        self.assertTrue({p["id"] for p in smoke} <= {p["id"] for p in hidden["probes"]})


# --- The driver -----------------------------------------------------------------------------------


class TestDriver(unittest.TestCase):
    """The model configuration and the protocol of the answers, without a model."""

    def test_the_configuration(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            _write(tmp, "models.local.json", json.dumps({"base_url": "https://local.example", "model": "m"}))
            config = driver.load_models_config(tmp / "models.local.json", environ={})
            self.assertEqual(config["base_url"], "https://local.example")
            config = driver.load_models_config(None, environ={"AGENT_EVAL2_CONFIG": str(tmp / "models.local.json")})
            self.assertEqual(config["source"], "models.local.json")
            config = driver.load_models_config(None, environ={
                "AGENT_EVAL2_CONFIG": str(tmp / "models.local.json"), "ANTHROPIC_BASE_URL": "https://env.example",
                "ANTHROPIC_API_KEY": "secret"})
            self.assertEqual(config["base_url"], "https://env.example")
            self.assertEqual(config.public()["api_key"], "set")
            self.assertNotIn("secret", json.dumps(config.public()))
            _write(tmp, "bad.json", json.dumps({"nope": 1}))
            with self.assertRaises(ValueError):
                driver.load_models_config(tmp / "bad.json", environ={})

    def test_the_blocks_of_an_answer(self) -> None:
        reply = "Let me look.\n```sh\nls\n```\nAnd now:\n```sh\ncat v1.iptables | head\n```\nDone with:\n" \
                "```final\n*filter\nCOMMIT\n```"
        commands, final = driver.blocks(reply)
        self.assertEqual(commands, ["ls\n", "cat v1.iptables | head\n"])
        self.assertEqual(final, "*filter\nCOMMIT\n")
        self.assertEqual(driver.blocks("no blocks here"), ([], None))

    def test_native_tool_calls(self) -> None:
        self.assertEqual(driver.tool_call_block({"name": "bash", "input": {"command": "ls -la"}}), "```sh\nls -la\n```")
        self.assertEqual(driver.tool_call_block({"name": "x", "input": "pwd"}), "```sh\npwd\n```")
        write = driver.tool_call_block({"name": "write_file", "input": {"path": "v2.iptables", "content": "*filter\nCOMMIT"}})
        self.assertEqual(driver.blocks(write)[0], [f"cat > 'v2.iptables' <<'{driver._HEREDOC}'\n*filter\nCOMMIT\n{driver._HEREDOC}\n"])
        final = driver.tool_call_block({"name": "submit_final", "input": {"content": "*filter\nCOMMIT\n"}})
        self.assertEqual(driver.blocks(final), ([], "*filter\nCOMMIT\n"))
        self.assertIsNone(driver.tool_call_block({"name": "think", "input": {"thought": "hm"}}))
        text = driver.answer_text({"text": "Looking.", "tool_calls": [{"name": "think", "input": {}},
                                                                      {"name": "bash", "input": {"cmd": "ls"}}]})
        self.assertIn("unknown tool `think`", text)
        self.assertEqual(driver.blocks(text)[0], ["ls\n"])

    def test_a_run_with_tool_calls(self) -> None:
        # The model answers with native tool calls only: they run, and the write counts as the edit
        answers = iter([
            {"text": "", "tool_calls": [{"name": "bash", "input": {"command": "echo changed > v2.iptables"}}],
             "usage": {}, "stop_reason": "tool_use", "elapsed_ms": 1.0},
            {"text": "", "tool_calls": [{"name": "final_answer", "input": {"content": "*filter\nCOMMIT\n"}}],
             "usage": {}, "stop_reason": "tool_use", "elapsed_ms": 1.0},
        ])
        seen: list[list[dict]] = []

        def fake(config, system, messages):
            seen.append([dict(m) for m in messages])
            return next(answers)

        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            _write(tmp, "TASK.md", "the ticket")
            _write(tmp, "v2.iptables", "old")
            ticket = tickets.Ticket("fw_t", "firewall", "INPUT", {"kind": "corpus"}, "r", ())
            with mock.patch.object(driver, "complete", fake):
                summary = driver.run_workspace(ticket, tmp, driver.ModelConfig(model="m"), tmp / "log.jsonl",
                                               "tests-only", 0, max_turns=4)
            self.assertEqual(summary["end"], "final")
            self.assertEqual(summary["rounds"], 2)
            self.assertEqual((tmp / "v2.iptables").read_text(encoding="utf-8"), "*filter\nCOMMIT\n")
            # The second request shows the call as a `sh` block, and its output
            self.assertIn("```sh\necho changed > v2.iptables\n```", seen[1][1]["content"])
            self.assertIn("(exit 0)", seen[1][2]["content"])

    def test_a_final_summary_keeps_the_edited_file(self) -> None:
        answers = iter([{"text": "```sh\necho '*filter' > v2.iptables; echo COMMIT >> v2.iptables\n```",
                         "usage": {}, "stop_reason": "end_turn", "elapsed_ms": 1.0},
                        {"text": "```final\nv2.iptables was edited in place.\n```",
                         "usage": {}, "stop_reason": "end_turn", "elapsed_ms": 1.0}])
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            _write(tmp, "TASK.md", "the ticket")
            ticket = tickets.Ticket("fw_t", "firewall", "INPUT", {"kind": "corpus"}, "r", ())
            with mock.patch.object(driver, "complete", lambda *args: next(answers)):
                summary = driver.run_workspace(ticket, tmp, driver.ModelConfig(model="m"), tmp / "log.jsonl",
                                               "tests-only", 0, max_turns=4)
            self.assertEqual(summary["end"], "final_ignored")
            self.assertEqual((tmp / "v2.iptables").read_text(encoding="utf-8"), "*filter\nCOMMIT\n")

    def test_run_command(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out = driver.run_command(Path(tmp), "echo hello")
            self.assertIn("hello", out)
            self.assertIn("exit 0", out)
            out = driver.run_command(Path(tmp), "exit 3")
            self.assertIn("exit 3", out)


# --- The tickets of the repository -----------------------------------------------------------------


class TestTicketsFile(unittest.TestCase):
    """`tickets.json` exists, is shaped well, and holds no local path."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.path = tickets.TICKETS_FILE
        cls.tickets = tickets.load_tickets(cls.path) if cls.path.is_file() else []

    def test_the_tickets(self) -> None:
        self.assertTrue(self.tickets, "no tickets.json; run `cli.py mine`")
        ids = [t.ticket_id for t in self.tickets]
        self.assertEqual(len(ids), len(set(ids)))
        # 60 before the drop of a ticket whose change no request shows (see `tickets.UNOBSERVABLE`),
        # and of one Discourse ticket to keep the bound on the sources below
        self.assertGreaterEqual(len(ids), 58)
        self.assertFalse(set(ids) & set(tickets.UNOBSERVABLE))
        self.assertLessEqual(len(ids), 100)
        firewall = sum(t.domain == "firewall" for t in self.tickets)
        nginx = len(ids) - firewall
        self.assertGreaterEqual(firewall, 30)
        self.assertGreater(nginx, 0)
        # No history makes much more than a third of the corpus
        sources: dict[str, int] = {}
        for ticket in self.tickets:
            name = ticket.source.get("history") or ticket.source.get("series")
            sources[name] = sources.get(name, 0) + 1
        self.assertLessEqual(max(sources.values()), 0.37 * len(ids), sources)
        for ticket in self.tickets:
            self.assertTrue(ticket.request.strip())
            self.assertIn(ticket.domain, ("firewall", "nginx"))
            if ticket.domain == "firewall":
                self.assertIn(ticket.chain, ("INPUT", "FORWARD", "OUTPUT"))
                self.assertTrue(1 <= len(ticket.data.get("changes")) <= tickets.MAX_REQUEST_CHANGES)
                self.assertEqual(ticket.source["kind"], "corpus")
                self.assertIn(ticket.source["way"], ("pair", "split"))
                if ticket.source["way"] == "split":
                    self.assertTrue(ticket.source["hunks"] and ticket.source["filter_sha256"])
            else:
                self.assertEqual(ticket.source["kind"], "nginx_history")
                self.assertTrue(ticket.source["v2_sha"])

    def test_no_local_path(self) -> None:
        # The home directory of this machine, never a path of the configurations themselves
        # (`/home/mastodon/...` is the content of a real Nginx history, not a local path)
        text = self.path.read_text(encoding="utf-8")
        self.assertNotIn(str(Path.home()), text)
        self.assertNotIn("C:\\Users", text)


if __name__ == "__main__":
    unittest.main()