"""
Sends packets through the filter table of the running kernel and reports the rules that they match.

This file runs as root and alone, in a network namespace of its own: `unshare -n python3 -I
iptables_real.py`. It reads one JSON job on its standard input and writes one JSON answer. It knows
nothing about the model: the packets arrive ready to be sent, and the answer holds kernel counters.

Two virtual cables join the firewall side (eth0, eth1) and the sender side (peer0, peer1); a job may
ask for more, with the names and routes of a real firewall (`ifaces`). The rules
of the `raw`, `mangle` and `security` tables only count: what arrives at the filter table, in which
connection state, what leaves it, and what the firewall sends back. The tested rules go to `filter`.
The ip sets of a case are made with `ipset` in the namespace, and their content is read after each
packet.
"""

from __future__ import annotations

import contextlib
import json
import re
import socket
import subprocess
import sys
import time
from pathlib import Path

HOOKS = ("INPUT", "FORWARD", "OUTPUT")
STATES = ("NEW", "ESTABLISHED", "RELATED", "INVALID", "UNTRACKED")
TIMEOUT_S = 2.0
_COUNTER_RE = re.compile(r'^\[(\d+):\d+\] -A (\S+) .*--comment "?([\w.-]+)"?')


def run(*command: str, text: str = "") -> str:
    done = subprocess.run(command, input=text, capture_output=True, text=True)
    if done.returncode:
        raise RuntimeError(f"{' '.join(command)}: {done.stderr.strip()}")
    return done.stdout


def set_up_network(job: dict) -> None:
    run("ip", "link", "set", "lo", "up")
    for number in (0, 1):
        run("ip", "link", "add", f"eth{number}", "type", "veth", "peer", "name", f"peer{number}")
        run("ip", "link", "set", f"eth{number}", "address", job["macs"][number], "arp", "off")
        run("ip", "link", "set", f"peer{number}", "arp", "off")
    settings = {
        "ip_forward": 1, "icmp_ratelimit": 0, "conf/all/rp_filter": 0, "conf/default/rp_filter": 0,
        "conf/all/send_redirects": 0, "conf/default/send_redirects": 0,
        **{f"conf/{name}/rp_filter": 0 for name in ("eth0", "eth1", "peer0", "peer1")},
    }  # fmt: skip
    for name, value in settings.items():
        Path("/proc/sys/net/ipv4", name).write_text(str(value))
    for name in ("eth0", "eth1", "peer0", "peer1"):
        Path(f"/proc/sys/net/ipv6/conf/{name}/disable_ipv6").write_text("1")
        run("ip", "link", "set", name, "up")
    for network in job["local"]:
        run("ip", "route", "add", "local", network, "dev", "lo")
    for network in job["behind_eth1"]:
        run("ip", "route", "add", network, "dev", "eth1")
    # The extra interfaces of a job (`ifaces`: name, MAC, networks routed through it), each one the end
    # of a cable of its own whose other end is `peer2`, `peer3`, ...
    for number, iface in enumerate(job.get("ifaces", ()), start=2):
        name, peer = iface["name"], f"peer{number}"
        run("ip", "link", "add", name, "type", "veth", "peer", "name", peer)
        run("ip", "link", "set", name, "address", iface["mac"], "arp", "off")
        run("ip", "link", "set", peer, "arp", "off")
        for end in (name, peer):
            Path(f"/proc/sys/net/ipv4/conf/{end}/rp_filter").write_text("0")
            Path(f"/proc/sys/net/ipv4/conf/{end}/send_redirects").write_text("0")
            Path(f"/proc/sys/net/ipv6/conf/{end}/disable_ipv6").write_text("1")
            run("ip", "link", "set", end, "up")
        for network in iface.get("networks", ()):
            run("ip", "route", "add", network, "dev", name)
    run("ip", "route", "add", "default", "dev", "eth0")


def observers(untracked_port: int) -> str:
    """The tables around `filter`; their rules carry the names of the counters."""

    def count(chain: str, name: str, match: str = "") -> str:
        return f"-A {chain} {match} -m comment --comment {name}"

    lines = ["*raw", "-A PREROUTING -i peer+ -j DROP"]      # the cable ends are not part of the firewall
    lines += [f"-A {chain} -p udp --sport {untracked_port} -j CT --notrack" for chain in ("PREROUTING", "OUTPUT")]
    lines += ["COMMIT", "*mangle"]
    for hook in HOOKS:
        lines += [count(hook, f"{hook}.{state}", f"-m conntrack --ctstate {state}") for state in STATES]
        lines += [count(hook, f"{hook}.arrived")]
    lines += ["COMMIT", "*security", *(count(hook, f"{hook}.accepted") for hook in HOOKS), "COMMIT"]
    return "\n".join(lines) + "\n"


class Firewall:
    def __init__(self, job: dict) -> None:
        self.backend = job["backend"]
        self.raw = socket.socket(socket.AF_INET, socket.SOCK_RAW, socket.IPPROTO_RAW)
        self.raw.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
        self.cables = {}
        names = ["eth0", "eth1", *(iface["name"] for iface in job.get("ifaces", ()))]
        for number, name in enumerate(names):
            self.cables[name] = cable = socket.socket(socket.AF_PACKET, socket.SOCK_RAW)
            cable.bind((f"peer{number}", 0))
        self.load(observers(job["untracked_port"]))
        self.sets: dict[str, str] = {}      # the sets made so far, with their types

    def make_sets(self, lines: list[str]) -> None:
        """
        Gives the sets of a case (`create` and `add` lines of `ipset restore`) their initial content:
        a set made for an earlier case is emptied, or remade if its type changed. The filter table
        must not use them.
        """
        commands = []
        for line in lines:
            words = line.split()
            if words[0] == "create":
                name, kind = words[1], words[2]
                if self.sets.get(name) == kind:
                    commands.append(f"flush {name}")
                    continue
                if name in self.sets:
                    run("ipset", "destroy", name)
                self.sets[name] = kind
            commands.append(line)
        if commands:
            run("ipset", "restore", text="\n".join(commands) + "\n")

    def saved_sets(self) -> str | None:
        return run("ipset", "save") if self.sets else None

    def load(self, text: str) -> None:
        run(f"{self.backend}-restore", text=text)

    def counters(self) -> dict[str, int]:
        found = {}
        for line in run(f"{self.backend}-save", "-c").splitlines():
            if m := _COUNTER_RE.match(line):
                found[m[3]] = int(m[1])
        return found

    def send(self, packet: dict) -> None:
        data = bytes.fromhex(packet["data"])
        if packet["from"] == "self":
            # The sender gets this error when the table drops the packet; the counters tell the rest
            with contextlib.suppress(PermissionError):
                self.raw.sendto(data, (socket.inet_ntoa(data[16:20]), 0))
        else:
            self.cables[packet["from"]].send(data)

    def observe(self, packet: dict, arrival: str) -> dict[str, int] | None:
        """How much each counter grows, or `None` if the packet does not arrive at the filter table."""
        before = self.counters()
        self.send(packet)
        deadline = time.monotonic() + TIMEOUT_S
        while self.counters()[arrival] == before[arrival]:
            if time.monotonic() > deadline:
                return None
        # The dump that saw the arrival may be older than the end of the evaluation
        after = self.counters()
        return {name: after[name] - before[name] for name in after if after[name] != before.get(name)}


def main() -> None:
    job = json.load(sys.stdin)
    set_up_network(job)
    firewall = Firewall(job)
    answers = []
    for case in job["cases"]:
        firewall.load("*filter\n:INPUT ACCEPT\n:FORWARD ACCEPT\n:OUTPUT ACCEPT\nCOMMIT\n")
        try:
            firewall.make_sets(case["sets"])
        except RuntimeError as exc:
            answers.append({"error": str(exc)})
            continue
        for packet in case["before"]:
            firewall.observe(packet, packet["arrival"])
        try:
            firewall.load(case["rules"])
        except RuntimeError as exc:
            answers.append({"error": str(exc)})
            continue
        packets, sets = [], []
        for packet in case["packets"]:
            packets.append(firewall.observe(packet, f"{case['hook']}.arrived"))
            sets.append(firewall.saved_sets() if case["sets"] else None)
        answers.append({"packets": packets, "sets": sets})
    json.dump(answers, sys.stdout)


if __name__ == "__main__":
    main()
