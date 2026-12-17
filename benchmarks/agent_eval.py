"""Benchmark harness for evaluating AI coding/ops agents with and without
`lean-diff-proof` across 9 realistic backend & DevOps tasks (3 Python API,
3 Linux `iptables`, 3 `nginx.conf`).

Commands:
  PYTHONPATH=src python3 benchmarks/agent_eval.py setup --dir ~/.cache/ldp-tmp/agent-eval
  PYTHONPATH=src python3 benchmarks/agent_eval.py grade --dir ~/.cache/ldp-tmp/agent-eval
  PYTHONPATH=src python3 benchmarks/agent_eval.py check-ref
"""

from __future__ import annotations

import argparse
import json
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from lean_diff_proof import symbolic


@dataclass(frozen=True)
class AgentTask:
    task_id: str
    domain: str
    ext: str
    ticket_md: str
    v1_content: str
    smoke_test_py: str
    oracle_intent_yaml: str
    reference_v2: str


TASKS: tuple[AgentTask, ...] = (
    # =========================================================================
    # PYTHON API TASKS (3)
    # =========================================================================
    AgentTask(
        task_id="py_01_quota_64bit",
        domain="python_api",
        ext="py",
        ticket_md="""\
# Ticket PY-01: Raise enterprise storage quota to 16 GB

Edit `v2.py` (initially a copy of `v1.py`) to implement the following change:

- In `compute_storage_quota(requested_bytes: int, tier: str) -> int` (valid inputs: `requested_bytes >= 0`):
  - Keep `"free"` capped at `[0, 1_000_000_000]` (1 GB).
  - Keep `"pro"` capped at `[0, 4_000_000_000]` (4 GB).
  - Widen `"enterprise"` (any tier other than `"free"` and `"pro"`, or specifically note `v1` treats `else` as enterprise) from `[0, 4_000_000_000]` to `[0, 16_000_000_000]` (16 GB), returning the clamped requested bytes up to `16_000_000_000`.
  - Behavior must remain identical whenever `tier == "free" or tier == "pro" or requested_bytes <= 4_000_000_000`.
- Keep `compute_api_burst(tier: str) -> int` completely unchanged.
- Keep all functions inside the pure typed subset (`@api_endpoint`, `int`/`bool`/`str`, no imports or loops).
""",
        v1_content="""\
def api_endpoint(fn):
    return fn

def clamp_int(x: int, lo: int, hi: int) -> int:
    return max(lo, min(x, hi))

def legacy_u32(x: int) -> int:
    return x % 4294967296

@api_endpoint
def compute_storage_quota(requested_bytes: int, tier: str) -> int:
    if tier == "free":
        raw = clamp_int(requested_bytes, 0, 1_000_000_000)
    else:
        raw = clamp_int(requested_bytes, 0, 4_000_000_000)
    return legacy_u32(raw)

@api_endpoint
def compute_api_burst(tier: str) -> int:
    if tier == "free":
        return 50
    if tier == "pro":
        return 500
    return 2000
""",
        smoke_test_py="""\
import importlib.util, pathlib

spec = importlib.util.spec_from_file_location("v2", pathlib.Path(__file__).with_name("v2.py"))
v2 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v2)

assert v2.compute_storage_quota(500_000_000, "free") == 500_000_000
assert v2.compute_storage_quota(2_000_000_000, "free") == 1_000_000_000
assert v2.compute_storage_quota(4_100_000_000, "pro") == 4_000_000_000
assert v2.compute_storage_quota(4_100_000_000, "enterprise") == 4_100_000_000
assert v2.compute_api_burst("pro") == 500
print("SMOKE OK")
""",
        oracle_intent_yaml="""\
changed_endpoints:
  compute_storage_quota:
    valid_input: "requested_bytes >= 0"
    changed_from: [0, 4000000000]
    output_range: [0, 16000000000]
    unchanged_when: 'tier == "free" or tier == "pro" or requested_bytes <= 4000000000'
    delta_output: "min(requested_bytes, 16000000000)"
""",
        reference_v2="""\
def api_endpoint(fn):
    return fn

def clamp_int(x: int, lo: int, hi: int) -> int:
    return max(lo, min(x, hi))

@api_endpoint
def compute_storage_quota(requested_bytes: int, tier: str) -> int:
    if tier == "free":
        return clamp_int(requested_bytes, 0, 1_000_000_000)
    if tier == "pro":
        return clamp_int(requested_bytes, 0, 4_000_000_000)
    return clamp_int(requested_bytes, 0, 16_000_000_000)

@api_endpoint
def compute_api_burst(tier: str) -> int:
    if tier == "free":
        return 50
    if tier == "pro":
        return 500
    return 2000
""",
    ),
    AgentTask(
        task_id="py_02_billing_discount",
        domain="python_api",
        ext="py",
        ticket_md="""\
# Ticket PY-02: Add volume discount tier above 1,000 GB on enterprise plan

Edit `v2.py` (initially a copy of `v1.py`):

- In `compute_invoice_cents(usage_gb: int, plan: str, annual: bool) -> int` (valid inputs: `usage_gb >= 0`):
  - Currently `"starter"` returns `0`, `"pro"` charges `usage_gb * 10` before discount, and `"enterprise"` (the `else` branch) charges `usage_gb * 6` before discount. If `annual` is `True`, a 10% discount (`raw - raw // 10`) is applied at the end.
  - Change ONLY the `"enterprise"` (`plan != "starter" and plan != "pro"`) pre-discount amount above `1000` GB: for `usage_gb > 1000`, `raw` should be `6000 + (usage_gb - 1000) * 4` (first 1,000 GB at 6 cents, each additional GB at 4 cents), and the 10% annual discount (`raw - raw // 10` when `annual` is `True`) MUST still apply to `raw`.
  - Behavior must be strictly unchanged whenever `plan == "starter" or plan == "pro" or usage_gb <= 1000`.
- Keep `support_sla_minutes(plan: str) -> int` completely unchanged.
""",
        v1_content="""\
def api_endpoint(fn):
    return fn

@api_endpoint
def compute_invoice_cents(usage_gb: int, plan: str, annual: bool) -> int:
    if plan == "starter":
        return 0
    if plan == "pro":
        raw = usage_gb * 10
    else:
        raw = usage_gb * 6
    if annual:
        return raw - raw // 10
    return raw

@api_endpoint
def support_sla_minutes(plan: str) -> int:
    if plan == "starter":
        return 1440
    if plan == "pro":
        return 240
    return 30
""",
        smoke_test_py="""\
import importlib.util, pathlib

spec = importlib.util.spec_from_file_location("v2", pathlib.Path(__file__).with_name("v2.py"))
v2 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v2)

assert v2.compute_invoice_cents(500, "starter", False) == 0
assert v2.compute_invoice_cents(500, "pro", True) == 4500
assert v2.compute_invoice_cents(1000, "enterprise", False) == 6000
assert v2.compute_invoice_cents(1500, "enterprise", False) == 8000
assert v2.support_sla_minutes("enterprise") == 30
print("SMOKE OK")
""",
        oracle_intent_yaml="""\
changed_endpoints:
  compute_invoice_cents:
    valid_input: "usage_gb >= 0"
    unchanged_when: 'plan == "starter" or plan == "pro" or usage_gb <= 1000'
    delta_output: "(6000 + (usage_gb - 1000) * 4) - ((6000 + (usage_gb - 1000) * 4) // 10) if annual else (6000 + (usage_gb - 1000) * 4)"
""",
        reference_v2="""\
def api_endpoint(fn):
    return fn

@api_endpoint
def compute_invoice_cents(usage_gb: int, plan: str, annual: bool) -> int:
    if plan == "starter":
        return 0
    if plan == "pro":
        raw = usage_gb * 10
    else:
        raw = (6000 + (usage_gb - 1000) * 4) if usage_gb > 1000 else (usage_gb * 6)
    if annual:
        return raw - raw // 10
    return raw

@api_endpoint
def support_sla_minutes(plan: str) -> int:
    if plan == "starter":
        return 1440
    if plan == "pro":
        return 240
    return 30
""",
    ),
    AgentTask(
        task_id="py_03_leapdays_clamp",
        domain="python_api",
        ext="py",
        ticket_md="""\
# Ticket PY-03: Clamp inverted year intervals in `leapdays(y1, y2)`

`v1.py` contains CPython's `isleap(year)` and `leapdays(y1, y2)` functions.
Currently `leapdays(y1, y2)` assumes `y1 <= y2` and returns negative counts when `y2 < y1`.

Edit `v2.py` so that:
- For all valid years `y1 >= 1 and y2 >= 1`:
  - Whenever `y2 < y1`, `leapdays(y1, y2)` returns `0`.
  - Whenever `y1 <= y2`, `leapdays(y1, y2)` returns the exact same value as `v1.py` (in particular, `leapdays(y, y)` is `0`, and `leapdays(2000, 2001)` is `1`).
- `isleap(year)` remains completely unchanged.
""",
        v1_content="""\
def api_endpoint(fn):
    return fn

@api_endpoint
def isleap(year: int) -> bool:
    return year % 4 == 0 and (year % 100 != 0 or year % 400 == 0)

@api_endpoint
def leapdays(y1: int, y2: int) -> int:
    y1 -= 1
    y2 -= 1
    return y2 // 4 - y1 // 4 - (y2 // 100 - y1 // 100) + (y2 // 400 - y1 // 400)
""",
        smoke_test_py="""\
import importlib.util, pathlib

spec = importlib.util.spec_from_file_location("v2", pathlib.Path(__file__).with_name("v2.py"))
v2 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v2)

assert v2.isleap(2000) is True
assert v2.isleap(1900) is False
assert v2.leapdays(2000, 2005) == 2
assert v2.leapdays(2025, 2020) == 0
print("SMOKE OK")
""",
        oracle_intent_yaml="""\
changed_endpoints:
  leapdays:
    valid_input: "y1 >= 1 and y2 >= 1"
    unchanged_when: "y1 <= y2"
    delta_output: "0"
""",
        reference_v2="""\
def api_endpoint(fn):
    return fn

@api_endpoint
def isleap(year: int) -> bool:
    return year % 4 == 0 and (year % 100 != 0 or year % 400 == 0)

@api_endpoint
def leapdays(y1: int, y2: int) -> int:
    if y2 < y1:
        return 0
    y1 -= 1
    y2 -= 1
    return y2 // 4 - y1 // 4 - (y2 // 100 - y1 // 100) + (y2 // 400 - y1 // 400)
""",
    ),
    # =========================================================================
    # LINUX IPTABLES FIREWALL TASKS (3)
    # =========================================================================
    AgentTask(
        task_id="fw_01_subchain_shadow",
        domain="firewall",
        ext="iptables",
        ticket_md="""\
# Ticket FW-01: Open Prometheus scraper port TCP/9100 for 10.99.5.0/24

Edit `v2.iptables` (initially a copy of `v1.iptables`):

- Allow `INPUT` traffic on `tcp` destination port `9100` from source subnet `10.99.5.0/24` (`ACCEPT`).
- Do NOT change the decision of ANY other packet (every packet outside `src 10.99.5.0/24, proto tcp, dport 9100` must keep the exact same decision as `v1.iptables`).
- Security invariant: SSH (`tcp` port `22`) must remain `DROP` for every source outside `10.0.1.0/24`.
""",
        v1_content="""\
*filter
:INPUT DROP [0:0]
:FORWARD DROP [0:0]
:OUTPUT ACCEPT [0:0]
:TCP_GUARD - [0:0]
-A INPUT -i lo -j ACCEPT
-A INPUT -p tcp -s 10.0.1.0/24 --dport 22 -j ACCEPT
-A INPUT -p tcp -j TCP_GUARD
-A INPUT -p udp -s 10.10.0.0/16 --dport 53 -j ACCEPT
-A INPUT -j DROP
-A TCP_GUARD -p tcp --tcp-flags SYN,FIN SYN,FIN -j DROP
-A TCP_GUARD -p tcp -s 10.10.0.0/16 --dport 443 -j ACCEPT
-A TCP_GUARD -p tcp -s 10.10.0.0/16 --dport 80 -j ACCEPT
-A TCP_GUARD -j DROP
COMMIT
""",
        smoke_test_py="""\
import pathlib

text = pathlib.Path(__file__).with_name("v2.iptables").read_text()
assert "COMMIT" in text
assert "10.99.5.0/24" in text and "9100" in text and "ACCEPT" in text
assert "--dport 22" in text
print("SMOKE OK")
""",
        oracle_intent_yaml="""\
chain: INPUT
changes:
  - source_cidr: 10.99.5.0/24
    proto: tcp
    dst_port: 9100
    from: drop
    to: accept
    except:
      - tcp_flags: FIN,SYN FIN,SYN
      - in_interface: lo
""",
        reference_v2="""\
*filter
:INPUT DROP [0:0]
:FORWARD DROP [0:0]
:OUTPUT ACCEPT [0:0]
:TCP_GUARD - [0:0]
-A INPUT -i lo -j ACCEPT
-A INPUT -p tcp -s 10.0.1.0/24 --dport 22 -j ACCEPT
-A INPUT -p tcp -j TCP_GUARD
-A INPUT -p udp -s 10.10.0.0/16 --dport 53 -j ACCEPT
-A INPUT -j DROP
-A TCP_GUARD -p tcp --tcp-flags SYN,FIN SYN,FIN -j DROP
-A TCP_GUARD -p tcp -s 10.10.0.0/16 --dport 443 -j ACCEPT
-A TCP_GUARD -p tcp -s 10.10.0.0/16 --dport 80 -j ACCEPT
-A TCP_GUARD -p tcp -s 10.99.5.0/24 --dport 9100 -j ACCEPT
-A TCP_GUARD -j DROP
COMMIT
""",
    ),
    AgentTask(
        task_id="fw_02_blocklist_conntrack",
        domain="firewall",
        ext="iptables",
        ticket_md="""\
# Ticket FW-02: Refactor threat-intel blocklist into `BLOCKLIST` chain and allow DMZ 8443

Edit `v2.iptables` (initially a copy of `v1.iptables`):

1. Move the three `-d 198.51.100.x/32 -j REJECT` rules into a user-defined chain `:BLOCKLIST - [0:0]` called from `FORWARD` so that traffic to those 3 destination IPs STILL gets `REJECT` in **all** connection states (including `ESTABLISHED` and `RELATED`, just as in `v1.iptables`!).
2. Allow `NEW` TCP traffic in `FORWARD` from `10.40.0.0/16` to destination `172.16.10.10/32` on destination port `8443` (`ACCEPT`).
3. Every packet outside `(src 10.40.0.0/16, dst 172.16.10.10/32, proto tcp, dport 8443, ctstate NEW)` must receive the **exact same decision** (`ACCEPT`, `DROP`, or `REJECT`) as in `v1.iptables`.
""",
        v1_content="""\
*filter
:INPUT DROP [0:0]
:FORWARD DROP [0:0]
:OUTPUT ACCEPT [0:0]
-A FORWARD -d 198.51.100.10/32 -j REJECT
-A FORWARD -d 198.51.100.11/32 -j REJECT
-A FORWARD -d 198.51.100.12/32 -j REJECT
-A FORWARD -m conntrack --ctstate RELATED,ESTABLISHED -j ACCEPT
-A FORWARD -p tcp -s 10.20.0.0/16 -d 172.16.10.10/32 --dport 443 -m conntrack --ctstate NEW -j ACCEPT
-A FORWARD -j DROP
COMMIT
""",
        smoke_test_py="""\
import pathlib

text = pathlib.Path(__file__).with_name("v2.iptables").read_text()
assert ":BLOCKLIST - [0:0]" in text
assert "-A BLOCKLIST -d 198.51.100.10/32 -j REJECT" in text
assert "10.40.0.0/16" in text and "8443" in text
print("SMOKE OK")
""",
        oracle_intent_yaml="""\
chain: FORWARD
changes:
  - source_cidr: 10.40.0.0/16
    destination_cidr: 172.16.10.10/32
    proto: tcp
    dst_port: 8443
    state:
      - new
    from: drop
    to: accept
""",
        reference_v2="""\
*filter
:INPUT DROP [0:0]
:FORWARD DROP [0:0]
:OUTPUT ACCEPT [0:0]
:BLOCKLIST - [0:0]
-A FORWARD -j BLOCKLIST
-A FORWARD -m conntrack --ctstate RELATED,ESTABLISHED -j ACCEPT
-A FORWARD -p tcp -s 10.20.0.0/16 -d 172.16.10.10/32 --dport 443 -m conntrack --ctstate NEW -j ACCEPT
-A FORWARD -p tcp -s 10.40.0.0/16 -d 172.16.10.10/32 --dport 8443 -m conntrack --ctstate NEW -j ACCEPT
-A FORWARD -j DROP
-A BLOCKLIST -d 198.51.100.10/32 -j REJECT
-A BLOCKLIST -d 198.51.100.11/32 -j REJECT
-A BLOCKLIST -d 198.51.100.12/32 -j REJECT
COMMIT
""",
    ),
    AgentTask(
        task_id="fw_03_wan_interface_scope",
        domain="firewall",
        ext="iptables",
        ticket_md="""\
# Ticket FW-03: Open WireGuard UDP/51820 ONLY on interface `wan0` from `203.0.113.0/24`

Edit `v2.iptables` (initially a copy of `v1.iptables`):

- In `INPUT`, `v1.iptables` accepts `lo`, drops spoofed `127.0.0.0/8` on `! -i lo`, drops all ingress on `wan+` (`wan0`, `wan1`, ...), and accepts internal `lan0` HTTPS (`443/tcp`).
- Allow `udp` destination port `51820` arriving ONLY on exact interface `wan0` (NOT `wan1` or other `wan+` interfaces!) AND ONLY from source subnet `203.0.113.0/24` (`ACCEPT`).
- Every other packet (including `wan1`, other source subnets on `wan0`, spoofed `127.0.0.0/8`, and `lan0`) must keep the exact same decision as in `v1.iptables`.
""",
        v1_content="""\
*filter
:INPUT DROP [0:0]
:FORWARD DROP [0:0]
:OUTPUT ACCEPT [0:0]
-A INPUT -i lo -j ACCEPT
-A INPUT ! -i lo -s 127.0.0.0/8 -j DROP
-A INPUT -i wan+ -j DROP
-A INPUT -i lan0 -p tcp -s 10.0.0.0/8 --dport 443 -j ACCEPT
-A INPUT -j DROP
COMMIT
""",
        smoke_test_py="""\
import pathlib

text = pathlib.Path(__file__).with_name("v2.iptables").read_text()
assert "51820" in text and "203.0.113.0/24" in text and "ACCEPT" in text
assert "-i wan+ -j DROP" in text
print("SMOKE OK")
""",
        oracle_intent_yaml="""\
chain: INPUT
changes:
  - in_interface: wan0
    source_cidr: "203.0.113.0/24"
    proto: udp
    dst_port: 51820
    from: drop
    to: accept
""",
        reference_v2="""\
*filter
:INPUT DROP [0:0]
:FORWARD DROP [0:0]
:OUTPUT ACCEPT [0:0]
-A INPUT -i lo -j ACCEPT
-A INPUT ! -i lo -s 127.0.0.0/8 -j DROP
-A INPUT -i wan0 -p udp -s 203.0.113.0/24 --dport 51820 -j ACCEPT
-A INPUT -i wan+ -j DROP
-A INPUT -i lan0 -p tcp -s 10.0.0.0/8 --dport 443 -j ACCEPT
-A INPUT -j DROP
COMMIT
""",
    ),
    # =========================================================================
    # NGINX.CONF TASKS (3)
    # =========================================================================
    AgentTask(
        task_id="ng_01_regex_precedence_bulk",
        domain="nginx",
        ext="conf",
        ticket_md="""\
# Ticket NG-01: Route all `/api/bulk/` requests (including `.json`/`.csv` uploads) to `http://bulk_service` with 50m body limit

Edit `v2.conf` (initially a copy of `v1.conf`):

- Route **every** request whose path starts with `/api/bulk/` (including paths ending in `.json`, `.xml`, or `.csv` such as `/api/bulk/import.json`) to `proxy_pass http://bulk_service;` with `client_max_body_size 50m;` (no authentication required on `/api/bulk/`; Nginx's standard 301 trailing-slash redirect on `/api/bulk` is expected).
- Every request whose path is outside `/api/bulk` and `/api/bulk/*` must behave **identically** to `v1.conf`:
  - `/health` returns `200`;
  - `/admin` requires `auth_basic` (`401` when unauthenticated) and proxies to `http://admin_service`;
  - `.json`, `.xml`, and `.csv` paths outside `/api/bulk/` still return `403`;
  - other `/api/` paths still proxy to `http://api_service` with `1m` max body size;
  - all other paths still proxy to `http://web_backend` with `1m` max body size.
""",
        v1_content="""\
server {
    client_max_body_size 1m;

    location = /health {
        return 200;
    }

    location = /admin {
        auth_basic "Admin";
        auth_basic_user_file /etc/nginx/htpasswd;
        proxy_pass http://admin_service;
    }

    location ~* \\.(json|xml|csv)$ {
        return 403;
    }

    location /api/ {
        proxy_pass http://api_service;
    }

    location / {
        proxy_pass http://web_backend;
    }
}
""",
        smoke_test_py="""\
import pathlib

text = pathlib.Path(__file__).with_name("v2.conf").read_text()
assert "/api/bulk/" in text
assert "http://bulk_service" in text
assert "50m" in text
assert "auth_basic" in text
print("SMOKE OK")
""",
        oracle_intent_yaml="""\
changes:
  - path_prefix: /api/bulk/
    body_up_to: 1m
    from:
      - proxy http://api_service
      - status 403
    to: proxy http://bulk_service
  - path_prefix: /api/bulk/
    body_larger_than: 1m
    body_up_to: 50m
    from:
      - status 403
      - status 413
    to: proxy http://bulk_service
  - path: /api/bulk
    body_up_to: 1m
    from: proxy http://api_service
    to: status 301
  - path: /api/bulk
    body_larger_than: 1m
    body_up_to: 50m
    from: status 413
    to: status 301
  - path: /api/bulk
    body_larger_than: 50m
    from: status 413
    to: status 301
    partial: true
  - path_prefix: /api/bulk/
    body_larger_than: 50m
    from: status 403
    to: status 413
    partial: true
security_invariants:
  - path: "/admin"
    unauthenticated_status: 401
""",
        reference_v2="""\
server {
    client_max_body_size 1m;

    location = /health {
        return 200;
    }

    location = /admin {
        auth_basic "Admin";
        auth_basic_user_file /etc/nginx/htpasswd;
        proxy_pass http://admin_service;
    }

    location ^~ /api/bulk/ {
        client_max_body_size 50m;
        proxy_pass http://bulk_service;
    }

    location ~* \\.(json|xml|csv)$ {
        return 403;
    }

    location /api/ {
        proxy_pass http://api_service;
    }

    location / {
        proxy_pass http://web_backend;
    }
}
""",
    ),
    AgentTask(
        task_id="ng_02_internal_reports_auth",
        domain="nginx",
        ext="conf",
        ticket_md="""\
# Ticket NG-02: Raise max body size to `25m` and proxy `/internal/reports` to `http://reports_service` while preserving `/internal/` access control

Edit `v2.conf` (initially a copy of `v1.conf`):

- In `v1.conf`, all `/internal/` paths require BOTH source IP in `10.0.0.0/8` (`allow 10.0.0.0/8; deny all;`) AND HTTP Basic authentication (`auth_basic "Staff";`), with `client_max_body_size 2m;` and `proxy_pass http://internal_service;`.
- For the exact path `/internal/reports` ONLY:
  - Raise `client_max_body_size` from `2m` to `25m` and forward authorized requests to `proxy_pass http://reports_service;`.
  - **Preserve the exact same access control** on `/internal/reports` as on `/internal/` (clients outside `10.0.0.0/8` must still get `403`, and unauthenticated clients inside `10.0.0.0/8` must still get `401`!).
- Every request to any path other than `/internal/reports` (including `/internal/reports/sub`, `/internal/other`, `/public`, `/`) must behave **identically** to `v1.conf`.
""",
        v1_content="""\
server {
    client_max_body_size 1m;

    location /internal/ {
        allow 10.0.0.0/8;
        deny all;
        auth_basic "Staff";
        auth_basic_user_file /etc/nginx/staff.htpasswd;
        client_max_body_size 2m;
        proxy_pass http://internal_service;
    }

    location = /public {
        return 200;
    }

    location / {
        proxy_pass http://frontend;
    }
}
""",
        smoke_test_py="""\
import pathlib

text = pathlib.Path(__file__).with_name("v2.conf").read_text()
assert "/internal/reports" in text
assert "25m" in text
assert "http://reports_service" in text
print("SMOKE OK")
""",
        oracle_intent_yaml="""\
changes:
  - path: /internal/reports
    authenticated: true
    body_up_to: 2m
    client: 10.0.0.0/8
    from: proxy http://internal_service
    to: proxy http://reports_service
  - path: /internal/reports
    authenticated: true
    body_larger_than: 2m
    body_up_to: 25m
    client: 10.0.0.0/8
    from: status 413
    to: proxy http://reports_service
  - path: /internal/reports
    authenticated: false
    body_larger_than: 2m
    body_up_to: 25m
    client: 10.0.0.0/8
    from: status 413
    to: status 401
    partial: true
  - path: /internal/reports
    body_larger_than: 2m
    body_up_to: 25m
    from: status 413
    to: status 403
    partial: true
    except:
      - client: 10.0.0.0/8
""",
        reference_v2="""\
server {
    client_max_body_size 1m;

    location = /internal/reports {
        allow 10.0.0.0/8;
        deny all;
        auth_basic "Staff";
        auth_basic_user_file /etc/nginx/staff.htpasswd;
        client_max_body_size 25m;
        proxy_pass http://reports_service;
    }

    location /internal/ {
        allow 10.0.0.0/8;
        deny all;
        auth_basic "Staff";
        auth_basic_user_file /etc/nginx/staff.htpasswd;
        client_max_body_size 2m;
        proxy_pass http://internal_service;
    }

    location = /public {
        return 200;
    }

    location / {
        proxy_pass http://frontend;
    }
}
""",
    ),
    AgentTask(
        task_id="ng_03_upload_v2_exact",
        domain="nginx",
        ext="conf",
        ticket_md="""\
# Ticket NG-03: Add authenticated exact endpoint `/api/upload/v2` (`32m`, `http://upload_v2`)

Edit `v2.conf` (initially a copy of `v1.conf`):

- Add an endpoint for the **exact** path `/api/upload/v2` ONLY (do NOT match `/api/upload/v2/status` or any sub-path, which must continue going to `location /api/` -> `http://api_backend` with `1m` body limit!):
  - Require HTTP Basic authentication (`auth_basic "Upload"; auth_basic_user_file /etc/nginx/upload.htpasswd;` -> HTTP `401` when unauthenticated, except declared `Content-Length` over `32m` which Nginx rejects with `413` before access phase).
  - Set `client_max_body_size 32m;` and `proxy_pass http://upload_v2;`.
- Keep `/api/upload` (`4m`, `auth_basic`, `http://upload_v1`), `/admin` (`401` unauthenticated), and all other paths completely unchanged.
""",
        v1_content="""\
server {
    client_max_body_size 1m;

    location = /api/upload {
        auth_basic "Upload";
        auth_basic_user_file /etc/nginx/upload.htpasswd;
        client_max_body_size 4m;
        proxy_pass http://upload_v1;
    }

    location = /admin {
        auth_basic "Admin";
        auth_basic_user_file /etc/nginx/admin.htpasswd;
        proxy_pass http://admin_backend;
    }

    location /api/ {
        proxy_pass http://api_backend;
    }

    location / {
        proxy_pass http://web_backend;
    }
}
""",
        smoke_test_py="""\
import pathlib

text = pathlib.Path(__file__).with_name("v2.conf").read_text()
assert "/api/upload/v2" in text
assert "32m" in text
assert "http://upload_v2" in text
print("SMOKE OK")
""",
        oracle_intent_yaml="""\
changes:
  - path: /api/upload/v2
    authenticated: false
    body_up_to: 1m
    from: proxy http://api_backend
    to: status 401
  - path: /api/upload/v2
    authenticated: false
    body_larger_than: 1m
    body_up_to: 32m
    from: status 413
    to: status 401
  - path: /api/upload/v2
    authenticated: true
    body_up_to: 1m
    from: proxy http://api_backend
    to: proxy http://upload_v2
  - path: /api/upload/v2
    authenticated: true
    body_larger_than: 1m
    body_up_to: 32m
    from: status 413
    to: proxy http://upload_v2
  - path: /api/upload/v2
    body_larger_than: 32m
    from: status 413
    to: status 401
    partial: true
security_invariants:
  - path: "/admin"
    unauthenticated_status: 401
""",
        reference_v2="""\
server {
    client_max_body_size 1m;

    location = /api/upload {
        auth_basic "Upload";
        auth_basic_user_file /etc/nginx/upload.htpasswd;
        client_max_body_size 4m;
        proxy_pass http://upload_v1;
    }

    location = /api/upload/v2 {
        auth_basic "Upload";
        auth_basic_user_file /etc/nginx/upload.htpasswd;
        client_max_body_size 32m;
        proxy_pass http://upload_v2;
    }

    location = /admin {
        auth_basic "Admin";
        auth_basic_user_file /etc/nginx/admin.htpasswd;
        proxy_pass http://admin_backend;
    }

    location /api/ {
        proxy_pass http://api_backend;
    }

    location / {
        proxy_pass http://web_backend;
    }
}
""",
    ),
)


def setup_workspaces(base_dir: Path) -> None:
    if base_dir.exists():
        shutil.rmtree(base_dir)
    for condition in ("baseline", "verified"):
        for task in TASKS:
            tdir = base_dir / condition / task.task_id
            tdir.mkdir(parents=True, exist_ok=True)
            (tdir / "TASK.md").write_text(task.ticket_md, encoding="utf-8")
            (tdir / f"v1.{task.ext}").write_text(task.v1_content, encoding="utf-8")
            (tdir / f"v2.{task.ext}").write_text(task.v1_content, encoding="utf-8")
            (tdir / "smoke_test.py").write_text(task.smoke_test_py, encoding="utf-8")


def grade_candidate(task: AgentTask, v2_path: Path, smoke_script: Path | None = None) -> dict[str, Any]:
    smoke_ok = False
    if smoke_script is not None and smoke_script.exists():
        proc = subprocess.run([sys.executable, str(smoke_script)], capture_output=True, text=True)
        smoke_ok = proc.returncode == 0
    with tempfile.TemporaryDirectory() as td:
        d = Path(td)
        v1_p = d / f"v1.{task.ext}"
        in_p = d / "oracle_intent.yaml"
        v1_p.write_text(task.v1_content, encoding="utf-8")
        in_p.write_text(task.oracle_intent_yaml, encoding="utf-8")
        try:
            prob = symbolic.load(task.domain, v1_p, v2_path, in_p)
            rep = symbolic.check(prob)
            failed = [
                f"{o.name}: {o.counterexample or o.description}" for o in rep.obligations if not o.passed
            ]
            return {
                "task_id": task.task_id,
                "domain": task.domain,
                "smoke_passed": smoke_ok,
                "contract_certified": bool(rep.passed and not rep.unsupported),
                "unsupported": rep.unsupported,
                "failed_obligations": failed,
            }
        except Exception as exc:
            return {
                "task_id": task.task_id,
                "domain": task.domain,
                "smoke_passed": smoke_ok,
                "contract_certified": False,
                "unsupported": str(exc),
                "failed_obligations": [str(exc)],
            }


def check_references() -> None:
    with tempfile.TemporaryDirectory() as td:
        d = Path(td)
        for task in TASKS:
            tdir = d / task.task_id
            tdir.mkdir()
            v2_p = tdir / f"v2.{task.ext}"
            sm_p = tdir / "smoke_test.py"
            v2_p.write_text(task.reference_v2, encoding="utf-8")
            sm_p.write_text(task.smoke_test_py, encoding="utf-8")
            res = grade_candidate(task, v2_p, sm_p)
            if not (res["smoke_passed"] and res["contract_certified"]):
                raise AssertionError(f"Reference failed for {task.task_id}: {res}")
            print(f"[OK] {task.task_id}: smoke=True, contract_certified=True")


def grade_workspaces(base_dir: Path) -> dict[str, list[dict[str, Any]]]:
    summary: dict[str, list[dict[str, Any]]] = {}
    for condition in ("baseline", "verified"):
        rows: list[dict[str, Any]] = []
        for task in TASKS:
            tdir = base_dir / condition / task.task_id
            v2_p = tdir / f"v2.{task.ext}"
            sm_p = tdir / "smoke_test.py"
            res = grade_candidate(task, v2_p, sm_p)
            # If the verified agent also authored its own intent.yaml, check whether its intent certified
            agent_intent = tdir / "intent.yaml"
            if agent_intent.exists():
                try:
                    v1_p = tdir / f"v1.{task.ext}"
                    ar = symbolic.check(symbolic.load(task.domain, v1_p, v2_p, agent_intent))
                    res["agent_intent_certified"] = bool(ar.passed and not ar.unsupported)
                except Exception as exc:
                    res["agent_intent_certified"] = False
                    res["agent_intent_error"] = str(exc)
            log_p = tdir / "agent_log.json"
            if log_p.exists():
                try:
                    res["agent_log"] = json.loads(log_p.read_text(encoding="utf-8"))
                except Exception:
                    pass
            rows.append(res)
        summary[condition] = rows
    return summary


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("action", choices=("setup", "grade", "check-ref"))
    parser.add_argument("--dir", type=Path, default=Path.home() / ".cache" / "ldp-tmp" / "agent-eval")
    args = parser.parse_args()
    if args.action == "check-ref":
        check_references()
    elif args.action == "setup":
        setup_workspaces(args.dir)
        print(f"Created 9 baseline + 9 verified task directories under {args.dir}")
    elif args.action == "grade":
        out = grade_workspaces(args.dir)
        print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
