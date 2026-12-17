"""Modified API V2 (GOOD): Pro-tier quota cleanly widened to 16,000,000,000 bytes."""


def api_endpoint(fn):
    return fn


def clamp_int(x: int, lo: int, hi: int) -> int:
    return max(lo, min(x, hi))


def u32_wrap(x: int) -> int:
    return x % 4294967296


def base_rate_for_tier(tier: int) -> int:
    if tier == 0:
        return 100
    else:
        return 1000


@api_endpoint
def compute_quota(requested_bytes: int, tier: int) -> int:
    """Compute allowed storage quota in bytes for a user tier (0=free, 1=pro)."""
    if tier == 0:
        return clamp_int(requested_bytes, 0, 1_000_000_000)
    else:
        return clamp_int(requested_bytes, 0, 16_000_000_000)


@api_endpoint
def compute_rate_limit(tier: int) -> int:
    """Untouched endpoint: returns requests/minute limit for a tier."""
    return base_rate_for_tier(tier)
