#!/usr/bin/env python3
"""verify_blake3_r3_refc2_witnesses.py — Zero-dependency verifier for BLAKE3-r3 REF_c2 witnesses.

Checks every witness in datasets/blake3_r3_refc2_2mib_witnesses.json for:
  1. Real fixed-IV Block-0 compression (flags=1, t=0, block_len=64) -> cv1_exp
  2. cv1_exp[5] == 0x99a9704a and cv1[5] == 0x99a9704a (REF_c2 Twin 1 target)
  3. Exact k=229/229 pinned-bit equality between cv1 and cv1_exp under PIN_MASK
  4. m1a != m1b and exact REF_c2 Twin-1 modular difference DEFAULT_DM (mod 2^32)
  5. Exact 512/512-bit full-state collision on Block 1 (flags=10, t=0, block_len=64)
  6. REF_c2 algebraic pp_compat checks for both Twin 0 and Twin 1
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

M32 = 0xFFFFFFFF
B3_IV = (
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
)
B3_PERM = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
G_COL = ((0, 4, 8, 12, 0, 1), (1, 5, 9, 13, 2, 3), (2, 6, 10, 14, 4, 5), (3, 7, 11, 15, 6, 7))
G_DIAG = ((0, 5, 10, 15, 8, 9), (1, 6, 11, 12, 10, 11), (2, 7, 8, 13, 12, 13), (3, 4, 9, 14, 14, 15))

# REF_c2 Twin 1 (used by v10_5 and v10_6)
KA = 0x1DD0
KB = 0x2210
RX = 0x2230
CV5_STAR = 0x99A9704A
PIN_MASK = (
    0xFFF00000, 0xFFFFFFFF, 0xFFFF01FF, 0xFFFFFFFF,
    0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF,
)
DEFAULT_DM = {
    2: ((KA << 16) + KA) & M32,   # 0x1dd01dd0
    3: (KB << 16) & M32,          # 0x22100000
    11: (-(KA << 16)) & M32,      # 0xe2300000
    13: (-KA) & M32,              # 0xffffe230
}

TWINS = (
    (0x1EFD, 0x2101, 0x2103, 0x636336B2),
    (0x1DD0, 0x2210, 0x2230, 0x99A9704A),
)


def _ror32(x: int, n: int) -> int:
    return ((x >> n) | (x << (32 - n))) & M32


def blake3_r3_compress_full(
    cv: tuple[int, ...] | list[int],
    words: tuple[int, ...] | list[int],
    flags: int,
    t_lo: int = 0,
    t_hi: int = 0,
    block_len: int = 64,
    rounds: int = 3,
) -> tuple[int, ...]:
    v = list(cv) + list(B3_IV[:4]) + [t_lo & M32, t_hi & M32, block_len & M32, flags & M32]
    m = [w & M32 for w in words]
    for _ in range(rounds):
        for a, b, c, d, i, j in G_COL + G_DIAG:
            v[a] = (v[a] + v[b] + m[i]) & M32
            v[d] = _ror32(v[d] ^ v[a], 16)
            v[c] = (v[c] + v[d]) & M32
            v[b] = _ror32(v[b] ^ v[c], 12)
            v[a] = (v[a] + v[b] + m[j]) & M32
            v[d] = _ror32(v[d] ^ v[a], 8)
            v[c] = (v[c] + v[d]) & M32
            v[b] = _ror32(v[b] ^ v[c], 7)
        m = [m[k] for k in B3_PERM]
    return tuple((v[i] ^ v[i + 8]) & M32 for i in range(8)) + tuple(
        (v[i + 8] ^ cv[i]) & M32 for i in range(8)
    )


def pp_compat(d: int, x: int) -> bool:
    c = (d ^ x) & M32
    bad = ((~(c ^ d)) & ((c >> 1) ^ c)) & 0x7FFFFFFF
    return ((c & 1) == 0) and (bad == 0)


def check_twin_algebra() -> None:
    for twin_idx, (ka, kb, rx, _cv5) in enumerate(TWINS):
        ka32, kb32, rx32 = (ka << 16) & M32, (kb << 16) & M32, (rx << 16) & M32
        ok = (
            ka != 0 and kb != 0 and rx != 0
            and ((ka + rx) == 0x4000)
            and pp_compat(kb32, kb32)
            and pp_compat((-kb32) & M32, kb32)
            and pp_compat((-ka) & M32, rx)
            and pp_compat((-kb32) & M32, rx32)
            and pp_compat(ka32, rx32)
        )
        if not ok:
            raise AssertionError(f"REF_c2 Twin {twin_idx} algebraic check failed")
    r0_act = {2, 3, 11, 13}
    r1_act = {i for i, p in enumerate(B3_PERM) if p in r0_act}
    r2_act = {i for i, p in enumerate(B3_PERM) if p in r1_act}
    if r1_act != {0, 2, 7, 9} or r2_act != {0, 4, 5, 12}:
        raise AssertionError(f"Unexpected MSG_PERM trail: R1={r1_act}, R2={r2_act}")


def parse_words(seq: list[str | int], expected_len: int) -> list[int]:
    if len(seq) != expected_len:
        raise AssertionError(f"Expected {expected_len} words, got {len(seq)}")
    return [(int(x, 16) if isinstance(x, str) else int(x)) & M32 for x in seq]


def verify_dataset(path: Path) -> int:
    check_twin_algebra()
    data = json.loads(path.read_text(encoding="utf-8"))
    wits = data.get("witnesses", [])
    if not wits:
        raise AssertionError(f"No witnesses found in {path}")
    k_expected = sum(w.bit_count() for w in PIN_MASK)
    if k_expected != 229:
        raise AssertionError(f"Expected PIN_MASK weight 229, got {k_expected}")

    seen_b0: set[tuple[int, ...]] = set()
    seen_m1a: set[tuple[int, ...]] = set()
    for w in wits:
        idx = w["idx"]
        k_val = w["k"]
        if k_val != 229:
            raise AssertionError(f"idx={idx}: expected k=229, got {k_val}")
        b0 = parse_words(w["b0"], 16)
        cv1 = parse_words(w["cv1"], 8)
        m1a = parse_words(w["m1a"], 16)
        m1b = parse_words(w["m1b"], 16)

        if tuple(b0) in seen_b0 or tuple(m1a) in seen_m1a:
            raise AssertionError(f"idx={idx}: duplicate witness entry")
        seen_b0.add(tuple(b0))
        seen_m1a.add(tuple(m1a))

        # 1. Real fixed-IV Block 0 (flags=1) -> cv1_exp
        cv1_exp = blake3_r3_compress_full(B3_IV, b0, flags=1)[:8]
        if cv1_exp[5] != CV5_STAR:
            raise AssertionError(
                f"idx={idx}: cv1_exp[5]=0x{cv1_exp[5]:08x} != 0x{CV5_STAR:08x}"
            )
        if cv1[5] != CV5_STAR:
            raise AssertionError(
                f"idx={idx}: cv1[5]=0x{cv1[5]:08x} != 0x{CV5_STAR:08x}"
            )

        # 2. Exact 229/229 pinned bits match
        pin_ok = sum(
            ((~(cv1[i] ^ cv1_exp[i])) & PIN_MASK[i]).bit_count() for i in range(8)
        )
        if pin_ok != 229:
            raise AssertionError(f"idx={idx}: pinned bits matched {pin_ok}/229")

        # 3. Distinct messages and exact REF_c2 Twin-1 DEFAULT_DM
        if m1a == m1b:
            raise AssertionError(f"idx={idx}: m1a == m1b")
        for i in range(16):
            dm_got = (m1b[i] - m1a[i]) & M32
            dm_exp = DEFAULT_DM.get(i, 0)
            if dm_got != dm_exp:
                raise AssertionError(
                    f"idx={idx}: dm[{i}]=0x{dm_got:08x} != 0x{dm_exp:08x}"
                )

        # 4. Exact 512/512-bit full-state collision on Block 1 (flags=10)
        h1 = blake3_r3_compress_full(cv1, m1a, flags=10)
        h2 = blake3_r3_compress_full(cv1, m1b, flags=10)
        if h1 != h2:
            raise AssertionError(f"idx={idx}: Block-1 512-bit output mismatch")

        u_match = (256 - 229) - sum(
            ((cv1[i] ^ cv1_exp[i]) & (~PIN_MASK[i] & M32)).bit_count() for i in range(8)
        )
        print(
            f"  [PASS] idx={idx:2d}: b0->cv1[5]=0x{cv1[5]:08x}, "
            f"pins=229/229, u_match={u_match:2d}/27, eq512=True, DM=exact"
        )
    return len(wits)


def main() -> int:
    default_ds = (
        Path(__file__).resolve().parent.parent
        / "datasets"
        / "blake3_r3_refc2_2mib_witnesses.json"
    )
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--dataset",
        type=Path,
        default=default_ds,
        help="Path to sanitized REF_c2 witness JSON",
    )
    ap.add_argument(
        "--self-test",
        action="store_true",
        help="Verify REF_c2 algebraic identities and default witness dataset",
    )
    args = ap.parse_args()
    if args.self_test:
        # Also sanity-check that flipping a single bit breaks verification.
        check_twin_algebra()
        data = json.loads(args.dataset.read_text(encoding="utf-8"))
        w0 = data["witnesses"][0]
        b0 = parse_words(w0["b0"], 16)
        cv1 = parse_words(w0["cv1"], 8)
        m1a = parse_words(w0["m1a"], 16)
        m1b = parse_words(w0["m1b"], 16)
        assert blake3_r3_compress_full(cv1, m1a, flags=10) == blake3_r3_compress_full(cv1, m1b, flags=10)
        m1b_bad = list(m1b)
        m1b_bad[0] ^= 1
        assert blake3_r3_compress_full(cv1, m1a, flags=10) != blake3_r3_compress_full(cv1, m1b_bad, flags=10)
        assert blake3_r3_compress_full(B3_IV, b0, flags=1)[5] == CV5_STAR
    n = verify_dataset(args.dataset)
    print(f"PASS: verified {n}/{n} BLAKE3-r3 REF_c2 witnesses (512/512-bit exact, k=229/229).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
