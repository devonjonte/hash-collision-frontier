#!/usr/bin/env python3
"""
tools/mix64_blake3_auditor.py — Exact GF(2) rank & 100%-sound all-planes 7-round
BLAKE3 active-G SAT auditor for byte-aligned reversed-Feistel Mix64.

Mix64 (10 XORs, zero bit-shifts; byte rotations 1, 4, 5, 8 bytes = 8, 32, 40, 64 bits):
    a2 = c2 ^ c0              ^ rotl128(c1, 32) ^ rotl128(c1,  8)
    a3 = c3 ^ rotl128(c0, 64) ^ c1
    a0 = c0 ^ rotl128(a2, 32) ^ rotl128(a3,  8)
    a1 = c1 ^ rotl128(a2,  8) ^ rotl128(a2, 40) ^ rotl128(a3, 32)

All-planes SAT soundness argument:
    Because every rotation is a whole-byte shift, the 8 bit-planes b in {0..7}
    never interact inside Mix64. For any nonzero input difference dx != 0, at
    least one bit-plane b has a nonzero 1-bit slice dx^(b) in GF(2)^active_bytes
    whose exact GF(2) image y^(b) = M * dx^(b) forces 32-bit BLAKE3 word
    w = j // 4 active whenever y_j^(b) = 1. Leaving words with y^(b) = 0 freely
    0 or 1 soundly over-approximates arbitrary activity across the remaining 7
    bit-planes. Pairing these exact linear clauses with the exhaustively checked
    32-bit BLAKE3 G activity clauses (128/128 forbidden half-step transitions
    proved UNSAT) gives a 100%-sound lower bound on 7-round active G calls.

Usage:
    python3 tools/mix64_blake3_auditor.py --self-test
    python3 tools/mix64_blake3_auditor.py --audit-ranks
    python3 tools/mix64_blake3_auditor.py --audit-sat [--drat-dir /tmp/drat]
"""

from __future__ import annotations

import argparse
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import _sat_core as sc
import blake3_arx_sat as b3
import blake3_r4_weakness_auditor as wa

MASK128 = (1 << 128) - 1


def rotl128(v: int, r: int) -> int:
    r &= 127
    return ((v << r) | (v >> (128 - r))) & MASK128


def mix64_forward(blk: bytes) -> bytes:
    """Forward byte-aligned reversed-Feistel Mix64 on a 64-byte block."""
    assert len(blk) == 64
    c0 = int.from_bytes(blk[0:16], "little")
    c1 = int.from_bytes(blk[16:32], "little")
    c2 = int.from_bytes(blk[32:48], "little")
    c3 = int.from_bytes(blk[48:64], "little")
    a2 = c2 ^ c0 ^ rotl128(c1, 32) ^ rotl128(c1, 8)
    a3 = c3 ^ rotl128(c0, 64) ^ c1
    a0 = c0 ^ rotl128(a2, 32) ^ rotl128(a3, 8)
    a1 = c1 ^ rotl128(a2, 8) ^ rotl128(a2, 40) ^ rotl128(a3, 32)
    return (
        a0.to_bytes(16, "little")
        + a1.to_bytes(16, "little")
        + a2.to_bytes(16, "little")
        + a3.to_bytes(16, "little")
    )


def mix64_inverse(blk: bytes) -> bytes:
    """Exact 4-line Feistel inverse of Mix64 on a 64-byte block."""
    assert len(blk) == 64
    a0 = int.from_bytes(blk[0:16], "little")
    a1 = int.from_bytes(blk[16:32], "little")
    a2 = int.from_bytes(blk[32:48], "little")
    a3 = int.from_bytes(blk[48:64], "little")
    c0 = a0 ^ rotl128(a2, 32) ^ rotl128(a3, 8)
    c1 = a1 ^ rotl128(a2, 8) ^ rotl128(a2, 40) ^ rotl128(a3, 32)
    c2 = a2 ^ c0 ^ rotl128(c1, 32) ^ rotl128(c1, 8)
    c3 = a3 ^ rotl128(c0, 64) ^ c1
    return (
        c0.to_bytes(16, "little")
        + c1.to_bytes(16, "little")
        + c2.to_bytes(16, "little")
        + c3.to_bytes(16, "little")
    )


def mix64pp_broken_forward(blk: bytes) -> bytes:
    """Negative control (broken variant Mix64++): has 64-bit exact fixed point (0,0,0,v||v) due to (1+y^8)."""
    assert len(blk) == 64
    c0 = int.from_bytes(blk[0:16], "little")
    c1 = int.from_bytes(blk[16:32], "little")
    c2 = int.from_bytes(blk[32:48], "little")
    c3 = int.from_bytes(blk[48:64], "little")
    a2 = c2 ^ c0 ^ rotl128(c1, 32) ^ rotl128(c1, 8)
    a3 = c3 ^ rotl128(c0, 64) ^ c1
    a0 = c0 ^ rotl128(a2, 32) ^ rotl128(a2, 96) ^ rotl128(a3, 8) ^ rotl128(a3, 72)
    a1 = c1 ^ rotl128(a2, 8) ^ rotl128(a2, 40) ^ rotl128(a2, 72) ^ rotl128(a3, 32) ^ rotl128(a3, 96)
    return (
        a0.to_bytes(16, "little")
        + a1.to_bytes(16, "little")
        + a2.to_bytes(16, "little")
        + a3.to_bytes(16, "little")
    )


def mix64star_forward(blk: bytes) -> bytes:
    """Forward byte-aligned reversed-Feistel Mix64* (16 XORs, unit-det GL(2) Step 2, 0 fixed points)."""
    assert len(blk) == 64
    c0 = int.from_bytes(blk[0:16], "little")
    c1 = int.from_bytes(blk[16:32], "little")
    c2 = int.from_bytes(blk[32:48], "little")
    c3 = int.from_bytes(blk[48:64], "little")
    a2 = c2 ^ c0 ^ rotl128(c1, 32) ^ rotl128(c1, 8)
    a3 = c3 ^ rotl128(c0, 64) ^ c1
    a0 = (
        c0
        ^ rotl128(a2, 48) ^ rotl128(a2, 104) ^ rotl128(a2, 120)
        ^ rotl128(a3, 56) ^ rotl128(a3, 88) ^ rotl128(a3, 120)
    )
    a1 = (
        c1
        ^ rotl128(a2, 32) ^ rotl128(a2, 96)
        ^ rotl128(a3, 8) ^ rotl128(a3, 40) ^ rotl128(a3, 80)
    )
    return (
        a0.to_bytes(16, "little")
        + a1.to_bytes(16, "little")
        + a2.to_bytes(16, "little")
        + a3.to_bytes(16, "little")
    )


def mix64star_inverse(blk: bytes) -> bytes:
    """Exact 4-line Feistel inverse of Mix64* on a 64-byte block."""
    assert len(blk) == 64
    a0 = int.from_bytes(blk[0:16], "little")
    a1 = int.from_bytes(blk[16:32], "little")
    a2 = int.from_bytes(blk[32:48], "little")
    a3 = int.from_bytes(blk[48:64], "little")
    c0 = (
        a0
        ^ rotl128(a2, 48) ^ rotl128(a2, 104) ^ rotl128(a2, 120)
        ^ rotl128(a3, 56) ^ rotl128(a3, 88) ^ rotl128(a3, 120)
    )
    c1 = (
        a1
        ^ rotl128(a2, 32) ^ rotl128(a2, 96)
        ^ rotl128(a3, 8) ^ rotl128(a3, 40) ^ rotl128(a3, 80)
    )
    c2 = a2 ^ c0 ^ rotl128(c1, 32) ^ rotl128(c1, 8)
    c3 = a3 ^ rotl128(c0, 64) ^ c1
    return (
        c0.to_bytes(16, "little")
        + c1.to_bytes(16, "little")
        + c2.to_bytes(16, "little")
        + c3.to_bytes(16, "little")
    )


def mix64star_712_forward(blk: bytes) -> bytes:
    """Forward byte-aligned reversed-Feistel Mix64* {7, 12} (16 XORs, 7 XORs on 1-child, [6,5,6,6] 4-ary min weights)."""
    assert len(blk) == 64
    c0 = int.from_bytes(blk[0:16], "little")
    c1 = int.from_bytes(blk[16:32], "little")
    c2 = int.from_bytes(blk[32:48], "little")
    c3 = int.from_bytes(blk[48:64], "little")
    a2 = c2 ^ c0 ^ rotl128(c1, 32) ^ rotl128(c1, 8)
    a3 = c3 ^ rotl128(c0, 64) ^ c1
    a0 = (
        c0
        ^ rotl128(a2, 48) ^ rotl128(a2, 104) ^ rotl128(a2, 120)
        ^ rotl128(a3, 56) ^ rotl128(a3, 88) ^ rotl128(a3, 120)
    )
    a1 = (
        c1
        ^ rotl128(a2, 56) ^ rotl128(a2, 96)
        ^ rotl128(a3, 8) ^ rotl128(a3, 40) ^ rotl128(a3, 80)
    )
    return (
        a0.to_bytes(16, "little")
        + a1.to_bytes(16, "little")
        + a2.to_bytes(16, "little")
        + a3.to_bytes(16, "little")
    )


def mix64star_712_inverse(blk: bytes) -> bytes:
    """Exact 4-line Feistel inverse of Mix64* {7, 12} on a 64-byte block."""
    assert len(blk) == 64
    a0 = int.from_bytes(blk[0:16], "little")
    a1 = int.from_bytes(blk[16:32], "little")
    a2 = int.from_bytes(blk[32:48], "little")
    a3 = int.from_bytes(blk[48:64], "little")
    c0 = (
        a0
        ^ rotl128(a2, 48) ^ rotl128(a2, 104) ^ rotl128(a2, 120)
        ^ rotl128(a3, 56) ^ rotl128(a3, 88) ^ rotl128(a3, 120)
    )
    c1 = (
        a1
        ^ rotl128(a2, 56) ^ rotl128(a2, 96)
        ^ rotl128(a3, 8) ^ rotl128(a3, 40) ^ rotl128(a3, 80)
    )
    c2 = a2 ^ c0 ^ rotl128(c1, 32) ^ rotl128(c1, 8)
    c3 = a3 ^ rotl128(c0, 64) ^ c1
    return (
        c0.to_bytes(16, "little")
        + c1.to_bytes(16, "little")
        + c2.to_bytes(16, "little")
        + c3.to_bytes(16, "little")
    )


def mix64_byte_eqs(variant: str = "mix64") -> list[set[int]]:
    """Exact GF(2) support of each output byte j in 0..63 as a set of input byte indices."""
    def xor_sets(*ss: set[int]) -> set[int]:
        r: set[int] = set()
        for s in ss:
            r ^= s
        return r

    c = [[{16 * L + i} for i in range(16)] for L in range(4)]

    def rot(lane: list[set[int]], shift_bytes: int) -> list[set[int]]:
        return [lane[(i - shift_bytes) % 16] for i in range(16)]

    a2 = [xor_sets(c[2][i], c[0][i], rot(c[1], 4)[i], rot(c[1], 1)[i]) for i in range(16)]
    a3 = [xor_sets(c[3][i], rot(c[0], 8)[i], c[1][i]) for i in range(16)]
    if variant in ("mix64star", "mix64star_712"):
        a0 = [
            xor_sets(
                c[0][i],
                rot(a2, 6)[i], rot(a2, 13)[i], rot(a2, 15)[i],
                rot(a3, 7)[i], rot(a3, 11)[i], rot(a3, 15)[i],
            )
            for i in range(16)
        ]
        s1 = 7 if variant == "mix64star_712" else 4
        a1 = [
            xor_sets(
                c[1][i],
                rot(a2, s1)[i], rot(a2, 12)[i],
                rot(a3, 1)[i], rot(a3, 5)[i], rot(a3, 10)[i],
            )
            for i in range(16)
        ]
    else:
        a0 = [xor_sets(c[0][i], rot(a2, 4)[i], rot(a3, 1)[i]) for i in range(16)]
        a1 = [xor_sets(c[1][i], rot(a2, 1)[i], rot(a2, 5)[i], rot(a3, 4)[i]) for i in range(16)]
    return a0 + a1 + a2 + a3


def gf2_rank(rows: list[int]) -> int:
    basis: list[int] = []
    for r in rows:
        x = r
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


SHAPES = [
    ("1child_n128", 16, 4, 0,   41),
    ("1child_n144", 18, 5, 0,   41),
    ("1child_n160", 20, 5, 0,   37),
    ("2child_n128", 32, 4, 0,   33),
    ("2child_n144", 36, 5, 32,  28),
    ("2child_n160", 40, 5, 64,  20),
    ("3child_n144", 54, 5, 176, 15),
    ("3child_n160", 60, 5, 224, 15),
    ("4child_n128", 64, 4, 256, 15),
]


SHAPES_MIX64STAR = [
    ("1child_n128", 16, 4, 0,   43),
    ("1child_n144", 18, 5, 0,   43),
    ("1child_n160", 20, 5, 0,   43),
    ("2child_n128", 32, 4, 0,   33),
    ("2child_n144", 36, 5, 32,  28),
    ("2child_n160", 40, 5, 64,  20),
    ("3child_n144", 54, 5, 176, 15),
    ("3child_n160", 60, 5, 224, 15),
    ("4child_n128", 64, 4, 256, 15),
]


SHAPES_MIX64STAR_712 = [
    ("1child_n128", 16, 4, 0,   43),
    ("1child_n144", 18, 5, 0,   43),
    ("1child_n160", 20, 5, 0,   43),
    ("2child_n128", 32, 4, 0,   34),
    ("2child_n144", 36, 5, 32,  25),
    ("2child_n160", 40, 5, 64,  20),
    ("3child_n144", 54, 5, 176, 15),
    ("3child_n160", 60, 5, 224, 15),
    ("4child_n128", 64, 4, 256, 15),
]


def _shapes_for(variant: str):
    if variant == "mix64star_712":
        return SHAPES_MIX64STAR_712
    if variant == "mix64star":
        return SHAPES_MIX64STAR
    return SHAPES


def audit_ranks(verbose: bool = True, variant: str = "mix64") -> None:
    eqs = mix64_byte_eqs(variant)
    shapes = _shapes_for(variant)
    for name, ab, _nw, exp_ker, _exp_g in shapes:
        def mask(s: set[int]) -> int:
            return sum(1 << i for i in s if i < ab)

        r_col = gf2_rank([mask(eqs[j]) for j in range(32)]) * 8
        r_diag = gf2_rank([mask(eqs[j]) for j in range(32, 64)]) * 8
        r_a0 = gf2_rank([mask(eqs[j]) for j in range(16)]) * 8
        r_a1 = gf2_rank([mask(eqs[j]) for j in range(16, 32)]) * 8
        ker_col = ab * 8 - r_col
        assert ker_col == exp_ker, f"{variant}/{name}: ker={ker_col} != {exp_ker}"
        assert r_diag == min(256, ab * 8), f"{variant}/{name}: r_diag={r_diag}"
        if ab == 16:
            assert r_a0 == 128 and r_a1 == 128
        if verbose:
            print(f"  [{variant:9s}] {name:12s} ({ab:2d} B): R0_Col={r_col:3d}b (ker={ker_col:3d}b) | R0_Diag={r_diag:3d}b | a0={r_a0:3d}b, a1={r_a1:3d}b")
    if variant in ("mix64star", "mix64star_712"):
        # Note: for any 2-rotation P12 = x^s1 + x^s2 (required for even wt(P12) -> invertible hi2child),
        # hitting 4/4 R0_Col columns on all 16 bytes of c2 mathematically forces s2 - s1 = 8, which creates
        # the weight-2 (1+x^8) pos=1 4-ary kernel in {4,12}. {7,12} eliminates that kernel (global min=5)
        # while keeping 4/4 R0_Col cols on all 48 bytes of c0, c1, c3 (100% of 1-child & 2-child inputs)
        # and >= 3/4 R0_Col cols on c2 (all 64 bytes still hit >= 3/4 cols + R0_Diag).
        min_cols_all = min(len({j // 8 for j in range(32) if pos in eqs[j]}) for pos in range(64))
        min_cols_013 = min(len({j // 8 for j in range(32) if pos in eqs[j]}) for pos in (*range(32), *range(48, 64)))
        assert min_cols_013 == 4, f"Expected 4/4 cols on c0/c1/c3, got {min_cols_013}"
        if variant == "mix64star":
            assert min_cols_all == 4, f"Expected 4/4 cols on all 64 bytes, got {min_cols_all}"
        else:
            assert min_cols_all == 3, f"Expected min 3/4 cols on c2 for {variant}, got {min_cols_all}"
        # Zero fixed points on hi2child (0, 0, c2, c3) -> R0_Col = 256/256!
        hi_mask = ((1 << 32) - 1) << 32
        r_hi_col = gf2_rank([sum(1 << i for i in eqs[j]) & hi_mask for j in range(32)]) * 8
        assert r_hi_col == 256, f"Expected hi2child->R0_Col rank 256, got {r_hi_col}"


def _add_xor(cnf: sc.CNF, lits: list[int], out: int) -> None:
    if not lits:
        cnf.add([-out])
        return
    cur = lits[0]
    for nxt in lits[1:]:
        tmp = cnf.new()
        cnf.add([-cur, -nxt, -tmp])
        cnf.add([cur, nxt, -tmp])
        cnf.add([cur, -nxt, tmp])
        cnf.add([-cur, nxt, tmp])
        cur = tmp
    cnf.add([-cur, out])
    cnf.add([cur, -out])


def build_mix64_7r_cnf(ab: int, nw_out: int, max_active_g: int, variant: str = "mix64") -> sc.CNF:
    eqs = mix64_byte_eqs(variant)
    cnf = sc.CNF()
    x = [cnf.new() for _ in range(ab)]
    cnf.add(x)  # At least one active byte in bit-plane b
    y = []
    for j in range(64):
        srcs = [x[i] for i in sorted(eqs[j]) if i < ab]
        yj = cnf.new()
        _add_xor(cnf, srcs, yj)
        y.append(yj)
    dm = [cnf.new() for _ in range(16)]
    for w in range(16):
        for yj in y[4 * w : 4 * w + 4]:
            cnf.add([-yj, dm[w]])  # Sound over-approximation across all 8 bit-planes
    st = [cnf.F] * 16
    ags = []
    for hr in range(14):
        sch = b3.round_sched("blake3", hr // 2)
        calls = b3.G_DIAG if (hr % 2 == 1) else b3.G_COL
        for a, b, c, d, mi, mj in calls:
            ags.append(wa.encode_g_word_activity(cnf, st, a, b, c, d, dm[sch[mi]], dm[sch[mj]]))
    for i in range(nw_out):
        cnf.add([-st[i], st[i + 8]])
        cnf.add([st[i], -st[i + 8]])
    cnf.at_most_k(ags, max_active_g)
    return cnf


def audit_sat(drat_dir: str | None = None, variant: str = "mix64") -> None:
    if drat_dir:
        os.makedirs(drat_dir, exist_ok=True)
    shapes = _shapes_for(variant)
    cmd_sfx = f" --variant {variant}" if variant != "mix64" else ""
    for name, ab, nw, _ker, exp_g in shapes:
        t0 = time.time()
        tag_u = f"slincs_{variant}_{name}_r7_activeG_le_{exp_g - 1}_Rung2"
        cnf_u = build_mix64_7r_cnf(ab, nw, exp_g - 1, variant=variant)
        drat_path = os.path.join(drat_dir, f"{tag_u}.drat") if drat_dir else None
        res_u = sc.solve_and_certify(cnf_u, tag_u, drat_out=drat_path, quiet=True, tlim=30)
        dt_u = time.time() - t0
        assert res_u == "UNSAT", f"{tag_u}: expected UNSAT, got {res_u}"

        cnf_s = build_mix64_7r_cnf(ab, nw, exp_g, variant=variant)
        res_s = sc.solve_and_certify(cnf_s, f"{variant}_{name}_sat_{exp_g}", quiet=True, tlim=30)
        assert res_s == "SAT", f"{variant}/{name}: expected SAT at {exp_g}, got {res_s}"
        print(f"SLINCS-vNext\t{tag_u}\tUNSAT\ts VERIFIED\t{dt_u:.2f}\tpython3 tools/mix64_blake3_auditor.py --audit-sat{cmd_sfx} --drat-dir /tmp/drat")


def gf2_nullspace(rows: list[int], ncols: int) -> list[int]:
    """Exact GF(2) nullspace basis of a binary matrix with `ncols` columns."""
    pivots: dict[int, int] = {}
    for r in rows:
        x = r
        while x:
            b = x.bit_length() - 1
            if b in pivots:
                x ^= pivots[b]
            else:
                pivots[b] = x
                break
    for b in sorted(pivots.keys()):
        for ob in list(pivots.keys()):
            if ob != b and ((pivots[ob] >> b) & 1):
                pivots[ob] ^= pivots[b]
    free = [c for c in range(ncols) if c not in pivots]
    basis = []
    for fc in free:
        v = 1 << fc
        for pb, row in pivots.items():
            if (row >> fc) & 1:
                v |= 1 << pb
        basis.append(v)
    return basis


def audit_ker(verbose: bool = True) -> None:
    """Exact GF(2) byte-plane ker(R0_Col) census for Mix64* across SLINCS arities (36/40/60 B)."""
    eqs = mix64_byte_eqs("mix64star")
    for ab, exp_min_words, exp_min_bytes in ((36, 7, 16), (40, 5, 12)):
        rows = [sum(1 << i for i in eqs[j] if i < ab) for j in range(32)]
        basis = gf2_nullspace(rows, ab)
        assert len(basis) == ab - 32
        diag_masks = [sum(1 << i for i in eqs[j] if i < ab) for j in range(32, 64)]
        best = (99, 99)
        for mask in range(1, 1 << len(basis)):
            v = 0
            for k in range(len(basis)):
                if (mask >> k) & 1:
                    v ^= basis[k]
            out_b = [j for j in range(32) if (diag_masks[j] & v).bit_count() & 1]
            out_w = len({j // 4 for j in out_b})
            if (out_w, len(out_b)) < best:
                best = (out_w, len(out_b))
        assert best == (exp_min_words, exp_min_bytes), f"{ab}B: got {best}, expected {(exp_min_words, exp_min_bytes)}"
        if verbose:
            print(f"  [Mix64* ker(R0_Col) {ab} B] dim={len(basis)*8:3d}b | exhaustive min R0_Diag = {best[0]}/8 words ({best[1]} B)")
    hits_60 = []
    for j in range(32):
        e = bytearray(64)
        e[32 + j] = 1
        x = mix64star_inverse(bytes(e))
        if x[60:64] == b"\x00\x00\x00\x00":
            hits_60.append((8 + j // 4, j % 4))
    assert hits_60 == [(9, 0), (11, 0), (11, 1), (12, 1)], f"Unexpected 60 B 1-byte hits: {hits_60}"
    if verbose:
        print(f"  [Mix64* ker(R0_Col) 60 B] exact 1-byte hits = {[f'm[{w}].b{b}' for w, b in hits_60]} (0 odd-word MSBs)")


def self_test() -> None:
    rng = random.Random(20261221)
    for _ in range(10000):
        x = rng.randbytes(64)
        assert mix64_inverse(mix64_forward(x)) == x
        assert mix64star_inverse(mix64star_forward(x)) == x
        assert mix64star_712_inverse(mix64star_712_forward(x)) == x
    fp = b"\x00" * 48 + b"\xde\xad\xbe\xef\xca\xfe\xba\xbe" * 2
    assert mix64pp_broken_forward(fp) == fp
    assert mix64star_forward(fp)[:32] != b"\x00" * 32
    assert mix64star_712_forward(fp)[:32] != b"\x00" * 32
    # Confirm {4,12} weight-2 pos=1 (1+y^8) kernel vs {7,12} sealing it (min weight 5)
    probe_pos1 = bytearray(64)
    probe_pos1[32] = 0x80
    probe_pos1[40] = 0x80
    in_412 = mix64star_inverse(bytes(probe_pos1))
    assert in_412[16:32] == b"\x00" * 16, "Expected {4,12} pos=1 weight-2 kernel"
    in_712 = mix64star_712_inverse(bytes(probe_pos1))
    assert in_712[16:32] != b"\x00" * 16, "Expected {7,12} to break {4,12} pos=1 weight-2 kernel"
    for var, fwd in (
        ("mix64", mix64_forward),
        ("mix64star", mix64star_forward),
        ("mix64star_712", mix64star_712_forward),
    ):
        eqs = mix64_byte_eqs(var)
        for pos in range(64):
            e = bytearray(64)
            e[pos] = 0x5A
            out = fwd(bytes(e))
            for j in range(64):
                exp = 0x5A if pos in eqs[j] else 0x00
                assert out[j] == exp, f"{var} basis mismatch at in={pos}, out={j}"
        audit_ranks(verbose=False, variant=var)
    audit_ker(verbose=False)
    print("tools/mix64_blake3_auditor.py: ALL SELF-TESTS PASSED (Mix64' + Mix64* {4,12} + Mix64* {7,12}: 30,000 bijections, 192/192 basis eqs, 27/27 exact GF(2) ranks, {4,12} pos=1 weight-2 kernel sealed by {7,12}, ker(R0_Col) 36/40/60 B census, 4/4 R0_Col cols, hi2child 256/256)!")


def main() -> None:
    ap = argparse.ArgumentParser(description="Mix64' / Mix64* GF(2) rank, ker(R0_Col), & 7-round BLAKE3 SAT auditor")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--audit-ranks", action="store_true")
    ap.add_argument("--audit-ker", action="store_true")
    ap.add_argument("--audit-sat", action="store_true")
    ap.add_argument("--variant", choices=["mix64", "mix64star", "mix64star_712"], default="mix64")
    ap.add_argument("--drat-dir", default=None)
    args = ap.parse_args()
    if args.self_test or not (args.audit_ranks or args.audit_ker or args.audit_sat):
        self_test()
    if args.audit_ranks:
        audit_ranks(verbose=True, variant=args.variant)
    if args.audit_ker:
        audit_ker(verbose=True)
    if args.audit_sat:
        audit_sat(drat_dir=args.drat_dir, variant=args.variant)


if __name__ == "__main__":
    main()
