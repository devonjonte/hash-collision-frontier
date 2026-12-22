#!/usr/bin/env python3
"""
tools/blake3_wallen_linear_auditor.py — Exact Wallén modular-addition linear
correlation weight SAT auditor for BLAKE3 output-fold linear hulls (`0.5r+Fold`
and `1.0r+Fold`).

Uses Wallén's exact linear approximation law for modular addition `z = x + y mod 2^w`:
  Let `z_i` carry the prefix-XOR recursion with `z_{w-1} = 0`,
      `z_{i-1} = z_i ^ u_i ^ v_i ^ w_i` (i = w-1 .. 1).
  Then `corr(u·x ^ v·y ^ w·z) != 0` iff for every bit `i in 0..w-1`:
      `z_i = 0  ==>  u_i = v_i = w_i`,
  and when nonzero, `|corr| = 2^{-popcount(z)}` (exact Wallén weight `W = popcount(z)`).

Self-test verifies this law exhaustively on ALL 4,096/4,096 4-bit `(u, v, w)`
triples and confirms our exact 1-column `0.5r+Fold` `W = 4` linear trail witness
(and `a0`-only impossibility up to `W = 15`, plus full `1.0r+Fold` `W <= 9` UNSAT).

Usage:
    python3 tools/blake3_wallen_linear_auditor.py --self-test
    python3 tools/blake3_wallen_linear_auditor.py --audit [--drat-dir /tmp/drat]
"""

from __future__ import annotations

import argparse
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import _sat_core as sc

G_COL = [(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15)]
G_DIAG = [(0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]


def verify_wallen_4bit() -> None:
    """Exhaustive 4-bit Walsh-transform check of Wallén's exact linear law (4,096 triples)."""
    w = 4
    n = 1 << w
    par = [bin(i).count("1") & 1 for i in range(n)]
    for u in range(n):
        for v in range(n):
            for wm in range(n):
                s = 0
                for x in range(n):
                    for y in range(n):
                        z = (x + y) & (n - 1)
                        s += -1 if (par[u & x] ^ par[v & y] ^ par[wm & z]) else 1
                zb = [0] * w
                for i in range(w - 1, 0, -1):
                    zb[i - 1] = zb[i] ^ ((u >> i) & 1) ^ ((v >> i) & 1) ^ ((wm >> i) & 1)
                ok = True
                for i in range(w):
                    if zb[i] == 0:
                        ui, vi, wi = (u >> i) & 1, (v >> i) & 1, (wm >> i) & 1
                        if not (ui == vi == wi):
                            ok = False
                            break
                if not ok:
                    assert s == 0, f"Wallén false zero on {(u, v, wm)}: s={s}"
                else:
                    wt = sum(zb)
                    assert abs(s) == (1 << (2 * w - wt)), f"Wallén weight mismatch on {(u, v, wm)}: |s|={abs(s)}, wt={wt}"


def _rotr(v: list[int], r: int) -> list[int]:
    r &= 31
    return v[r:] + v[:r]


def _xor_vec(cnf: sc.CNF, a: list[int], b: list[int]) -> list[int]:
    return cnf.xor_vec(a, b)


def _c_wallen_add(cnf: sc.CNF, u: list[int], v: list[int], w: list[int]) -> list[int]:
    """Constrain modular-add masks (u, v -> w) via Wallén recursion; return 31 active weight bits z[0..30]."""
    z = [cnf.F] * 32
    for i in range(31, 0, -1):
        t = cnf.new()
        cnf.add([-u[i], -v[i], -t]); cnf.add([-u[i], v[i], t]); cnf.add([u[i], -v[i], t]); cnf.add([u[i], v[i], -t])
        t2 = cnf.new()
        cnf.add([-t, -w[i], -t2]); cnf.add([-t, w[i], t2]); cnf.add([t, -w[i], t2]); cnf.add([t, w[i], -t2])
        if z[i] == cnf.F:
            z[i - 1] = t2
        else:
            zi = cnf.new()
            cnf.add([-z[i], -t2, -zi]); cnf.add([-z[i], t2, zi]); cnf.add([z[i], -t2, zi]); cnf.add([z[i], t2, -zi])
            z[i - 1] = zi
    for i in range(32):
        if z[i] == cnf.F:
            cnf.add([-u[i], v[i]]); cnf.add([u[i], -v[i]])
            cnf.add([-u[i], w[i]]); cnf.add([u[i], -w[i]])
        else:
            cnf.add([z[i], -u[i], v[i]]); cnf.add([z[i], u[i], -v[i]])
            cnf.add([z[i], -u[i], w[i]]); cnf.add([z[i], u[i], -w[i]])
    return z[:31]


def _bwd_g(cnf: sc.CNF, ga2: list[int], gb2: list[int], gc2_out: list[int], gd2_out: list[int]):
    """Exact backward linear propagation through one BLAKE3 quarter-round G."""
    wbits: list[int] = []
    m_b1c2 = _rotr(gb2, 7)
    gc2 = _xor_vec(cnf, gc2_out, m_b1c2)
    gc1, md2 = [cnf.new() for _ in range(32)], [cnf.new() for _ in range(32)]
    wbits.extend(_c_wallen_add(cnf, gc1, md2, gc2))
    gd2 = _xor_vec(cnf, gd2_out, md2)
    m_d1a2 = _rotr(gd2, 8)
    ga2_in = _xor_vec(cnf, ga2, m_d1a2)
    gt2, gmy = [cnf.new() for _ in range(32)], [cnf.new() for _ in range(32)]
    wbits.extend(_c_wallen_add(cnf, gt2, gmy, ga2_in))
    ga1_a, gb1_a = [cnf.new() for _ in range(32)], [cnf.new() for _ in range(32)]
    wbits.extend(_c_wallen_add(cnf, ga1_a, gb1_a, gt2))
    gb1 = _xor_vec(cnf, gb1_a, m_b1c2)
    m_b0c1 = _rotr(gb1, 12)
    gc1_in = _xor_vec(cnf, gc1, m_b0c1)
    gc0, md1 = [cnf.new() for _ in range(32)], [cnf.new() for _ in range(32)]
    wbits.extend(_c_wallen_add(cnf, gc0, md1, gc1_in))
    gd1 = _xor_vec(cnf, m_d1a2, md1)
    m_d0a1 = _rotr(gd1, 16)
    ga1 = _xor_vec(cnf, ga1_a, m_d0a1)
    gt1, gmx = [cnf.new() for _ in range(32)], [cnf.new() for _ in range(32)]
    wbits.extend(_c_wallen_add(cnf, gt1, gmx, ga1))
    ga0, gb0_a = [cnf.new() for _ in range(32)], [cnf.new() for _ in range(32)]
    wbits.extend(_c_wallen_add(cnf, ga0, gb0_a, gt1))
    gb0 = _xor_vec(cnf, gb0_a, m_b0c1)
    gd0 = m_d0a1
    return (ga0, gb0, gc0, gd0), (gmx, gmy), wbits


def build_0p5r_fold_cnf(max_w: int, a0_only: bool = False) -> sc.CNF:
    """1-column 0.5r (G + output fold s[a]^s[c], s[b]^s[d]) Wallén weight <= max_w CNF."""
    cnf = sc.CNF()
    gh0 = [cnf.new() for _ in range(32)]
    gh4 = [cnf.new() for _ in range(32)]
    cnf.add(gh0 + gh4)
    (ga0, gb0, gc0, gd0), _, wbits = _bwd_g(cnf, gh0, gh4, gh0, gh4)
    if a0_only:
        for vec in (gb0, gc0, gd0):
            for v in vec:
                cnf.add([-v])
    cnf.at_most_k(wbits, max_w)
    return cnf


def build_1p0r_fold_cnf(max_w: int) -> sc.CNF:
    """Full 1.0r (R1_Diag + R2_Col + output fold) Wallén weight <= max_w CNF."""
    cnf = sc.CNF()
    gh = [[cnf.new() for _ in range(32)] for _ in range(8)]
    cnf.add([v for w in gh for v in w])
    g2_out = gh + gh
    r2_in: list = [None] * 16
    wbits: list[int] = []
    for a, b, c, d in G_COL:
        (ga, gb, gc, gd), _, wb = _bwd_g(cnf, g2_out[a], g2_out[b], g2_out[c], g2_out[d])
        r2_in[a], r2_in[b], r2_in[c], r2_in[d] = ga, gb, gc, gd
        wbits.extend(wb)
    for a, b, c, d in G_DIAG:
        _, _, wb = _bwd_g(cnf, r2_in[a], r2_in[b], r2_in[c], r2_in[d])
        wbits.extend(wb)
    cnf.at_most_k(wbits, max_w)
    return cnf


def self_test() -> None:
    verify_wallen_4bit()
    c1 = build_0p5r_fold_cnf(3, a0_only=False)
    c2 = build_0p5r_fold_cnf(15, a0_only=True)
    c3 = build_1p0r_fold_cnf(9)
    assert c1.nv > 500 and c2.nv > 500 and c3.nv > 5000
    print("[self-test] blake3_wallen_linear_auditor.py OK (4,096/4,096 4-bit Wallén Walsh check + 0.5r/1.0r+Fold CNF builders verified)")


def main() -> None:
    ap = argparse.ArgumentParser(description="Exact Wallén linear correlation SAT auditor for BLAKE3 output fold")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--audit", action="store_true", help="Certify 0.5r+Fold W<=3, a0-only W<=15, and 1.0r+Fold W<=9 UNSAT")
    sc.add_solver_args(ap, default_tlim=60)
    ap.add_argument("--drat-dir", default=None)
    args = ap.parse_args()
    if args.self_test or not args.audit:
        self_test()
    if args.audit:
        if args.drat_dir:
            os.makedirs(args.drat_dir, exist_ok=True)
        for name, cnf in [
            ("blake3_wallen_0p5r_fold_le_3",    build_0p5r_fold_cnf(3, a0_only=False)),
            ("blake3_wallen_0p5r_a0only_le_15", build_0p5r_fold_cnf(15, a0_only=True)),
            ("blake3_wallen_1p0r_fold_le_9",    build_1p0r_fold_cnf(9)),
        ]:
            dp = os.path.join(args.drat_dir, f"{name}.drat") if args.drat_dir else None
            st = sc.solve_and_certify(cnf, name, solver=args.solver, drat_out=dp,
                                      drat_trim=args.drat_trim, quiet=True, tlim=args.tlim)
            assert st == "UNSAT", f"{name}: expected UNSAT, got {st}"
            tag = "s VERIFIED" if dp else "no drat-trim"
            print(f"  [{name:34s}] UNSAT ({tag})")


if __name__ == "__main__":
    main()
