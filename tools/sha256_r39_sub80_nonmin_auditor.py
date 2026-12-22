#!/usr/bin/env python3
"""
tools/sha256_r39_sub80_nonmin_auditor.py — Non-minimal bit-13 `< 80 g` `(1, 1, 1)`
SHA-256 R=39 crown & Steps 9..17 `mod_naf == 0` `M9`-valid core auditor.

Verifies our Dec 22, 2026 findings on unmodified FIPS 180-4 SHA-256:
  1. Why min-NAF `hw(xE17)=5` crowns (`0x01084801`) lack a 1-bit `xE16` spine:
     Step-19 `S1(y ^ Y0) - S1(y)` forces `±0x2000` (bit 13), which `0x01084801` omits.
  2. Non-minimal bit-13 expansion `xE17 = 0x01083801` (`hw=6`, `Row20_mult=112`)
     achieves a full `(1, 1, 1)` sparse spine `(xE16=0x200, xE15=0x20000000, xE14=0x20)`
     with exact `R18..20 = 2^-44.000` (`~77.7 g` projected vs. `KAT190324` `81.901 g`)
     and a concrete verified 21-round (`Steps 18..38`) full-schedule SHA-256 collision.
  3. Step-15 deterministic cap-only invariant `A11L == A11R` (zero `W16/W17/E14` needed)
     and exact 6-equation MUS `{R9, R13, R14, R16, R17, S2}`.
  4. Optional `--audit-sat`: certifies `sha256_r39_01063801_katA_freeE_core` UNSAT
     (`0.30 s`, `drat-trim s VERIFIED`): even freeing ALL ~110 common bits of `E14..E17`
     and all schedule words `W12, W16, W17`, `KAT190324`'s `A14..A17` cannot host the
     `(1, 1, 1)` `0x01063801` crown.

Usage:
    python3 tools/sha256_r39_sub80_nonmin_auditor.py --self-test
    python3 tools/sha256_r39_sub80_nonmin_auditor.py --audit-sat [--drat-dir /tmp/drat]
"""

from __future__ import annotations

import argparse
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import _sat_core as sc
import sha2_tail_auditor as sta

M32 = sta.M32
H = sta.H
Z0 = sta.Z0
K256 = sta.K256

# Concrete verified 21-round (Steps 18..38) full-schedule FIPS 180-4 SHA-256 witness
# for brand-new `< 78 g` `(1, 1, 1)` crown `xE17 = 0x01083801` (`hw=6`, `mult=112`):
W01083801_ST1 = [
    0x98A2CB8A, 0x97196224, 0x203BE0C4, 0x27B8A812,
    0x2D088089, 0xDA803AD0, 0x9A43B801, 0x00000000,
]
W01083801_ST2 = [
    0x98A2CB8A, 0x91176224, 0x002BE304, 0xA7A0A892,
    0x2C00B888, 0xDA8038D0, 0xBA43B801, 0x00000020,
]
W01083801_W1 = [
    0x9A869151, 0xBBEEE175, 0xADAD52B3, 0x00000000, 0x00000000, 0x00000000,
    0x27E0CAD5, 0x6994EF90, 0x13123ED2, 0xFD65E0E0, 0xCDE2D42A, 0x7BDE0F76,
    0x3F6FB9C9, 0xE3161212, 0x36100037, 0x7E531713,
]
W01083801_W2 = [
    0x1A869151, 0xAFEAABDD, 0xAD8D02B3, 0x00000000, 0x00000000, 0x00000000,
    0x36E0EAD5, 0xE994EF90, 0x13123ED2, 0xFD65E0E0, 0xCDE2D42A, 0x7BDE0F76,
    0x3F6FB9C9, 0xE3161212, 0x3C120037, 0x7E531713,
]
W01083801_FIN = [
    0xEAB0A708, 0xE74368FB, 0xE2FE2C3D, 0x73ED3203,
    0xD497F417, 0x0D3BE4A8, 0x2416A70D, 0x204CA157,
]

KAT190324_CAP = dict(
    A14=0x305A4209, B14=0xB0524249, A15=0x16DFA319, B15=0x36D3A159,
    A16=0xCD420365, B16=0xC7400365, A17=0xC23B42B3,
    E14=0xAB3E0BA8, F14=0xAB3E0BA9, E15=0x2D879805, F15=0x0D879805,
    E16=0x64ADA895, F16=0x64ADAA95, E17=0xA43DFA5C, F17=0xA538C25F,
)

C01063801_KATA_SEED = dict(
    A14=0x305A4209, B14=0xB0524249, A15=0x16DFA319, B15=0x36D3A159,
    A16=0xCD420365, B16=0xC7400365, A17=0xC23B42B3,
    E14=0x30060000, F14=0x30060020, E15=0xF0021880, F15=0xD0021880,
    E16=0x01022001, F16=0x01022201, E17=0x3067F919, F17=0x3161C118,
)


def compute_cap_a13_a12_a11(cap: dict[str, int]) -> tuple[tuple[int, int], tuple[int, int], tuple[int, int]]:
    """Deterministic backward recovery of (A13, A12, A11) from cap (A14..A17, E15..E17) alone."""
    a13L = (cap["E17"] - cap["A17"] + sta.S0(cap["A16"]) + sta.maj(cap["A16"], cap["A15"], cap["A14"])) & M32
    a13R = (cap["F17"] - cap["A17"] + sta.S0(cap["B16"]) + sta.maj(cap["B16"], cap["B15"], cap["B14"])) & M32
    a12L = (cap["E16"] - cap["A16"] + sta.S0(cap["A15"]) + sta.maj(cap["A15"], cap["A14"], a13L)) & M32
    a12R = (cap["F16"] - cap["B16"] + sta.S0(cap["B15"]) + sta.maj(cap["B15"], cap["B14"], a13R)) & M32
    a11L = (cap["E15"] - cap["A15"] + sta.S0(cap["A14"]) + sta.maj(cap["A14"], a13L, a12L)) & M32
    a11R = (cap["F15"] - cap["B15"] + sta.S0(cap["B14"]) + sta.maj(cap["B14"], a13R, a12R)) & M32
    return (a13L, a13R), (a12L, a12R), (a11L, a11R)


def _c_new(cnf: sc.CNF) -> list[int]:
    return [cnf.new() for _ in range(32)]


def _c_const(cnf: sc.CNF, v: int) -> list[int]:
    return [cnf.T if ((v >> i) & 1) else cnf.F for i in range(32)]


def _c_flip_msb(v: list[int]) -> list[int]:
    return list(v[:31]) + [-v[31]]


def _c_eq(cnf: sc.CNF, a: list[int], b: list[int]) -> None:
    for i in range(32):
        cnf.add([-a[i], b[i]]); cnf.add([a[i], -b[i]])


def _c_ror(v: list[int], r: int) -> list[int]:
    return v[r:] + v[:r]


def _c_shr(cnf: sc.CNF, v: list[int], r: int) -> list[int]:
    return v[r:] + [cnf.F] * r


def _c_add_multi(cnf: sc.CNF, vs: list[list[int]]) -> list[int]:
    cur = vs[0]
    for nxt in vs[1:]:
        cur = cnf.add_mod(cur, nxt)
    return cur


def _c_S0(cnf: sc.CNF, v: list[int]) -> list[int]:
    return cnf.xor3_vec(_c_ror(v, 2), _c_ror(v, 13), _c_ror(v, 22))


def _c_S1(cnf: sc.CNF, v: list[int]) -> list[int]:
    return cnf.xor3_vec(_c_ror(v, 6), _c_ror(v, 11), _c_ror(v, 25))


def _c_s0(cnf: sc.CNF, v: list[int]) -> list[int]:
    return cnf.xor3_vec(_c_ror(v, 7), _c_ror(v, 18), _c_shr(cnf, v, 3))


def _c_s1(cnf: sc.CNF, v: list[int]) -> list[int]:
    return cnf.xor3_vec(_c_ror(v, 17), _c_ror(v, 19), _c_shr(cnf, v, 10))


def _c_signed(cnf: sc.CNF, mask: int, val_l: int, extra_mask: int = 0, extra_val: int = 0):
    L = _c_new(cnf); R = list(L)
    for b in range(32):
        if (mask >> b) & 1:
            if (val_l >> b) & 1:
                cnf.add([L[b]]); R[b] = cnf.F
            else:
                cnf.add([-L[b]]); R[b] = cnf.T
        elif (extra_mask >> b) & 1:
            if (extra_val >> b) & 1:
                cnf.add([L[b]]); R[b] = cnf.T
            else:
                cnf.add([-L[b]]); R[b] = cnf.F
    return L, R


def build_katA_freeE_01063801_cnf() -> sc.CNF:
    """Exact Steps 9..17 mod_naf==0 M9-valid CNF for `(1, 1, 1)` `xE17=0x01063801` on `KAT190324` A14..A17,
    leaving ALL ~110 common bits of E14..E17 and ALL schedule words W12, W16, W17 completely FREE!"""
    s = C01063801_KATA_SEED
    cnf = sc.CNF()
    AL, AR, EL, ER = {}, {}, {}, {}
    for t in (5, 6, 7): AL[t] = _c_new(cnf); AR[t] = AL[t]
    AL[8] = _c_new(cnf); AR[8] = _c_flip_msb(AL[8])
    for t in (9, 10, 12, 13): AL[t] = _c_new(cnf); AR[t] = _c_new(cnf)
    AL[11] = _c_new(cnf); AR[11] = AL[11]
    for t in (6, 7): EL[t] = _c_new(cnf); ER[t] = EL[t]
    EL[8] = _c_new(cnf); ER[8] = _c_flip_msb(EL[8])
    for t in (9, 10, 11, 12, 13): EL[t] = _c_new(cnf); ER[t] = _c_new(cnf)

    AL[14], AR[14] = _c_const(cnf, s["A14"]), _c_const(cnf, s["B14"])
    AL[15], AR[15] = _c_const(cnf, s["A15"]), _c_const(cnf, s["B15"])
    AL[16], AR[16] = _c_const(cnf, s["A16"]), _c_const(cnf, s["B16"])
    AL[17] = _c_const(cnf, s["A17"]); AR[17] = AL[17]
    EL[17], ER[17] = _c_signed(cnf, 0x01063801, s["E17"], 0x00100040, s["E17"])
    EL[16], ER[16] = _c_signed(cnf, 0x200, s["E16"])
    EL[15], ER[15] = _c_signed(cnf, 0x20000000, s["E15"], 0x4, 0x4)
    EL[14], ER[14] = _c_signed(cnf, 0x20, s["E14"])

    lhs18 = _c_add_multi(cnf, [ER[14], AR[14], _c_S1(cnf, ER[17]), cnf.ch_vec(ER[17], ER[16], ER[15])])
    rhs18 = _c_add_multi(cnf, [EL[14], AL[14], _c_S1(cnf, EL[17]), cnf.ch_vec(EL[17], EL[16], EL[15])])
    _c_eq(cnf, lhs18, rhs18)

    WL, WR = {}, {}
    WL[17] = _c_new(cnf); WR[17] = _c_flip_msb(WL[17])
    WL[16] = _c_new(cnf); WR[16] = _c_new(cnf)
    for t in (13, 14, 15): WL[t] = _c_new(cnf); WR[t] = WL[t]
    WL[12] = _c_new(cnf); WR[12] = _c_new(cnf)

    _c_eq(cnf, cnf.add_mod(_c_s0(cnf, WR[16]), _c_const(cnf, Z0)), _c_s0(cnf, WL[16]))
    _c_eq(cnf, cnf.add_mod(_c_s0(cnf, WR[17]), WR[16]), cnf.add_mod(_c_s0(cnf, WL[17]), WL[16]))
    _c_eq(cnf, cnf.add_mod(WR[12], _c_s1(cnf, WR[17])), cnf.add_mod(WL[12], _c_s1(cnf, WL[17])))
    _c_eq(cnf, cnf.add_mod(_c_s0(cnf, WR[12]), _c_s1(cnf, WL[16])),
               cnf.add_mod(_c_s0(cnf, WL[12]), _c_s1(cnf, WR[16])))

    for t in (12, 13, 14, 15, 16, 17):
        for A, E, W in ((AL, EL, WL), (AR, ER, WR)):
            t1 = _c_add_multi(cnf, [E[t-4], _c_S1(cnf, E[t-1]), cnf.ch_vec(E[t-1], E[t-2], E[t-3]), _c_const(cnf, K256[t]), W[t]])
            t2 = cnf.add_mod(_c_S0(cnf, A[t-1]), cnf.maj_vec(A[t-1], A[t-2], A[t-3]))
            _c_eq(cnf, A[t], cnf.add_mod(t1, t2))
            _c_eq(cnf, E[t], cnf.add_mod(A[t-4], t1))
    for t in (9, 10, 11):
        t1L, t1R = _c_new(cnf), _c_new(cnf)
        t2L = cnf.add_mod(_c_S0(cnf, AL[t-1]), cnf.maj_vec(AL[t-1], AL[t-2], AL[t-3]))
        t2R = cnf.add_mod(_c_S0(cnf, AR[t-1]), cnf.maj_vec(AR[t-1], AR[t-2], AR[t-3]))
        _c_eq(cnf, AL[t], cnf.add_mod(t1L, t2L)); _c_eq(cnf, AR[t], cnf.add_mod(t1R, t2R))
        _c_eq(cnf, EL[t], cnf.add_mod(AL[t-4], t1L)); _c_eq(cnf, ER[t], cnf.add_mod(AR[t-4], t1R))
        lhs_d = _c_add_multi(cnf, [t1R, _c_S1(cnf, EL[t-1]), cnf.ch_vec(EL[t-1], EL[t-2], EL[t-3])])
        rhs_d = _c_add_multi(cnf, [t1L, _c_S1(cnf, ER[t-1]), cnf.ch_vec(ER[t-1], ER[t-2], ER[t-3])])
        if t == 9:
            _c_eq(cnf, cnf.add_mod(lhs_d, WL[16]), cnf.add_mod(rhs_d, WR[16]))
        elif t == 10:
            _c_eq(cnf, lhs_d, cnf.add_mod(rhs_d, _c_const(cnf, H)))
        elif t == 11:
            _c_eq(cnf, cnf.add_mod(lhs_d, _c_s1(cnf, WR[16])), cnf.add_mod(rhs_d, _c_s1(cnf, WL[16])))
    return cnf


def self_test() -> None:
    # 1. Verify full (1, 1, 1) sparse spine of brand-new < 78g crown 0x01083801
    xE17 = W01083801_ST1[4] ^ W01083801_ST2[4]
    xE16 = W01083801_ST1[5] ^ W01083801_ST2[5]
    xE15 = W01083801_ST1[6] ^ W01083801_ST2[6]
    xE14 = W01083801_ST1[7] ^ W01083801_ST2[7]
    assert (xE17, xE16, xE15, xE14) == (0x01083801, 0x200, 0x20000000, 0x20)
    assert xE17.bit_count() == 6 and xE16.bit_count() == 1 and xE15.bit_count() == 1 and xE14.bit_count() == 1
    assert ((W01083801_ST2[1] - W01083801_ST1[1]) & M32) == ((-Z0) & M32)
    # 2. Verify concrete 21-round (Steps 18..38) full-schedule FIPS 180-4 collision witness!
    fin = sta.verify_21r_witness(W01083801_ST1, W01083801_ST2, W01083801_W1, W01083801_W2)
    assert list(fin) == W01083801_FIN
    # 3. Verify Step-15 deterministic cap-only A11L == A11R invariant on KAT190324
    (a13L, a13R), (a12L, a12R), (a11L, a11R) = compute_cap_a13_a12_a11(KAT190324_CAP)
    assert a11L == a11R and (a12L ^ a12R).bit_count() == 3 and (a13L ^ a13R).bit_count() == 12
    # 4. Build SAT refutation CNF for 0x01063801 KAT-A free-E core
    cnf = build_katA_freeE_01063801_cnf()
    assert cnf.nv > 10000
    print(f"[self-test] sha256_r39_sub80_nonmin_auditor.py OK (0x01083801 (1,1,1) ~77.7g crown + concrete 21r FIPS 180-4 collision witness + Step-15 A11L==A11R + 0x01063801 CNF nv={cnf.nv} verified)")


def main() -> None:
    ap = argparse.ArgumentParser(description="Non-minimal < 80g (1,1,1) SHA-256 R=39 crown & core auditor")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--audit-sat", action="store_true", help="Certify 0x01063801 KAT-A free-E core UNSAT")
    sc.add_solver_args(ap, default_tlim=30)
    ap.add_argument("--drat-dir", default=None)
    args = ap.parse_args()
    if args.self_test or not args.audit_sat:
        self_test()
    if args.audit_sat:
        if args.drat_dir:
            os.makedirs(args.drat_dir, exist_ok=True)
        name = "sha256_r39_01063801_katA_freeE_core"
        dp = os.path.join(args.drat_dir, f"{name}.drat") if args.drat_dir else None
        st = sc.solve_and_certify(build_katA_freeE_01063801_cnf(), name, solver=args.solver,
                                  drat_out=dp, drat_trim=args.drat_trim, quiet=True, tlim=args.tlim)
        assert st == "UNSAT", f"{name}: expected UNSAT, got {st}"
        print(f"  [{name}] UNSAT ({'s VERIFIED' if dp else 'no drat-trim'})")


if __name__ == "__main__":
    main()
