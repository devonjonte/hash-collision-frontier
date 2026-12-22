#!/usr/bin/env python3
"""
qrom_bounds_auditor.py — Numerical Regression & Comparison Tool for Ideal-Oracle
QROM Bounds from anthropics/crypto-notes @ a9d52cd5 (Dec 22, 2026).

Note on verification scope:
  - This script performs floating-point regression checks and finite-point evaluations;
    it is NOT a formal proof or outward-rounded interval certificate.
  - Sequential depth-unbounded QROM query crossings (log2 q where an upper bound reaches 1)
    are NOT real quantum work factors or quantum security bits: Grover search does not
    parallelize linearly under circuit-depth bounds (Zalka 1999; Bernstein SHARCS 2009;
    NIST MAXDEPTH).
  - Note 000011 Appendix G proves bounds for deterministic signers with fixed distinct
    public seeds and explicitly key-named single-RO interfaces (instantiated for SHRINCS);
    it does NOT transfer directly to hedged SLINCS with its three-call H_MSG.
"""
import argparse
import math

def check_dspr_regression():
    """Numerical regression checks on Note 000011 App. H (SM-DSPR/DM-DSPR, range size B >= 32)."""
    # Sufficient envelope 2*exp(x - 1) - 1 <= 0 for x <= 1 - ln(2) (~0.30685 > 0.3)
    envelope_root = 1.0 - math.log(2.0)
    assert envelope_root > 0.3068 and 2.0 * math.exp(0.3 - 1.0) - 1.0 < 0.0
    for i in range(1001):
        x = i / 1000.0
        assert 2.0 * math.exp(x - 1.0) - 1.0 <= x + 1e-15

    # Lone probability pi(B) = (1 - 1/B)^(B-1) <= 3/8 for B >= 32 (fails at B = 16)
    def lone(B): return (1.0 - 1.0 / B) ** (B - 1)
    assert lone(16) > 3.0 / 8.0 and lone(32) <= 3.0 / 8.0
    for bits in range(5, 35):
        p = lone(1 << bits)
        assert p <= 3.0 / 8.0
        r = p / (1.0 - p)
        assert 8.0 * (1.0 + r) / (1.0 - r) <= 32.0 + 1e-12
        assert 4.0 * (1.0 + r) / (1.0 - r) <= 16.0 + 1e-12

    # Finite-grid spot check of Lean's polynomial identity 280 x^2 + 945(x-y)^2 - 216 y^2 = (35x-27y)^2
    for x in range(-10, 11):
        for y in range(-10, 11):
            assert 280 * x * x + 945 * (x - y) * (x - y) - 216 * y * y == (35 * x - 27 * y) ** 2
    assert 30240 // 945 == 32 and 30240 % 945 == 0

    # Grover optimality spot-check at range cardinality B = 2^20
    B = 1 << 20
    best_adv, best_t = 0.0, 0
    for t in range(0, 1024, 8):
        adv = 0.0
        for k in range(20):
            log_pmf = (math.lgamma(B) - math.lgamma(k + 1) - math.lgamma(B - k)
                       + k * math.log(1.0 / B) + (B - 1 - k) * math.log(1.0 - 1.0 / B))
            p_claim = math.cos(2 * t * math.asin(math.sqrt(k / (B - 1)))) ** 2
            adv += (1.0 if k == 0 else -1.0) * math.exp(log_pmf) * p_claim
        if adv > best_adv:
            best_adv, best_t = adv, t
    return {"envelope_root": envelope_root, "lone_32": lone(32),
            "grover_adv": best_adv, "grover_q_over_sqrtB": (2 * best_t) / math.sqrt(B)}

def app_g_shrincs_envelope(H, k, a, q_s, U, rho_bits=128, occupancy_cap=24, max_p=30):
    """Floating-point evaluation of Note 000011 App. G's 128-bit secret-seed bound
    (literal 2^-64 seed term and 2^-127 floor) using the POINTWISE slot-coverage
    upper bound c_pt(r) = min(1, (r / 2^a)^k) / 2^H (NOT the conditional mean!).
    Explicitly charges the truncated upper binomial tail mass above N_tail at c_pt = 1 / 2^H."""
    M = float(1 << H)
    lam = q_s / M
    p0 = 2.0 ** (-H)
    log_p0 = -H * math.log(2.0)
    log_1mp0 = math.log1p(-p0)
    lg_qs1 = math.lgamma(q_s + 1.0)
    N_tail = max(occupancy_cap + 40, int(lam + 25 * math.sqrt(max(lam, 1.0)) + 50))
    pmf = []
    mass_sum = 0.0
    for r in range(N_tail + 1):
        if r > q_s:
            pmf.append(0.0)
        else:
            lp = lg_qs1 - math.lgamma(r + 1.0) - math.lgamma(q_s - r + 1.0) + r * log_p0 + (q_s - r) * log_1mp0
            v = math.exp(lp) if lp > -740 else 0.0
            pmf.append(v)
            mass_sum += v
    # Conservatively bound omitted upper-tail probability mass P(O > N_tail) via Markov/Chernoff or max(0, 1 - mass_sum)
    # Using exact Chernoff bound for Bin(q_s, p0) at r0 = N_tail + 1 when r0 > lam:
    r0 = N_tail + 1
    if r0 <= q_s and r0 > lam:
        # Chernoff: P(X >= r0) <= exp(-r0 * ln(r0/lam) + r0 - lam)
        tail_mass = math.exp(-r0 * math.log(r0 / lam) + r0 - lam)
    else:
        tail_mass = 0.0

    def c_pt(r):
        if r == 0:
            return 0.0
        # Pointwise upper bound on realized FORS slot coverage 2^-H * prod_i (D_{u,j,i} / 2^a)
        # since distinct leaves D_{u,j,i} <= min(r, 2^a) pointwise!
        return min(1.0, (r * (2.0 ** (-a))) ** k) / M

    # Pointwise single-key mean envelope (including conservative upper tail at 1/M):
    mean_pt = M * (sum(pmf[r] * c_pt(r) for r in range(1, len(pmf))) + tail_mass * (1.0 / M))

    # App. G literal 128-bit parameters: floor 2^-127, seed term 2^-64
    r_term = 2.0 ** (-rho_bits)
    phi = max(0.0, (2.0 ** (-127)) - r_term)

    best_eps = float("inf")
    for cap in range(max(1, int(lam)), min(occupancy_cap, len(pmf) - 1) + 1):
        c_cap = c_pt(cap)
        # Tail E[B] charges both r in (cap..N_tail] AND omitted mass > N_tail at max slot value 1/M
        eb = M * (sum(pmf[r] * (c_pt(r) - c_cap) for r in range(cap + 1, len(pmf)))
                  + tail_mass * max(0.0, (1.0 / M) - c_cap))
        if U * eb >= best_eps:
            continue
        scale = 1.0 / max(c_cap, 2.0 ** (-128))
        x_vals = [c_pt(min(r, cap)) * scale for r in range(len(pmf))]
        x_cap_s = c_cap * scale
        kappas = [0.0]
        for j in range(1, max_p + 1):
            # Include omitted tail mass at clipped value x_cap_s
            ej = sum(pmf[r] * (x_vals[r] ** j) for r in range(1, len(pmf))) + tail_mass * (x_cap_s ** j)
            kappas.append(M * ej)
        B_poly = [1.0] + [0.0] * max_p
        for m in range(1, max_p + 1):
            B_poly[m] = sum(math.comb(m - 1, j - 1) * kappas[j] * B_poly[m - j] for j in range(1, m + 1))
        phi_s = phi * scale
        for p in range(1, max_p + 1):
            lp1 = p * math.log(phi_s) if phi_s > 0 else float("-inf")
            lp2 = math.log(U) + math.log(B_poly[p]) if B_poly[p] > 0 else float("-inf")
            m_lp = max(lp1, lp2)
            term_s = 0.0 if m_lp == float("-inf") else math.exp((m_lp + math.log(math.exp(lp1 - m_lp) + math.exp(lp2 - m_lp))) / p)
            cand = (term_s / scale) + U * eb + r_term
            if cand < best_eps:
                best_eps = cand

    # Sequential ideal-QROM vacuousness crossings (where upper bound equals 1; NOT parallel/MAXDEPTH quantum bits!)
    log2_q_cl_vac = -math.log2(best_eps)
    log2_q_qm_vac = -math.log2(2.0 * ((2.0 ** (-64)) + math.sqrt(best_eps)))
    return {
        "mean_pt_log2": math.log2(mean_pt) if mean_pt > 0 else float("-inf"),
        "eps_log2": math.log2(best_eps),
        "log2_q_cl_at_1": log2_q_cl_vac,
        "log2_q_seq_qrom_at_1": log2_q_qm_vac,
    }

def sponge_indiff_log2_q(c_bits, adv=0.5):
    """Note 000094: sequential ideal-permutation QROM sponge indifferentiability 15*sqrt(q^3/2^c) = adv."""
    return (c_bits + 2.0 * math.log2(adv / 15.0)) / 3.0

def self_test():
    ds = check_dspr_regression()
    assert ds["envelope_root"] > 0.3068 and 0.28 < ds["grover_adv"] < 0.31
    # Calibrate against Note 000011 App. G published SHRINCS row (H=45, 10x2^13, q_s=2^40, U=2^27, rho=128)
    sh = app_g_shrincs_envelope(H=45, k=10, a=13, q_s=1 << 40, U=1 << 27, rho_bits=128)
    assert abs(sh["log2_q_cl_at_1"] - 127.0) < 0.05 and abs(sh["log2_q_seq_qrom_at_1"] - 61.7) < 0.05, sh
    # Note 000094 sponge indifferentiability regression (SHAKE128 c=256 -> ~82.06, SHA3-256 c=512 -> ~167.40)
    assert 82.0 <= sponge_indiff_log2_q(256, 0.5) <= 83.0
    assert 167.0 <= sponge_indiff_log2_q(512, 0.5) <= 168.0
    print("qrom_bounds_auditor.py --self-test: PASS (regression checks on App. H, App. G SHRINCS, Note 000094 OK)")

def report():
    ds = check_dspr_regression()
    print("=== 1. Ideal-RO SM-DSPR / DM-DSPR Regression (Note 000011 App. H, range size B >= 32) ===")
    print(f"  Sufficient classical zero-adv envelope root : x <= {ds['envelope_root']:.5f} (> 0.30)")
    print(f"  Lone odds at B = 32                         : pi = {ds['lone_32']:.6f} <= 3/8 => 32 q^2/B (SM), 16 q^2/B (DM)")
    print(f"  Grover spot-check (B = 2^20)                : adv = {ds['grover_adv']:.3f} at {ds['grover_q_over_sqrtB']:.2f} sqrt(B) queries")

    print("\n=== 2. Note 000011 App. G Calibration (SHRINCS, deterministic signer, 128-bit secret seed) ===")
    print("  NOTE: log2_q_seq_qrom_at_1 is where 4*q^2*(2^-64+sqrt(eps))^2 crosses 1 (depth-unbounded QROM),")
    print("  NOT a real quantum security level (Grover does not parallelize linearly: Zalka 1999 / DJB SHARCS 2009 / MAXDEPTH).")
    sh = app_g_shrincs_envelope(H=45, k=10, a=13, q_s=1 << 40, U=1 << 27, rho_bits=128)
    print(f"  SHRINCS (H=45, 10x2^13, q_s=2^40, U=2^27) | pt-mean=2^{sh['mean_pt_log2']:.1f} | eps=2^{sh['eps_log2']:.1f} | Cl q=2^{sh['log2_q_cl_at_1']:.1f} | seq-QROM q=2^{sh['log2_q_seq_qrom_at_1']:.1f}")

    print("\n=== 3. Ideal-Permutation Quantum Sponge Indifferentiability (Note 000094: 15*sqrt(q^3/2^c) = 1/2) ===")
    for nm, c in [("SHAKE128 / MiniSHAKE128 / Ascon-Hash256", 256), ("SHA3-256 / SHAKE256", 512)]:
        print(f"  {nm:40s} (c={c:3d}): q = 2^{sponge_indiff_log2_q(c):.2f} calls (inner-collision 2^{c/3:.2f}, old bound 2^{c/9:.2f})")

def main():
    ap = argparse.ArgumentParser(description="Numerical regression tool for ideal-oracle QROM bounds (anthropics/crypto-notes)")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--report", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        self_test()
    if args.report:
        report()
    if not (args.self_test or args.report):
        ap.print_help()

if __name__ == "__main__":
    main()
