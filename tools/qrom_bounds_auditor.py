#!/usr/bin/env python3
"""
qrom_bounds_auditor.py — Independent Quantitative Auditor for QROM Multi-Target,
Multi-Key Hash-Based Signature, Quantum Sponge, & Collision-Memory Bounds.

Independently reproduces and verifies the key quantitative theorems from
anthropics/crypto-notes @ a9d52cd5 (Dec 22, 2026) and evaluates them on
SLINCS / BLINCS profiles ([8,8,14](16,11), [19,11](16,8), [8](16,8), [8](16,9)),
SHRINCS, SLH-DSA, and SHA-3 / BLAKE3 primitives:

  1. Note 000011 App. H (Multi-target SM-DSPR & DM-DSPR, closing 2019 Conjecture 16):
       - Classical: R - W <= (q + 1)/N; R <= W for (q + 1) <= 0.3 N (exact root 1 - ln 2)
       - Quantum:   R - W <= 32 q^2 / N (SM-DSPR, N >= 32), 16 q^2 / N (DM-DSPR)
       - Exact Lean algebraic cancellation check & Grover tightness benchmark
  2. Note 000011 App. G (Direct QROM multi-key strong unforgeability via negative association):
       - Bound: q*(sigma + eps) classical, 4*q^2*(sqrt(sigma) + 2^(-n/2) + sqrt(eps))^2 quantum
       - Evaluates exact unluckiest-key FORS coverage eps for SLINCS/BLINCS & SHRINCS
         across U in {1, 2^27, 10^15} keys using exact cumulant/moment Jensen bounds
  3. Note 000011 Ch. 13 & App. J (Pruning & WOTS+C counter-order reuse hazards):
       - Birthday collision counts on shared top-layer OTS leaves (512 leaves -> ~14-20 sigs)
  4. Note 000094 (Quantum sponge indifferentiability: adv <= 15 * sqrt(q^3 / 2^c)):
       - Evaluates exact 1/2-advantage thresholds for SHAKE128, SHA3-256, SHAKE256, MiniSHAKE128, Ascon
  5. Note 000095 (Quantum collision memory lower bound T^2 * S >= N^(1 - o(1))) &
     Notes 000100/000101 (STB precomputation STB/N + T^2/N & additive quantum+advice S + T).
"""
import argparse
import math

def verify_dspr_bounds():
    """Verify every analytical inequality and threshold in Note 000011 Appendix H."""
    # 1. Classical zero-advantage threshold: 2 * exp(x - 1) - 1 <= 0 iff x <= 1 - ln(2)
    root = 1.0 - math.log(2.0)
    assert root > 0.3068 and 2.0 * math.exp(0.3 - 1.0) - 1.0 < 0.0
    # Convexity check across [0, 1]: 2*exp(x - 1) - 1 <= x
    for i in range(1001):
        x = i / 1000.0
        assert 2.0 * math.exp(x - 1.0) - 1.0 <= x + 1e-15

    # 2. Lone probability pi(N) = (1 - 1/N)^(N-1) <= 3/8 for all N >= 32 (and fails at N = 16!)
    def lone(N): return (1.0 - 1.0 / N) ** (N - 1)
    assert lone(16) > 3.0 / 8.0
    assert lone(32) <= 3.0 / 8.0
    for bits in range(5, 35):
        p = lone(1 << bits)
        assert p <= 3.0 / 8.0
        r = p / (1.0 - p)
        assert r <= 3.0 / 5.0
        assert 8.0 * (1.0 + r) / (1.0 - r) <= 32.0 + 1e-12
        assert 4.0 * (1.0 + r) / (1.0 - r) <= 16.0 + 1e-12

    # 3. Exact Lean Proof/DsprQuantum.lean linear-cancellation perfect-square identity:
    #    280*x^2 + 945*(x - y)^2 - 216*y^2 == (35*x - 27*y)^2 >= 0, and 30240 / 945 == 32!
    for x in range(-10, 11):
        for y in range(-10, 11):
            lhs = 280 * x * x + 945 * (x - y) * (x - y) - 216 * y * y
            rhs = (35 * x - 27 * y) ** 2
            assert lhs == rhs and lhs >= 0
    assert 30240 // 945 == 32 and 30240 % 945 == 0

    # 4. Grover tightness check (N = 2^20, Poisson-approx matches Binomial PMF to <1e-5):
    N = 1 << 20
    best_adv, best_t = 0.0, 0
    # Exact binomial PMF via log-gamma for k=0..19
    for t in range(0, 1024, 8):
        adv = 0.0
        for k in range(20):
            # Binom(N-1, 1/N) pmf at k:
            log_pmf = (math.lgamma(N) - math.lgamma(k + 1) - math.lgamma(N - k)
                       + k * math.log(1.0 / N) + (N - 1 - k) * math.log(1.0 - 1.0 / N))
            pmf = math.exp(log_pmf)
            p_claim = math.cos(2 * t * math.asin(math.sqrt(k / (N - 1)))) ** 2
            adv += (1.0 if k == 0 else -1.0) * pmf * p_claim
        if adv > best_adv:
            best_adv, best_t = adv, t
    grover_q_ratio = (2 * best_t) / math.sqrt(N)
    assert 0.28 < best_adv < 0.31 and 1.1 < grover_q_ratio < 1.3
    return {"classical_zero_root": root, "lone_32": lone(32), "grover_adv": best_adv, "grover_q_over_sqrtN": grover_q_ratio}

def app_g_fors_eps(H, k, a, q_s, U, n_bits=128, rho_bits=256, cap_N=24, max_p=30):
    """Exact Appendix G (Note 000011) Jensen + negative-association upper bound on worst-user
    covered-digest expectation eps across U keys, each making q_s stateless signatures.
    Uses exact multinomial marginal Bin(q_s, 2^-H) and c(n) = min(1, n^k / 2^(k*a)) / 2^H.
    Returns (eps, log2_q_classical, log2_q_quantum) where q is where the bound reaches 1."""
    # Exact Poisson-like/Binomial marginal P(n_i = n) for one FORS key (M = 2^H keys, p0 = 2^-H):
    M = float(1 << H)
    lam = q_s / M
    # Compute exact Binomial(q_s, 2^-H) PMF for n = 0 .. N_tail using log-space (stable for q_s up to 2^40!)
    # log P(n) = lgamma(q_s+1) - lgamma(n+1) - lgamma(q_s-n+1) + n*log(p0) + (q_s-n)*log1p(-p0)
    p0 = 2.0 ** (-H)
    log_p0 = -H * math.log(2.0)
    log_1mp0 = math.log1p(-p0)
    lg_qs1 = math.lgamma(q_s + 1.0)
    N_tail = max(cap_N + 40, int(lam + 20 * math.sqrt(max(lam, 1.0)) + 40))
    pmf = []
    for n in range(N_tail + 1):
        if n > q_s:
            pmf.append(0.0)
        else:
            lp = lg_qs1 - math.lgamma(n + 1.0) - math.lgamma(q_s - n + 1.0) + n * log_p0 + (q_s - n) * log_1mp0
            pmf.append(math.exp(lp) if lp > -740 else 0.0)

    def c_val(n):
        if n == 0:
            return 0.0
        # Exact FORS coverage probability for one key hit n times: (1 - (1 - 2^-a)^n)^k / 2^H
        # Bounded above by min(1.0, (n * 2^-a)^k) / 2^H (we use the exact tighter (1 - (1-2^-a)^n)^k / 2^H,
        # which is nondecreasing in n so negative association applies verbatim!)
        p_leaf = -math.expm1(n * math.log1p(-(2.0 ** (-a))))
        return (p_leaf ** k) / M

    # Single-key mean covered fraction:
    mean_single = M * sum(pmf[n] * c_val(n) for n in range(1, len(pmf)))

    # Optimize (N_cap, p) per Appendix G: E[max(phi, C_1..C_U)] <= (phi^p + U*E[A^p])^(1/p) + U*E[B]
    base_floor = 2.0 ** (-(n_bits - 1))  # 2^(-(n-1)), e.g. 2^-127 for n=128
    r_term = 2.0 ** (-rho_bits)
    phi = max(0.0, base_floor - r_term)

    best_eps = float("inf")
    for N_cap in range(max(1, int(lam)), min(cap_N, len(pmf) - 1) + 1):
        # Tail E[B] = M * sum_{n > N_cap} pmf[n] * (c(n) - c(N_cap))
        c_cap = c_val(N_cap)
        eb = M * sum(pmf[n] * (c_val(n) - c_cap) for n in range(N_cap + 1, len(pmf)))
        if U * eb >= best_eps:
            continue
        # Independent-variable cumulants kappa_j = M * E[X^j] (upper-bounding central cumulants via raw moments
        # of non-negative X_i = c(min(n_i, N_cap)) since for compound Poisson/independent sum all Bell polynomials have >=0 coeffs!)
        # Actually compute exact moments E[A_ind^p] via raw moments of X_i using exact recursion for independent sum?
        # Even cleaner (matching App. G verbatim): E[exp(t*X_i)] = 1 + sum_{j>=1} E[X_i^j] t^j/j! <= exp(sum_{j>=1} E[X_i^j] t^j/j!),
        # so E[exp(t*sum X_i)] <= exp(sum_{j>=1} (M * E[X_i^j]) t^j/j!), whose t^p coefficient gives an EXACT upper bound on E[A^p]!
        kappas = [0.0]
        # Rescale by 1 / max(c_cap, 2^-n_bits) so every x_vals[n] <= 1.0 (zero float overflow!)
        scale = 1.0 / max(c_cap, 2.0 ** (-n_bits))
        x_vals = [c_val(min(n, N_cap)) * scale for n in range(len(pmf))]
        for j in range(1, max_p + 1):
            ej = sum(pmf[n] * (x_vals[n] ** j) for n in range(1, len(pmf)))
            kappas.append(M * ej)
        # Complete exponential Bell polynomials B_m(kappas[1..m]) = E[(A_scaled)^m] upper bound:
        B = [1.0] + [0.0] * max_p
        for m in range(1, max_p + 1):
            s = 0.0
            for j in range(1, m + 1):
                s += math.comb(m - 1, j - 1) * kappas[j] * B[m - j]
            B[m] = s
        phi_s = phi * scale
        for p in range(1, max_p + 1):
            lp1 = p * math.log(phi_s) if phi_s > 0 else float("-inf")
            lp2 = math.log(U) + math.log(B[p]) if B[p] > 0 else float("-inf")
            m_lp = max(lp1, lp2)
            if m_lp == float("-inf"):
                term_s = 0.0
            else:
                term_s = math.exp((m_lp + math.log(math.exp(lp1 - m_lp) + math.exp(lp2 - m_lp))) / p)
            cand = (term_s / scale) + U * eb + r_term
            if cand < best_eps:
                best_eps = cand

    # Appendix G Theorem (sigma = 0 for all-usable digests):
    #   Classical: q * eps <= 1  =>  q <= 1 / eps
    #   Quantum:   4 * q^2 * (2^(-n/2) + sqrt(eps))^2 <= 1  =>  q <= 1 / (2 * (2^(-n/2) + sqrt(eps)))
    log2_q_cl = -math.log2(best_eps)
    log2_q_qm = -math.log2(2.0 * (2.0 ** (-n_bits / 2.0) + math.sqrt(best_eps)))
    return {
        "mean_single_log2": math.log2(mean_single) if mean_single > 0 else float("-inf"),
        "eps_log2": math.log2(best_eps),
        "classical_bits": log2_q_cl,
        "quantum_bits": log2_q_qm,
    }

def sponge_indiff_bits(c_bits, adv=0.5):
    """Note 000094: tight quantum sponge indifferentiability advantage <= 15 * sqrt(q^3 / 2^c)."""
    # 15 * sqrt(q^3 / 2^c) = adv  =>  q^3 = (adv/15)^2 * 2^c
    return (c_bits + 2.0 * math.log2(adv / 15.0)) / 3.0

def quantum_collision_bht_bits(n_bits, log2_S):
    """Note 000095: T^2 * S >= 2^n (asymptotic exponent); ideal BHT query count vs memory S."""
    log2_T = max(n_bits / 3.0, 0.5 * (n_bits - log2_S))
    return log2_T

def self_test():
    # 1. Verify Note 000011 Appendix H DSPR inequalities & Grover tightness
    ds = verify_dspr_bounds()
    assert ds["classical_zero_root"] > 0.3068

    # 2. Calibrate Appendix G bound against SHRINCS published table in Note 000011 (H=45, k=10, a=13, q_s=2^40, U=2^27, rho=128):
    #    Note 000011 Appendix G reports: SHRINCS 2^40 @ U=2^27 -> 127.0 classical, 61.7 quantum!
    sh = app_g_fors_eps(H=45, k=10, a=13, q_s=1 << 40, U=1 << 27, n_bits=128, rho_bits=128)
    assert abs(sh["classical_bits"] - 127.0) < 0.05, sh
    assert abs(sh["quantum_bits"] - 61.7) < 0.05, sh

    # 3. Evaluate SLINCS / BLINCS Core Default [8,8,14](16,11) (H=30, k=16, a=11, q_s=10^9, rho=256) across U=1, 2^27, 10^15!
    sl_1 = app_g_fors_eps(H=30, k=16, a=11, q_s=10**9, U=1, n_bits=128, rho_bits=256)
    sl_27 = app_g_fors_eps(H=30, k=16, a=11, q_s=10**9, U=1 << 27, n_bits=128, rho_bits=256)
    sl_15 = app_g_fors_eps(H=30, k=16, a=11, q_s=10**9, U=10**15, n_bits=128, rho_bits=256)
    assert sl_1["classical_bits"] > 126.99 and sl_27["classical_bits"] > 126.99 and sl_15["classical_bits"] > 126.99
    assert sl_15["quantum_bits"] > 61.7

    # 4. Calibrate Note 000094 sponge indifferentiability against published table (SHAKE128 c=256 -> ~82, SHA3-256 c=512 -> ~167):
    b_256 = sponge_indiff_bits(256, 0.5)
    b_512 = sponge_indiff_bits(512, 0.5)
    assert 82.0 <= b_256 <= 83.0 and 167.0 <= b_512 <= 168.0, (b_256, b_512)

    # 5. Verify Note 000095 quantum collision memory tradeoff exponents:
    assert abs(quantum_collision_bht_bits(256, 0) - 128.0) < 1e-9
    assert abs(quantum_collision_bht_bits(256, 85.3333333) - 256.0 / 3.0) < 1e-5
    assert abs(quantum_collision_bht_bits(256, 40) - 108.0) < 1e-9
    print("qrom_bounds_auditor.py --self-test: PASS (App. H DSPR + App. G SHRINCS/SLINCS QROM + Note 000094/000095 verified!)")

def report():
    ds = verify_dspr_bounds()
    print("=== 1. Multi-Target SM-DSPR / DM-DSPR (Note 000011 App. H) ===")
    print(f"  Classical zero-advantage threshold : x <= {ds['classical_zero_root']:.5f} (> 0.30000)")
    print(f"  Lone odds at N = 32                : pi = {ds['lone_32']:.6f} <= 3/8 => r <= 3/5 => 32 q^2/N (SM), 16 q^2/N (DM)")
    print(f"  Grover tightness (N = 2^20)        : adv = {ds['grover_adv']:.3f} at {ds['grover_q_over_sqrtN']:.2f} sqrt(N) queries")

    print("\n=== 2. Direct QROM Multi-Key Unforgeability (Note 000011 App. G, 0 target-count loss) ===")
    profiles = [
        ("SHRINCS (H=45, 10x2^13, q_s=2^40, rho=128)",           45, 10, 13, 1 << 40, 1 << 27, 128, 128),
        ("SLINCS-128 Core [8,8,14](16,11) q_s=10^9 @ U=1",       30, 16, 11, 10**9,   1,       128, 256),
        ("SLINCS-128 Core [8,8,14](16,11) q_s=10^9 @ U=2^27",    30, 16, 11, 10**9,   1 << 27, 128, 256),
        ("SLINCS-128 Core [8,8,14](16,11) q_s=10^9 @ U=10^15",   30, 16, 11, 10**9,   10**15,  128, 256),
        ("SLINCS-128 Core [8,8,14](16,11) q_s=10^10 @ U=10^15",  30, 16, 11, 10**10,  10**15,  128, 256),
        ("SLINCS-128 [19,11](16,8) fail-soft 10^9 @ U=1",        30, 16,  8, 10**9,   1,       128, 256),
        ("SLINCS-128 [19,11](16,8) fail-soft 10^9 @ U=10^15",    30, 16,  8, 10**9,   10**15,  128, 256),
        ("SLINCS-128 [8](16,8) q_s=1 @ U=10^15",                  8, 16,  8, 1,       10**15,  128, 256),
        ("SLINCS-144 Core [8,8,14](16,12) q_s=10^9 @ U=10^15",   30, 16, 12, 10**9,   10**15,  144, 256),
        ("SLINCS-160 Core [8,8,14](16,13) q_s=10^9 @ U=10^15",   30, 16, 13, 10**9,   10**15,  160, 256),
    ]
    for name, H, k, a, qs, U, nb, rho in profiles:
        r = app_g_fors_eps(H, k, a, qs, U, nb, rho)
        print(f"  {name:52s} | 1-key={r['mean_single_log2']:6.1f}b | worst eps={r['eps_log2']:6.1f}b | Cl={r['classical_bits']:5.1f}b | Qm={r['quantum_bits']:4.1f}b")

    print("\n=== 3. Quantum Sponge Indifferentiability (Note 000094: 15*sqrt(q^3/2^c) = 1/2) ===")
    for nm, c in [("SHAKE128 / MiniSHAKE128 / Ascon-Hash256", 256), ("SHA3-256 / SHAKE256", 512)]:
        print(f"  {nm:40s} (c={c:3d}): 2^{sponge_indiff_bits(c):.2f} calls (inner-collision attack 2^{c/3:.2f}, old bound 2^{c/9:.2f})")

    print("\n=== 4. Quantum Collision Memory Lower Bound (Note 000095: T^2 * S >= N^(1-o(1))) ===")
    for log2_S in (0, 20, 40, 64, 85.33):
        print(f"  N=2^256, memory S=2^{log2_S:5.2f} bits -> T >= 2^{quantum_collision_bht_bits(256, log2_S):6.2f} queries")

def main():
    ap = argparse.ArgumentParser(description="QROM multi-target DSPR, multi-key signature, sponge & collision-memory auditor")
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
