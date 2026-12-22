# QROM Multi-Target, Multi-Key, Sponge, & Collision-Memory Bounds (`anthropics/crypto-notes` Synthesis)

This note integrates the relevant black-box QROM and collision-complexity theorems from Anthropic's [`crypto-notes`](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9) (`a9d52cd5`, Dec 22, 2026) into our cryptanalysis toolkit via [`tools/qrom_bounds_auditor.py`](../tools/qrom_bounds_auditor.py). Every bound below sits strictly at **Rung 4** (ideal-oracle / black-box random-function or random-permutation theorems) and complements—never replaces—our Rung 2–3 concrete white-box audits of `BLAKE3`, `SHA-256`, and `Keccak`.

---

## 1. Multi-Target SM-DSPR & DM-DSPR (`Note 000011`, Appendix H)

For a random function $H(P, T, m) \to Y$ ($|Y| = N \ge 32$, $|S| \ge N$, target message domain $|D| \ge N$) with hidden seed $P$, arbitrary classical collection requests in Stage 1 (each target's tweak unique), and $q$ total direct queries across both stages:

- **Classical:** $R - W \le (q + 1)/N$, and **$R \le W$ (zero advantage)** whenever $q + 1 \le 0.3 N$ (exact convexity root $1 - \ln 2 \approx 0.30685$).
- **Quantum (SM-DSPR):** $R - W \le 32 q^2 / N$, with **zero target-count loss** and **zero signature-count loss** (closing the 2019 SPHINCS+ Conjecture 16, Kudinov's SHRINCS Table 6 row, and Hülsing–Kudinov `2022/346` Table 1).
- **Quantum (DM-DSPR, 1-stage distinct keys):** $R - W \le 16 q^2 / N$.
- **Tightness:** Grover's search on $N = 2^{20}$ messages reaches advantage `0.292` in `1.23 √N` queries (`qrom_bounds_auditor.py --report`).
- **Scope boundary:** Requires $|D| \ge N$ (messages at least as long as the hash; shorter inputs break immediately with 0 queries) and models ideal random functions rather than concrete SHA-256/BLAKE3 internal structure.

---

## 2. Direct QROM Multi-Key Unforgeability Applied to `SLINCS` / `BLINCS` (`Note 000011`, Appendix G)

Appendix G proves direct QROM strong unforgeability across $U$ keys with distinct public seeds and independent uniform $n$-bit secret seeds for deterministic hash-based signatures satisfying five structural conditions (all five satisfied by `SLINCS` Core Default `[8, 8, 14](16, 11)` and `[8](16, 8)` with deterministic signing and antichain `WOTS-MT`, $\sigma = 0$, $\rho = 256$):
$$\mathrm{Adv}_{\text{cl}} \le q \varepsilon, \qquad \mathrm{Adv}_{\text{qm}} \le 4 q^2 \bigl(2^{-n/2} + \sqrt{\varepsilon}\bigr)^2,$$
where $\varepsilon = \mathbb{E}[\max(2^{-(n-1)}, C_1 + 2^{-\rho}, \dots, C_U + 2^{-\rho})]$ is bounded via Jensen + negative association (`qrom_bounds_auditor.py --report`):

| Profile ($q_s$ signatures/key, $U$ keys) | 1-Key FORS Mean | Worst-User $\varepsilon$ | Classical $\log_2 q$ | Quantum $\log_2 q$ |
|---|---:|---:|---:|---:|
| SHRINCS ($H{=}45$, $10{\times}2^{13}$, $q_s{=}2^{40}$, $U{=}2^{27}$) | $2^{-130.2}$ | $2^{-127.0}$ | `127.0 b` | `61.7 b` |
| **SLINCS-128 Core** $[8,8,14](16,11)$ ($q_s{=}10^9$, $U{=}10^{15}$) | $2^{-143.5}$ | $2^{-127.0}$ | **`127.0 b`** | **`61.7 b`** |
| **SLINCS-128** $[8](16,8)$ ($q_s{=}1$, $U{=}10^{15}$) | $2^{-136.0}$ | $2^{-127.0}$ | **`127.0 b`** | **`61.7 b`** |
| **SLINCS-128** $[19,11](16,8)$ 100%-amnesia fail-soft ($q_s{=}10^9$, $U{=}1$ / $10^{15}$) | $2^{-95.7}$ | $2^{-95.7}$ / $2^{-86.4}$ | `95.7 b` / `86.4 b` | `46.9 b` / `42.2 b` |
| **SLINCS-144 Core** $[8,8,14](16,12)$ ($q_s{=}10^9$, $U{=}10^{15}$) | $2^{-159.4}$ | $2^{-143.0}$ | **`143.0 b`** | **`69.7 b`** |
| **SLINCS-160 Core** $[8,8,14](16,13)$ ($q_s{=}10^9$, $U{=}10^{15}$) | $2^{-175.4}$ | $2^{-159.0}$ | **`159.0 b`** | **`77.7 b`** |

**Operational pitfalls (`Note 000011`, Ch. 13 & App. J):** Reusing one secret seed across two different tree prunings breaks a shared top-layer OTS leaf in median $2^{29}$ hashes (~20 sigs each), and two signers searching `WOTS+C` counters in different orders break a shared key in median $2^{39}$–$2^{42}$ hashes (~14 sigs each). `SLINCS` eliminates both classes by using deterministic counter-free `WOTS-MT` and isolating distinct `shape4` configurations under `0xE:4 / 0xE:1 / 0xE:0` `master_seed` derivation.

---

## 3. Quantum Sponge Indifferentiability & Collision-Memory Floors (`Notes 000094, 000095, 000100, 000101`)

- **Quantum sponge indifferentiability (`Note 000094`, Lean 4.34.1):** Advantage against an ideal-permutation sponge with capacity $c$ is at most $15\sqrt{q^3 / 2^c}$—reaching `1/2` at **`2^{82.06}` calls** for `SHAKE128` / `MiniSHAKE128` / `Ascon-Hash256` ($c = 256$, vs. Alagic et al.'s `2^{28.44}`) and **`2^{167.40}` calls** for `SHA3-256` / `SHAKE256` ($c = 512$, vs. `2^{56.89}`), matching the $2^{c/3}$ quantum inner-collision attack up to constants. This confirms that Rule `W1` ($c \ge 2N$) holds tight even against QROM distinguishers, while white-box attacks on the concrete permutation (such as our live 6/12-round Door 3 zero-sum cubes on `Keccak`) remain strictly outside the ideal-permutation model.
- **Quantum collision memory lower bound (`Note 000095`, Lean 4.34.1):** Every black-box quantum collision finder using $T$ queries and $S$ total qubits + classical bits satisfies $T^2 S \ge N^{1 - o(1)}$, proving that BHT's $N^{1/3}$ speedup requires proportional memory ($S \approx N^{1/3}$) and that low-memory quantum computers achieve no asymptotic speedup over classical Pollard rho ($N^{1/2}$).
- **Precomputation & quantum advice on Merkle–Damgård (`Notes 000100, 000101`):** Classical $S$-bit advice over $B$-block messages satisfies the STB bound $\tilde{O}(STB/N + T^2/N)$ across broad regimes; quantum $S$-qubit advice and quantum queries **add** ($S + T$) rather than multiply ($ST$) up to $N^{o(1)}$.
- **Stateless hash-signature floors (`Note 000012-pq-zcash`):** Any stateless random-oracle signature with polynomial signing and $2^{\Omega(\lambda)}$ budget needs $\Omega(\lambda^2 / \log^2 \lambda)$ verifier queries and (for deterministic verifiers) $\Omega(\lambda^3 / \log^2 \lambda)$ signature bits (`plain-signature-floors.md`), with practical reply floors of `1.3–5.7 kB` for SPHINCS+-style value-revealing signers (`hash-signer-reply-floor.md`).

**Reproduce:** `python3 tools/qrom_bounds_auditor.py --self-test --report`
