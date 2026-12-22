# Ideal-Oracle QROM, Sponge, & Collision-Memory Bounds (`anthropics/crypto-notes` Reference Note)

This note catalogs relevant ideal-oracle (Rung 4) theorems from Anthropic's [`crypto-notes`](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9) (`a9d52cd5`, Dec 22, 2026) alongside numerical regression checks in [`tools/qrom_bounds_auditor.py`](../tools/qrom_bounds_auditor.py).

**Verification & cost-model boundaries (explicit):**
1. External Lean 4.34.1 proofs in `anthropics/crypto-notes` are separate developments from this repository's Lean modules and `drat-trim` receipts; `qrom_bounds_auditor.py` is a floating-point numerical regression script, not a formal certificate.
2. **Sequential depth-unbounded QROM query counts are not quantum security bits:** where an $O(q^2/B)$ upper bound crosses `1` does **not** halve real quantum security. Grover search does not parallelize linearly ($P$ processors at depth $D$ achieve $O(P \cdot D^2)$ work, not $(PD)^2$: Zalka 1999; Bernstein SHARCS 2009; NIST `MAXDEPTH`).
3. Every result below sits strictly at **Rung 4** (ideal random functions/permutations) and complements—never replaces—our concrete Rung 2–3 white-box audits of `BLAKE3`, `SHA-256`, and `Keccak`.

---

## 1. Ideal-RO Multi-Target `SM-DSPR` & `DM-DSPR` (`Note 000011`, App. H)

For an ideal random function $H(P, T, m)$ with range cardinality $B \ge 32$, target-length message domain $|\mathcal{D}| \ge B$, at least $B$ uniform seeds, hidden uniform seed during classical stage-1 collection (each target's tweak appearing in no other collection request), seed disclosure before stage 2, and $q$ total direct oracle queries:

- **Classical (`SM-DSPR`):** $\max(0, p_{\mathrm{right}} - p_{\mathrm{wrong}}) \le (q + 1)/B$, and `0` whenever $q + 1 \le 0.3 B$ (sufficient envelope $2 e^{x-1} - 1 \le 0$ for $x \le 1 - \ln 2 \approx 0.30685$).
- **Quantum (`SM-DSPR`):** $\max(0, p_{\mathrm{right}} - p_{\mathrm{wrong}}) \le 32 q^2 / B$ with no explicit multiplicative target-count factor (matching Conjecture 16 of BHKNRS19 in the ideal-RO model).
- **Quantum (`DM-DSPR`, separate one-stage game):** $\le 16 q^2 / B$.
- **Scope:** Ideal random-oracle model only; does not address concrete hash structure or the standard-model adaptive-opening game `SM-oPRE`.

---

## 2. Related Work: Deterministic Multi-Key QROM & Reuse Measurements (`Note 000011`, App. G, Ch. 13, App. J)

- **Appendix G (*Strong unforgeability over many keys*, external Lean 4.34.1):** Proves multi-key QROM bounds ($q\varepsilon$ classical, $4q^2(\sqrt{\sigma} + 2^{-64} + \sqrt{\varepsilon})^2$ sequential QROM) for deterministic hash-based signers with fixed distinct public seeds, 128-bit secret seeds, and explicitly key-named single-RO interfaces (instantiated for SHRINCS at $U = 2^{27}$: classical crossing $2^{127.0}$, sequential depth-unbounded QROM crossing $2^{61.7}$ — a vacuousness crossing of the query bound, not a parallel/MAXDEPTH quantum work factor). **Does not apply directly to hedged `SLINCS`**, which uses fresh `opt_rand` signing randomness and a three-call composed `H_MSG`.
- **Empirical reuse hazards (Ch. 13 & App. J):** Reusing one secret seed across two different hypertree prunings collides on a top-layer one-time leaf in ~20 signatures (median $2^{29}$ hashes); two signers sharing a seed while scanning `WOTS+C` counters in different orders collide in ~14 signatures (median $2^{39}$–$2^{42}$ hashes). Reinforces deterministic counter-free `WOTS-MT` and cross-shape seed isolation.

---

## 3. Quantum Sponge Indifferentiability, Collision Memory, & Stateless Floors (`Notes 000012, 000094, 000095`)

- **Quantum sponge indifferentiability (`Note 000094`, external Lean 4.34.1):** Advantage against an ideal-permutation sponge of capacity $c$ is at most $15\sqrt{q^3 / 2^c}$ — crossing `1/2` at $q \approx 2^{82.06}$ calls for $c = 256$ (`SHAKE128` / `MiniSHAKE128` / `Ascon-Hash256`) and $q \approx 2^{167.40}$ calls for $c = 512$ (`SHA3-256` / `SHAKE256`), matching the $2^{c/3}$ quantum inner-collision threshold up to constants. Concrete permutation attacks (such as our Door 3 zero-sum cubes on `Keccak`) remain outside the ideal-permutation model.
- **Quantum collision memory lower bound (`Note 000095`, external Lean 4.34.1):** Every black-box quantum collision finder using $T$ queries and $S$ total qubits plus classical bits satisfies $T^2 S \ge B^{1 - o(1)}$, showing that BHT's $B^{1/3}$ query exponent requires proportional memory ($S \approx B^{1/3}$) and reinforcing physical memory-cost analyses (Bernstein 2009 SHARCS).
- **Stateless signature floors (`Note 000012-pq-zcash`):** Stateless RO signatures (polynomial Sign, $2^{\Omega(\lambda)}$ budget) require $\Omega(\lambda^2 / \log^2 \lambda)$ verifier queries and (for deterministic verifiers) $\Omega(\lambda^3 / \log^2 \lambda)$ signature bits (`plain-signature-floors.md`), with practical reply floors of `1.3–5.7 kB` for value-revealing signers (`hash-signer-reply-floor.md`); `hash-signer-many-keys.md` studies selectively widening secret/intermediate "inner values" while keeping outer nodes short in a distinct hash-based signer.

**Reproduce regression checks:** `python3 tools/qrom_bounds_auditor.py --self-test --report`
