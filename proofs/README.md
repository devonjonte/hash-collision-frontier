# Lean 4.34.1 Proof Modules (`proofs/`)

All **31 Lean 4.34.1 modules** in this directory compile with **zero `sorry`**, **zero `native_decide`**, and **zero external packages (`mathlib`-free)**, using only standard Lean core axioms (`propext`, `Quot.sound`, `Classical.choice`).

Verify any single file in seconds:
```bash
lean proofs/UnifiedCryptanalysisTheory.lean
```
Or verify the baseline defensive cover (`D1`–`D6`) and calibration gate:
```bash
./verify_all.sh --board
```

## Quick Index by Research Question (Copy-Paste Commands)

| If you want to verify... | Command |
|---|---|
| **All 11 distinct unified cross-family collision laws** (MSB Cliff + `adp^⊕≤1/2`, ARX/SHA-2 Pinch Law, 2×2 QD automaton, involution zero-sum, $\chi_5$ degree, 4-step peel, Diagonal-Fold Barrier) | `lean proofs/UnifiedCryptanalysisTheory.lean` |
| **Goldzweig's 3-round `BLAKE3` collision & 4-round structural barriers** (`arx_round_msg_injective`, `R2+R3` folded witness, `D3`/`D6` covers) | `lean proofs/Spec.lean && lean proofs/Blake3R4Weaknesses.lean && python3 tools/blake3_signed_sat_auditor.py --self-test` |
| **`SHA-256` 39-step MSB carrier tail & 40-step `L = 9, 10` walls** (`L_min = 9`, `q = 14`, `GF(2)` transition, `K_31-NAF5` witness) | `lean proofs/Sha2ScheduleAndRecords.lean && python3 tools/sha2_tail_auditor.py --self-test` |
| **`SHA3-256` / `TurboSHAKE128` 3-round concrete-pair impossibility & 7r distinguisher** (`(K, V)` affine hull, `χ_5` linearization, `50/50` 2-bit `ker(θ)` orbits) | `lean proofs/Chi5DerivativeLinearization.lean && lean proofs/Keccak.lean && python3 tools/sha3_w_inf_auditor.py --self-test` |
| **Baseline structural-cover board (`D1`–`D6`)** | `./verify_all.sh --board` |

---

## 1. Unified Cross-Family Collision Theory

| Module | Theorems | Scope |
|---|---:|---|
| [`UnifiedCryptanalysisTheory.lean`](UnifiedCryptanalysisTheory.lean) | 12 | **Start here.** Master theorems organizing 30+ findings across `BLAKE2/3`, `SHA-256/512`, and `Keccak` into 3 mechanisms: complete all-width **MSB-Cliff & `adp^⊕ ≤ 1/2` Dichotomy**, all-width **ARX + SHA-2 Step-Rigidity Pinch Law**, all-$n$ $2\times 2$ quasidifferential automaton (Wallén + Lipmaa–Moriai), bijection involution zero-sum vs. $4/3$ & $16/9$ geometric hulls, Midpoint-PNB $2^{k-1}\times$ optimality, $\chi_5$ unbiased-partner & $\deg(\Delta A_r)=2^{r-2}-2$, 4-step `W`-free peel, Diagonal-Fold Coupling Barrier, $\sigma_0$ fixed points & coupled-carry zero-crossing, plus keyed-wrapper `MiniSHAKE128` 7-clique and Prime-31 `Pack_2` laws. |
| [`Wave3SymmetricBarriers.lean`](Wave3SymmetricBarriers.lean) | 13 | Wave-3 `BLINCS-128 vNext` barriers: `Mix64++` `(1+y^8)` fixed-point refutation, `Mix64*` bijection & 1-child SIMD cancel, Keccak Door 2 (`rot=24`) & Door 3, 3-call `Hedged-1-NMAC`, `H<=40` `VK`, and `AuditKey`. |
| [`KeccakDoor3Universal.lean`](KeccakDoor3Universal.lean) | 7 | **NEW — Universal Keccak Pigeonhole Door 3 Law (`Keccak-f[25w]`, all `w`):** `gcd(3,5)=1` distinct `π`-rows, `m ≥ 6` Pigeonhole force, `χ₀` distinct-row zero cross-term, `(2,7)+(4,9)` `2w` `deg-1` vars (`128` on `f[1600]` `64 B` → `7/12`r `2^65`; `64` on `f[800]` `32 B` → live `6/12`r `2^33`), binary `k ≤ 2` contrast, and Grassmann linear-mixer barrier. |

---

## 2. `BLAKE3` & `BLAKE2` (`ARX`)

| Module | Theorems | Scope |
|---|---:|---|
| [`Blake3.lean`](Blake3.lean) | 36 | Concrete `BLAKE3` / `BLAKE2s` / `BLAKE2b` collision & near-collision witnesses (incl. `56.9 s` 2-round `R2+R3` `{2,3,11,13}` folded re-collision witness, `1.5r` `62v63B`, `2.0r` `238/256`, `2.5r` `181/256`, `BLAKE2b` `1.5r` full-state & `Δb=Δd=0` resonance), D7 `m ≠ 0` `G`-cancellation iff laws, and `2^{256}`/`2^{384}` fold preimage uniqueness. |
| [`Blake3R4Weaknesses.lean`](Blake3R4Weaknesses.lean) | 6 | All-width, all-rotation ARX master theorems (`BLAKE3`, `BLAKE2s`, `BLAKE2b`, `ChaCha`): quarter-round rigidity, `arx_round_msg_injective` (no 1-round full-512b re-collision for any support), 4-diagonal fold-partner injectivity, 32 B fold vs. 64 B XOF hidden-state separation, and 4-round diffusion/rotational/order-8-slide defenses. |

---

## 3. `SHA-256` & `SHA-512` (`ARX-Boolean`)

| Module | Theorems | Scope |
|---|---:|---|
| [`Sha2ScheduleAndRecords.lean`](Sha2ScheduleAndRecords.lean) | 49 | All-width `σ_1` bijectivity, `16`-zero rigidity, `q = 14` forced re-ignition, local-collision floor `L_min = 9`, `r39 → r40` `GF(2)` phase transition (`W_0 = MSB`), `K_31-NAF5` `21`-round concrete tail witnesses, `s_0` fixed-point `tz` ceilings, and `24`-step `SHA-256` / `21`-step `SHA-512` full-collision witnesses. |
| [`Sha2DoubleClaw.lean`](Sha2DoubleClaw.lean) | 8 | All-width 9-step standard-IV connector, `E[5..7]`-neutral bit absorption (`3w + (w - hw(ΔE_9))` simultaneous neutral bits), exact `ΔW_16, ΔW_17` preservation, and `r40` `q=15, s=17` tail impossibility. |

---

## 4. `SHA-3` & `Keccak` (`Quadratic Sponge`)

| Module | Theorems | Scope |
|---|---:|---|
| [`Keccak.lean`](Keccak.lean) | 57 | All-width `(K, V)` affine-hull soundness, `χ_5` Row-0 `10/32` valid patterns, exhaustive all-$2^{1600}$-pair 3-round `SHA3-256` collision impossibility for all `50/50` 2-bit `ker(θ)` orbits + `cyc[0,6]` + `cyc8[17]`, unique `1/50` miracle orbit `(3,1)+(3,4)` (`7/12r` deterministic `TurboSHAKE128` distinguisher), `4r` `SHA3-256` / `5r` `249/256` witnesses, `6r` half-lane symmetry, and same-column `θ`-cancellation. |
| [`Chi5DerivativeLinearization.lean`](Chi5DerivativeLinearization.lean) | 9 | Universal `χ_5` derivative linearization (`hw(dx) ≥ 2` linearizes all `5/5` bits), `31/31` nonzero `dy` `DDT=4` affine preimage coverage, and the `640`-D `A_1` constant-space obstruction. |

---

## 5. Community Contributions (16 Modules by `@0xplemonade`, PRs `#3`–`#14`+)

All 16 modules below were contributed by `@0xplemonade` and kernel-verified under pinned Lean 4.34.1 (zero `sorry`, zero `native_decide`):

| Family | Module | Theorems | Scope |
|---|---|---:|---|
| `BLAKE3` | [`Blake3R3RotSlideAndSignLaws.lean`](Blake3R3RotSlideAndSignLaws.lean) | 58 | `r = 3` cyclic column-rotation schedule consistency, slide/`cv[7]` invariants, and `w10` 4-sign laws (PR `#12`). |
| `BLAKE3` | [`Blake3R2MsbEraserAndFactP.lean`](Blake3R2MsbEraserAndFactP.lean) | 10 | All-even-width ($w = 2r_1$) probability-1 Round-2 full-state MSB eraser across all 8 `G`-calls (`512/512` at $w=32$; `1024/1024` at $w=64$). |
| `BLAKE3` | [`Blake3FoldAndParityObstructions.lean`](Blake3FoldAndParityObstructions.lean) | 5 | Exact fold-parity obstructions on 32-byte folded `BLAKE3`. |
| `BLAKE3` | [`Blake3ArxC3Algebra.lean`](Blake3ArxC3Algebra.lean) | 14 | Exact ARX `C3` modular/XOR algebraic identities. |
| `SHA-256` | [`Sha256R39SuperconductorBit13AndD11.lean`](Sha256R39SuperconductorBit13AndD11.lean) | 117 | `R = 39` `b = 31` 9-word closure, `GF(2)` `|S17*|` rank-cap certificates, Superconductor, `xA10 = 0x2000`, and `D11` algebra (PR `#13`). |
| `SHA-256` | [`Sha256R39M9AdjointAndE8HyperAlgebra.lean`](Sha256R39M9AdjointAndE8HyperAlgebra.lean) | 21 | `R = 39` `M9/REV3` adjoint and `E8-HYPER` differential algebra (PR `#13`). |
| `SHA-256` | [`Sha256R39Q2bAlgebra.lean`](Sha256R39Q2bAlgebra.lean) | 17 | 39-step `Q2b` message-schedule algebraic relations (paired with [`docs/Q2B_R39_OPEN_PROBLEM.md`](../docs/Q2B_R39_OPEN_PROBLEM.md) & [`datasets/q2b_r39_and_dead_ends.json`](../datasets/q2b_r39_and_dead_ends.json), PR `#14`). |
| `SHA-256` | [`Sha256R39ModeCAndStep17Barriers.lean`](Sha256R39ModeCAndStep17Barriers.lean) | 16 | `R = 39` `< 80 g` Mode-C quotient collapse, opposite-sign Step-17 conservation vs. `T2_12`, `nw17L[31]` R19 MSB guard, `0xC0` coset lock, `EL15[2]` bit-2 masking, `0x14044aa8` commutator, & `W16` bit-9 parity wall (paired with [`docs/R39_SUB80_OPEN_PROBLEM.md`](../docs/R39_SUB80_OPEN_PROBLEM.md) & [`datasets/sha256_r39_sub80_barriers_and_dfas.json`](../datasets/sha256_r39_sub80_barriers_and_dfas.json)). |
| `SHA-256` | [`Sha256R40QuotientAndObstructions.lean`](Sha256R40QuotientAndObstructions.lean) | 16 | 40-step `SHA-256` quotient obstructions. |
| `SHA-256` | [`Sha256QuotientAndGaugeBijection.lean`](Sha256QuotientAndGaugeBijection.lean) | 11 | Quotient & gauge bijections on `SHA-256` round transitions. |
| `SHA-256` | [`Sha256ExpansionBijectionAndExtensionBarriers.lean`](Sha256ExpansionBijectionAndExtensionBarriers.lean) | 15 | Message-expansion bijections and extension barriers. |
| `SHA-256` | [`Sha2WeirdTransformationsAndClaws.lean`](Sha2WeirdTransformationsAndClaws.lean) | 11 | Non-standard `SHA-2` claw & schedule transformations. |
| `SHA-256` | [`Sha256RotationEquivarianceAndBidirectionalInvariants.lean`](Sha256RotationEquivarianceAndBidirectionalInvariants.lean) | 22 | Rotation equivariance and bidirectional step invariants. |
| `SHA-256` | [`Sha256KShiftSameCVBarriers.lean`](Sha256KShiftSameCVBarriers.lean) | 7 | Same-CV round-constant shift barriers. |
| `SHA-256` | [`Sha256NoetherMod15.lean`](Sha256NoetherMod15.lean) | 20 | Exact `mod 15` conserved algebraic invariants on `SHA-256`. |
| Shared | [`Gc2BitSound.lean`](Gc2BitSound.lean) | 11 | Bit-soundness lemmas for 2-bit modular/XOR gate covers. |

---

## 6. Shared Specs, Cover Board (`D1`–`D6`), & Companion Applications

| Module | Theorems | Scope |
|---|---:|---|
| [`Spec.lean`](Spec.lean) | — | Reference specifications for `SHA-256`, `BLAKE3` (incl. multi-block `blakeChunkBytes` + compile-time Calibration Gate checking `@omergoldz`'s 129 B 3-round collision), and `SHA3-256`. |
| [`Encoding.lean`](Encoding.lean), [`Permutation.lean`](Permutation.lean), [`Frontier.lean`](Frontier.lean) | 24 | Baseline two-layer structural cover board (`SHA-256: D1→D2`, `BLAKE3: D3→D6`, `SHA3-256: D4→D5`), checked by `./verify_all.sh --board`. |
| [`BigThreeSafety.lean`](BigThreeSafety.lean) & [`SlhDsaAttacks.lean`](SlhDsaAttacks.lean) | 25 | Companion applications ([`COMPANION_APPLICATIONS.md`](../COMPANION_APPLICATIONS.md)): Rung-4 mode proofs (MD length extension, `HMAC`, `BLAKE3` flags/counters, Merkle/Bao depth, dual-hash combiners) and 11-family keyed hash-wrapper audits. |
