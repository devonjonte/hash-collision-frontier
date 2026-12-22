# `hash-collision-frontier`

Machine-checked proofs (**31 standalone Lean 4.34.1 modules**, zero external dependencies / zero `mathlib`), **289 independently checked `drat-trim` SAT/UNSAT certificates**, and reproducible **Python / C / C++20 OpenMP** cryptanalysis tools for reduced-round collision attacks, Wave-3 symmetric interface barriers (`Mix64*` full-arity `ker(R0_Col)` & 19 signed-modular `adp^⊕` bounds, 3-call `Hedged-NMAC`, Keccak Doors 2 & 3 incl. the Universal Pigeonhole Door 3 Law — live `18.3 s` `6/12`r `MiniSHAKE128` 2-child `32 B` `800/800` & `19.5 s` `6/12`r `TurboSHAKE128`/`SHA3-256` 3-child `48 B` `1600/1600` zero-sum cubes — `Epoch-Pinned` `SubtreeCache + SlotFilter` & `AuditKey`), Wallén linear-hull barriers (`BLAKE3` `0.5r/1.0r+Fold`), `BLAKE3-r3` shorter-than-129 B twins & `1,529/1,529` real-`IV[5]` UNSAT census, and `< 78 g` `(1, 1, 1)` `SHA-256 R=39` non-minimal crown cryptanalysis (`xE17 = 0x01083801`, verified 21r witness) on **`BLAKE3` / `BLAKE2`**, **`SHA-256` / `SHA-512`**, and **`SHA-3` / `Keccak`** (`SHA3-256`, `SHAKE128`, `TurboSHAKE128`, `MiniSHAKE128`).

---

## Current Reduced-Round Collision Frontier (At a Glance)

| Hash Family | Best Real-IV Full Collision | Verified Local Witnesses | Strongest Machine-Checked Barriers (Lean 4 / `drat-trim`) | Start Here |
|---|---|---|---|---|
| **`BLAKE3`** (`7r`) | **`3.0r`** (`129 B`, `@omergoldz`, Dec 2026 — checked in `Spec.lean`; 1-block real-IV `0fff_1001` solves `128/256` in `17.3 s`) | `2r` folded re-collision witness on Goldzweig's 4-word support `{2,3,11,13}` (`56.9 s`); `1.5r` 1-block full; `2.0r` `238/256`; `2.5r` `181/256` | **Rung 3:** `4r` `{2,3,11,13}` full-512b re-collision `UNSAT`; joint diagonal `G_5×G_7` `2r` exact floor `hw ≥ 1`. **Rung 2:** 3-state signed-modular `adp^⊕` with free `Δblen/Δflags/Δctr` (`R0`-exempt only: `3r=5b`, `3.5r=8/10b`, `4r=12/15b`; **`R0+R1_Col`-exempt** per Rule #3: `3r=2b`, `3.5r=4b`, `4r=8b` free-CV+meta / `9b` same-len); exhaustively sound (`128/128` 32-bit `G` checked) active-`G` floors (`4r ≥ 9/32`, `7r ≥ 16/56`, `10r ≥ 22/80`); all-width single-round message injectivity & Prob-1 R2 MSB Eraser *(Rung 1 `r0_charged`: `4r≥23b`, `4.5r≥26b`, `5r≥26b`)* | [`BLAKE3_R4_WEAKNESS_AUDIT.md`](BLAKE3_R4_WEAKNESS_AUDIT.md) · [`POSTMORTEM_BLAKE3_R3.md`](POSTMORTEM_BLAKE3_R3.md) |
| **`SHA-256`** (`64s`) | `31s` practical / `39s` ordinary `< 2^{128}` (`82.49g`, `@dariolina`/`@lamb356`/`@Jbenisek`) · **`41s–42s` SFS broken** (`FUSE-28/29`, `@Jbenisek` et al.) | `24s` full ordinary (`2^{128}` family); 39-step MSB carrier tail `2^{-67.72}` (`NAF = 5`, `0/128` dead classes, `Steps 10..17 SAT` in `0.05 s`) | **Rung 3:** 40-step `L = 9, 10` top-bit (`b ∈ 23..31`) `UNSAT`; exact 39- & 40-step global NAF schedule optima (`drat-trim`). **Rung 2:** all-width local-collision floor `L_min = 9`, quiet-zone cap `q = 14`, `39s→40s` `GF(2)` transition (`W_0 = MSB`), 4-step schedule-free digest peel | [`GUIDE.md`](GUIDE.md) §2 · `tools/sha2_tail_auditor.py` |
| **`SHA-512`** (`80s`) | `31s` practical / `39s` `< 2^{128}` | `21s` full ordinary; `22s` `502/512` near-collision; `31s` distinguisher (`22.6σ`) | **Rung 3:** 40-step `L = 9` (`b ∈ 44..63`) & `L = 10` (`b ∈ 42..63`) `UNSAT`; `0/128` `σ_1` `NAF 1→1` transitions (`12.3×` harder cascades than `SHA-256`). **Rung 2:** `σ_0` fixed-point trailing-zero ceiling `tz ≤ 7` | [`GUIDE.md`](GUIDE.md) §2 · `tools/sha2_naf_schedule_sat.py` |
| **`SHA3-256`** (`24r`) / **`TurboSHAKE128`** (`12r`) | `5r` practical / `6r` `< 2^{128}` | `4r` `SHA3-256` (`2^{31}` family); `5r` `249/256`; `6r` `11/256` deterministic; `7/12r` `TurboSHAKE128` 1-pair `100%` deterministic | **Rung 2–3:** all `272.73B` states `1 ≤ hw(ΔA_4) ≤ 4` excluded (`hw(ΔA_4) ≥ 5`); exact 3-round `W = ∞` floor `hw(ΔB_4) ≥ 3`; all `50/50` 2-bit `ker(θ)` orbits + `cyc[0,6]` + `cyc8[17]` proved 3-round concrete-pair impossible over all `2^{1600}` states | [`GUIDE.md`](GUIDE.md) §3 · `tools/sha3_w_inf_auditor.py` |

*Notation:* `r` = rounds (`BLAKE`/`Keccak`), `s` = steps (`SHA-2`), `hw` = Hamming weight, `NAF` = signed non-adjacent form, `adp^⊕` = additive-to-XOR differential probability, `UNSAT` = independently verified unsatisfiable (`drat-trim`), `Rung 1–4` = evidence scope defined below.

---

## 30-Second Quickstart

```bash
# 1. Verify the core Lean 4.34.1 proofs & Goldzweig 3-round BLAKE3 calibration gate (no SAT solver needed):
./verify_all.sh --board
lean proofs/UnifiedCryptanalysisTheory.lean

# 2. Run all offline Python tool self-tests + Goldzweig r=3 audit (official KATs, 4,001 concrete G checks, witnesses):
./verify_all.sh

# 3. Optional: replay live drat-trim UNSAT certificates (requires kissat or cadical + drat-trim):
python3 tools/blake3_signed_sat_auditor.py --audit-r0free --drat-dir /tmp/drat
python3 tools/sha2_naf_schedule_sat.py --r40-L9-bit 31 --drat-out /tmp/r40_b31.drat
python3 tools/sha3_w_inf_auditor.py --audit-a4-zwin 9 --max-hw 5 --drat-out /tmp/a4_hw5.drat
```

---

## Canonical 4-Rung Evidence Ladder (Anti-Overclaiming Discipline)

Following our candid postmortem of `@omergoldz`'s 3-round `BLAKE3` break ([`POSTMORTEM_BLAKE3_R3.md`](POSTMORTEM_BLAKE3_R3.md)), every defensive bound in this repository is labeled on one shared ladder from narrowest to broadest scope, paired with an explicit **Escape-Hatch Ledger** and **Known-Attack Calibration Gate**:

1. **Rung 1 — Search-Model Pruning:** Heuristic attack templates (e.g., XOR `xdp^+`, Markov independence, word subsets). Useful for pruning searches; easily sidestepped by changing difference algebra (as Goldzweig's signed-modular 3r `BLAKE3` collision demonstrated).
2. **Rung 2 — Structural & Sound Over-Approximation Barriers:** Algebra-agnostic component laws and sound SAT lower bounds (`D1–D6`, active-`G` bounds, exact 3-state signed-modular `adp^⊕` `drat-trim` bounds, Keccak `(K, V)` affine-hull walls, all-width `SHA-2` `L_min = 9` / `q = 14`).
3. **Rung 3 — Exact Concrete-Pair `UNSAT` & Verified Witnesses:** Bit-exact non-existence over the true primitive equations with zero Markov proxy (`g5g7-2r-floor`, `BLAKE3-r4 {2,3,11,13}` full-512b `UNSAT`, `SHA2-r40` `L=9/10` top-bit walls) plus kernel-verified concrete collision/near-collision witnesses.
4. **Rung 4 — Outer-Mode / Black-Box Reductions:** Provable mode guarantees assuming an ideal inner primitive (`BigThreeSafety.lean`: length extension, `HMAC`, `BLAKE3` flags/counters, Merkle/Bao depth, dual-hash combiners), complemented by calibrated 64-core empirical sweeps.

---

## Navigation Map

### Track 1 — Core Reduced-Round Hash Collisions (Start Here)
| Document | What You Get |
|---|---|
| **[`UNIFIED_THEORY.md`](UNIFIED_THEORY.md)** · **[8-page PDF](https://devonjonte.github.io/blincs-paper/UNIFIED_CRYPTANALYSIS_THEORY.pdf)** | **3-Phase Collision Anatomy & 3 Organizing Mechanisms** synthesizing 30+ discoveries across `BLAKE2/3`, `SHA-256/512`, and `Keccak` into **11 distinct Lean 4.34.1 Master Theorems** (`proofs/UnifiedCryptanalysisTheory.lean`). |
| **[`GUIDE.md`](GUIDE.md)** | Deep per-family field guide: proved dead ends (with exact hypotheses), concrete collision/near-collision records, and highest-leverage open attack vectors for `BLAKE3`, `SHA-256`/`SHA-512`, and `SHA3-256`/`TurboSHAKE128`. |
| **[`POSTMORTEM_BLAKE3_R3.md`](POSTMORTEM_BLAKE3_R3.md)** · **[`< 129 B` Audit](docs/BLAKE3_R3_SHORTER_BARRIER_2026_12_22.md)** | Complete trace and 5 modeling-gap analysis of `@omergoldz`'s 129 B 3-round `BLAKE3` collision, reverse 3-stage SAT decoupling (`56.9 s` `R2+R3` witness), 7 new `FREE-CV` Goldzweig-identity twins, `1,529/1,529` real-`IV[5]` UNSAT census, and the 4-Rung Ladder rules. |
| **[`BLAKE3_R4_WEAKNESS_AUDIT.md`](BLAKE3_R4_WEAKNESS_AUDIT.md)** · **[QROM & Collision Bounds](docs/QROM_AND_COLLISION_BOUNDS_SYNTHESIS.md)** | 4-round `BLAKE3` defensive audit (collisions, DL, cubes, `RX`, slide) plus Rung-4 QROM multi-target `SM-DSPR`, multi-key `SLINCS`/`SHRINCS` bounds, quantum sponge indifferentiability, & collision-memory floors (`anthropics/crypto-notes`). |

### Track 2 — Machine-Checked Proofs, Tools, & Datasets
| Path | What You Get |
|---|---|
| **[`proofs/README.md`](proofs/README.md)** | Categorized index of all **28 Lean 4.34.1 modules** (core theory, per-family proofs, and **15 community modules** contributed by `@0xplemonade` across PRs `#3`–`#14`, plus [`docs/Q2B_R39_OPEN_PROBLEM.md`](docs/Q2B_R39_OPEN_PROBLEM.md)). |
| **[`tools/README.md`](tools/README.md)** | One-table **Tool Chooser** + cryptanalytic recipes (`_sat_core.py`, ARX/SHA-2/Keccak SAT certifiers, reverse decoupled solvers, bilinear connectors, OpenMP sweepers). |
| **[`datasets/drat_receipts.tsv`](datasets/drat_receipts.tsv)** & `datasets/*.json` | **289 independently checked `drat-trim` `s VERIFIED` certificates** with exact reproducible commands, plus machine-readable bound/witness JSON archives. |

### Companion Applications *(Separate Landing Page)*
Mode-level comparisons (`BLAKE3` vs. `SHA-256` vs. `SHA-3`), the baseline structural-cover board (`D1`–`D6`), and keyed hash-wrapper audits are kept separately in **[`COMPANION_APPLICATIONS.md`](COMPANION_APPLICATIONS.md)** so the main path above stays focused on reduced-round hash cryptanalysis.

---

## Feedback Welcome

If you work on reduced-round hash cryptanalysis, we would especially value feedback via GitHub issues or PRs on:
1. **Escape hatches we missed:** Are there signed-modular, rebound, biclique, or multi-block pathways not captured in our Escape-Hatch Ledgers or SAT models?
2. **Sharpest open targets:** Which next Rung-2/Rung-3 bounds on `BLAKE3-r4`, `SHA-256-r40`, or `SHA3-256-r6` would save you the most search time?
3. **Tool ergonomics:** Are `_sat_core.py`, the signed-modular `adp^⊕` encoder, and the Keccak `(K, V)` / bilinear connector easy to adapt to your own experiments?
4. **Formalization value:** Which algebraic lemmas (e.g., all-width ARX/SHA-2/Keccak obstructions like `@0xplemonade`'s community PRs) are most worth machine-checking in Lean 4?

## Requirements
- **Proofs:** Lean `4.34.1` (zero external packages / zero `mathlib`).
- **Tools:** Python `3.10+` (stdlib only); `kissat` (recommended for witness extraction) or `cadical` + `drat-trim` for SAT/UNSAT certification; `cc`/`g++` with OpenMP for C/C++ sweepers.
