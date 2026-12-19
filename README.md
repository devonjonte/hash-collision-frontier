# `hash-collision-frontier`

A compact, zero-cruft cryptanalyst's toolkit for reduced-round **full ordinary collision** targets (`hw = 0`, real fixed IV): **`BLAKE3-r4`** (after Omer Goldzweig's Dec 17, 2026 real-IV full collision broke `BLAKE3-r3`), **`SHA256-r39`**, **`SHA256-r40`**, and **`SHA3-256-r6`** (plus their `64`-bit `SHA-512`, `BLAKE2`, and `TurboSHAKE128` generalizations).

**[Defensive Pareto board](FRONTIER.md)** · What can you rule out now that you couldn't before? Check the cover with `./verify_all.sh --board` (Lean 4.34.1 only).

**[Postmortem: `@omergoldz`'s real-IV 3-round BLAKE3 collision](POSTMORTEM_BLAKE3_R3.md)** (December 17, 2026) · Independent verification (`tools/audit_omergoldz_blake3_r3.py`), theorem-by-theorem gap audit (zero proof errors; five concrete modeling gaps), the 4-Rung Ladder applied to this archive, and new rules for future defensive theorems.

- **Start here:** **[`GUIDE.md`](GUIDE.md)** opens with a 1-screen **Frontier Scorecard** (historical HashSmash full-ordinary-collision targets, proved dead ends, verified records grouped strictly by attack class, open attack vectors, and exact commands to run).
- **Tools reference:** **[`tools/README.md`](tools/README.md)** gives a 1-table Tool Chooser, the shared `_sat_core.py` architecture, core recipes, and our causal-control checklist.
- **Machine-checked proofs (`proofs/`):** shared [spec](proofs/Spec.lean), [cover](proofs/Frontier.lean) and supporting modules.
- **Standalone tools (`tools/`):** `1` shared CNF/DRAT core (`_sat_core.py`) + `6` zero-dependency Python solvers/certifiers + `2` OpenMP C/C++ sweepers (`sha3_sweeper.c`, `sha3_a4_kv_sweeper.cpp`).
- **Verified data (`datasets/`):** machine-readable bounds, witnesses, and a historical log of solver runs.
- **Companion papers & portal:** [13-Family SLINCS-Sufficiency Frontier (`W1`–`W3`)](https://devonjonte.github.io/blincs-paper/slincs-sufficiency.html) · [Symmetric Frontier Combined Paper (PDF)](https://devonjonte.github.io/blincs-paper/SYMMETRIC_FRONTIER_CRYPTO.pdf) · [`BLINCS_WHITEBOX.pdf`](https://devonjonte.github.io/blincs-paper/BLINCS_WHITEBOX.pdf).

---

## Quick Verification

```bash
./verify_all.sh              # Checks all Lean modules including the board
                             # + runs KAT, truth-table, & witness self-tests on all 7 Python modules + C/C++ sweepers
./verify_all.sh --with-sat   # Also replays live drat-trim UNSAT certificates + K_31-NAF5 real-SHA256 check
                             # + 3r-locked 4r SHA3-256 collisions (requires kissat/cadical & optional drat-trim)
```

---

## Repository Contents

| Path | What it provides |
|---|---|
| [`GUIDE.md`](GUIDE.md) | Day-1 Cryptanalyst's Briefing: 1-screen Frontier Scorecard, proved dead ends, exact hypothesis boundaries, and open escape hatches |
| [`proofs/Blake3.lean`](proofs/Blake3.lean) | **22 checked theorems:** all-width symbolic `G`-bijection & zero-`(a,b)` obstruction, paired universal all-width all-rotation `G` annihilation laws (`G(a,-1,0,0;-a,0)` Bitwise-NOT `Δa=Δc=0` & `Δb=Δd=0, Δa=Δc=2^{b+w-r1}+1`), universal `BLAKE2` `1.5r` full-state collision, zero-carry `G(Δmx=+1)` exact `14`-bit law, `MSG_PERM` col-skip census, `1.0r` `BLAKE3` diff-length family, `G_4+G_6` & `G_5+G_7` output-hash fold-partition laws, **`47v63B` joint `G_5×G_7` EXACT GLOBAL FLOOR `hw=1` (`255/256`) & `hw=2` witnesses**, & witnesses (real-IV `BLAKE3`: `1.5r` full ordinary collision, `2.0r` `238/256` & `2.5r` `181/256` near-collisions; free-start `BLAKE3`: `3.0r` `512/512` + `3.5r` `238/256` near-collision; real-IV `BLAKE2b`/`BLAKE2s` `1.5r` full + `2.0r`/`2.5r` near-collisions; free-start `BLAKE2b` `471/512` & `BLAKE2s` `214/256` `2.5r` near-collisions) |
| [`proofs/Sha2ScheduleAndRecords.lean`](proofs/Sha2ScheduleAndRecords.lean) | **33 checked theorems:** universal all-width `16`-zero rigidity & `q=14` forced re-ignition, universal `L_min = 9` local-collision bound, `SHA256-r38/r39 → r40` `GF(2)` nullspace phase transition (`tot_hw=25`, `9`-word eigen-schedule; forced `W[0]=0x80000000` at `40r`), exact `SHA-256` commutator (`b∈{28..31}`) & double-commutator (`b=31` unique!) classification + concrete `b=29,30,31` `39`-round witnesses, universal all-width `3w`-bit free `(W[13..15])` `7`-word `W[0..6]` back-compensation invariance (`96` free bits on `SHA-256`, `192` on `SHA-512`), **exact `K_31` (`b=31`) vs `K_P` (`b=30`) Row-28 symbolic `1/8` vs `9/128` theorem + symbolic 3-fiber disjointness of `Z_0 ⊔ Z_2 ⊔ Z_3` (`2^{-67.717}`, `97.1×` over `36`-carrier `K_P`!) + concrete `21`-round (`Steps 18..38`) `K_31` (`Z_0`, `Z_3`), `K_31*` (`2^{-72.771}`), & historic world-record `K_31-NAF5` (`2^{-67.771}` single / `2^{-67.717}` union) + zero-`A17` `K_31-MAX` full-schedule collision witnesses**, universal `ΔW[25]=0` & bijective `W[24]` linearity, `s0` fixed-point trailing-zero ceiling (`tz < r2`), explicit `GF(2)` `σ1` inverses, optimal `r39` (`NAF=3`) & `r40` (`NAF=6`) schedules, `24`-step `SHA-256` full ordinary collision, & `21`-step `SHA-512` full ordinary collision + `502/512` `22`-step near-collision |
| [`proofs/Sha2DoubleClaw.lean`](proofs/Sha2DoubleClaw.lean) | **8 checked theorems:** all-width 9-step Standard-IV connector, disjoint-support modular `Ch` neutral-bit invariance, `E[5]+E[6]+E[7]` neutral absorption, all-width `dW[16..17]` modular-difference invariance, `r40 s=17, q=15` tail `L_min = 9` impossibility, **all-width `SHA256-r40` `q ≥ 13` `L = 9` `6`-recurrence reduction, & all-width `q ≥ 13` `L = 10` sparse `3`-word tail law** |
| [`proofs/Keccak.lean`](proofs/Keccak.lean) | **39 checked theorems:** universal all-width `(K, V)` affine-hull & **rotation-asymmetry soundness (`25/128` digest + `183/800` state symbolic `6`-round `SHA3-256` half-lane symmetry from ANY `100%`-sym `A_3` across all `2^{800}` states!)**, **universal concrete-pair `3`-round AND `2`-round `SHA3-256` collision impossibility bridges** (ALL `50/50` `2`-bit `ker(θ)` `ΔA_3`, `cyc[0]`, `cyc[6]`, `cyc8[17]`, `23/25` `4`-bit `1`-col `ΔA_3`; ALL `155/155` `1`-col & `250/250` `z0` `2`-bit `ΔA_4` — extended by `sha3_a4_kv_sweeper.cpp` to `272.73B` `hw(ΔA_4) ≤ 4` states!), **exact global `3r W=∞` `hw(ΔB_4)=3` floor witness (`[(1,1,0),(4,1,30),(4,4,24)]`)**, global `1/800`-branch miracle-orbit `(3,1)+(3,4)` uniqueness, symbolic `7/12r` `100%` det. & `6r` `127/256`-det + `6/24r` `SHA3-256` (`11/256`) & `SHA3-224` (`9/224`) distinguishers, `0`-axiom `χ_5` `±1/4` & `±1/2` bias, `7r` `ΔB_6` lock, same-column `θ`-cancellation, half-lane symmetry, `RC[3]` asymmetry, `χ_5` Row-0 `L4` obstruction, `0/8` (`f[1600]`) & `0/20` (`f[800]`) anti-chaining, `32,768`-branch `5r` obstruction, `800`-branch `2`-bit `ker(θ)` `5r` floor `hw ≥ 2`, magic lane `(3,1)` (`α = 16`), & witnesses (`SHA3-256` `4r` full + `5r` `249/256`; `SHAKE128`/`TurboSHAKE128` `4r` full, `5r` `160/160` + `254/256`, `6r` `224/256` & `213/256`) |
| [`proofs/Chi5DerivativeLinearization.lean`](proofs/Chi5DerivativeLinearization.lean) | **8 checked theorems (zero `Classical.choice`):** universal `χ_5` directional-derivative linearization (`hw(dx) ≥ 2` → `100%` affine on all `5/5` output bits), universal `DDT == 4` (`3`-eq) coverage for all `31/31` nonzero `dy`, & `DDT == 4` exact `3`-constant-output-equation obstruction (`640`-dim `A_1` constant space) |
| [`tools/README.md`](tools/README.md) + [`tools/_sat_core.py`](tools/_sat_core.py) | Cryptanalyst's Tools manual (1-table Tool Chooser, recipes, causal-control checklist) & shared constant-folding bit-vector `CNF` + `solve_and_certify` (`drat-trim`) core |
| [`tools/blake3_arx_sat.py`](tools/blake3_arx_sat.py) | Exact Lipmaa–Moriai `xdp^+` SAT solver + exact concrete-pair `--g-audit` (`g-fold-floor`, `double-zero-*`, `g-out-floor`, **`g5g7-2r-floor`**) + `drat-trim` certifier |
| [`tools/sha2_naf_schedule_sat.py`](tools/sha2_naf_schedule_sat.py) | Exact concrete-pair `(W, W')` signed-modular NAF SAT solver (`--require-last-nz`), `SHA256-r39` `b=31` signed-bit online-tail optimizer (`--signed-tail-opt`), cross-width `SHA-256`/`SHA-512` `r40` `--r40-L9-bit` & `--r40-L10-sparse-bit`, `R=38/39→40` `--gf2-phase-transition` auditor, & `drat-trim` certifier |
| [`tools/sha2_tail_auditor.py`](tools/sha2_tail_auditor.py) | General `SHA256-r39` Row-20 `ΔE17` spectrum optimizer (`--spectrum`), causal unmodified FIPS 180-4 `SHA-256` tail verifier (`K_31`, `K_31*`, **`K_31-NAF5`**, **`K_31-MAX`**), `21`-round witness synthesizer, & concrete `Steps 10..17` SAT reachability tester |
| [`tools/sha2_domino_solver.py`](tools/sha2_domino_solver.py) | Exact `GF(2)`-carry-intersection `S0Solver32`, `W`-free 4-step digest peeler, & `SHA-256`/`SHA-512` witness + distinguisher runner |
| [`tools/sha3_bilinear_connector.py`](tools/sha3_bilinear_connector.py) + [`tools/sha3_sweeper.c`](tools/sha3_sweeper.c) | `2r` & `3r`-locked (`--ddt4` / `--max-ddt2 K`) Keccak bilinear-radical connector + OpenMP Gray-code sweeper (`HAS_DA3_L` fast path) |
| [`tools/sha3_w_inf_auditor.py`](tools/sha3_w_inf_auditor.py) + [`tools/sha3_a4_kv_sweeper.cpp`](tools/sha3_a4_kv_sweeper.cpp) | Weight-independent (`W = ∞`) `3r`/`2r` Keccak SAT auditor (`--audit-hw`, `--audit-orbit`, `--audit-ker45-pullback`, `--audit-a4-orbit`, `--audit-a4-hw2`) + `drat-trim` certifier + **quarter-trillion-state (`272.73B`) `hw(ΔA_4) ≤ 4` C++20 OpenMP `(K, V)` sweeper** |
| [`datasets/`](datasets/) | Verified JSON bounds/witnesses + **`169`** reproducible `drat-trim` receipts (`drat_receipts.tsv`) |

## Requirements
- **Lean proofs:** Lean `4.34.1` (zero external packages / zero `mathlib`).
- **Tools:** Python `3.10+` (stdlib only); `kissat` or `cadical` (and optionally `drat-trim`) for SAT/UNSAT certification; `cc -O3 -fopenmp` for `tools/sha3_sweeper.c`.

---

## Contributed Pure-Kernel Modules: Poseidon-Orchard & SHA-256 Algebraic / Noether Mod-15 Barriers

| Path | What it provides |
|---|---|
| [`proofs/PoseidonOrchardBarriers.lean`](proofs/PoseidonOrchardBarriers.lean) | **20 checked theorems (43 total decls, `0 sorry`, `0 native_decide`):** Poseidon-Orchard (`P128Pow5T3` over 255-bit Pallas) universal quintic S-box rank-`≤5` bilinear & additive claw impossibility, concrete 2-round deployed Pallas right-inverse barrier, Round-0 exact additive claw, partial-round Krylov eigen-decoupling & 3-round zero-trail barrier, middle-out uniqueness, 2-round affine bypass, and Grassi shift absorption (extends [`0xplemonade/poseidon-orchard-claw-barriers`](https://github.com/0xplemonade/poseidon-orchard-claw-barriers)) |
| [`proofs/Sha256AlgebraicBarriers.lean`](proofs/Sha256AlgebraicBarriers.lean) | **16 checked theorems (`0 sorry`, `0 native_decide`):** SHA-256 bidirectional step bijection & `W`-free/`K`-free `(A, E)` invariant, exact cyclic bit-shift equivariance of `Σ₀/Σ₁/Ch/Maj` + modular addition carry-boundary break witness, exact `σ₀`/`σ₁` commutator defect across all 32 bit rotations (`k ∈ {29, 30, 31}` iff zero, `Q2b` `k ∈ {3, 4, 5}` weights), and `k`-shift same-CV / free-start barriers |
| [`proofs/Sha256NoetherMod15.lean`](proofs/Sha256NoetherMod15.lean) | **17 checked theorems (`0 sorry`, `0 native_decide`):** exact Noether mod-15 & mod-3 carry-adjusted conservation laws for SHA-256 `ROTR`, `Σ₀`, `Σ₁`, `T₂`, co-moving `(A_t - E_t)`, and 2-round linear cancellation of `A_t - Σ₀(A_t)` and `E_t + Σ₁(E_t)` via `(a ⊕ b ⊕ c) + 2·Maj(a,b,c) = a + b + c` |
