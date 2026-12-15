# `hash-collision-frontier`

A compact, zero-cruft cryptanalyst's toolkit for four open reduced-round **full ordinary collision** targets (`hw = 0`, real fixed IV): **`BLAKE3-r3`**, **`SHA256-r39`**, **`SHA256-r40`**, and **`SHA3-256-r6`** (plus their `64`-bit `SHA-512`, `BLAKE2`, and `TurboSHAKE128` generalizations).

Every file is organized by target — zero historical stepping stones, zero duplicated definitions, zero external Lean packages, and zero trust required:

- **Start here:** **[`GUIDE.md`](GUIDE.md)** opens with a 1-screen **Frontier Scorecard** (live public HashSmash full-ordinary-collision targets, proved dead ends, verified records grouped strictly by attack class, open attack vectors, and exact commands to run).
- **Machine-checked proofs (`proofs/`):** `5` target-aligned Lean `4.34.1` modules (**`97`** `#print axioms` headline theorems, `0 sorry`, `0 native_decide`).
- **Standalone tools (`tools/`):** `5` zero-dependency Python solvers/certifiers + `1` OpenMP C sweeper.
- **Verified data (`datasets/`):** machine-readable bounds, witnesses, and **`38`** reproducible `drat-trim` (`s VERIFIED`) receipts.

---

## Quick Verification

```bash
./verify_all.sh              # Compiles all 5 Lean 4.34.1 proof modules (97 checked theorems, 0 sorry)
                             # + runs KAT, truth-table, & solver self-tests on all 5 Python tools + C sweeper
./verify_all.sh --with-sat   # Also replays live drat-trim UNSAT certificates + 3r-locked 4r SHA3-256 collisions
                             # (requires kissat/cadical and optionally drat-trim in PATH)
```

---

## Repository Contents

| Path | What it provides |
|---|---|
| [`GUIDE.md`](GUIDE.md) | Day-1 Cryptanalyst's Briefing: 1-screen Frontier Scorecard, proved dead ends, exact hypothesis boundaries, and open escape hatches |
| [`proofs/Blake3.lean`](proofs/Blake3.lean) | **20 checked theorems:** all-width symbolic `G`-bijection & zero-`(a,b)` obstruction, paired universal all-width all-rotation `G` annihilation laws (`G(a,-1,0,0;-a,0)` Bitwise-NOT `Δa=Δc=0` & `Δb=Δd=0, Δa=Δc=2^{b+w-r1}+1`), universal `BLAKE2` `1.5r` full-state collision, zero-carry `G(Δmx=+1)` exact `14`-bit law, `MSG_PERM` col-skip census, `1.0r` `BLAKE3` diff-length family, `G_4+G_6` & `G_5+G_7` output-hash fold-partition laws, & witnesses (real-IV `BLAKE3`: `1.5r` full ordinary collision, `2.0r` `238/256` & `2.5r` `181/256` near-collisions; free-start `BLAKE3`: `3.0r` `512/512` full state + `3.5r` `238/256` near-collision; real-IV `BLAKE2b`/`BLAKE2s` `1.5r` full + `2.0r`/`2.5r` near-collisions; free-start `BLAKE2b` `471/512` & `BLAKE2s` `214/256` `2.5r` near-collisions) |
| [`proofs/Sha2ScheduleAndRecords.lean`](proofs/Sha2ScheduleAndRecords.lean) | **29 checked theorems:** universal all-width `16`-zero rigidity & `q=14` forced re-ignition, universal `L_min = 9` local-collision bound, `SHA256-r38/r39 → r40` `GF(2)` nullspace phase transition (`tot_hw=25`, `9`-word eigen-schedule; forced `W[0]=0x80000000` at `40r`), exact `SHA-256` commutator (`b∈{28..31}`) & double-commutator (`b=31` unique!) classification + concrete `b=29,30,31` `39`-round witnesses, universal all-width `3w`-bit free `(W[13..15])` `7`-word `W[0..6]` back-compensation invariance (`96` free bits on `SHA-256`, `192` on `SHA-512`), **exact `K_31` (`b=31`) vs `K_P` (`b=30`) Row-28 symbolic `1/8` vs `9/128` theorem + symbolic disjointness of `Z_0=0x06020000 ⊔ Z_3=0x06060000` borrow fibers + concrete `21`-round (`Steps 18..38`) `Z_0` & `Z_3` full-schedule `K_31` collision witnesses**, universal `ΔW[25]=0` & bijective `W[24]` linearity, `s0` fixed-point trailing-zero ceiling (`tz < r2`), explicit `GF(2)` `σ1` inverses, optimal `r39` (`NAF=3`) & `r40` (`NAF=6`) schedules, `24`-step `SHA-256` full ordinary collision, & `21`-step `SHA-512` full ordinary collision + `502/512` `22`-step near-collision |
| [`proofs/Sha2DoubleClaw.lean`](proofs/Sha2DoubleClaw.lean) | **6 checked theorems:** all-width 9-step Standard-IV connector, disjoint-support modular `Ch` neutral-bit invariance, `E[5]+E[6]+E[7]` neutral absorption, all-width `dW[16..17]` modular-difference invariance, & `r40 s=17, q=15` tail `L_min = 9` impossibility |
| [`proofs/Keccak.lean`](proofs/Keccak.lean) | **34 checked theorems:** universal all-width `(K, V)` affine-hull soundness engine & **universal concrete-pair `3`-round `SHA3-256` collision impossibility bridge (`keccak_kv_row0_kills_3r_sha3_256_collision`, proving ALL `50/50` `2`-bit `ker(θ)` `ΔA_3` orbits [`3,200` states], `6`-bit `cyc[0]` & `cyc[6]`, `8`-bit `4`-column `RHO`-cycle `cyc8[17]`, and `23/25` `4`-bit single-column orbits can NEVER collide on `SHA3-256` over all `2^{1600}` concrete states!)**, global `1/800`-branch miracle-orbit `(3,1)+(3,4)` uniqueness, symbolic deterministic `7/12`-round (`58.3%`) `A_7[3,0].b53 = B_7[3,0].b53` & `6r` `127/256`-det distinguisher theorem, symbolic `6/24`-round (`25%`) `SHA3-256` (`11/256` det.) & `SHA3-224` (`9/224` det.) distinguisher theorem, `0`-axiom `χ_5` `±1/4` & `±1/2` bias theorem, `7r` `ΔB_6` lock theorem, same-column `θ`-cancellation, half-lane symmetry invariance, `RC[3]` asymmetry, `χ_5` Row-0 `L4` obstruction, `0/8` (`f[1600]`) & `0/20` (`f[800]`) anti-chaining, `32,768`-branch `5r` obstruction, `800`-branch `2`-bit `ker(θ)` `5r` floor `hw ≥ 2`, magic lane `(3,1)` (`α = 16`), & witnesses (`SHA3-256` `4r` full ordinary collision + `5r` `249/256` near-collision; `SHAKE128`/`TurboSHAKE128` `4r` full ordinary collision, `5r` `160/160` truncated full + `254/256` near-collision, `6r` `224/256` & `213/256` near-collisions) |
| [`proofs/Chi5DerivativeLinearization.lean`](proofs/Chi5DerivativeLinearization.lean) | **8 checked theorems (zero `Classical.choice`):** universal `χ_5` directional-derivative linearization (`hw(dx) ≥ 2` → `100%` affine on all `5/5` output bits), universal `DDT == 4` (`3`-eq) coverage for all `31/31` nonzero `dy`, & `DDT == 4` exact `3`-constant-output-equation obstruction (`640`-dim `A_1` constant space) |
| [`tools/blake3_arx_sat.py`](tools/blake3_arx_sat.py) | Exact Lipmaa–Moriai `xdp^+` SAT solver + exact concrete-pair `--g-audit` (`g-fold-floor`, `double-zero-c3c7`, `double-zero-c3c11`, `double-zero-c7c15`, `g-out-floor`) + `drat-trim` certifier |
| [`tools/sha2_naf_schedule_sat.py`](tools/sha2_naf_schedule_sat.py) | Exact concrete-pair `(W, W')` signed-modular NAF SAT solver (`--require-last-nz`), `SHA256-r39` `b=31` signed-bit online-tail optimizer (`--signed-tail-opt`), `R=38/39→40` `--gf2-phase-transition` auditor, & `drat-trim` certifier (`SHA-256` & `SHA-512`) |
| [`tools/sha2_domino_solver.py`](tools/sha2_domino_solver.py) | Exact `GF(2)`-carry-intersection `S0Solver32`, `W`-free 4-step digest peeler, & `SHA-256`/`SHA-512` witness + distinguisher runner |
| [`tools/sha3_bilinear_connector.py`](tools/sha3_bilinear_connector.py) + [`tools/sha3_sweeper.c`](tools/sha3_sweeper.c) | `2r` & `3r`-locked (`--ddt4` / `--max-ddt2 K`) Keccak bilinear-radical connector + OpenMP Gray-code sweeper (`HAS_DA3_L` fast path) |
| [`tools/sha3_w_inf_auditor.py`](tools/sha3_w_inf_auditor.py) | Weight-independent (`W = ∞`) `3`-round Keccak SAT auditor + `drat-trim` certifier + multi-width RHO-cycle census |
| [`datasets/`](datasets/) | Verified JSON bounds/witnesses + **`38`** reproducible `drat-trim` receipts (`drat_receipts.tsv`) |

## Requirements
- **Lean proofs:** Lean `4.34.1` (zero external packages / zero `mathlib`).
- **Tools:** Python `3.10+` (stdlib only); `kissat` or `cadical` (and optionally `drat-trim`) for SAT/UNSAT certification; `cc -O3 -fopenmp` for `tools/sha3_sweeper.c`.

---

## Contributed Extensions: `s = 9` / All-Channel `G` Qualifications & Open `Q2b` `R = 39` Dataset

| Path | What it provides |
|---|---|
| [`proofs/Sha2DoubleClaw.lean`](proofs/Sha2DoubleClaw.lean) | **+5 checked theorems (`11` total in module, `0 sorry`, `0 native_decide`):** explicit `GF(2)` `σ_1` inverse (`sha256_s1_left_inv`), exact `s = 9` `W_16` cancellation (`sha256_s9_w16_exact_cancel`), non-degenerate `s = 9` free-word freedom (`sha2_s9_double_claw_free_words`), and universal all-width/all-rotation/all-channel Round-0 BLAKE3 `G` cancellation with zero carry-free precondition (`blakeG_all_channel_d_cancel` / `blake3_G_all_channel_d_cancel`) |
| [`docs/Q2B_R39_OPEN_PROBLEM.md`](docs/Q2B_R39_OPEN_PROBLEM.md) + [`datasets/q2b_r39_and_dead_ends.json`](datasets/q2b_r39_and_dead_ends.json) | **Open `Q2b` (`R = 39`, `k ∈ {3, 4, 5}`) SHA-256 giveaway & non-sensitive dead-end bounds:** exact `W_12/W_16/W_17` `GF(2)` subspaces, 72-state `EQ 11`-First automaton, 2 concrete `Steps 0..18` `GOLD` witnesses, exact `k = 5 mpp_p32` `w12free` stuck point, plus `BLAKE3-r2/r3` odd-`delta`/2-block & `SHA3-r6` multi-target `dA4'` dead ends |
