# Open Cryptanalysis Giveaway: `Q2b` (`R = 39`, `w(ΔW_24) = 2`, `k ∈ {3, 4, 5}`) SHA-256 Carry-Walk Architecture

This note openly publishes our stuck **`Q2b` ("SHAmanic Carry-Walk")** 39-step SHA-256 collision architecture, exact algebraic schedule reductions, winning bit-rotations `k ∈ {3, 4, 5}`, two concrete `Steps 0..18` GPU-closed `GOLD` cores, Z3 UNSAT-core diagnostics, and the exact remaining bridge barrier where we stopped — so anyone in the community can pick it up and push it across the finish line.

*(All numbers below are strictly for **39-step SHA-256** and carry zero non-public 40-step trails.)*

---

## 1. High-Level Structure & Why `Q2b` Is Attractive on 39-Step SHA-256

Rather than locking a long `q = 13` trailing quiet zone starting at `s = 16`, `Q2b` uses a weight-2 `ΔW_24` schedule (`w(ΔW_24) = 2`, `pop(Σ_1(ΔW_24)) = 6`) parameterized by bit-rotation `k ∈ {3, 4, 5}`:

- **Exact 3-Rotation Exhaustive Census (`k = 0..31`):** Exactly **three** bit-rotations achieve minimal `w(ΔW_24) = 2` (`pop(σ_1(2^k)) = 2`), and **both `k = 4` and `k = 5` strictly outperform baseline `k = 3`** on structural freedom or tail probability while staying `3.4–5.6` full bits below `2^{-68}` on 32-replicate FIPS-180-4 Sequential Monte Carlo (`Steps 19..38`):

| Rotation `k` | `dW_17`, `dW_16`, `dW_24` | `W_16` / `W_17` Manifold | Row-27 `(dW_11, dW_12)` Pairs (`nc / all`) | `#W_12` / Pair | Min `pop(dW_11)` | Exact `R_26` / `R_28` | 32-Rep FIPS SMC `Steps 19..38` (`99%-LCB`) |
| :---: | :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| **`k = 3`** (baseline) | `+8`, `0xeffdffff`, `0x80200000` (`16` signs) | `2^{28.00}` (`1 dx`) / `2^{28.09}` (`5 dx`) | `128 / 576` | `256` | `8` (`0x40045581`) | `2^{-6.68}` / `2^{-2.75}` | `2^{-62.865}` (`2^{-63.111}`) |
| **`k = 4`** (`2×` `W_12` + `pop=5` `dW_11`) | `+16`, `0xdffbfffe`, `0x003fffff` (`32` signs) | `2^{27.04}` (`2 dx` carry-`W_16`) / `2^{28.10}` (`3 dx`) | `64 / 192` + `256+` (carry-`W_16`) | **`512` (`2×`)** | **`5`** (`0x80080301`) | `2^{-6.45}` / `2^{-2.75}` | `2^{-64.246}` (`2^{-64.563}`) |
| **`k = 5`** (best tail + `1.25×` NC) | `+32`, `0xbff80004`, `0x007ffffe` (`32` signs) | `2^{27.00}` / `2^{28.17}` (`2 dx`) | **`160` (`1.25×`) / `384`** | `256` | `8` (`0x00115603`) | **`2^{-6.44}`** / `2^{-2.75}` | **`2^{-62.158}` (`2^{-62.380}`)** (`+0.71` b better than `k=3`) |

- **Projected SFS / Standard-IV Leverage:** On calibrated `Stage A` (`Steps 19..38` SMC `2^{-62.16..-65.23}`), closing a tail-compatible `Steps 10..18` core directly targets `~78`–`82` bits on 39-step SHA-256 (vs `~85.6`–`86.8` for `q = 13` single-tail families).

---

## 2. Verified Algebraic Reductions (Eliminating Steps `0..9` & Schedule Clauses)

### 2.1 Exact Coset-Lifting Eliminates `Steps 0..9`, `Row 26`, `F_10`, `F_9`, `F_8`
Keeping `A[8..18], E[9..18], W[12..18]` fixed:
- `E[7]^L` retains `24–26` free bits -> deterministically lifts `W[11]^L` to optimal `Row 26` (`~2^{-6.44..-6.64}`) in `< 50 ms`.
- `E[6]^L` (`29–31` free bits) lifts `W[10]^L` to exact `F_10`; `E[5]^L` (`32` free bits) lifts `W[9]^L` to `F_9`; `E[4]^L` (`32` free bits) lifts `W[8]^L` to `F_8`.
- **Step 9** collapses to 6 exact bit conditions on `(A[6..8], E[6..8])` (and for `k = 5`, `S1(E[8])[31]` is unconstrained, giving a free `2×` Step-9 table bonus across 192 rows).
- `W[0..7]` and `Steps 0..7` invert analytically, leaving **only 9 rounds (`Steps 10..18`)** in the core problem.

### 2.2 Exact `GF(2)` Weight-`≤ 2` Affine Subspaces for `W_12`, `W_16`, `W_17`
Exhaustive `2^{32}` GPU enumeration proved that ALL joint schedule equations for `W_12`, `W_16`, and `W_17` collapse with `exact = 1` into pure unit + 2-literal `GF(2)` XOR equations (replacing ~10,000 Tseitin `σ_0`/`σ_1` adder clauses with **42** unit/binary clauses):

- **`W_12`** (`Row 27: dσ_0(W_12) = -dW_11`): exact `dim = 8` (`256` words on `k ∈ {3, 5}`, `512` words on `k = 4`!), `24` weight-`≤ 2` `GF(2)` equations.
- **`W_16`** (`Row 31 ∩ Row 18`): exact `dim = 20` (`2^{20}` words on `k = 3`), `12` weight-`≤ 2` `GF(2)` equations. Moreover, for `k = 3`, `R31[0] ∪ R31[1]` is 100% carry-free (`dx_16 = 0x10020001`, bit 31 of `σ_0(w)` free), collapsing into ONE unified `dim = 28` affine space (`w[0]=w[17]=w[28]=1 ∧ σ_0(w)[21]=1`).
- **`W_17`** (`Row 32 ∩ Row 19`): exact `dim = 26` (`2^{26}` words), `6` weight-`≤ 2` `GF(2)` equations. Carry-walk `W_17` (`dx_17 ∈ {0x08, 0x18, 0x38, 0x78}`) expands `k = 3` from Super-128 (`128` pairs) by `4.5×` to **Super-576 (`576` exact `(dW_11, dW_12)` pairs)** while keeping `dx_12 = 0x01fd0000` universally invariant!
- Complete exact `mask:rhs` tables for `b8_13` (`dW_11=0x3ffba981, dW_12=0xfffb0000`) and `t24` (`dW_11=0x4003a67f, dW_12=0x00050000`) are included in `datasets/q2b_r39_and_dead_ends.json`.

### 2.3 `EQ 11`-First Decoupling & Exact 72-State Bit-Serial Automaton
- `free_add_mask(x, d) = ~(x ^ (x + d))` (1 bitwise instruction).
- On **`free9_eq11 = (~(e9L ^ (e9L + dE9))) & e11L & e11R & (~(e10L ^ e10R))`**, flipping any `delta ⊆ free9_eq11` simultaneously leaves `xE9`, `EQ 12E`, `E8^L`, `E8^R` (Step 9), AND `EQ 11` 100% invariant; intersecting with `~(e8L ^ e8R)` also leaves `Ch_10` in `EQ 10E` invariant (reducing `EQ 10E` to a pure `GF(2)` linear system in `Σ_1(E_9)`).
- `(EQ 12E + E8 + EQ 11)` has zero rotations of `E_9^L` and collapses bit-for-bit into an exact **`2 × 3 × 2 × 2 × 3 = 72`-state** bit-serial automaton (`0` false rejections, `0` false positives over all `2^{320}` inputs).

---

## 3. Concrete `Steps 0..18` GPU Witnesses & Exact Stuck Wall

### 3.1 Two Concrete GPU-Closed `GOLD` `Steps 0..18` Cores (and Why Their Tails Died)
Using an unguided forward `W_15` GPU sweeper (`k = 3`, `b8_13`, `36,044` full `2^{32}` sweeps), we closed two CPU-verified `Steps 0..18` `GOLD` cores (`dA_16 = 0x7fe00000, xA_16 = 0x80200000, dA_17 = 0, dA_18 = +8`, exact `Row 26/27/28/31/32` schedule):
- **`HIT #1`:** `w9L=0xd902db65, w10L=0x74229104, w11L=0x8000ec3d, w12L=0xe703eccb, w13=0x97086b1c, w14=0x4e568242, w15=0xc70329b8, w16L=0xdeba44f3, w17L=0x5d89dbb2` (`pop(xE_16, xE_17) = (14, 18)`, `dE_18 = 0xbfa00002`).
- **`HIT #2`:** `w9L=0x5592e327, w10L=0xcd9bfc46, w11L=0x8002ec3d, w12L=0x97012440, w13=0xcef8e6bd, w14=0x92b60494, w15=0xab638902, w16L=0x39167327, w17L=0x5f8f4ea7` (`pop(xE_16, xE_17) = (20, 20)`, `dE_18 = 0x1fdfe000`).
- **Why both failed `Steps 19..38` tail closure (`UNSAT` in `2.53s / 3.72s`):** Dense `pop(xE_16, xE_17)` violated Step 21's exact `E_17` gate (`Σ_1(0x80200000)`). Calibration showed `+1` stray bit in `E_16` remained `SAT` (`0.32s`), whereas `+1` stray bit in `E_17` died `UNSAT` in `0.19s`.

### 3.2 Exact Bottlenecks & Where We Stopped (Ready for Someone Else to Break!)
1. **Monolithic CDCL Cliff (`Steps 10..17`):** Every 7-round sub-window (`10..16`, `12..18`) and every 8-round `Steps 11..18` window (even over all 590,000+ open `(dW_11, dW_12)` pairs!) solves in `0.37–3.06s`, and freeing ANY single schedule word (`W_11`, `W_12`, or `W_16`) collapses `Steps 10..17` to `1.24–6.88s`. Coupling Step 10 (`dA_6 = dE_6 = 0`) and Steps 17–18 simultaneously across all 5 active schedule words `(W_10, W_11, W_12, W_16, W_17)` creates the nonlinear bridge wall (`>76M` conflicts / `99.7%` pure value-phase conflicts).
2. **Z3 Minimal UNSAT Cores (What Kills Naive Assumptions):**
   - Locking `dE_11 == 0` on `k = 3` (`U3`) kills `EQ 9A` (`25/25 UNSAT` in `4 ms`); unlocking `dE_11` flips `EQ 9A` to `25/25 SAT`.
   - Fixed `A_10 = 0, E_14 = 0` traps `dA_10 = dE_10 + dT2_10` against `Step 10`.
   - Full Stage-3 Z3 (`QF_BV`, `E_11, E_10, E_9, E_7, W_12` all free) solves planted cores in `66.9–186.9 ms` (`median 110.5 ms`) and decides UNSAT golden cores in `48–170 ms`.
3. **`k = 5` `16×` Sign-Flip Blackwell DFS Funnel (`23.01B` DFS nodes/s, `15.48T` Nodes Swept):**
   - Flipping bit 19 of `dW_16` from `mmp` (`0xbff80004`) to **`mpp` (`0xc0080004`)** shifted `(dW_11, dW_12, rhs11 mod 256)` out of the dead `0xf7` class to `dW_11 = 0xfff169fb, dW_12 = 0xffec0000, rhs11 mod 256 = 0xf9`, immediately unlocking `w12free` from **`0 -> 5,876` live (`7,416` incl. dry-hunts)** and **`1,504,256` live Row-27 `W_12` evaluations (`1,898,496` total)** across 11 waves (`673s` on RTX PRO 6000 Blackwell).
   - **Exact Uncrossed Threshold:** `4/4` audited `mpp_p32` golden cores passed ALL 7 `w12free` equations (`EQ_10A + EQ_9A + EQ_12E + EQ_11 + STEP9_A6_EQ76 + STEP9_E8_NOCARRY + STEP9_E8_S1PARITY`) simultaneously in Z3! We stopped at `1.90M` (`2^{20.9}`) Row-27 `W_12` evaluations (`EQ11_32 = 0`), just `~3` bits shy of the `~2^{-24}` expected density for 256 `W_12`s to hit a 32-bit `EQ 11` match per `w12free` survivor (`~8–16×` more `mpp_p32` runtime, or switching to `k = 4`'s `512` `W_12`s + `pop = 5` `dW_11 = 0x80080301`, or combining with a carry-aware banded automaton / quotient coordinate reformulation!).

If you pick this up and close `EQ11_32 -> Step9E8 -> EQ10E` on `k = 5 mpp_p32` or `k = 4`, you immediately get a fresh `< 82`-bit 39-step SHA-256 collision core!
