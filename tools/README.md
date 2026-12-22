# Cryptanalyst's Tools Reference

**What this toolkit does (in 30 seconds):** These zero-dependency Python `3.10+` and OpenMP C/C++ tools let you test reduced-round `BLAKE3`, `SHA-256`/`SHA-512`, and `SHA-3`/`Keccak` against collisions, near-collisions, related-key/tweak leaks, cube/integral zero-sums, and signature-wrapper shortcuts. Every SAT/UNSAT script shares one constant-folding CNF builder and automatic `drat-trim` proof checker ([`_sat_core.py`](_sat_core.py)), so every certifier accepts the same `--solver`, `--drat-out`, `--drat-trim`, and `--tlim` flags and comes with an offline `--self-test` needing no SAT solver.

> **Quick note on `σ` in empirical tests (`blake3_r4_empirical_audit.cpp`):** When testing `N` random input pairs, each of the 256 output bits has a z-score $Z_b = (2 \cdot \text{zeros}_b - N)/\sqrt{N}$ measuring how many standard deviations (`σ`) its 0/1 balance sits from a fair coin flip. Reporting `max|Z|` across 256 bits naturally yields random noise around `2.5σ–3.7σ` (taking the maximum of 256 standard Gaussians), while leaks like `13σ` ($p < 10^{-37}$), `331σ`, or `1024σ` are unmistakable non-random biases.

---

## 1. Tool Chooser

| I want to... | Tool | Example Command |
|---|---|---|
| Verify multi-target QROM `SM-DSPR`/`DM-DSPR`, direct multi-key QROM `SLINCS`/`SHRINCS` bounds, quantum sponge indifferentiability, & collision-memory floors (`anthropics/crypto-notes`) | [`qrom_bounds_auditor.py`](qrom_bounds_auditor.py) | `python3 tools/qrom_bounds_auditor.py --self-test --report` |
| Verify 8 `FREE-CV` `BLAKE3-r3` full-512b Goldzweig-identity twins (`SHIFT_4` + 7 new `b0=0` twins) & certify 11 Rung-2/3 `drat-trim` real-`IV[5]` / `65,535`-support UNSAT walls | [`blake3_r3_shorter_auditor.py`](blake3_r3_shorter_auditor.py) | `python3 tools/blake3_r3_shorter_auditor.py --self-test` (or `--audit-drat --drat-dir /tmp/drat`) |
| Prove `BLAKE3` / `BLAKE2s` `xdp^+` differential lower bounds (`W <= K` or `W = inf`) | [`blake3_arx_sat.py`](blake3_arx_sat.py) | `python3 tools/blake3_arx_sat.py --cipher blake3 --half-rounds 6 --iv fixed --target folded --active-words 13 --msb-only --free-r0 --max-w 128 --drat-out /tmp/b3.drat` |
| Certify concrete-pair `BLAKE3` single-`G` or joint `G_5 × G_7` folded-collision floors | [`blake3_arx_sat.py`](blake3_arx_sat.py) | `python3 tools/blake3_arx_sat.py --g-audit g5g7-2r-floor --delta 16 --dc3 -0x00100001 --dc11 0x00100001 --max-hw 0 --drat-out /tmp/g5g7.drat` |
| Prove concrete-pair signed-modular NAF schedule optima (`SHA-256` & `SHA-512`) or `SHA256-r40` `L = 9` tail walls | [`sha2_naf_schedule_sat.py`](sha2_naf_schedule_sat.py) | `python3 tools/sha2_naf_schedule_sat.py --r40-L9-bit 31 --drat-out /tmp/r40_b31.drat` |
| Optimize `SHA256-r39` Row-20 `ΔE17` tails (`K_31-NAF5`, `2^{-67.771}`), verify on real FIPS 180-4 `SHA-256`, & test `Steps 10..17` SAT | [`sha2_tail_auditor.py`](sha2_tail_auditor.py) | `python3 tools/sha2_tail_auditor.py --spectrum && python3 tools/sha2_tail_auditor.py --verify-preset k31-naf5 --check-t10-17` |
| Solve `s0(w + dW) - s0(w) == rhs`, peel `4` steps off a `SHA-2` digest, or run `SHA-256`/`SHA-512` domino distinguishers | [`sha2_domino_solver.py`](sha2_domino_solver.py) | `python3 tools/sha2_domino_solver.py --solve-s0 0xba5421f9 0xfd77ff00` |
| Verify `SHA256-r39` `< 80 g` Mode-C collapse, Step-17 conservation, `nw17L[31]` R19 guard, 32-state `W17` DFA, & `0x14044aa8` Inside-Out solver | [`sha256_r39_sub80_barriers_auditor.py`](sha256_r39_sub80_barriers_auditor.py) | `python3 tools/sha256_r39_sub80_barriers_auditor.py --self-test` |
| Certify `W = inf` `3r` `SHA3-256` obstructions (`hw(ΔB_4) <= 2`, `2`-col `ΔA_3` orbits, `ΔA_4 ∈ ker(θ_4)`, `ker45` pullbacks) | [`sha3_w_inf_auditor.py`](sha3_w_inf_auditor.py) | `python3 tools/sha3_w_inf_auditor.py --audit-ker45-pullback 26 --max-hw 256 --drat-out /tmp/k45.drat` |
| Build a `2r` or `3r`-locked `SHA3-256` / `TurboSHAKE128` affine collision subspace & export `subspace.h` | [`sha3_bilinear_connector.py`](sha3_bilinear_connector.py) | `python3 tools/sha3_bilinear_connector.py --profile sha3-256 --mode 3r --max-ddt2 42 --export-h /tmp/sub.h --verify-live 256` |
| Sweep an exported Keccak affine subspace in parallel with OpenMP Gray-code enumeration | [`sha3_sweeper.c`](sha3_sweeper.c) | `cc -O3 -fopenmp -DSUBSPACE_HEADER="\"/tmp/sub.h\"" tools/sha3_sweeper.c -o /tmp/sweep -lm && /tmp/sweep` |
| Reproduce the `272.73B`-state (`hw(ΔA_4) <= 4`) `2`-round `SHA3-256` `(K, V)` concrete-pair sweep (`2.6 s` on 64 cores) | [`sha3_a4_kv_sweeper.cpp`](sha3_a4_kv_sweeper.cpp) | `g++ -O3 -std=c++20 -fopenmp tools/sha3_a4_kv_sweeper.cpp -o /tmp/a4_sw && /tmp/a4_sw --hw 4 --dump-survivors` |
| Certify Rung-3 `BLAKE3-r4` `{2,3,11,13}` full-512b `UNSAT` & `SLINCS vNext` `Parity-Locked TriFold` `W_R0 <= 7 UNSAT` | [`blake3_r4_defensive_audit.py`](blake3_r4_defensive_audit.py) | `python3 tools/blake3_r4_defensive_audit.py --all --drat-dir /tmp/drat` |
| Solve exact 2-round `BLAKE3` `R2(Goldzweig ΔS_R1={0,10} -> ΔS_R2=0) + R3(Folded)` via reverse 3-stage SAT decoupling (`56.9 s`) | [`blake3_r2r3_decoupled_solver.py`](blake3_r2r3_decoupled_solver.py) | `python3 tools/blake3_r2r3_decoupled_solver.py --self-test` (or `--solve --workers 32`) |
| Audit FIPS 205 `SLH-DSA-SHAKE-128s` (`512`-bit `ker(θ)`, `α ≥ 26` hedged `ADRS`) vs. `SLINCS vNext` (`15`-clique `α ≤ 15 < 17`) | [`slh_dsa_keccak_auditor.py`](slh_dsa_keccak_auditor.py) | `python3 tools/slh_dsa_keccak_auditor.py --report` |
| Certify algebra-agnostic `BLAKE3-r4` min active-`G` floors (collisions, 128b truncated, 224b near-col, related-key, related-tweak + Goldzweig calibration gate) | [`blake3_r4_weakness_auditor.py`](blake3_r4_weakness_auditor.py) | `python3 tools/blake3_r4_weakness_auditor.py --all --drat-dir /tmp/drat` |
| Run 64-core C++20 OpenMP `BLAKE3-r4` multi-weakness empirical audit (DL, cubes, `RX` rotational, 32 B fold vs. 64 B XOF) with live `HR=2,4` calibration controls | [`blake3_r4_empirical_audit.cpp`](blake3_r4_empirical_audit.cpp) | `g++ -O3 -std=c++20 -fopenmp tools/blake3_r4_empirical_audit.cpp -o /tmp/b3_mw && /tmp/b3_mw` |
| Score `BLAKE3` pairs in exact signed-modular (`adp^xor` + `adp^rotr`) vs. XOR (`xdp^+`) algebra (calibrated on Goldzweig `0x1dd0`: `52.2 b` vs. `114.0 b`) | [`blake3_signed_naf_auditor.py`](blake3_signed_naf_auditor.py) | `python3 tools/blake3_signed_naf_auditor.py --self-test --report` |
| Certify sound 3-state signed-modular (`adp^xor`) SAT lower bounds on `BLAKE3` (`3r..5r`, 2-block chain, Merkle parent, & `SLINCS vNext Pack_1/Pack_2`) | [`blake3_signed_sat_auditor.py`](blake3_signed_sat_auditor.py) | `python3 tools/blake3_signed_sat_auditor.py --audit --audit-vnext --drat-dir /tmp/drat` |
| Run the zero-dependency cross-family `SLINCS vNext` Option-1B executable reference & 72-case negative-control forgery verifier (`BLAKE3`, `SHA-512/256`, `SHA3-256` × `N ∈ {128,144,160}`) | [`slincs_vnext_ref_audit.py`](slincs_vnext_ref_audit.py) | `python3 tools/slincs_vnext_ref_audit.py --self-test` |
| Certify algebra-agnostic `BLAKE3` `3r..10r` round scaling, 2-block differential chaining (`min max(G0,G1)`), & Merkle parent-node bottlenecks | [`blake3_multiblock_chaining_auditor.py`](blake3_multiblock_chaining_auditor.py) | `python3 tools/blake3_multiblock_chaining_auditor.py --all --drat-dir /tmp/drat` |
| Run head-to-head 64-core `BLAKE3` vs. `SHA-256` vs. `SHA3-256` DL/SAC/16-D-cube decay audit (with official empty-string KAT self-checks) | [`big_three_decay_audit.cpp`](big_three_decay_audit.cpp) | `g++ -O3 -std=c++20 -fopenmp tools/big_three_decay_audit.cpp -o /tmp/b3_dec && /tmp/b3_dec` |

Run every self-test (official KATs, exact truth tables, and witness checks — zero SAT solver required):
```bash
python3 tools/_sat_core.py
for t in blake3_arx_sat blake3_r2r3_decoupled_solver blake3_r4_weakness_auditor blake3_multiblock_chaining_auditor blake3_signed_naf_auditor blake3_signed_sat_auditor slincs_vnext_ref_audit slh_dsa_keccak_auditor sha2_naf_schedule_sat sha2_tail_auditor sha2_domino_solver sha256_r39_sub80_barriers_auditor sha3_w_inf_auditor sha3_bilinear_connector; do
  python3 "tools/${t}.py" --self-test
done
```

---

## 2. Shared Architecture ([`_sat_core.py`](_sat_core.py))

Every SAT-backed tool imports `CNF`, `add_solver_args`, and `solve_and_certify` from `_sat_core.py`:

- **Constant-folding `CNF`:** Variable `1` is pinned `TRUE` (`T = 1`, `F = -1`). Every gate (`xor2`, `xor3`, `xor_list`, `and2`, `maj3`, `ch3`, `add_mod`, `add_const`, `eq_vec`, `neq_vec`, `naf_diff`, Sinz sequential `at_most_k`) propagates constants eagerly, shrinking CNFs dramatically on sparse differences.
- **Unified `solve_and_certify(...)`:** Emits DIMACS to a temp file, auto-detects `kissat` or `cadical`, runs with `--time=TLIM`, and — whenever `--drat-out FILE` is given and `UNSAT` is returned — automatically invokes `drat-trim` and raises an error unless `s VERIFIED` is printed.
- **Adding a new audit mode (< 30 lines):** Instantiate `cnf = CNF()`, wire bit vectors using `add_mod`/`xor_vec`/`ror_vec`/`at_most_k`, call `solve_and_certify(cnf, label, ...)`, and record the exact verified command in `datasets/drat_receipts.tsv`.

---

## 3. Core Cryptanalytic Recipes

### A. Concrete-Pair vs Differential-Model SAT
Linearized differential models (`xdp^+` for ARX, `DDT` for Keccak `χ_5`) are sound over-approximations: an `UNSAT` proof rules out every concrete pair, while a `SAT` trail can still be an impossible differential ghost (e.g., `BLAKE3` `TRUE FREE-CV` `3.0r` `m[13] = 0x80000000` has `W_xdp = 12` yet is concrete-pair `UNSAT`).
- Use differential SAT (`blake3_arx_sat.py --max-w`, `sha3_w_inf_auditor.py`) to **prove broad impossibility walls** across millions of trails.
- Use concrete-pair SAT (`blake3_arx_sat.py --g-audit`, `sha2_naf_schedule_sat.py`, `sha2_tail_auditor.py --check-t10-17`) to **certify exact bit-level floors and synthesize real colliding inputs**.

### B. `SHA256-r39` Online-Tail Spectrum Optimization (`sha2_tail_auditor.py`)
1. Run `--spectrum` to enumerate all `15,360` Row-20 reachable `D = F17 - E17` values disjoint from `Y` and rank them by `log2(Row20_mult) - 2 · NAF(D)`. On `(Y_0, Z_0) = (0x00100040, 0x06020000)`, this immediately singles out **`D = 0x00f7b7ff`** (`mult = 112`, `NAF = 5`, `E17 = 0x00084801, F17 = 0x01000000`).
2. Pair `D` with minimal-Hamming-weight `(E16, F16)` solving Row 19 (`E16 = 0x00002000, F16 = 0x00000200`, `hw = 2`) and `(E15, F15)` solving Row 18.
3. Verify empirically on unmodified FIPS 180-4 `SHA-256` (`--verify-preset k31-naf5 --check-t10-17`): confirms `Rows 18..20 ≈ 2^{-42}`, `Steps 21..25 ≈ 2^{-14}`, synthesizes a concrete `21`-round (`Steps 18..38`) collision witness, and checks `Steps 10..17` SAT reachability (`0.05 s`).

### C. `Keccak` `3r`-Locked Bilinear Connector + OpenMP Sweeper
1. Run `sha3_bilinear_connector.py --profile sha3-256 --mode 3r --max-ddt2 42 --export-h /tmp/subspace.h` (or `--profile turboshake128 --ddt4`). Using `Chi5DerivativeLinearization.lean` (`hw(dx) >= 2` fibers linearize `χ_5` on all `5/5` bits), it outputs a `~112`-D (`2r`) or `~31..98`-D (`3r`) affine message subspace holding `ΔA_2` or `ΔA_3` with probability `1.000`.
2. Compile `sha3_sweeper.c` against `/tmp/subspace.h` (`-O3 -fopenmp`); when `HAS_DA3_L` is defined, the sweeper runs only Rounds `3..R-1` (`2×` throughput, `>55M` pairs/s on 64 cores).

### D. Reverse Multi-Stage Algebraic SAT Decoupling (`blake3_r2r3_decoupled_solver.py`)
Monolithic concrete-pair CNFs spanning 8–10 ARX quarter-rounds frequently stall across 30+ parallel workers, **and a timed-out monolithic SAT run is never evidence of impossibility!** Instead, partition the dataflow graph in **reverse freedom order**:
1. **Stage 1 (most constrained active words first):** Couple the message-sharing active `G`-calls (`R2_G2 + R2_G6 + R3_G2,G3,G5,G7`, all reading active `{2,3,11,13}`) so the solver keeps full freedom over `m[2]` and `m[11]` (`~35 s` on 32 cores).
2. **Stage 2 (under-constrained inactive calls):** Solve the remaining `R3_G4 + R3_G6` calls with 8 completely free 32-bit words (`256` free bits vs. `128` folded target bits, `~22 s`).
3. **Stage 3 (exact boundary polisher):** Use untouched message words (`m[7, 9, 10, 12]`, `128` free bits) to polish the boundary state (`0.03 s` → exact 2-word Goldzweig `ΔS_R1 = {0, 10}`!).
4. **Solver extraction rule:** Always use **`kissat --sat`** when extracting concrete witnesses; `cadical --sat` omits BVE-eliminated variables from its `v` model lines, causing decoded models to violate clauses unless verified independently.

### E. Wrapper-Level Keccak White-Box Auditing (`slh_dsa_keccak_auditor.py`)
For signature/MAC wrappers built on `Keccak-f[1600]`, check BOTH Round-0 degree-1 doors before trusting a byte layout:
- **Door 1 (`ker(θ)`):** Count stacked attacker lanes per column (`L4..L16` in FIPS 205 `SLH-DSA-SHAKE-128s` `PRF_msg` yields 8 independent co-column pairs = `512` bits).
- **Door 2 (`χ_0`-independence):** Build the post-$(\theta+\rho+\pi)$ adjacency conflict graph over legal variable public bits. An independent set of size $\ge 17$ breaks 5 rounds (`2^{17}` cube); a clique cover of size $k < 17$ (e.g., `15` cliques on SLINCS vNext's duplicated 58-bit row-0 tweak) yields a tiny Pigeonhole certificate proving $\alpha \le k < 17$ across all $2^{58}$ subsets in Lean~4.

### F. Byte-Aligned `Mix64` All-Planes SAT Auditing (`mix64_blake3_auditor.py`) & 64-Byte XOF PNB Audit (`blake3_xof64_pnb_auditor.cpp`)
- **`mix64_blake3_auditor.py`** verifies the 10-XOR, byte-aligned reversed-Feistel `Mix64` bijection (`10,000` round-trips, exact `GF(2)` ranks across all 9 `1/2/3/4`-child × `N ∈ {128,144,160}` shapes) and certifies 100%-sound all-planes 7-round BLAKE3 active-`G` lower bounds (`41/41/37` on 1-child, `33/28/20` on 2-child, `15/15` on 3-child, `15` on 4-child) via Kissat + `drat-trim` (`--audit-sat --drat-dir /tmp/drat`).
- **`blake3_xof64_pnb_auditor.cpp`** (`g++ -O3 -Wall -Wextra -std=c++20 -fopenmp`) reproduces the hidden-state fiber audit of [issue #16](https://github.com/devonjonte/hash-collision-frontier/issues/16): 32-byte folded noise vs. 64-byte XOF `Δb1` peel at `1.5r` (`--self-test`), live `2.0r` key recovery recovering all `19/19` identifiable SNB bits of an unknown `sk_seed` in ~3.5 s (`--break-2r`), and `2.5r` PNB neutrality & distinguisher bounds (`--audit-2.5r`).

---

## 4. Causal-Control & Verification Checklist

Follow these four rules before publishing any new bound or record:
1. **Pair every `UNSAT` bound with a causal `SAT` control:** Relax the bound by `1` step/bit (or drop the schedule coupling) and verify the solver returns `SAT` with a decoded concrete witness (`sha2_naf_schedule_sat.py` prints and verifies decoded schedules automatically).
2. **Verify every `UNSAT` proof independently:** Always pass `--drat-out FILE` and confirm `[drat-trim] s VERIFIED!` before citing a bound.
3. **Never strided-sample sorted arrays:** Exact `Row 18..20` sums over sorted `xs` arrays show periodic correlation across `(x & Z)` bins under `i += stride`; use either `stride = 1` exact enumeration or unbiased random sampling (`rng.getrandbits(32)`).
4. **Always test witnesses on unmodified primitives:** Every tool's `--self-test` anchors its reference primitive directly against `hashlib` / FIPS 180-4 / FIPS 202 / RFC 7693 / official BLAKE3 KATs derived from integer prime roots with zero verbatim magic tables.
