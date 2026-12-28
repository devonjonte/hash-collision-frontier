# `hash-collision-frontier`

Reproducible reduced-round cryptanalysis tools, concrete collision and key-recovery witnesses, independently verified SAT/UNSAT proofs (`drat-trim`), and standalone Lean `4.34.1` structural lemmas for **`BLAKE3`**, **`SHA-256` / `SHA-512`**, and **`SHA-3` / `Keccak`**.

*Scope:* Full-round `BLAKE3` (7r), `SHA-256` (64s), `SHA-512` (80s), and `SHA-3` (24r) remain unbroken. Every `UNSAT` bound is scoped to its exact differential/algebraic model; see [`POSTMORTEM_BLAKE3_R3.md`](POSTMORTEM_BLAKE3_R3.md) for a candid breakdown of how our earlier XOR-differential (`xdp^+`) SAT model missed Omer Goldzweig's signed-modular 3-round `BLAKE3` collision.

---

## Concrete, Reproducible Results

1. **`BLAKE3` 64-byte XOF vs. 32-byte folded output — live 2.0r key recovery (`tools/blake3_xof64_pnb_auditor.cpp`):**
   - In keyed counter-mode `BLAKE3` (`m = 0`, secret `cv = sk`, varying counter `t`), the standard 32-byte folded output `s[i] ^ s[i+8]` shows no bias at `1.5` rounds (`3.37σ`).
   - Reading all 64 bytes of XOF output additionally releases `s[i+8] ^ sk[i]`, allowing ChaCha-style Probabilistic Neutral Bits (PNBs) to peel the final half-rounds backward on one quarter-round differential: `158.5σ` distinguisher at `1.5r` (0 guesses), **partial key recovery of 19 bits of an unknown `sk` at `2.0r` in ~3.5 s** (`19/19` identifiable SNB bits on `G(3,4,9,14)`, modulo the 1-bit gauge `sk[1][7] ^ sk[4][0]`, not full 256-bit key recovery), and a `10.6σ` distinguisher at `2.5r` (`173/256` PNBs, estimated `2^{89.1}`–`2^{97.2}` work).
   - Reproduce: `g++ -O3 -Wall -Wextra -std=c++20 -fopenmp tools/blake3_xof64_pnb_auditor.cpp -o /tmp/b3_xof && /tmp/b3_xof --break-2r`

2. **`BLAKE3` 3.0-round free-start collisions & Goldzweig `< 129 B` `CV[5]` barrier (`tools/blake3_r3_shorter_auditor.py`, `datasets/blake3_r3_shorter_twins_2026_12_22.json`):**
   - Eight concrete 1-block (64 B, `flags = 0x0A`) full 512/512-bit **free-start** collisions on 3.0-round `BLAKE3` (routine free-CV SAT outputs, ~4.7 s median; not real-IV collisions), plus a 52 s SAT rediscovery of block 1 of Omer Goldzweig's Dec 2026 129 B real-IV 3-round collision given his block-0 chaining value `CV1`.
   - Across 300 SAT-sampled `flags = 0x0A` free-start collisions on Goldzweig's differential, `CV[5]` is pinned onto a 15-bit affine subspace (`CV[5] & 0x227d1437 == 0x00291002`, `CV[5][14] ^ CV[5][15] == 1`) incompatible with the real `IV[5]`, backed by `drat-trim` `UNSAT` proofs across 1,529 real-`IV[5]` instances — explaining why Goldzweig needed block 0 (`129 B`) to obtain a free `CV`.
   - Also includes a `drat-trim`-verified 4-round full-512-bit re-collision `UNSAT` proof on Goldzweig's 4-word support `{2, 3, 11, 13}`, 3-state signed-modular (`adp^⊕`) SAT bounds (`tools/blake3_signed_sat_auditor.py`), and a 2-round `R2+R3` folded witness (`56.9 s`, `tools/blake3_r2r3_decoupled_solver.py`).

3. **`SHA-256` & `SHA-512` reduced-round collisions and schedule bounds (`tools/sha2_naf_schedule_sat.py`, `tools/sha2_tail_auditor.py`, `datasets/sha256_r39_r40_optima_and_bounds.json`):**
   - Concrete real-IV full collisions on 24-step `SHA-256` and 21-step `SHA-512` (plus a 22-step `502/512` `SHA-512` near-collision).
   - 39-step `SHA-256` `K_31` (`ΔW_26 = 2^{31}`, `NAF = 5`) tail witnesses over Steps 18..38 and `< 80 g` non-minimal crown analysis (`docs/R39_SUB80_OPEN_PROBLEM.md`).
   - `drat-trim`-verified `UNSAT` proofs for 40-step `SHA-256` / `SHA-512` `L = 9, 10` top-bit schedules and all-width Lean 4 proofs of local-collision floor `L_min = 9` and quiet-zone cap `q = 14`.

4. **`SHA3-256` & `TurboSHAKE128` reduced-round cubes and 3-round obstructions (`tools/live_keccak1600_6r_33d.cpp`, `tools/sha3_w_inf_auditor.py`):**
   - Concrete 4-round `SHA3-256` collision, 5-round `249/256` near-collision, and live 6/12-round `TurboSHAKE128` / `SHA3-256` zero-sum cubes (~19.5 s in C++) when 48 B of attacker-controlled input shares a rate block.
   - `drat-trim` exclusion of all `1 ≤ hw(ΔA_4) ≤ 4` states (`hw(ΔA_4) ≥ 5`), exact 3-round `W = ∞` floor `hw(ΔB_4) ≥ 3`, and concrete-pair 3-round impossibility over all `2^{1600}` states for all 50 2-bit `ker(θ)` orbits.

---

## Quickstart

```bash
# Run all 23 offline Python tool self-tests (official KATs, truth tables, and concrete witness checks — no SAT solver needed):
./verify_all.sh

# Replay individual drat-trim UNSAT certificates (requires kissat or cadical + drat-trim):
python3 tools/blake3_signed_sat_auditor.py --audit-r0free --drat-dir /tmp/drat
python3 tools/sha2_naf_schedule_sat.py --r40-L9-bit 31 --drat-out /tmp/r40_b31.drat
python3 tools/sha3_w_inf_auditor.py --audit-a4-zwin 9 --max-hw 5 --drat-out /tmp/a4_hw5.drat
```

---

## Repository Map

| Path | Contents |
|---|---|
| [`tools/`](tools/README.md) | Zero-dependency Python `3.10+` SAT/differential auditors (`_sat_core.py`) and OpenMP C/C++20 empirical sweepers. |
| [`datasets/`](datasets/) | Machine-readable JSON witness archives and [`drat_receipts.tsv`](datasets/drat_receipts.tsv) (**317** `drat-trim` `s VERIFIED` certificates with exact replay commands). |
| [`proofs/`](proofs/README.md) | **31 standalone Lean `4.34.1` modules** (zero `mathlib`, including 15 community modules by `@0xplemonade` across PRs `#3`–`#14`). |
| [`POSTMORTEM_BLAKE3_R3.md`](POSTMORTEM_BLAKE3_R3.md) | Trace of Goldzweig's 3-round `BLAKE3` collision, the 5 gaps in our earlier XOR SAT model, and our 4-level evidence taxonomy (`Rung 1`–`4`). |
| [`GUIDE.md`](GUIDE.md) · [`BLAKE3_R4_WEAKNESS_AUDIT.md`](BLAKE3_R4_WEAKNESS_AUDIT.md) | Per-family cryptanalysis field guide (`BLAKE3`, `SHA-2`, `SHA-3`) and 4-round `BLAKE3` defensive audit. |
| [`docs/`](docs/) | Specific studies: [`BLAKE3_R3_SHORTER_BARRIER_2026_12_22.md`](docs/BLAKE3_R3_SHORTER_BARRIER_2026_12_22.md), [`R39_SUB80_OPEN_PROBLEM.md`](docs/R39_SUB80_OPEN_PROBLEM.md), [`Q2B_R39_OPEN_PROBLEM.md`](docs/Q2B_R39_OPEN_PROBLEM.md), [`QROM_AND_COLLISION_BOUNDS_SYNTHESIS.md`](docs/QROM_AND_COLLISION_BOUNDS_SYNTHESIS.md). |
| [`docs/BLAKE3_R3_REFC2_2MIB.md`](docs/BLAKE3_R3_REFC2_2MIB.md) | `REF_c2` `T`-family law, `cv[5]* = rol12(b1*) ^ c1*`, live `v10_5` (`71.746 g`, `2 MiB`) & local `v10_6` `a5_exact.c` (`71.514 g`), `tlim=1800s` `(0,1,0)` `20/36 SAT, 0/36 UNSAT`, and `6`-witness replay ([`verify_blake3_r3_refc2_witnesses.py`](tools/verify_blake3_r3_refc2_witnesses.py), [`dataset`](datasets/blake3_r3_refc2_2mib_witnesses.json)). |
| [`COMPANION_APPLICATIONS.md`](COMPANION_APPLICATIONS.md) | Separate notes on signature-scheme hash wrappers (`SLINCS` / `BLINCS`) and mode-level properties. |

## Requirements
- **Proofs:** Lean `4.34.1` (zero external packages / zero `mathlib`).
- **Tools:** Python `3.10+` (stdlib only); `kissat` (recommended for witness extraction) or `cadical` + `drat-trim` for SAT/UNSAT certification; `cc`/`g++` with OpenMP for C/C++ sweepers.
