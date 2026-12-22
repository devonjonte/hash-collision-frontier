# BLAKE3 3.0-Round Shorter-Than-129B Collision Audit (December 22, 2026)

**Question.** `@omergoldz` published a real-IV full 256/256-bit collision on 3.0-round BLAKE3 at **129 bytes (3 blocks)**: Block 0 (`64 B`, `flags = 0x01`) searches `128,407,127 ≈ 2^{26.94}` prefixes to reach `GOLD_CV1`, Block 1 (`64 B`, `flags = 0x00`) collides all 512 internal state bits on message support `{2, 3, 11, 13}`, and Block 2 (`1 B`, `flags = 0x0A`) finalizes the chunk ([`POSTMORTEM_BLAKE3_R3.md`](../POSTMORTEM_BLAKE3_R3.md)). Can we break that 129 B length barrier with a **2-block (`≤ 128 B`, `flags = 0x0A`)** or **1-block (`≤ 64 B`, `CV = IV, flags = 0x0B`)** real-IV full collision?

**Headline status.** Real-IV `≤ 128 B` and `≤ 64 B` remain **open** (a 3-hour 60-core portfolio is actively running). This audit contributes four verified technical findings and **11 new `drat-trim s VERIFIED` certificates** (`tools/blake3_r3_shorter_auditor.py`, `datasets/blake3_r3_shorter_twins_2026_12_22.json`):

1. **Explicit-Diff + Lipmaa–Moriai ARX SAT propagator (`30×–100×` speedup) and non-cheating scratch rediscovery of `@omergoldz`'s Block 1:** solves `FREE-CV` (`flags = 0x0A`, `64 B` and `56 B`, strictly free-start) in **`3.56–5.19 s`** (`300/300` SAT) and independently rediscovers `@omergoldz`'s exact 512-bit Block 1 from scratch (`GOLD_CV1, flags = 0x00`) in **`40.19 s`** (rigid-core hints), **`52.14 s`** (zero hints), and **`56.81 s` with `(k_a, k_b)` completely free**.
2. **Seven brand-new non-Goldzweig `FREE-CV` full-512b 3.0r collision twins (`b0 = 0`, `T3_s11..s16`):** all **8/8** concrete 512/512-bit witnesses (`SHIFT_4` + 7 new twins) verified offline in `datasets/blake3_r3_shorter_twins_2026_12_22.json`.
3. **Exhaustive `1,529 / 1,529 UNSAT` real-`IV[5]` twin census (plus `1,987 / 1,996` `T4` UNSATs):** every clean non-wrapping Goldzweig-identity `(k_a, k_b, r2_x)` twin (`s ≤ 16`, `hw(k_b) ∈ {2, 3}`) is `UNSAT` on real BLAKE3 `IV[5] = 0x9b05688c` even with all other 7 chaining words `CV[0..4, 6, 7]` completely free; all 8 `FREE-CV`-SAT twins and `IV[5]` `hw ≤ 10` on `GOLD_DM` carry `drat-trim s VERIFIED` receipts.
4. **Exact structural diagnosis of the real-IV `≤ 128 B` (`flags = 0x0A`) barrier** and exhaustive **`65,535`-support** minimum-cancellation floors (`E = 16` full-512b, `E = 8` folded-256b, both `drat-trim s VERIFIED`).

---

## 1. Known-Attack Calibration Gate

Before asserting any barrier on `≤ 128 B` or `≤ 64 B`, our SAT encoder (`tools/blake3_r3_shorter_auditor.py`) passes a strict non-cheating calibration on `@omergoldz`'s known 129 B witness (`GOLD_CV1`, `flags = 0x00`, zero `R0_Col`/`R0_Diag`/`R1_Col` modular pins, zero `m[0..15]` hints):

| Calibration Instance (`GOLD_CV1, flags = 0x00`) | Extra Pins | Outcome | Wall Time | Rediscovered Digest |
|---|---|---|---|---|
| `CAL00_withHint` (4 `unique_xor=1` core masks) | `GOLD_DM`, `r1d_x=0x22100000`, `r2_x=0x2230` | **SAT** | `40.19 s` | `ee722b64…3ed41662` (exact match) |
| `CAL00_zeroHint` (no intermediate hints) | `GOLD_DM`, `r1d_x=0x22100000`, `r2_x=0x2230` | **SAT** | `52.14 s` | `ee722b64…3ed41662` (exact match) |
| **`CAL00_kakb16_k6` (`(k_a, k_b)` FREE!)** | `hw(k_b) ≤ 3`, `hw(xa)+hw(xc) ≤ 6`, `hw(r2) ≤ 4` | **SAT** | **`56.81 s`** | `ee722b64…3ed41662` (rediscovered `(0x1dd0, 0x2210)`) |
| `SC_CAL00_k6_r4` (soft-cardinality, no `xa/xc/r2_x` pins) | `GOLD_DM`, `hw_r1d ≤ 6`, `hw_r2 ≤ 4` | **SAT** | `88.48 s` | `ee722b64…3ed41662` (exact match) |
| `CAL00_k8_r5_k` (relaxed soft-cardinality) | `GOLD_DM`, `hw_r1d ≤ 8`, `hw_r2 ≤ 5` | **SAT** | `202.64 s` | `ee722b64…3ed41662` (exact match) |

---

## 2. Seven Brand-New `FREE-CV` 3.0r Full-512b Collision Twins

Goldzweig's 4-word modular difference satisfies the identity
$$k_b = 2^{b_0} + 2^{b_1} (+ 2^{b_2}), \quad k_a = 2^s - 2^{b_0+1} - k_b, \quad r_{2,x} = k_b + 2^{b_0+1},$$
with $\Delta^+ m[2] = (k_a \ll 16) + k_a$, $\Delta^+ m[3] = k_b \ll 16$, $\Delta^+ m[11] = -(k_a \ll 16)$, $\Delta^+ m[13] = -k_a$. Screening all **`1,529`** distinct clean non-wrapping twins (`1,452` with `s ≤ 15` plus shifts `SHIFT_0..6`, and `77` distinct new `s = 16` twins) on `FREE-CV` (`flags = 0x0A`, 10 s/twin on 62 Zen 4 cores) uncovered **8** `FREE-CV` full-512b 3.0r collision trails (`1,520` UNSAT, `1` timeout `T3_s13_0_5_12`):

| Twin Name | Bit Positions `(b0, b1, b2; s)` | `ka` | `kb` | `r2_x` | `FREE-CV` (`flags = 0x0A`) | Real `IV[5] = 0x9b05688c` (`drat-trim`) |
|---|---|---|---|---|---|---|
| `SHIFT_4_GOLD` | `(4, 9, 13; 14)` | `0x1dd0` | `0x2210` | `0x2230` | **SAT (`4.28 s`, verified 512/512)** | **UNSAT (`0.84 s`, `s VERIFIED`)** |
| `T3_s11_0_5_10` | `(0, 5, 10; 11)` | `0x03dd` | `0x0421` | `0x0423` | **SAT (`9.74 s`, verified 512/512)** | **UNSAT (`1.08 s`, `s VERIFIED`)** |
| `T3_s12_0_6_11` | `(0, 6, 11; 12)` | `0x07bd` | `0x0841` | `0x0843` | **SAT (`11.76 s`, verified 512/512)** | **UNSAT (`1.78 s`, `s VERIFIED`)** |
| `T3_s13_0_7_12` | `(0, 7, 12; 13)` | `0x0f7d` | `0x1081` | `0x1083` | **SAT (`9.35 s`, verified 512/512)** | **UNSAT (`1.82 s`, `s VERIFIED`)** |
| `T3_s13_0_8_12` | `(0, 8, 12; 13)` | `0x0efd` | `0x1101` | `0x1103` | **SAT (`6.87 s`, verified 512/512)** | **UNSAT (`1.36 s`, `s VERIFIED`)** |
| `T3_s14_0_8_13` | `(0, 8, 13; 14)` | `0x1efd` | `0x2101` | `0x2103` | **SAT (`5.28 s`, verified 512/512)** | **UNSAT (`0.88 s`, `s VERIFIED`)** |
| `T3_s15_0_9_14` | `(0, 9, 14; 15)` | `0x3dfd` | `0x4201` | `0x4203` | **SAT (`6.08 s`, verified 512/512)** | **UNSAT (`0.53 s`, `s VERIFIED`)** |
| `T3_s16_0_5_15` | `(0, 5, 15; 16)` | `0x7fdd` | `0x8021` | `0x8023` | **SAT (`7.94 s`, verified 512/512)** | **UNSAT (`1.34 s`, `s VERIFIED`)** |

*Strict attack-class note:* All 8 concrete witnesses in `datasets/blake3_r3_shorter_twins_2026_12_22.json` are **FREE-CV (free-start)** collisions, **not** real-IV collisions.

---

## 3. Why Real-IV `≤ 128 B` and `≤ 64 B` Resisted Direct SAT

### A. Real-IV `≤ 128 B` (2-block, `flags = 0x0A`)
- `flags = 0x0A` has the same local difficulty as `flags = 0x00`: `13 / 16` real Block-0 `CV1`s matching `CV1[5] == 0x95ab908a` (`EX00..15`) solve **SAT in `11.85–42.37 s`** on `flags = 0x0A` when only `CV[0]` is free.
- Across `300` `FREE-CV` solutions (`GF(2)` affine rank `240/256`), `CV[5]` has `15` fixed bits (`mask = 0x227d1437, val = 0x00291002`), `1` linear relation (`CV[5][14] ^ CV[5][15] == 1`), and `273/300` unique values (`~21.3` constrained bits), while `R0_Col G_1` locks `28/32` bits of `a1` (`8` values) and `29/32` bits of `R0C_s[13]` (`3` values).
- Under pinned `(r1d_x = 0x22100000, r2_x = 0x2230)`, fixing `k` low bits of `CV[0]` flips from **SAT** (`k = 4`: `EX10 22.12 s`, `GOLD_CV1 33.94 s`) to **UNSAT** (`k = 8`: `EX10 40.77 s`; `k = 12`: `GOLD_CV1 33.29 s`), consistent with `116/116` UNSATs on fixed 8-word CVs (`EX00..15`, `B0F`, `B0A`, `C0A`, `C00`) and `16/16` UNSATs on `EX00..15` even when stopping at `R1_Diag` without `R2_Col`. That measures a **`~25`-bit nonlinear deficit on `CV[0]`** under pinned `(r1d_x, r2_x)` (`GOLD_CV1 + flags = 0x0A` also hit UNSAT at `hw ≤ 9, rx = 0x2230` in `588.52 s`).

### B. Real-IV `≤ 64 B` (1-block, `CV = IV, flags = 0x0B`)
- **All `1,529 / 1,529` clean non-wrapping `T2/T3` twins are `UNSAT` on real BLAKE3 `IV[5] = 0x9b05688c`** (`1,452` checked directly on `IV[5]`, `76` `s = 16` twins `UNSAT` even on `FREE-CV`, and `T3_s16_0_5_15` `drat-trim` `UNSAT` on `IV[5]` in `1.34 s`), and **`1,987 / 1,996` `T4` (`hw(k_b) = 4`, `s ≤ 16`) twins hit `UNSAT` on `IV[5]`** (`0` SAT, `9` TO at `8 s`).
- Dropping `r1d_x` on `GOLD_DM` makes `IV[5]` **SAT in `4.34 s`** (`12/12`), with `drat-trim`-certified lower bound **`hw(xa) + hw(xc) ≥ 11`** (`b3_r3_iv5_gold_hw_le_10_unsat`, `0.58 s`, `s VERIFIED`) achieved by `(0x23f00000, 0x26100000)`.
- Exhaustive word-level cancellation audit over all `65,535` supports (`b3_r3_all65535_full512_eq_le_15`, `0.27 s`; `b3_r3_all65535_fold256_eq_le_7`, `0.04 s`, both `drat-trim s VERIFIED`) confirms `{2, 3, 11, 13}` remains the unique sparse full-512b support, while `S ⊆ {8..15}` (`ZERO R0_Col`) admits 9-`G` folded-256b supports `(8,), (12,), (14,), (8, 9)` (all `R1+R2` SAT, full 3r `IV64` open).

---

## 4. 4-Rung Ladder & Escape-Hatch Ledger

| Claim | Rung | Exact Hypothesis Scope | Open Escape Hatches |
|---|---|---|---|
| `all65535_full512_eq_le_15` & `fold256_eq_le_7` (`drat-trim`) | **Rung 2** | Sound word-level zero/nonzero cancellation count over all `65,535` 3.0r supports | Exact 32-bit carry structure can make `E = 16` realizable (as `{2,3,11,13}` proves) |
| `iv5_*_unsat` (8 twins + `1,529/1,529` census + `iv5_gold_hw_le_10`, `drat-trim`) | **Rung 3** | Concrete 32-bit 3.0r equations on `{2, 3, 11, 13}` with `CV[5] = IV[5]` and pinned zero-carry `(r1d_x, r2_x)` or `GOLD_DM` `hw ≤ 10` | Higher-weight `hw ≥ 12` carry trails on `GOLD_DM`; arbitrary 32-bit `(k_a, k_b)` or free `(dm2,dm3,dm11,dm13)`; non-`{2,3,11,13}` or folded-256b supports (`S ⊆ {8..15}`); multi-block `Block 0` prefix search (`≤ 128 B`) with a sub-millisecond constructive `Block 1` solver |

**Reproduce offline:** `python3 tools/blake3_r3_shorter_auditor.py --self-test`
**Replay all 11 `drat-trim` receipts:** `python3 tools/blake3_r3_shorter_auditor.py --audit-drat --drat-dir /tmp/drat`
