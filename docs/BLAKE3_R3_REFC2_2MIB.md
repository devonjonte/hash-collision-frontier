# `BLAKE3 R=3` `REF_c2` 2-MiB CDCL Solvers & `cv[5]*` `(b15,b14,b13)=(0,1,0)` Phase Findings

This note documents the `REF_c2` algebraic differential family for 3-round `BLAKE3` (`flags=1 -> flags=10`), the `<= 2 MiB` (`mem_log2=21`) freestanding CDCL solvers (`v10_5` and `v10_6` `a5_exact.c`), the exact `cv[5]* = rol12(b1*) ^ c1*` target identity, and empirical findings on the `(b15,b14,b13)=(0,1,0)` region.

**Verification status labels (kept strictly separate):**
- **Live verified (`review`, `valid: true`):** `v10_5` submission (`e24eab78`, `71.746122873654 g`, `2 MiB`, `mem_log2=21`).
- **Local verified:** `v10_6` (`a5_exact.c`, `71.514224 g`, `2 MiB`, `mem_log2=21`, `cf_mux_sel_1b` + `cf_cs_decode_eq8` + non-circular `g_pp_oc[0..24]` Appendix B & `F1` fixed).
- **Empirical findings (deep `tlim=1800s` resolution completed through `5.67M–6.56M` conflicts):** `(b15,b14,b13)=(0,1,0)` **`20/36 SAT, 0/36 UNSAT, 16 TO`** (`20/20 = 100%` of resolved are `SAT`; `p_UNSAT=3.779e-9`), `hip05_010` `k=230` (`10/10 SAT`), `k=234` (`7/16 SAT, 0 UNSAT`), and `hid6_19ab` `b17=1` fast refutation (`1/6, 5 UNSAT`).

Standalone witness replay:
```bash
python3 tools/verify_blake3_r3_refc2_witnesses.py --self-test
```

---

## 1. `REF_c2` Exact `T`-Family Algebraic Law

`REF_c2` acts on 4 message words of Block 1 (`R0` active set `{2, 3, 11, 13}`), parameterized by a 16-bit parameter `T = KA` with `RX = 0x4000 - KA` and `KB` chosen to satisfy the XOR/add compatibility predicates `pp_compat`:

```text
dm[2]  = T | (T << 16)          = (KA << 16) + KA
dm[3]  = KB << 16               (Twin 0: KB = RX - 0x02; Twin 1: KB = RX - 0x20)
dm[11] = -(T << 16)  mod 2^32
dm[13] = -T          mod 2^32
dm[i]  = 0           for all i not in {2, 3, 11, 13}
```

Under `BLAKE3` `MSG_PERM`, the active message-word trail across the 3 rounds is:
- **Round 0:** `{2, 3, 11, 13}`
- **Round 1:** `{0, 2, 7, 9}`
- **Round 2:** `{0, 4, 5, 12}`

Compatibility predicate (`pp_compat(d, x)`):
```c
c = d ^ x;
bad = (~(c ^ d)) & ((c >> 1) ^ c) & 0x7FFFFFFFu;
ok = ((c & 1u) == 0u) && (bad == 0u);
```
Both twins satisfy all five required checks simultaneously: `pp_compat(KB<<16, KB<<16)`, `pp_compat(-(KB<<16), KB<<16)`, `pp_compat(-KA, RX)`, `pp_compat(-(KB<<16), RX<<16)`, and `pp_compat(KA<<16, RX<<16)`.

| Twin | `KA` (`T`) | `KB` | `RX` | `KA + RX` | `b0[2]`, `b0[3]` | `cv[5]*` | `dm[2]`, `dm[3]`, `dm[11]`, `dm[13]` |
|---:|---|---|---|---|---|---|---|
| **0** | `0x1efd` | `0x2101` | `0x2103` | `0x4000` | `0x5d426901`, `0x69420001` | `0x636336b2` | `0x1efd1efd`, `0x21010000`, `0xe1030000`, `0xffffe103` |
| **1** | `0x1dd0` | `0x2210` | `0x2230` | `0x4000` | `0x5d426903`, `0x69420003` | `0x99a9704a` | `0x1dd01dd0`, `0x22100000`, `0xe2300000`, `0xffffe230` |

*(Twin 1 is the target used by both `v10_5` and `v10_6` below.)*

---

## 2. Exact `cv[5]* = rol12(b1*) ^ c1*` Target Identity

Across the `REF_c2` Twin-1 target family, the feasible Block-0 chaining-value word `cv[5]*` is governed by the exact relation:

```text
cv[5]* = rol12(b1*) ^ c1*
```

This identity explains the discrete family of feasible `cv[5]*` constants observed in `REF_c2` Twin-1 mining and pin-mask sweeps:
- `0x99a9704a` (`(b15, b14, b13) = (0, 1, 1)` — `v10_5` / `v10_6` baseline)
- `0x19a9704a` (`(b15, b14, b13) = (0, 1, 1)`, bit 31 flipped)
- `0x19a9504a` (`(b15, b14, b13) = (0, 1, 0)`, e.g. `hip05_010`)
- `0x99a9504a` (`(b15, b14, b13) = (0, 1, 0)`, bit 31 flipped)
- `0x83565fb0` (`(b15, b14, b13) = (0, 1, 0)`)

Notice that all three `010`-class targets (`0x19a9504a`, `0x99a9504a`, `0x83565fb0`) share the exact nibble pattern `(b15, b14, b13) = (0, 1, 0)` (hex nibble `5 = 0b0101`), distinguishing them from the `(0, 1, 1)` baseline (`0x99a9704a`, `0x19a9704a`, hex nibble `7 = 0b0111`).

---

## 3. `v10_5` (Live Verified) & `v10_6` `a5_exact.c` (Local Verified)

Both solvers target real-IV `REF_c2` Twin 1 (`flags=1 -> flags=10`, `k=229`, `u=27`, mask `k229p1_c0lo20_c2_b1_p1`: `pm = [0xfff00000, 0xffffffff, 0xffff01ff, 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff]`) strictly inside a **`<= 2 MiB` (`mem_log2=21`) freestanding ISO C99** footprint with zero floating point, zero variable shifts, zero `mul/div/mod` at `-O2`, 32-byte-aligned power-of-2 static arrays, per-bank read/write caps, and a single startup RNG call (`independent_uniform_random256`).

### Solver Comparison

| Metric | `v10_5` (**Live verified**: `e24eab78`, `review`, `valid: true`) | `v10_6` `a5_exact.c` (**Local verified**) | Delta |
|---|---:|---:|---:|
| Status | Live `review` (`valid: true`) | Local verified | — |
| Memory footprint (`mem_log2`) | `<= 2 MiB` (`21`) | `<= 2 MiB` (`21`, `text+data+bss = 1,997,117 B` with frozen caps; `1,904,640 B` static arena) | `<= 2 MiB` |
| Static arrays / active banks | 7 active (`6,7,9,10,11,12,14`; `13,15 = 0`) | 44 aligned arrays, 7 active (`6,7,9,10,11,12,14`; `13,15 = 0`) | — |
| Stage-B `n=32` holdout SAT | `27/32` (`CP99.9 = 0.570670`) | `27/32` (`CP99.9 = 0.570670`, identical `outcome_seq`) | parity |
| Stage-B `g_mem_raw_max` | `162,420,409,559,161,934` | `126,861,537,301,592,236` | **`-21.89%`** |
| Stage-B `g_mem_frozen_140x` | `236,883,584,448,552,620` | `186,541,865,656,416,096` | **`-21.25%`** |
| `TM_999 @ 1.40x` (`mem+wc+p0`, proxy) | `71.3445 g` | `71.0010 g` | `-0.3435 b` |
| Packaged `normalized_time_memory_log2` | **`71.746122873654 g`** (live `e24eab78`) | **`71.514224 g`** (local verified)* | **`-0.2319 b`** |

*\*The `v10_6` package uses full conservative AST accounting with `direct_gate_components: []`, including `cf_mux_sel_1b`, `cf_cs_decode_eq8`, and non-circular `g_pp_oc[0..24]` Appendix B accounting with `F1` fixed. (A draft template build at `p_sat_override=0.570000` measured `71.511931 g`.)*

### `v10_6` `a5_exact.c` Key Engineering Improvements (Zero-`SAT%`-Loss)

1. **4-way LRU scalar word cache (`wc4`) on `g_lc_pool` (`ab=14`, `512 KiB`):** Zero extra static RAM; cuts `rd_14` by `-16.4%` and `wr_14` by `-19.2%`.
2. **`uint16_t g_vmtf_stamp` (`ab=10`) with `vmtf_rescale()`:** Moved down from `uint32_t` (`ab=11`), freeing memory headroom and contributing to a `-76.4%` drop in `rd_11`.
3. **`O(n log n)` heapsort `vmtf_bump_analyzed()` with `g_anl_stamp[8192]` (`uint16_t`, `ab=9`):** Replaced `O(n^2)` insertion sort, cutting `rd_7` `-62.7%`, `rd_9` `-55.6%`, and `wr_9` `-42.3%`.
4. **Deferred `w0 <-> w1` swap on `vo==1u` blit misses + reduced `lit_val()` reads in `eval_gate_prop(GK_MAJ3, GK_FA)` + cached `g_vmtf_search` stamp in `backtrack_to()`.**
5. **Cross-arch parity & abort enforcement:** `x86_64 == aarch64` bit-exact across 34 checked fields at `50k` conflicts; `15/15` live bank-cap (`cap=100`) abort self-tests passed (`res=-1, abort=1, ovf=0`).
6. **Stage-A/B parity vs `v10_5`:**
   - Stage-A `n=32`: `22/32` SAT, `8` UNSAT, `2` `res=-1`, `0` timeouts (`v10_5` timed out on `idx=2`). `29/32` trials matched `v10_5` bit-exactly (`g_mem_raw_max = 133,244,189,745,589,686`, `-21.25%`).
   - Stage-B `n=32` (disjoint holdout, frozen `1.40x` caps from Stage-A): `27/32` verified SAT, `5` UNSAT (`idx = 4, 7, 13, 18, 19`), `0` timeouts, `0` aborts, `0` overflows, `max_bank_ratio = 0.684980` (`rd_14`, `idx=24`). `30/32` trials matched `v10_5` bit-exactly; all `27/27` SAT witnesses and `32/32` outcomes match identically (`outcome_seq = 11110110111110111100111111111111`).
   - Sanity check: `u_match_mean = 13.963 / 27`, `full_2blk_exact_matches = 0`, `20/20` plausible Stage-B checks clean.

### Appendix B / Accounting Fixes in `v10_6`
- `cf_mux_sel_1b` and `cf_cs_decode_eq8` properly accounted without bespoke direct components (`direct_gate_components: []`).
- Non-circular `g_pp_oc[0..24]` Appendix B output buffer separating cap outputs (`0..13`) and selection metadata (`14+`) from solver reads.
- `F1`-clean advice provenance breakdown (`293 B`, `log2 = 9`).
- Exact 64-step restoring division (`ceil(cap_mult * max)`) with zero `mul/div/varshift` in freestanding preprocessing.

---

## 4. Empirical Findings: `(b15,b14,b13)=(0,1,0)` `0/36 UNSAT` Discovery

**Status: Verified through `tlim=1800s` (`5.67M–6.56M` conflicts; ultra-heavy UNSATs past `6.6M` remain theoretically possible).**

Across `36` unique slots targeting `cv[5]*` values in the `(b15, b14, b13) = (0, 1, 0)` slice (contrast baseline `(0, 1, 1)` where `REF_99a9` sees `57/117` UNSAT):
- **Deep `tlim=1800s` resolution (`12` exact prior `TO@800–820s` seeds extended to `5.67M–6.56M` conflicts):** **`5/5` resolved `SAT`, `0/12` `UNSAT`, `7/12` `TO@1800s`** (`hip05_010` `k=232`: `2/2 SAT` at `2.88M / 4.93M`; `hip05_010` `k=234`: `2/7 SAT` at `3.62M / 4.09M`; `ref_010` `k=234`: `1/3 SAT` at `4.99M`).
- **Cumulative `(b15, b14, b13) = (0, 1, 0)` (`n=36`):** **`20/36 (55.6%) SAT, 0/36 (0.0%) UNSAT, 16 TO`** (`20/20 = 100%` of resolved are `SAT`; `p_UNSAT = 3.779e-9` and resolved `p_SU = 7.387e-6` vs `(0, 1, 1)` `REF_99a9`; `p_UNSAT = 5.191e-8` vs `hip05_19a9`).
- **`hip05_010` (`cv[5]* = 0x19a9504a`):** **`10/10 SAT`** at `k=230`; **`5/10 SAT, 0 UNSAT, 5 TO@1800s`** at `k=234` (`u=22`, `Δg_p = -1.166 b` vs baseline `k=232`); `k=0` `n=64` free-`cv` bit-bias map shows **zero hidden `b13=0` filter** (`fixed=0/224`, `Bonferroni<0.05 = 0`).
- **Combined `(0, 1, 0)` targets at `k=234` (`u=22`, `n=16`):** **`7/16 (43.8%) SAT, 0 UNSAT, 9 TO`** (`Δg_lo = -0.931 b`, `Δg_p = -1.078 b` vs baseline `k=232`).
- **`hid6_19ab` (`b17 = 1`):** fast refutation (**`1/6`, `5 UNSAT`**), isolating a sharp bit-level obstruction at `b17 = 1`.

All `20` `(0, 1, 0)` SATs landed within `570k–4.99M` conflicts (`<=2M: 11/20, <=3M: 16/20, <=4M: 17/20, <=5M: 20/20`), making `max_c = 5.0M` the key calibration target for `<= 2 MiB` freestanding `a5_exact.c` builds at `k=234` (`u=22`).

---

## 5. Reproducible Witness Verification

[`datasets/blake3_r3_refc2_2mib_witnesses.json`](../datasets/blake3_r3_refc2_2mib_witnesses.json) stores a sanitized sample of `6` verified Stage-B witnesses (`idx = 0, 1, 2, 3, 5, 6`; `idx, b0, cv1, m1a, m1b, k=229` only) from the `27/32` `v10_6` `a5_exact.c` holdout run.

[`tools/verify_blake3_r3_refc2_witnesses.py`](../tools/verify_blake3_r3_refc2_witnesses.py) (Python stdlib only) independently checks:
1. `REF_c2` Twin 0 & Twin 1 `pp_compat` identities and `MSG_PERM` trail `{2,3,11,13} -> {0,2,7,9} -> {0,4,5,12}`.
2. Real fixed-IV Block-0 compression (`flags=1`, `t=0`, `block_len=64`) yields `cv1_exp[5] == 0x99a9704a`.
3. `cv1` matches `cv1_exp` on all `229/229` pinned bits under `PIN_MASK` and satisfies `cv1[5] == 0x99a9704a`.
4. `m1a != m1b` and `(m1b[i] - m1a[i]) mod 2^32 == DEFAULT_DM[i]` for all `i in 0..15`.
5. `blake3_r3_compress_full(cv1, m1a, flags=10) == blake3_r3_compress_full(cv1, m1b, flags=10)` (`512/512`-bit exact equality).

```bash
python3 tools/verify_blake3_r3_refc2_witnesses.py --self-test
```
