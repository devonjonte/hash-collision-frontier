# A Unified Theory of Reduced-Round Hash Cryptanalysis: Three Mechanisms Explaining `BLAKE2/3`, `SHA-256/512`, and `Keccak`

*December 20, 2026 · Standalone 8-page PDF: [`UNIFIED_CRYPTANALYSIS_THEORY.pdf`](https://devonjonte.github.io/blincs-paper/UNIFIED_CRYPTANALYSIS_THEORY.pdf) · Machine-checked in Lean 4.34.1 ([`proofs/UnifiedCryptanalysisTheory.lean`](proofs/UnifiedCryptanalysisTheory.lean), **12 master theorems**, zero `sorry`, zero `native_decide`, zero `mathlib`), alongside [`proofs/Blake3R4Weaknesses.lean`](proofs/Blake3R4Weaknesses.lean), [`proofs/Sha2ScheduleAndRecords.lean`](proofs/Sha2ScheduleAndRecords.lean), [`proofs/Keccak.lean`](proofs/Keccak.lean), and 12 community proof modules by `@0xplemonade`.*

Reduced-round hash collision research often looks like a collection of family-specific tricks across ARX (`BLAKE2`/`BLAKE3`), ARX-Boolean (`SHA-256`/`SHA-512`), and quadratic sponges (`SHA-3`/`Keccak`/`TurboSHAKE128`/`MiniSHAKE128`). Across more than thirty attacks, barriers, and structural observations in this repository, **every result organizes around one 3-phase collision anatomy driven by three elementary mechanisms**:

```text
  PHASE 1: OPENING                 PHASE 2: MID-ROUND COLLAPSE            PHASE 3: OUTPUT ABSORPTION
  (Message Injection & Pinch)      (Local Nonlinearity Cliff)             (Projection Fiber & Width)
  ───────────────────────────      ─────────────────────────────────      ─────────────────────────────
  Mechanism 2:                     Mechanism 1:                           Mechanism 3:
  Step Rigidity & Kernel Bypass    Two-Group Mismatch Gate                Output Fiber & Width Law
  (Pinch Law, L_min=9, ker(θ))     (MSB Cliff / adp^⊕≤1/2 vs. deg-2 χ₅)  (W-free peel, Fold, 32→64b)
```

*(Scope & notation: rebound, biclique, generic algebraic, and side-channel attacks sit outside these three mechanisms and require separate evaluation. All defensive bounds follow the canonical 4-Rung Ladder in [`POSTMORTEM_BLAKE3_R3.md`](POSTMORTEM_BLAKE3_R3.md). Notation: `r` = rounds, `s` = SHA-2 steps, `hw` = Hamming weight, `NAF` = signed non-adjacent form, `adp^⊕` = additive-to-XOR differential probability, `R0_Col`/`R0_Diag` = BLAKE column/diagonal half-rounds, `PNB` = probabilistic neutral bits.)*

---

## The Three Mechanisms (60-Second Mental Model)

1. **Mechanism 1 — The Two-Group Mismatch Gate (Local Nonlinearity):**
   Local resistance exists only because two operations fail to commute:
   - **ARX / ARX-Boolean (`BLAKE2/3`, `SHA-2`):** modular addition $(\mathbb{Z}_{2^w}, +)$ vs. bitwise XOR $(\mathbb{F}_2^w, \oplus)$ (plus `Ch`/`Maj` in `SHA-2`). *One sharp dichotomy:* binary carries flow strictly upward ($0 \to \dots \to w-1$) and **fall off a zero-carry cliff at bit $w-1$ (`adp^⊕ = 1`)**, whereas every active non-MSB XOR pays **`adp^⊕ ≤ 1/2` (`≥ 1.000` bit)** and every nonzero rotation knocks $\mathrm{MSB}_w$ off the cliff!
   - **Quadratic S-Box (`Keccak` / `Ascon`):** linear $(\theta,\rho,\pi)$ vs. degree-2 $\chi_5(x)_j = x_j \oplus (\neg x_{j+1} \land x_{j+2})$. *One root cause:* **every directional derivative of a degree-2 map is affine** ($\deg \Delta_a f \le 1$).
2. **Mechanism 2 — Step Rigidity, the Collision Pinch, & Injection Kernels (Where Inputs Enter):**
   In both ARX quarter-rounds (`BLAKE`/`ChaCha`) and `SHA-2` Davies–Meyer steps, fixed-message updates are bijections and fixed-state message injections are injective (**Pinch Law**): no 1-step/1-round full-state collision can happen from equal state, so every collision must open a nonzero state difference early and cancel it via a *later* message injection. Conversely, whenever controllable inputs admit a nonzero difference inside $\ker(\text{first } d \text{ mixing layers})$, those $d$ rounds vanish.
3. **Mechanism 3 — Output Projection Fibers & Bidirectional Word Width (What the Attacker Sees):**
   The final output map $\pi_{\mathrm{out}} : \mathcal{S} \to \mathcal{Y}$ leaves a hidden-state fiber $|\pi_{\mathrm{out}}^{-1}(y)|$. Zero hidden bits let attackers peel final rounds backward for free (`SHA-2` 4-step `W`-free peel; `BLAKE3` 64 B XOF); 32 B folded outputs create same-column cancellation alongside a `+2 mod 4` diagonal barrier; and widening $w : 32 \to 64$ trades slower per-round sparse diffusion ($\propto 1/w$) against stronger recursive carry cascades.

---

## Pillar I — The Two-Group Mismatch Engine (`UnifiedCryptanalysisTheory.lean`, Theorems 1–5)

### Master Law 1: Complete All-Width MSB-Cliff & `adp^⊕ ≤ 1/2` Dichotomy (`msb_cliff_and_adp_dichotomy` & `msb_cliff_universal_law`)
For **every** bit-width $w \ge 2$, bit $w-1$ ($\mathrm{MSB}_w = 2^{w-1}$) divides $(\mathbb{Z}_{2^w}, +)$ vs. $(\mathbb{F}_2^w, \oplus)$ into two exact regimes:
- **ON the cliff ($\Delta = \mathrm{MSB}_w$):** $x + \mathrm{MSB}_w = x \oplus \mathrm{MSB}_w$ and $\mathrm{MSB}_w + \mathrm{MSB}_w = \mathrm{MSB}_w \oplus \mathrm{MSB}_w = 0$ (exact zero-carry isomorphism, `0` bits).
- **OFF the cliff ($\Delta \notin \{0, \mathrm{MSB}_w\}$):** At any lowest active non-MSB bit $k < w - 1$, exactly `2/4` input bit pairs flip the carry into bit $k+1$ (`adp^⊕ ≤ 1/2`, paying **`≥ 1.000` bit** per active non-MSB XOR gate), AND **every** rotation $0 < r < w$ knocks $\mathrm{MSB}_w$ strictly below bit $w-1$ into the carry zone!

*Four previously separate discoveries drop out immediately as one dichotomy (and clarify where non-MSB cancellation sits):*
- **Why pure-MSB ARX trails break vs. Goldzweig's non-MSB `0x1dd0` 3-round `BLAKE3` collision:** Goldzweig's `0x1dd0`/`0x2230`/`0x2210` differences carry **no MSB bit** and rely on non-MSB bit-sign duality (`R2_Diag` drops to `0.00 b` in signed-modular vs. `12.0 b` XOR, and Monte Carlo `R1_Diag + R2 ≈ 49 b` vs. `114 b` XOR). The off-cliff half of this law explains why *no* pure-MSB trail can stay carry-free across rotations — yielding honest **Rung-2 `r0_free=True`** + free `Δblen/Δflags/Δctr` bounds of `3r = 5b`, `3.5r = 8/10b`, and `4r = 12b` (free-CV/meta) / `15b` (same-len) (`drat-trim` verified).
- **`SHA-256` Carrier `K_31` (`b = 31`):** shifting Porechna's 39-step carrier from $b=30$ to the MSB cliff $b=31$ kills bit-31 carries, raising Row-28 probability from `9/128` to `1/8`, wiping out all `72/128` dead $\sigma_0(W_{11})$ sign classes (`0/128` dead!), and making the second-order schedule commutator vanish uniquely at $b=31$.
- **`SHA-256` Pre-Key Smuggler:** setting $\Delta d_4 = \Delta h_4 = \mathrm{MSB}_{32}$ cancels $\Delta d_4 + \Delta h_4 = 0$ identically across every secret key word `sk[0]`!
- **`BLAKE3` Round-2 Probability-1 Full-State MSB Eraser (Community Proof, PR `#9` by `@0xplemonade`):** [`proofs/Blake3R2MsbEraserAndFactP.lean`](proofs/Blake3R2MsbEraserAndFactP.lean) independently applies the exact same MSB-cliff identity (`add_msb_eq_xor_msb`, `msb_add_msb`, and `rotr_{w/2}` involution!) to prove for every even width $w = 2r_1$ that flipping the MSB on 7 message words erases a 6-bit post-R1 state difference to the **all-zero full state (`512/512` at $w=32$, `1024/1024` at $w=64$) across all 8 `G`-calls of Round 2 with probability 1**!
- **`SHA-256` 40-step $\mathrm{GF}(2)$ collapse:** the extra step forces the sole surviving seed onto $W_0 = \mathrm{MSB}_{32}$.

### Master Law 2: One Exact $2 \times 2$ Bit-Serial Operator (`qd_automaton_unifies_linear_diff_and_fixedkey`)
**One** inductive $2 \times 2$ bit-serial quasidifferential automaton over arbitrary bit-width $n$ specializes with zero extra assumptions to:
1. **Wallén signed linear hulls** ($\Delta = 0$),
2. **Lipmaa–Moriai XOR differentials $\mathrm{xdp}^+$** ($u = 0$), and
3. **Fixed-key / fixed-constant Fourier swings** (explaining why real FIPS $K_r$ constants flip `SHA-256` 9s/10s hulls by $26.7\sigma$ and swing `SHA-1` by $+1{,}279\sigma$, and why RFC 8439 constants suppress `ChaCha` hulls by $1{,}259\times$).

### Master Law 3: Involution Cancellation vs. Geometric Alignment (`signed_hull_involution_and_geometric_series_laws`)
Standard Parseval RMS ($\sqrt{\sum c^2}$) and Markov trail summation ($\sum 2^{-w}$) err in opposite directions depending on trail signs:
- **Destructive cancellation (exact zero):** Whenever a weight-preserving, sign-reversing bijection $\iota$ acts on the trail space (proved by genuine `List.Perm` reindexing: $S = -S \implies S = 0$), **every nonzero trail cancels to exact integer $0$**! Specializing to the chained-addition LSB carry-fork yields the exact `iff` law $(a_1 \oplus b_1 \oplus b_3 \oplus g_3) = 0$ — unifying `1,136`-trail exact zero on 12-step `SHA-256`, `718/718` Z3-proved coupled-carry ghost trails on `BLAKE3`, `40,547`-trail exact zero on 3-round `AES`, and all-weights $\infty\times$ round-constant separations across `SHA3-256`, `TurboSHAKE128`, and `MiniSHAKE128`!
- **Constructive alignment (exact rational hull):** When signs align without involution, carry extensions form exact geometric series proved for all depths $N$: $\sum (1/4)^k \to \mathbf{4/3}$ (`ChaCha20`/`BLAKE3`) and $\sum (k+1)(1/4)^k \to \mathbf{16/9}$ (`BLAKE2b`).

### Master Law 4: Monotone Carry Threshold $\implies$ Universal Midpoint-PNB (`midpoint_pnb_universal_optimality`)
Because backward borrow $\mathbf{1}[z < s]$ across a $k$-bit PNB block ($M = 2m = 2^k$) is a monotone threshold, its exact $L_1$ disagreement count $\sum_{s < 2m} |s - g|$ is uniquely minimized at the **midpoints $g \in \{m, m-1\}$** (`0x8000…` / `0x7fff…`), holding exact error $1/4$ and **constant correlation $+1/2$ independent of $k$** — an exact **$2^{k-1}\times$ bias gain ($4^{k-1}\times$ fewer queries)** over traditional zero-PNB (`g = 0`, correlation $2^{-k}$).

### Master Law 5: Degree-2 S-Box Linearization & Closed-Form Degree (`quadratic_sbox_derivative_and_degree_laws`)
Paired with [`Chi5DerivativeLinearization.lean`](proofs/Chi5DerivativeLinearization.lean) and [`Keccak.lean`](proofs/Keccak.lean): because Keccak's $\chi_5$ has degree 2, every differential fiber is affine, an unbiased lane-3 difference `r` preserves exact **$+1/2$ bias** on both $\Delta A[2]$ and $\Delta A[2] \oplus \Delta A[3]$, the `(K, V)` affine-hull propagator simultaneously yields **1-pair deterministic `7/12`r distinguishers on `TurboSHAKE128`/`SHAKE128`** and **all-$2^{1600}$ concrete-pair 3r impossibilities on `SHA3-256`**, and the first-order differential degree obeys $\deg(\Delta A_r) = 2^{r-2} - 2$ (`14` at 6r, `30` at 7r `TurboSHAKE128`).

---

## Pillar II — Step Rigidity, the Collision Pinch, & Injection Kernels (`cross_family_step_rigidity_pinch_law` & `coupling_graph_bypass_and_countermeasure_laws`)

### Master Law 6: Cross-Family Step-Rigidity & Collision Pinch Law (`cross_family_step_rigidity_pinch_law` — NEW)
Proved simultaneously across **every** bit-width $w$ and **every** rotation tuple $(r_1, r_2, r_3, r_4)$ for both ARX quarter-rounds (`BLAKE3`, `BLAKE2s`, `BLAKE2b`, `ChaCha`) and `SHA-2` Davies–Meyer steps (`SHA-256`, `SHA-512`):
- **Fixed message $\implies$ bijection / state recovery:** No nonzero internal state difference can vanish without a message difference (ARX: full `(a,b,c,d)` bijection; `SHA-2`: fixed `t1` uniquely determines `(a..g)`).
- **Fixed input state $\implies$ injective message entry:** No nonzero message difference can preserve the state across one step/quarter-round (in `SHA-2`, $\Delta t_1 \neq 0 \implies \Delta a_{t+1} \neq 0 \land \Delta e_{t+1} \neq 0$; in `BLAKE`/`ChaCha`, $(\Delta m_x, \Delta m_y) \neq (0, 0) \implies \Delta G \neq 0$).
- **Pinch Corollary:** Paired with `arx_round_msg_injective` (`Blake3R4Weaknesses.lean`), `L_min = 9` / `q = 14` (`Sha2ScheduleAndRecords.lean`), and `D6`/`D7` (`Frontier.lean`/`Blake3.lean`), every reduced-round full-state collision MUST open a nonzero state difference early and cancel it via a *later* message injection — cleanly organizing the 3-phase anatomy of Goldzweig's 3-round `BLAKE3` collision (`{2,3,11,13}`), Dariia Porechna's (`@dariolina`) 39-step `SHA-256` **ordinary** collision (`ef0e26f8-...`, now down to `82.49g` alongside `@Jbenisek`/`@lamb356`'s 41R–42R SFS collisions), and 5r/6r `SHA3-256` connectors.

### Master Law 7: Injection-Kernel Bypasses (`coupling_graph_bypass_and_countermeasure_laws`)
Conversely, whenever controllable inputs admit a nonzero difference inside $\ker(\text{first } d \text{ mixing layers})$, the attacker enters Round $d$ at zero cost:
- **`Keccak` (`SHA-3`, `TurboSHAKE128`, `MiniSHAKE128`):** Co-column pairs $(\Delta A[x, y_1] = \Delta A[x, y_2])$ lie in $\ker(\theta)$ (`0` column-parity change), forming the universal Round-0 gateway for both unkeyed collisions and keyed-wrapper bypasses.
- **`SHA-256` / `SHA-512`:** Late injection in $W[12..15]$ skips 12 compression steps (`runSteps` invariant); pre-key injection in $W[0..3]$ before a secret key at $W[4]$ triggers the **Pre-Key Smuggler** (`Ch(0xffffffff, f, g) = f`, `MSB + MSB = 0` → `6/8` matching words across `sk[0]`, breaking 11 steps on `8/8` keys), sealed at Step 0 by **Keyed-IV (`IV_sk`)**.
- **`BLAKE2/3`:** `R0_Col` reads only `m[0..7]` and ignores `m[8..15]` (`R0_Diag`), letting differences in `m[8..15]` skip half a round.
- **Dual-Pipe (`MD4`/`MD5`/`SHA-1`):** Fixing Pipe A on a constant subspace $E_A(M) = C_A$ reduces dual-pipe MITM to single-pipe $E_B(M) = Y^* \oplus C_A$.

---

## Pillar III — Output Projection Fibers & Bidirectional Width Scaling (Laws 8–9)

### 3a. Output Projection Fibers & Fold Geometry (`projection_peel_and_diagonal_fold_barrier` — Law 8)
1. **Zero-Hidden-State Backward Peel (All Widths $w$):**
   - `SHA-256`/`SHA-512` Davies–Meyer exposes `0` hidden bits → our all-width **4-Step Schedule-Free Digest Peel** (`peel_a_m7`) recovers exact internal `s0.d` directly from the digest with zero knowledge of the message schedule `W` or round constants `K`. Any final-step divergence $\delta \neq 0$ forces $\mathrm{hw}(\Delta H[0]) + \mathrm{hw}(\Delta H[4]) \ge 2$, proving `hw = 2` is the exact Depth-4 near-collision minimum.
   - `BLAKE3` 64 B unfolded XOF exposes `0` hidden bits (`331.6σ` vs. `13.05σ` folded at 2r).
2. **Projection Alignment Geometry (The Diagonal-Fold Coupling Barrier):**
   - In 32 B folded `BLAKE3`/`ChaCha` (`y_i = v_i ⊕ v_{i+8}`), every fold pair sits in the **exact same column** (`col(i) = col(i+8)`) — explaining why odd-half-round fold-canceling masks break **1.5r folded `BLAKE3` (`248.8σ`) and 3r folded `ChaCha` (`2^{26.9}` blind key recovery)** — yet every fold pair bridges **two distinct diagonals shifted by `+2 mod 4`** (`Diag 0 ↔ Diag 2`, `Diag 1 ↔ Diag 3`), blocking single-diagonal folded masks at the next even half-round (**2.0r `BLAKE3` / 4r `ChaCha`**).

### 3b. Bidirectional $32 \to 64$-Bit Width Scaling (`sha2_s0_modular_fixed_points_and_coupled_carry` — Law 9 & Empirical Width Law)
Widening word size $w : 32 \to 64$ pits slower per-round **sparse diffusion** ($\rho_{\mathrm{diff}} \propto 1/w$, making sparse trails persist farther per round) against **recursive carry and capacity gains** ($\gamma_{\mathrm{rec}}$):
- **`BLAKE2s/3` ($32$-b) vs. `BLAKE2b` ($64$-b):** Pure permutation schedule $\implies \gamma_{\mathrm{rec}} = 0$. Only sparse-diffusion slowing acts → `BLAKE2b` leaks `0.5r–1.0r` farther per round than `BLAKE2s`/`BLAKE3` (live `3.0r` unknown-key `BLAKE2b`-MAC distinguisher on `8/8` keys), while a single diagonal feed-forward layer forces higher minimum linear mask weight (`W_ff = 7` vs. `6`). Full `BLAKE2b` pairs wider words with `12r` vs. `7r`/`10r`.
- **`SHA-256` ($32$-b) vs. `SHA-512` ($64$-b):** Recursive $\sigma_0/\sigma_1$ expansion chains modular carries $\implies p_{64} \approx p_{32}^2$ (`12.3×/step` harder $\sigma_0$ SAT rate; `σ₁` NAF `1→1` drops `18/64 → 0/128` [`drat-trim`]; both admit exact modular $\sigma_0$ fixed points and exact all-$n$ coupled-carry zero-crossings at $c = 2^{n-1}$, proved in Law 9).
- **`Keccak-f[800]` ($w=32$) vs. `Keccak-f[1600]` ($w=64$):** Bit-sliced $\chi_5$ has zero inter-slice carry; 64-bit `SHA3-256` shows a `129.7σ` 4r masked differential-linear bias where 32-bit `Keccak[800]` stays at noise, whereas halving $w$ increases 6-bit $\rho$-cycles (`20` vs. `8`) and lowers 5r collision cost (`34.01` vs. `42.9`).

---

## Appendix A — Companion Application: Keyed Hash Wrappers (`Laws 10–11`)

The three mechanisms above also govern keyed hash wrappers and stateless hash-based signatures (full red-team in [`SLINCS_VNEXT_REDTEAM_REPORT.md`](SLINCS_VNEXT_REDTEAM_REPORT.md) and [`proofs/SlhDsaAttacks.lean`](proofs/SlhDsaAttacks.lean)):

- **Law 10 (`Keccak` Row-0 Multi-Column Tweak Duplication — `minishake128_slincs_7clique_no_8bit_chi0_cube`):** Co-column tweaks in `Keccak` expose 512 bits in $\ker(\theta)$ (`7/24` FIPS 205 `SLH-DSA-SHAKE` distinguisher) and a 26-bit $\chi_0$-independent cube. Duplicating a 58-bit tweak across Row-0 lanes admits Lean 4 Pigeonhole clique covers over all $2^{58}$ subsets: **15 cliques (`α ≤ 15 < 17`)** on `Keccak-f[1600]` and **7 cliques (`α ≤ 7`, exact `4`)** on 32-bit `Keccak-f[800]` / `MiniSHAKE128` (confirmed live on 64 cores: 9-D 4r cubes drop `256/256 → 0/256` and `512/512 → 0/512`).
- **Law 11 (Universal 64-Byte Prime-31 `Pack_2` — `slincs_vnext_pack2_universal_laws`):** Folding dual parity `q_0 = L ⊕ rotl(R, 32)`, `q_1 = R ⊕ rotr(L, 1)` mod `P = 64 − 2n` into `BLAKE3`'s `R0_Col` (`blk[0..P−1]`) with verbatim `L ‖ R` in `blk[P..63]` works across all $N \in \{128, 144, 160\}$ (`gcd(31, N) = 1` ⇒ exact 2-element kernel `{(0,0), (allOnes, allOnes)}`, zero self-cancellation inside `R0_Col`, `3.61–4.62σ` noise at `1.5r`, and `19/56` active `G` at `N = 128, 160`).
- **Uniform Hidden-State Binding (`L_out ≤ W − 2N`):** Withholding at least `2N` internal state bits blocks both zero-hidden-state backward peels (`SHA-256`, `64 B` `SHA-512`, `64 B` `BLAKE3` XOF) and low-capacity sponge collisions (`SHAKE128` at `N > 128`) with zero primitive-type branching.

---

## Law 12 — Universal Quotient-Collapse & Keccak Pigeonhole Door 3 Law (`KeccakDoor3Universal.lean` — NEW)

One unifying principle explains every major Wave-3 and community breakthrough across all three families — **Quotient-Invariant Subspace Collapse**: whenever a shift $\delta \neq 0$ lies inside $\ker(\pi)$ of a round/output projection $\pi$, those rounds vanish unconditionally:

| Family / Phenomenon | Quotient $\pi$ | Vanishing Subspace $\ker(\pi)$ | Consequence |
|---|---|---|---|
| `SHA-256 R=39` Mode-C (`@0xplemonade`, PR `#17`) | `(A13, E13)` state | `(+dw,+dw,+dw,+dw)` on `(A17,EL17,ER17,W17L)` | Collapses Mode-C onto `≤ 8` `dW12` cosets |
| `BLAKE3` `Mix64++` (refuted) | `R0_Col` (`a0, a1`) | `(0, 0, 0, v ‖ v)` via `(1 + y^8)` | `1,014.36σ` 1.5r leak (killed by `Mix64*`) |
| `BLINCS` cross-shape `VK` (caught) | `0x4..0xB` tweaks | `Δshape4` omitted outside `0xE:0` | Instant WOTS-MT reuse (killed by `0xE:4/1/0`) |
| `Keccak` Door 1 / Door 2 | `θ` / `χ₀` | Co-column / unrotated Row-0 | Closed by `(0,0)+(1,0,rot=24)` (`α = 6`) |
| **`Keccak` Door 3 (`KeccakDoor3Universal.lean`)** | `θ` + `χ₀` rows | **Any `m ≥ 6` message lanes** (`gcd(3,5)=1` + Pigeonhole!) | **Immune to ALL `rot` & linear pre-mixers (`Grassmann`)!** |

**Breakthrough Live Silicon Receipts (`x86-workhorse`, 62 Zen 4 cores, zero key conditions, rotated Row-0 tweaks active):**
Because `gcd(3, 5) = 1`, any two distinct lanes `(x, y₁) ≠ (x, y₂)` in a shared Keccak column land in **distinct `π`-rows**, so **all `w` CP-kernel variables are unconditionally `χ₀`-independent (`deg(R₁) = 1`)**; adding `(4, 9)` to `(2, 7)` hits four pairwise-distinct `π`-rows `{4, 2, 3, 1}` (**`2w` variables**, verified `bad_pairs = 0/8128` on `f[1600]` and `0/2016` on `f[800]`):

- **`MiniSHAKE128` (`Keccak-f[800]`, 12r full, *ordinary 2-child `32 B` Merkle node*, `rot=8`):** `32-D` control (`8.48 s`): `396/800` zero bits; **`33-D` LIVE (`18.29 s`, `469.7 M/s`): `800/800` zero bits (`544/544` rate — 50.0% of full `MiniSHAKE128`!)**. Closing Door 3 on `f[800]` requires `1-child ≤ 20 B` (not just `k ≤ 2`!).
- **`TurboSHAKE128` / `SHA3-256` (`Keccak-f[1600]`, *3-child `48 B` `TriFold`*, `rot=24`, pair `(2,7)` only):** `32-D` control (`9.56 s`): `781/1600` zero bits; **`33-D` LIVE (`19.45 s`, `441.7 M/s`): `1600/1600` zero bits (`1088/1088` rate — 50.0% of full `TurboSHAKE128`!)**.
- **`TurboSHAKE128` / `SHA3-256` (`f[1600]`, *4-child `64 B` `QuadFold`*, `rot=24`, `128` vars `(2,7)+(4,9)`):** Exact `deg(R₁) = 1` proved in Lean 4 + Python (`0/8128` bad pairs) implies **`7/12`-round (`58.3%`) `65-D` (`2^65 ≪ 2^128`) full `1600/1600` zero-sum distinguisher** on all keys and tweaks!
- **Negative control (honesty check):** Re-testing our initial `4.73σ` peak on `BLAKE3 3.0r` `XOF-64` (`m = 0`, `t_bit = 31`, `s[4][27]`) at `N = 2^26` yielded `1.265σ` pure noise — properly falsified!
- **Scope:** Zero-sum cubes are **unconditional integral/PRF/indifferentiability distinguishers** (not collisions/preimages by themselves). On `f[1600]`, binary `k ≤ 2` (`32 B = 4` lanes `≤ 5`) closes Door 3 completely!

---

## Appendix B — Lean 4.34.1 Theorem Map (`proofs/UnifiedCryptanalysisTheory.lean`)

All 12 master theorems below compile in pure Lean 4.34.1 (`lean proofs/UnifiedCryptanalysisTheory.lean`, zero `sorry`, zero `native_decide`, zero `mathlib`):

| Law | Lean 4 Theorem | Core Cryptanalytic Phenomenon |
|---|---|---|
| 1 | `msb_cliff_and_adp_dichotomy` (`msb_cliff_universal_law`) | All-width on-cliff zero-carry (`x+MSB=x⊕MSB`) vs. off-cliff `adp^⊕ ≤ 1/2` & rotation exit |
| 2 | `qd_automaton_unifies_linear_diff_and_fixedkey` | All-$n$ $2\times 2$ bit-serial quasidifferential automaton (Wallén + Lipmaa–Moriai + fixed-key swings) |
| 3 | `signed_hull_involution_and_geometric_series_laws` | `List.Perm` exact-zero involution, LSB carry-fork `iff`, & constructive $4/3$, $16/9$ geometric hulls |
| 4 | `midpoint_pnb_universal_optimality` | Symbolic all-$m$ Midpoint-PNB optimality (constant $+1/2$ correlation, exact $2^{k-1}\times$ gain) |
| 5 | `quadratic_sbox_derivative_and_degree_laws` | `Keccak` $\chi_5$ unbiased-partner $+1/2$ preservation & closed-form $\deg(\Delta A_r) = 2^{r-2}-2$ |
| 6 | `cross_family_step_rigidity_pinch_law` | All-width ARX quarter-round + `SHA-2` step bijection & fixed-state message injectivity (Pinch Law) |
| 7 | `coupling_graph_bypass_and_countermeasure_laws` | `Keccak` $\ker(\theta)$, `SHA-2` late-tweak & Pre-Key Smuggler / Keyed-IV, Dual-Pipe `CONST_A` |
| 8 | `projection_peel_and_diagonal_fold_barrier` | All-width `SHA-2` 4-step schedule-free peel, Depth-4 `hw ≥ 2`, & ARX Diagonal-Fold Coupling Barrier |
| 9 | `sha2_s0_modular_fixed_points_and_coupled_carry` | `SHA-256`/`SHA-512` $\sigma_0$ modular fixed points & all-$n$ coupled-carry zero-crossing ($c = 2^{n-1}$) |
| 10 | `minishake128_slincs_7clique_no_8bit_chi0_cube` | `Keccak-f[800]` 7-clique Pigeonhole cover (`α ≤ 7`, exact `4` over all $2^{58}$ subsets) |
| 11 | `slincs_vnext_pack2_universal_laws` | All-width `gcd(31, N) = 1` prime-31 dual-parity kernel & zero-cancellation `i % P` fold law |
