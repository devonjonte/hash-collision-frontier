/-
  Pure-kernel, all-width Lean 4 formalization of structural SHA-2 round transformations,
  cross-step message-schedule cancellations, zero-borrow bitmask algebra, and Single-Claw
  neutral absorption (zero `sorry`, zero `bv_decide`, zero `native_decide`).

  Contents:
    1. `sha2_t1_elim_bridge` & `sha2_dual_e_elimination`:
       2-step Dual-E elimination (all `±1` coefficients, ALL bit widths `w`) eliminating
       `E[i+4]`, `T[i]`, and `T[i+4]` simultaneously.
    2. `sha2_elim_e2_identity`:
       2-step E-eliminated relation (`E[i+8] - 2*A[i+4] - A[i] + ... = 0`, ALL bit widths `w`).
    3. `sha2_w_stride9_elim` & `sha2_w_3step_q_elim`:
       Stride-9 (`Step i - Step(i-9)`, all `±1` coeffs) and 3-step (`Step i + Step(i-16) - Step(i-7)`)
       message-expansion eliminations (ALL bit widths `w`).
    4. Weird bit-level SHA-256 `σ₁`/`σ₀` linear cancellations (ZERO carries!):
       - `sha256_s1_top_stride2_cancel`: `s1(y)[22+k] ^^ s1(y)[24+k] = y[7+k] ^^ y[11+k]` (`k < 8`).
       - `sha256_s1_s0_cross_step_cancel`: `s1(y)[22+k] ^^ s1(y)[24+k] ^^ s0(y)[4+k] = y[22+k]` (`k < 8`),
         directly recovering 8 raw message bits `W[i-2][22..29]` across steps `i` and `i+13`!
    5. Zero-borrow mask & MSB involution laws (ALL bit widths `w`):
       - `drop_mask_exact_diff`: `(A &&& ~~~M) = (B &&& ~~~M) → A - B = (A &&& M) - (B &&& M)`.
       - `msb_xor_add_involution`: `(x ^^^ (1 <<< (w - 1))) + (1 <<< (w - 1)) = x` (`w ≥ 1`).
    6. Atomic Single-Claw (`A[i]`-free `E[i+4]`-invariant & neutral `E[i]`-absorption, ALL widths `w`):
       - `sha2_single_claw_e_invariant`: shifting `(A[i], W[i]) ↦ (A[i] + δ, W[i] - δ)` leaves
         `E[i+4]` bit-for-bit identical while shifting `T1[i]` and `A[i+4]` by `-δ`.
       - `sha2_single_claw_neutral_e_absorb`: shifting `(E[i], W[i]) ↦ (E[i] + δ, W[i] - δ)` leaves
         `T1[i]`, `A[i+4]`, and `E[i+4]` all bit-for-bit identical.
-/

namespace HashFrontier.Sha2WeirdTransformations

private theorem bv_add_neg_self {w : Nat} (x : BitVec w) : x + -x = 0#w := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

/-! ## 1 & 2: All-Width 2-Step Dual-E and E-Eliminated Compression Identities -/

/-- Generic SHA-2 compression step equations at step `i` (width `w`). -/
structure StepEqs (w : Nat) where
  Ai   : BitVec w
  Ai4  : BitVec w
  Ei   : BitVec w
  Ei4  : BitVec w
  Ti   : BitVec w
  sg0  : BitVec w
  sg1  : BitVec w
  ch   : BitVec w
  maj  : BitVec w
  K    : BitVec w
  W    : BitVec w
  hT   : Ti = Ei + sg1 + ch + K + W
  hE   : Ei4 = Ai + Ti
  hA   : Ai4 = Ti + sg0 + maj

/-- Exact `T_1`-eliminated bridge `E[i+4] + sg0 + maj = A[i+4] + A[i]` (ALL widths `w`). -/
theorem sha2_t1_elim_bridge {w : Nat} (s : StepEqs w) :
    s.Ei4 + s.sg0 + s.maj = s.Ai4 + s.Ai := by
  rw [s.hE, s.hA]
  ac_rfl

/-- Theorem 1 (Dual-E, ALL bit widths `w`, ALL `±1` coefficients):
    Combining step `i` (`s0`) and step `i+4` (`s4`, sharing `s4.Ei = s0.Ei4` and `s4.Ai = s0.Ai4`)
    eliminates `E[i+4]`, `T[i]`, and `T[i+4]` simultaneously! -/
theorem sha2_dual_e_elimination {w : Nat} (s0 s4 : StepEqs w)
    (hElink : s4.Ei = s0.Ei4) (_hAlink : s4.Ai = s0.Ai4) :
    s4.Ai4 - s0.Ai4 - s0.Ai - s4.sg0 - s4.maj + s0.sg0 + s0.maj
      - s4.sg1 - s4.ch - s4.K - s4.W = 0#w := by
  have hb := sha2_t1_elim_bridge s0
  have hA4 : s4.Ai4 = s0.Ei4 + s4.sg1 + s4.ch + s4.K + s4.W + s4.sg0 + s4.maj := by
    rw [s4.hA, s4.hT, hElink]
  have hsum : s4.Ai4 + s0.sg0 + s0.maj =
      s0.Ai4 + s0.Ai + s4.sg0 + s4.maj + s4.sg1 + s4.ch + s4.K + s4.W := by
    calc s4.Ai4 + s0.sg0 + s0.maj
        = (s0.Ei4 + s0.sg0 + s0.maj) + s4.sg1 + s4.ch + s4.K + s4.W + s4.sg0 + s4.maj := by
            rw [hA4]; ac_rfl
      _ = (s0.Ai4 + s0.Ai) + s4.sg1 + s4.ch + s4.K + s4.W + s4.sg0 + s4.maj := by rw [hb]
      _ = s0.Ai4 + s0.Ai + s4.sg0 + s4.maj + s4.sg1 + s4.ch + s4.K + s4.W := by ac_rfl
  have h_eq : s4.Ai4 - s0.Ai4 - s0.Ai - s4.sg0 - s4.maj + s0.sg0 + s0.maj - s4.sg1 - s4.ch - s4.K - s4.W =
      (s4.Ai4 + s0.sg0 + s0.maj) - (s0.Ai4 + s0.Ai + s4.sg0 + s4.maj + s4.sg1 + s4.ch + s4.K + s4.W) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    ac_rfl
  rw [h_eq, hsum, BitVec.sub_self]

/-- Theorem 2 (2-step E-elimination, ALL bit widths `w`):
    `E[i+8] - 2*A[i+4] - A[i] + sg0[i] + maj[i] - sg1[i+4] - ch[i+4] - K[i+4] - W[i+4] = 0`. -/
theorem sha2_elim_e2_identity {w : Nat} (s0 s4 : StepEqs w)
    (hElink : s4.Ei = s0.Ei4) (hAlink : s4.Ai = s0.Ai4) :
    s4.Ei4 - (s0.Ai4 + s0.Ai4) - s0.Ai + s0.sg0 + s0.maj
      - s4.sg1 - s4.ch - s4.K - s4.W = 0#w := by
  have hb := sha2_t1_elim_bridge s0
  have hE8 : s4.Ei4 = s0.Ai4 + s0.Ei4 + s4.sg1 + s4.ch + s4.K + s4.W := by
    rw [s4.hE, s4.hT, hAlink, hElink]; ac_rfl
  have hsum : s4.Ei4 + s0.sg0 + s0.maj =
      (s0.Ai4 + s0.Ai4) + s0.Ai + s4.sg1 + s4.ch + s4.K + s4.W := by
    calc s4.Ei4 + s0.sg0 + s0.maj
        = s0.Ai4 + (s0.Ei4 + s0.sg0 + s0.maj) + s4.sg1 + s4.ch + s4.K + s4.W := by
            rw [hE8]; ac_rfl
      _ = s0.Ai4 + (s0.Ai4 + s0.Ai) + s4.sg1 + s4.ch + s4.K + s4.W := by rw [hb]
      _ = (s0.Ai4 + s0.Ai4) + s0.Ai + s4.sg1 + s4.ch + s4.K + s4.W := by ac_rfl
  have h_eq : s4.Ei4 - (s0.Ai4 + s0.Ai4) - s0.Ai + s0.sg0 + s0.maj - s4.sg1 - s4.ch - s4.K - s4.W =
      (s4.Ei4 + s0.sg0 + s0.maj) - ((s0.Ai4 + s0.Ai4) + s0.Ai + s4.sg1 + s4.ch + s4.K + s4.W) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    ac_rfl
  rw [h_eq, hsum, BitVec.sub_self]

/-! ## 3: All-Width Stride-9 & 3-Step Message-Expansion Eliminations -/

/-- Theorem 3a (Stride-9 elimination `Step i - Step(i-9)`, ALL `±1` coefficients, ALL widths `w`):
    Eliminates `W[i-16]` cleanly between `W[i] = W[i-16] + s0[i] + W[i-7] + s1[i]` and
    `W[i-9] = W[i-25] + s0[i-9] + W[i-16] + s1[i-9]`. -/
theorem sha2_w_stride9_elim {w : Nat}
    (Wi Wi16 s0i Wi7 s1i Wi9 Wi25 s0i9 s1i9 : BitVec w)
    (h1 : Wi = Wi16 + s0i + Wi7 + s1i)
    (h2 : Wi9 = Wi25 + s0i9 + Wi16 + s1i9) :
    Wi - Wi9 - s0i - Wi7 - s1i + Wi25 + s0i9 + s1i9 = 0#w := by
  have hsum : Wi + Wi25 + s0i9 + s1i9 = Wi9 + s0i + Wi7 + s1i := by
    rw [h1, h2]
    ac_rfl
  have h_eq : Wi - Wi9 - s0i - Wi7 - s1i + Wi25 + s0i9 + s1i9 =
      (Wi + Wi25 + s0i9 + s1i9) - (Wi9 + s0i + Wi7 + s1i) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    ac_rfl
  rw [h_eq, hsum, BitVec.sub_self]

/-- Theorem 3b (3-step elimination `Step i + Step(i-16) - Step(i-7)`, ALL widths `w`):
    Simultaneously eliminates both `W[i-16]` and `W[i-23]`. -/
theorem sha2_w_3step_q_elim {w : Nat}
    (Wi Wi16 s0i Wi7 s1i Wi32 s0i16 Wi23 s1i16 s0i7 Wi14 s1i7 : BitVec w)
    (h1 : Wi = Wi16 + s0i + Wi7 + s1i)
    (h2 : Wi16 = Wi32 + s0i16 + Wi23 + s1i16)
    (h3 : Wi7 = Wi23 + s0i7 + Wi14 + s1i7) :
    Wi - (Wi7 + Wi7) - s0i - s1i - Wi32 - s0i16 - s1i16 + s0i7 + Wi14 + s1i7 = 0#w := by
  have hsum : Wi + s0i7 + Wi14 + s1i7 = (Wi7 + Wi7) + s0i + s1i + Wi32 + s0i16 + s1i16 := by
    calc Wi + s0i7 + Wi14 + s1i7
        = (Wi32 + s0i16 + Wi23 + s1i16) + s0i + Wi7 + s1i + s0i7 + Wi14 + s1i7 := by rw [h1, h2]
      _ = Wi7 + (Wi23 + s0i7 + Wi14 + s1i7) + s0i + s1i + Wi32 + s0i16 + s1i16 := by ac_rfl
      _ = (Wi7 + Wi7) + s0i + s1i + Wi32 + s0i16 + s1i16 := by rw [← h3]
  have h_eq : Wi - (Wi7 + Wi7) - s0i - s1i - Wi32 - s0i16 - s1i16 + s0i7 + Wi14 + s1i7 =
      (Wi + s0i7 + Wi14 + s1i7) - ((Wi7 + Wi7) + s0i + s1i + Wi32 + s0i16 + s1i16) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    ac_rfl
  rw [h_eq, hsum, BitVec.sub_self]

/-! ## 4: Weird Bit-Level SHA-256 `σ₁`/`σ₀` Linear Cancellations (Zero Carry!) -/

def s0_32 (x : BitVec 32) : BitVec 32 := x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)
def s1_32 (x : BitVec 32) : BitVec 32 := x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

private theorem getLsbD_s1_hi (y : BitVec 32) (j : Nat) (hlo : 22 ≤ j) (hhi : j < 32) :
    (s1_32 y).getLsbD j = (y.getLsbD (j - 15) ^^ y.getLsbD (j - 13)) := by
  unfold s1_32
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, BitVec.getLsbD_ushiftRight]
  have h1 : ¬ (j < 32 - 17 % 32) := by omega
  have h2 : ¬ (j < 32 - 19 % 32) := by omega
  have hj1 : j - (32 - 17 % 32) = j - 15 := by omega
  have hj2 : j - (32 - 19 % 32) = j - 13 := by omega
  have hsh : y.getLsbD (10 + j) = false := by
    rw [BitVec.getLsbD]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
  simp only [h1, h2, ↓reduceIte, hj1, hj2, hhi, decide_true, Bool.true_and, hsh, Bool.xor_false]

/-- Theorem 4a (Top-10-bit Stride-2 `σ₁` cancellation):
    For every `y : BitVec 32` and `k < 8`, `s1(y)[22+k] ^^ s1(y)[24+k] = y[7+k] ^^ y[11+k]`. -/
theorem sha256_s1_top_stride2_cancel (y : BitVec 32) (k : Nat) (hk : k < 8) :
    ((s1_32 y).getLsbD (22 + k) ^^ (s1_32 y).getLsbD (24 + k)) =
    (y.getLsbD (7 + k) ^^ y.getLsbD (11 + k)) := by
  rw [getLsbD_s1_hi y (22 + k) (by omega) (by omega),
      getLsbD_s1_hi y (24 + k) (by omega) (by omega)]
  have e1 : 22 + k - 15 = 7 + k := by omega
  have e2 : 22 + k - 13 = 9 + k := by omega
  have e3 : 24 + k - 15 = 9 + k := by omega
  have e4 : 24 + k - 13 = 11 + k := by omega
  rw [e1, e2, e3, e4]
  cases y.getLsbD (7 + k) <;> cases y.getLsbD (9 + k) <;> cases y.getLsbD (11 + k) <;> rfl

/-- Theorem 4b (Cross-Step `σ₁[i]` + `σ₀[i+13]` raw-bit recovery):
    Steps `i` (`s1(W[i-2])`) and `i+13` (`s0(W[i-2])`) read the exact same message word `y = W[i-2]`.
    For every `k < 8`, `s1(y)[22+k] ^^ s1(y)[24+k] ^^ s0(y)[4+k] = y[22+k]` — directly recovering
    8 raw message bits `W[i-2][22..29]` with ZERO carries! -/
theorem sha256_s1_s0_cross_step_cancel (y : BitVec 32) (k : Nat) (hk : k < 8) :
    ((s1_32 y).getLsbD (22 + k) ^^ (s1_32 y).getLsbD (24 + k) ^^ (s0_32 y).getLsbD (4 + k)) =
    y.getLsbD (22 + k) := by
  rw [sha256_s1_top_stride2_cancel y k hk]
  unfold s0_32
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, BitVec.getLsbD_ushiftRight]
  have h1 : 4 + k < 32 - 7 % 32 := by omega
  have h2 : 4 + k < 32 - 18 % 32 := by omega
  have e1 : 7 % 32 + (4 + k) = 11 + k := by omega
  have e2 : 18 % 32 + (4 + k) = 22 + k := by omega
  have e3 : 3 + (4 + k) = 7 + k := by omega
  simp only [h1, h2, ↓reduceIte, e1, e2, e3]
  cases y.getLsbD (7 + k) <;> cases y.getLsbD (11 + k) <;> cases y.getLsbD (22 + k) <;> rfl

/-! ## 5: All-Width Zero-Borrow DROP-Mask & MSB Involution Laws -/

private theorem nat_add_eq_or_of_and_zero : ∀ (a b : Nat), (a &&& b) = 0 → a + b = (a ||| b) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hand
    if ha : a = 0 then
      subst ha; simp
    else
      have hdiv_lt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)
      have hand_div : ((a / 2) &&& (b / 2)) = 0 := by
        have h := congrArg (· / 2) hand
        simpa [Nat.and_div_two_pow (n := 1)] using h
      have hand_mod : ((a % 2) &&& (b % 2)) = 0 := by
        have h := congrArg (· % 2) hand
        simpa [Nat.and_mod_two_pow (n := 1)] using h
      have hrec := ih (a / 2) hdiv_lt (b / 2) hand_div
      have hbit : a % 2 + b % 2 = ((a % 2) ||| (b % 2)) := by
        have ha_cases : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb_cases : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha_cases with ha0 | ha1 <;> rcases hb_cases with hb0 | hb1
        · rw [ha0, hb0]; rfl
        · rw [ha0, hb1]; rfl
        · rw [ha1, hb0]; rfl
        · rw [ha1, hb1] at hand_mod; contradiction
      have hor_div : (a ||| b) / 2 = ((a / 2) ||| (b / 2)) := by
        simpa using (Nat.or_div_two_pow (a := a) (b := b) (n := 1))
      have hor_mod : (a ||| b) % 2 = ((a % 2) ||| (b % 2)) := by
        simpa using (Nat.or_mod_two_pow (a := a) (b := b) (n := 1))
      have hdecom_or : (a ||| b) = 2 * ((a ||| b) / 2) + (a ||| b) % 2 := (Nat.div_add_mod _ 2).symm
      omega

private theorem bv_add_eq_or_of_and_zero {w : Nat} (x y : BitVec w) (h : x &&& y = 0#w) :
    x + y = x ||| y := by
  apply BitVec.eq_of_toNat_eq
  have hand : (x.toNat &&& y.toNat) = 0 := by
    have ht := congrArg BitVec.toNat h
    simpa [BitVec.toNat_and, BitVec.toNat_zero] using ht
  have hnat := nat_add_eq_or_of_and_zero x.toNat y.toNat hand
  have hlt : (x.toNat ||| y.toNat) < 2 ^ w := by
    have ht : (x ||| y).toNat = (x.toNat ||| y.toNat) := BitVec.toNat_or x y
    rw [← ht]; exact (x ||| y).isLt
  rw [BitVec.toNat_add, BitVec.toNat_or, hnat, Nat.mod_eq_of_lt hlt]

private theorem bv_and_or_compl {w : Nat} (A M : BitVec w) :
    (A &&& M) + (A &&& ~~~M) = A := by
  have hdisj : (A &&& M) &&& (A &&& ~~~M) = 0#w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases A.getLsbD i <;> cases M.getLsbD i <;> rfl
  have hor : (A &&& M) ||| (A &&& ~~~M) = A := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases A.getLsbD i <;> cases M.getLsbD i <;> rfl
  exact (bv_add_eq_or_of_and_zero (A &&& M) (A &&& ~~~M) hdisj).trans hor

/-- Theorem 5a (All-width Zero-Borrow DROP-Mask identity):
    If two `w`-bit words `A, B` agree on all bits outside `M` (`A & ~M = B & ~M`),
    then `A - B = (A & M) - (B & M)` with ZERO borrow leakage across the masked bits! -/
theorem drop_mask_exact_diff {w : Nat} (A B M : BitVec w)
    (h : (A &&& ~~~M) = (B &&& ~~~M)) :
    A - B = (A &&& M) - (B &&& M) := by
  calc A - B
      = ((A &&& M) + (A &&& ~~~M)) - ((B &&& M) + (B &&& ~~~M)) := by
          rw [bv_and_or_compl A M, bv_and_or_compl B M]
    _ = ((A &&& M) + (B &&& ~~~M)) - ((B &&& M) + (B &&& ~~~M)) := by rw [h]
    _ = (A &&& M) + -(B &&& M) + ((B &&& ~~~M) + -(B &&& ~~~M)) := by
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    _ = (A &&& M) - (B &&& M) := by
          rw [bv_add_neg_self, BitVec.add_zero, ← BitVec.sub_eq_add_neg]

private theorem msb_double_eq_zero {w : Nat} (hw : 1 ≤ w) :
    let msb : BitVec w := 1#w <<< (w - 1)
    msb + msb = 0#w := by
  intro msb
  apply BitVec.eq_of_toNat_eq
  have hgt1 : 1 < 2 ^ w := by
    calc 1 = 2 ^ 0 := rfl
      _ < 2 ^ w := Nat.pow_lt_pow_right (by omega) (by omega)
  have hlt : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by omega) (by omega)
  have hmsb : msb.toNat = 2 ^ (w - 1) := by
    simp only [msb, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hgt1, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hlt]
  have hpow : 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w := by
    have h1 : w = (w - 1) + 1 := by omega
    have h2 : 2 ^ w = 2 ^ ((w - 1) + 1) := congrArg (2 ^ ·) h1
    rw [Nat.pow_succ] at h2
    omega
  rw [BitVec.toNat_add, BitVec.toNat_zero, hmsb, hpow, Nat.mod_self]

/-- Theorem 5b (All-width MSB XOR-Add Involution):
    Flipping the MSB of any `w`-bit word (`w ≥ 1`) by XOR equals adding `2^(w-1)` mod `2^w`,
    so `(x ^^^ msb) + msb = x`. -/
theorem msb_xor_add_involution {w : Nat} (hw : 1 ≤ w) (x : BitVec w) :
    let msb : BitVec w := 1#w <<< (w - 1)
    (x ^^^ msb) + msb = x := by
  intro msb
  have hmsb_bit : ∀ i, i < w → msb.getLsbD i = decide (i = w - 1) := by
    intro i hi
    simp only [msb, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    if hge : w - 1 ≤ i then
      have heq : i = w - 1 := by omega
      have h0 : 0 < w := by omega
      simp [heq, h0]
    else
      have hlt : i < w - 1 := by omega
      have hne : i ≠ w - 1 := by omega
      simp [hlt, hne]
  have hlow := bv_and_or_compl x msb
  cases hx : x.getLsbD (w - 1)
  · have hand0 : x &&& msb = 0#w := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, hmsb_bit i hi]
      if heq : i = w - 1 then
        subst heq; simp [hx]
      else
        simp [heq]
    have hxor_or : x ^^^ msb = x ||| msb := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_or, hmsb_bit i hi]
      if heq : i = w - 1 then
        subst heq; simp [hx]
      else
        simp [heq]
    have hxor_add : x ^^^ msb = x + msb := by
      rw [hxor_or, ← bv_add_eq_or_of_and_zero x msb hand0]
    rw [hxor_add, BitVec.add_assoc, msb_double_eq_zero hw, BitVec.add_zero]
  · have hand1 : x &&& msb = msb := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, hmsb_bit i hi]
      if heq : i = w - 1 then
        subst heq; simp [hx]
      else
        simp [heq]
    have hxor_lo : x ^^^ msb = x &&& ~~~msb := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hmsb_bit i hi]
      simp only [hi, decide_true, Bool.true_and]
      if heq : i = w - 1 then
        subst heq; simp [hx]
      else
        simp [heq]
    calc (x ^^^ msb) + msb
        = (x &&& ~~~msb) + (x &&& msb) := by rw [hxor_lo, hand1]
      _ = (x &&& msb) + (x &&& ~~~msb) := BitVec.add_comm _ _
      _ = x := hlow

/-! ## 6: Atomic Single-Claw Neutral Absorptions (ALL bit widths `w`) -/

/-- Theorem 6a (Atomic Single-Claw `A[i]`-free -> `E[i+4]`-invariant):
    Shifting `(A[i], W[i]) ↦ (A[i] + δ, W[i] - δ)` at any step `i` leaves `E[i+4]`
    bit-for-bit identical while shifting `T1[i]` and `A[i+4]` by `-δ`. -/
theorem sha2_single_claw_e_invariant {w : Nat}
    (Ai Ei sg0 sg1 ch maj K W δ : BitVec w) :
    let T1  := Ei + sg1 + ch + K + W
    let T1' := Ei + sg1 + ch + K + (W - δ)
    let E4  := Ai + T1
    let E4' := (Ai + δ) + T1'
    let A4  := T1 + sg0 + maj
    let A4' := T1' + sg0 + maj
    E4' = E4 ∧ A4' = A4 - δ := by
  dsimp only
  constructor
  · simp only [BitVec.sub_eq_add_neg]
    have h : Ai + δ + (Ei + sg1 + ch + K + (W + -δ)) =
        Ai + (Ei + sg1 + ch + K + W) + (δ + -δ) := by ac_rfl
    rw [h, bv_add_neg_self, BitVec.add_zero]
  · simp only [BitVec.sub_eq_add_neg]
    ac_rfl

/-- Theorem 6b (Pure neutral `E[i]`-absorption):
    Shifting `(E[i], W[i]) ↦ (E[i] + δ, W[i] - δ)` leaves `T1[i]`, `A[i+4]`, AND `E[i+4]`
    all bit-for-bit identical (used to absorb free `E[5..7]` into `W[5..7]` without
    disturbing the downstream state!). -/
theorem sha2_single_claw_neutral_e_absorb {w : Nat}
    (Ai Ei sg0 sg1 ch maj K W δ : BitVec w) :
    let T1  := Ei + sg1 + ch + K + W
    let T1' := (Ei + δ) + sg1 + ch + K + (W - δ)
    T1' = T1 ∧ Ai + T1' = Ai + T1 ∧ T1' + sg0 + maj = T1 + sg0 + maj := by
  dsimp only
  have hT : (Ei + δ) + sg1 + ch + K + (W - δ) = Ei + sg1 + ch + K + W := by
    simp only [BitVec.sub_eq_add_neg]
    have h : Ei + δ + sg1 + ch + K + (W + -δ) =
        Ei + sg1 + ch + K + W + (δ + -δ) := by ac_rfl
    rw [h, bv_add_neg_self, BitVec.add_zero]
  exact ⟨hT, by rw [hT], by rw [hT]⟩

#print axioms sha2_t1_elim_bridge
#print axioms sha2_dual_e_elimination
#print axioms sha2_elim_e2_identity
#print axioms sha2_w_stride9_elim
#print axioms sha2_w_3step_q_elim
#print axioms sha256_s1_top_stride2_cancel
#print axioms sha256_s1_s0_cross_step_cancel
#print axioms drop_mask_exact_diff
#print axioms msb_xor_add_involution
#print axioms sha2_single_claw_e_invariant
#print axioms sha2_single_claw_neutral_e_absorb

end HashFrontier.Sha2WeirdTransformations
