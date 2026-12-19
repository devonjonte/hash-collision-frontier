/-!
# Machine-Checked Pure-Kernel Noether Mod-15 & Mod-3 Invariants for SHA-256

Pure Lean 4 kernel proofs — ZERO external dependencies, ZERO `sorry`, ZERO `native_decide`,
ZERO `bv_decide` (`#print axioms` audited on every headline theorem).

Because `2^4 ≡ 1 (mod 15)` (so `2^32 ≡ 1 (mod 15)`), every 32-bit right-rotation acts as exact
scalar multiplication mod 15:
  - `ROTR2(x) ≡ 4x`, `ROTR13(x) ≡ 8x`, `ROTR22(x) ≡ 4x (mod 15)`  ⇒  sum = `16x ≡ +1·x (mod 15)`
  - `ROTR6(x) ≡ 4x`, `ROTR11(x) ≡ 2x`, `ROTR25(x) ≡ 8x (mod 15)`  ⇒  sum = `14x ≡ -1·x (mod 15)`

Combining this with the universal all-width integer identity
  `(a ⊕ b ⊕ c) + 2 · Maj(a, b, c) = a + b + c` (in `ℕ`)
yields exact carry-adjusted mod-15 (and mod-3) conservation laws for SHA-256 `Σ₀`, `Σ₁`, `T₂`,
co-moving `(A_t - E_t)`, and 2-round linear cancellation of `A_t` and `E_t`:
  - `sigma0_exact_mod15` / `sigma0_exact_mod3`: `Σ₀(x) + 2·Maj(R2, R13, R22) ≡ +x (mod 15)`
  - `sigma1_exact_mod15` / `sigma1_exact_mod3`: `Σ₁(x) + x + 2·Maj(R6, R11, R25) ≡ 0 (mod 15)`
  - `sha256_T2_exact_mod15`: exact 1-step `T₂` invariant mod 15
  - `sha256_AE_comoving_exact_mod15`: exact `T₁`-eliminated `(A_t, E_t)` invariant mod 15
  - `sha256_2round_At_linear_cancel_mod15`: exact 2-round `A_t - Σ₀(A_t)` cancellation mod 15
  - `sha256_2round_Et_linear_cancel_mod15`: exact 2-round `E_t + Σ₁(E_t)` cancellation mod 15
-/

namespace Sha256NoetherMod15

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 := BitVec.rotateRight x n
def big0 (x : BitVec 32) : BitVec 32 := rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22
def big1 (x : BitVec 32) : BitVec 32 := rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25
def maj {w : Nat} (x y z : BitVec w) : BitVec w := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def ch (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (~~~x &&& z)
def o0 (x : BitVec 32) : BitVec 32 := maj (rotr32 x 2) (rotr32 x 13) (rotr32 x 22)
def o1 (x : BitVec 32) : BitVec 32 := maj (rotr32 x 6) (rotr32 x 11) (rotr32 x 25)

/-! ## Part 1: Pure-Kernel Rotation Split & All-Width `XOR3 + 2·Maj = Sum` Identity -/

private theorem mod15_from_split (x rval q m powR powCR inv : Nat)
    (hx : x = q * powR + m) (hr : rval = q + m * powCR)
    (h1 : (inv * powR) % 15 = 1) (h2 : powCR % 15 = inv % 15) :
    rval % 15 = (inv * x) % 15 := by
  rw [hx, hr]
  calc (q + m * powCR) % 15
      = (q % 15 + (m % 15 * (powCR % 15)) % 15) % 15 := by rw [Nat.add_mod, Nat.mul_mod]
    _ = (q % 15 + (m % 15 * (inv % 15)) % 15) % 15 := by rw [h2]
    _ = (((1 * (q % 15)) % 15) + ((inv % 15) * (m % 15)) % 15) % 15 := by
        rw [Nat.one_mul, Nat.mod_mod, Nat.mul_comm (m % 15) (inv % 15)]
    _ = ((((inv * powR) % 15) * (q % 15)) % 15 + ((inv % 15) * (m % 15)) % 15) % 15 := by rw [h1]
    _ = ((inv * (q * powR)) % 15 + (inv * m) % 15) % 15 := by
        rw [← Nat.mul_mod, ← Nat.mul_mod, Nat.mul_comm q powR, Nat.mul_assoc]
    _ = (inv * (q * powR + m)) % 15 := by rw [← Nat.add_mod, Nat.mul_add]

private theorem testBit_add_mul_pow2 (q m k i : Nat) (hq : q < 2 ^ k) :
    (q + m * 2 ^ k).testBit i = if i < k then q.testBit i else m.testBit (i - k) := by
  rw [Nat.testBit, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte]
    have hsplit : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (q + m * 2 ^ k) / 2 ^ i = q / 2 ^ i + m * 2 ^ (k - i) := by
      rw [hsplit, Nat.mul_comm (2 ^ i), ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    rw [hdiv]
    have heven : 2 ∣ 2 ^ (k - i) := by
      obtain ⟨t, ht⟩ : ∃ t, k - i = t + 1 := ⟨k - i - 1, by omega⟩
      rw [ht, Nat.pow_succ]; exact Nat.dvd_mul_left 2 (2 ^ t)
    obtain ⟨u, hu⟩ := heven
    rw [hu, ← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
    simp [Nat.add_mul_mod_self_left]
  · simp only [hi, ↓reduceIte]
    have hsplit : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv1 : (q + m * 2 ^ k) / 2 ^ k = m := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hq, Nat.zero_add]
    rw [hsplit, ← Nat.div_div_eq_div_mul, hdiv1]

/-- Exact pure-kernel arithmetic formula for 32-bit right rotation:
    `ROTR_r(x) = (x / 2^r) + (x % 2^r) * 2^(32 - r)`. -/
theorem rotr32_toNat_split (x : BitVec 32) (r : Nat) (hr : r < 32) :
    (rotr32 x r).toNat = x.toNat / 2 ^ r + (x.toNat % 2 ^ r) * 2 ^ (32 - r) := by
  have hpow : 2 ^ (32 - r) * 2 ^ r = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
  have hq : x.toNat / 2 ^ r < 2 ^ (32 - r) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r), hpow]; exact x.isLt
  have hm : x.toNat % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
  have hlt : x.toNat / 2 ^ r + (x.toNat % 2 ^ r) * 2 ^ (32 - r) < 2 ^ 32 := by
    have h1 : (x.toNat % 2 ^ r) * 2 ^ (32 - r) + 2 ^ (32 - r) ≤ 2 ^ r * 2 ^ (32 - r) := by
      have hle : x.toNat % 2 ^ r + 1 ≤ 2 ^ r := hm
      calc (x.toNat % 2 ^ r) * 2 ^ (32 - r) + 2 ^ (32 - r)
          = (x.toNat % 2 ^ r + 1) * 2 ^ (32 - r) := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ 2 ^ r * 2 ^ (32 - r) := Nat.mul_le_mul_right _ hle
    have hcomm : 2 ^ r * 2 ^ (32 - r) = 2 ^ 32 := by rw [Nat.mul_comm, hpow]
    omega
  have hbv : rotr32 x r = BitVec.ofNat 32 (x.toNat / 2 ^ r + (x.toNat % 2 ^ r) * 2 ^ (32 - r)) := by
    ext i hi
    unfold rotr32
    rw [BitVec.getElem_rotateRight, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        testBit_add_mul_pow2 _ _ (32 - r) i hq]
    simp only [Nat.mod_eq_of_lt hr]
    by_cases hlti : i < 32 - r
    · simp only [hlti, ↓reduceDIte, ↓reduceIte]
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.testBit,
          Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← Nat.pow_add]
    · simp only [hlti, ↓reduceDIte, ↓reduceIte]
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_mod_two_pow]
      have hsub : i - (32 - r) < r := by omega
      simp [hsub]
  have hnat := congrArg BitVec.toNat hbv
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hnat
  exact hnat

/-- Exact `ROTR_r` linearity mod 15 for any shift `r < 32` with `inv * 2^r ≡ 1 (mod 15)`. -/
theorem rotr32_mod15_general (x : BitVec 32) (r inv : Nat) (hr : r < 32)
    (h1 : (inv * 2 ^ r) % 15 = 1) (h2 : (2 ^ (32 - r)) % 15 = inv % 15) :
    (rotr32 x r).toNat % 15 = (inv * x.toNat) % 15 := by
  have hx : x.toNat = (x.toNat / 2 ^ r) * 2 ^ r + x.toNat % 2 ^ r := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hrot := rotr32_toNat_split x r hr
  exact mod15_from_split x.toNat (rotr32 x r).toNat _ _ (2 ^ r) (2 ^ (32 - r)) inv hx hrot h1 h2

-- Exact ROTR linearity mod 15 for ALL 6 SHA-256 rotation constants
theorem rotr_2_mod15  (x : BitVec 32) : (rotr32 x 2).toNat  % 15 = (4 * x.toNat) % 15 :=
  rotr32_mod15_general x 2  4 (by decide) (by decide) (by decide)
theorem rotr_13_mod15 (x : BitVec 32) : (rotr32 x 13).toNat % 15 = (8 * x.toNat) % 15 :=
  rotr32_mod15_general x 13 8 (by decide) (by decide) (by decide)
theorem rotr_22_mod15 (x : BitVec 32) : (rotr32 x 22).toNat % 15 = (4 * x.toNat) % 15 :=
  rotr32_mod15_general x 22 4 (by decide) (by decide) (by decide)
theorem rotr_6_mod15  (x : BitVec 32) : (rotr32 x 6).toNat  % 15 = (4 * x.toNat) % 15 :=
  rotr32_mod15_general x 6  4 (by decide) (by decide) (by decide)
theorem rotr_11_mod15 (x : BitVec 32) : (rotr32 x 11).toNat % 15 = (2 * x.toNat) % 15 :=
  rotr32_mod15_general x 11 2 (by decide) (by decide) (by decide)
theorem rotr_25_mod15 (x : BitVec 32) : (rotr32 x 25).toNat % 15 = (8 * x.toNat) % 15 :=
  rotr32_mod15_general x 25 8 (by decide) (by decide) (by decide)

private theorem toNat_div2_step {w : Nat} (x : BitVec (w + 1)) :
    x.toNat = (x.setWidth w).toNat + (if x.msb then 1 else 0) * 2 ^ w := by
  have h1 : x.toNat % 2 ^ w = (x.setWidth w).toNat := by simp [BitVec.toNat_setWidth]
  have h2 : x.toNat / 2 ^ w = if x.msb then 1 else 0 := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem (by omega),
        BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hlt : x.toNat / 2 ^ w < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), Nat.mul_comm, ← Nat.pow_succ]
      exact x.isLt
    simp only [Nat.add_sub_cancel]
    have h01 : x.toNat / 2 ^ w = 0 ∨ x.toNat / 2 ^ w = 1 := by
      have hd : (x.toNat / 2 ^ w : Nat) < 2 := hlt
      match x.toNat / 2 ^ w, hd with
      | 0, _ => exact Or.inl rfl
      | 1, _ => exact Or.inr rfl
    rcases h01 with h0 | h1
    · rw [h0]; rfl
    · rw [h1]; rfl
  have hdm := Nat.div_add_mod x.toNat (2 ^ w)
  rw [h1, h2] at hdm
  rw [Nat.mul_comm] at hdm
  omega

/-- Universal all-width pure-kernel identity over `ℕ`:
    `(a ⊕ b ⊕ c) + 2 · Maj(a, b, c) = a + b + c` for ALL widths `w` and ALL `a b c : BitVec w`. -/
theorem xor3_exact_add_maj_nat : ∀ {w : Nat} (a b c : BitVec w),
    (a ^^^ b ^^^ c).toNat + 2 * (maj a b c).toNat = a.toNat + b.toNat + c.toNat
  | 0, a, b, c => by
    have ha : a.toNat = 0 := by have := a.isLt; omega
    have hb : b.toNat = 0 := by have := b.isLt; omega
    have hc : c.toNat = 0 := by have := c.isLt; omega
    have hx : (a ^^^ b ^^^ c).toNat = 0 := by have := (a ^^^ b ^^^ c).isLt; omega
    have hm : (maj a b c).toNat = 0 := by have := (maj a b c).isLt; omega
    omega
  | w + 1, a, b, c => by
    have ih := xor3_exact_add_maj_nat (a.setWidth w) (b.setWidth w) (c.setWidth w)
    have hsw_xor : (a ^^^ b ^^^ c).setWidth w = a.setWidth w ^^^ b.setWidth w ^^^ c.setWidth w := by
      ext i hi; simp
    have hsw_maj : (maj a b c).setWidth w = maj (a.setWidth w) (b.setWidth w) (c.setWidth w) := by
      ext i hi; simp [maj]
    have hmsb_xor : (a ^^^ b ^^^ c).msb = (a.msb ^^ b.msb ^^ c.msb) := by
      simp [BitVec.msb_xor]
    have hmsb_maj : (maj a b c).msb = ((a.msb && b.msb) ^^ (a.msb && c.msb) ^^ (b.msb && c.msb)) := by
      simp [maj, BitVec.msb_xor, BitVec.msb_and]
    have hbit :
        (if (a ^^^ b ^^^ c).msb then 1 else 0) + 2 * (if (maj a b c).msb then 1 else 0) =
        (if a.msb then 1 else 0) + (if b.msb then 1 else 0) + (if c.msb then 1 else 0) := by
      rw [hmsb_xor, hmsb_maj]
      cases a.msb <;> cases b.msb <;> cases c.msb <;> decide
    rw [toNat_div2_step (a ^^^ b ^^^ c), toNat_div2_step (maj a b c),
        toNat_div2_step a, toNat_div2_step b, toNat_div2_step c,
        hsw_xor, hsw_maj]
    generalize (2 ^ w : Nat) = P at *
    have hmul :
        ((if (a ^^^ b ^^^ c).msb then 1 else 0) + 2 * (if (maj a b c).msb then 1 else 0)) * P =
        ((if a.msb then 1 else 0) + (if b.msb then 1 else 0) + (if c.msb then 1 else 0)) * P :=
      congrArg (· * P) hbit
    simp only [Nat.add_mul, Nat.mul_assoc] at hmul
    omega

/-! ## Part 2: Exact Noether `Σ₀ ≡ +x` & `Σ₁ ≡ -x` (mod 15 & mod 3) -/

theorem sigma0_exact_mod15 (x : BitVec 32) :
    ((big0 x).toNat + 2 * (o0 x).toNat) % 15 = x.toNat % 15 := by
  unfold big0 o0
  rw [xor3_exact_add_maj_nat]
  have h1 := rotr_2_mod15 x
  have h2 := rotr_13_mod15 x
  have h3 := rotr_22_mod15 x
  omega

theorem sigma0_exact_mod3 (x : BitVec 32) :
    ((big0 x).toNat + 2 * (o0 x).toNat) % 3 = x.toNat % 3 := by
  have h := sigma0_exact_mod15 x; omega

theorem sigma1_exact_mod15 (x : BitVec 32) :
    ((big1 x).toNat + x.toNat + 2 * (o1 x).toNat) % 15 = 0 := by
  unfold big1 o1
  have hsum := xor3_exact_add_maj_nat (rotr32 x 6) (rotr32 x 11) (rotr32 x 25)
  have h1 := rotr_6_mod15 x
  have h2 := rotr_11_mod15 x
  have h3 := rotr_25_mod15 x
  omega

theorem sigma1_exact_mod3 (x : BitVec 32) :
    ((big1 x).toNat + x.toNat + 2 * (o1 x).toNat) % 3 = 0 := by
  have h := sigma1_exact_mod15 x; omega

/-! ## Part 3: Wrap-Carry Mod-15 Conservation Laws Across 1 & 2 SHA-256 Steps -/

theorem add2_wrap_exact (a b : BitVec 32) :
    ∃ c32 : Nat, c32 ≤ 1 ∧ (a + b).toNat + c32 * 2 ^ 32 = a.toNat + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  by_cases h : a.toNat + b.toNat < 2 ^ 32
  · exact ⟨0, by omega, by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]; omega⟩
  · exact ⟨1, by omega, by rw [BitVec.toNat_add]; omega⟩

private theorem add_pow32_mod15 (A C : Nat) : (A + C * 2 ^ 32) % 15 = (A + C) % 15 := by
  have hp : 2 ^ 32 % 15 = 1 := by decide
  calc (A + C * 2 ^ 32) % 15
      = (A % 15 + (C % 15 * (2 ^ 32 % 15)) % 15) % 15 := by rw [Nat.add_mod, Nat.mul_mod]
    _ = (A % 15 + C % 15) % 15 := by rw [hp, Nat.mul_one, Nat.mod_mod]
    _ = (A + C) % 15 := by rw [← Nat.add_mod]

private theorem mod15_wrap_eq (A B C D : Nat) (h : A + C * 2 ^ 32 = B + D * 2 ^ 32) :
    (A + C) % 15 = (B + D) % 15 := by
  have h1 : (A + C * 2 ^ 32) % 15 = (B + D * 2 ^ 32) % 15 := congrArg (· % 15) h
  rw [add_pow32_mod15, add_pow32_mod15] at h1
  exact h1

theorem add2_wrap_carry_mod15 (a b : BitVec 32) :
    ∃ c32 : Nat, c32 ≤ 1 ∧ ((a + b).toNat + c32) % 15 = (a.toNat + b.toNat) % 15 := by
  obtain ⟨c32, hc, h⟩ := add2_wrap_exact a b
  have hm := mod15_wrap_eq (a + b).toNat (a.toNat + b.toNat) c32 0 (by simpa using h)
  exact ⟨c32, hc, by simpa using hm⟩

private theorem add_step_wrap (s x : BitVec 32) (base c : Nat)
    (hs : s.toNat + c * 2 ^ 32 = base) :
    ∃ c' : Nat, c' ≤ c + 1 ∧ (s + x).toNat + c' * 2 ^ 32 = base + x.toNat := by
  obtain ⟨d, hd, hadd⟩ := add2_wrap_exact s x
  refine ⟨c + d, by omega, ?_⟩
  rw [Nat.add_mul, Nat.add_comm (c * 2 ^ 32) (d * 2 ^ 32), ← Nat.add_assoc, hadd, Nat.add_right_comm, hs]

theorem add6_wrap_exact (x1 x2 x3 x4 x5 x6 : BitVec 32) :
    ∃ c : Nat, c ≤ 5 ∧
      (x1 + x2 + x3 + x4 + x5 + x6).toNat + c * 2 ^ 32 =
        x1.toNat + x2.toNat + x3.toNat + x4.toNat + x5.toNat + x6.toNat := by
  obtain ⟨c1, hc1, h1⟩ := add2_wrap_exact x1 x2
  obtain ⟨c2, hc2, h2⟩ := add_step_wrap (x1 + x2) x3 _ c1 h1
  obtain ⟨c3, hc3, h3⟩ := add_step_wrap (x1 + x2 + x3) x4 _ c2 h2
  obtain ⟨c4, hc4, h4⟩ := add_step_wrap (x1 + x2 + x3 + x4) x5 _ c3 h3
  obtain ⟨c5, hc5, h5⟩ := add_step_wrap (x1 + x2 + x3 + x4 + x5) x6 _ c4 h4
  exact ⟨c5, by omega, h5⟩

private theorem mod15_add_congr {a b c d : Nat} (h1 : a % 15 = c % 15) (h2 : b % 15 = d % 15) :
    (a + b) % 15 = (c + d) % 15 := by
  rw [Nat.add_mod, h1, h2, ← Nat.add_mod]

private theorem mod15_cancel_left {x a b : Nat} (h : (x + a) % 15 = (x + b) % 15) :
    a % 15 = b % 15 := by
  have h1 : (x % 15 + a % 15) % 15 = (x % 15 + b % 15) % 15 := by
    rw [← Nat.add_mod, h, Nat.add_mod]
  have hxm : x % 15 < 15 := Nat.mod_lt x (by decide)
  have ham : a % 15 < 15 := Nat.mod_lt a (by decide)
  have hbm : b % 15 < 15 := Nat.mod_lt b (by decide)
  generalize x % 15 = xm at h1 hxm
  generalize a % 15 = am at h1 ham ⊢
  generalize b % 15 = bm at h1 hbm ⊢
  omega

private theorem mod15_cancel_s0 (L R a s0 o0 cL cR w : Nat)
    (hm : (a + L + cL) % 15 = (R + s0 + cR) % 15)
    (hs0 : (s0 + 2 * o0) % 15 = a % 15)
    (hw : w + cL = 4 + cR) :
    (2 * o0 + L + 4) % 15 = (R + w) % 15 := by
  apply mod15_cancel_left (x := s0 + cL)
  have h1 : (s0 + cL + (2 * o0 + L + 4)) % 15 = (a + L + cL + 4) % 15 := by
    have ha : (s0 + cL + (2 * o0 + L + 4)) = (s0 + 2 * o0) + (L + cL + 4) := by omega
    have hb : (a + L + cL + 4) = a + (L + cL + 4) := by omega
    rw [ha, hb]; exact mod15_add_congr hs0 rfl
  have h2 : (a + L + cL + 4) % 15 = (R + s0 + cR + 4) % 15 := mod15_add_congr hm rfl
  have h3 : (R + s0 + cR + 4) = (s0 + cL + (R + w)) := by omega
  rw [h1, h2, h3]

private theorem mod15_cancel_s0_1r (L R a s0 o0 cL cR w : Nat)
    (hm : (L + cL) % 15 = (R + s0 + cR) % 15)
    (hs0 : (s0 + 2 * o0) % 15 = a % 15)
    (hw : w + cL = 2 + cR) :
    (L + 2 * o0 + 2) % 15 = (R + a + w) % 15 := by
  apply mod15_cancel_left (x := cL)
  have h1 : (cL + (L + 2 * o0 + 2)) = (L + cL) + (2 * o0 + 2) := by omega
  have h2 : ((L + cL) + (2 * o0 + 2)) % 15 = ((R + s0 + cR) + (2 * o0 + 2)) % 15 := mod15_add_congr hm rfl
  have h3 : ((R + s0 + cR) + (2 * o0 + 2)) = (s0 + 2 * o0) + (R + cR + 2) := by omega
  have h4 : ((s0 + 2 * o0) + (R + cR + 2)) % 15 = (a + (R + cR + 2)) % 15 := mod15_add_congr hs0 rfl
  have h5 : (a + (R + cR + 2)) = (cL + (R + a + w)) := by omega
  rw [h1, h2, h3, h4, h5]

private theorem mod15_cancel_s1 (L R e s1 o1 cL cR w : Nat)
    (hm : (L + cL) % 15 = (e + s1 + R + cR) % 15)
    (hs1 : (s1 + e + 2 * o1) % 15 = 0)
    (hw : w + cL = 5 + cR) :
    (L + 2 * o1 + 5) % 15 = (R + w) % 15 := by
  apply mod15_cancel_left (x := cL)
  have h1 : (cL + (L + 2 * o1 + 5)) = (L + cL) + (2 * o1 + 5) := by omega
  have h2 : ((L + cL) + (2 * o1 + 5)) % 15 = ((e + s1 + R + cR) + (2 * o1 + 5)) % 15 := mod15_add_congr hm rfl
  have h3 : ((e + s1 + R + cR) + (2 * o1 + 5)) = (s1 + e + 2 * o1) + (R + cR + 5) := by omega
  have h4 : ((s1 + e + 2 * o1) + (R + cR + 5)) % 15 = (0 + (R + cR + 5)) % 15 := mod15_add_congr hs1 rfl
  have h5 : (0 + (R + cR + 5)) = (cL + (R + w)) := by omega
  rw [h1, h2, h3, h4, h5]

theorem sha256_T2_exact_mod15 (a b c : BitVec 32) :
    let t2 := big0 a + maj a b c
    ∃ c32 : Nat, c32 ≤ 1 ∧
      (t2.toNat + 2 * (o0 a).toNat + c32) % 15 = (a.toNat + (maj a b c).toNat) % 15 := by
  dsimp only
  obtain ⟨c32, hc, hadd⟩ := add2_wrap_exact (big0 a) (maj a b c)
  have hm := mod15_wrap_eq (big0 a + maj a b c).toNat ((big0 a).toNat + (maj a b c).toNat) c32 0 (by simpa using hadd)
  have hs0 := sigma0_exact_mod15 a
  refine ⟨c32, hc, ?_⟩
  generalize (big0 a + maj a b c).toNat = t2v at hm ⊢
  generalize (big0 a).toNat = s0v at hm hs0
  generalize (maj a b c).toNat = mjv at hm ⊢
  generalize (o0 a).toNat = o0v at hs0 ⊢
  generalize a.toNat = av at hs0 ⊢
  omega

private theorem comb_1r (an en t1 t2 d s0 mj ce ca ct2 P : Nat)
    (he : en + ce * P = d + t1) (ha : an + ca * P = t1 + t2) (ht2 : t2 + ct2 * P = s0 + mj) :
    (an + d) + (ca + ct2) * P = ((en + mj) + s0) + ce * P := by
  rw [Nat.add_mul]
  generalize ce * P = eP at he ⊢
  generalize ca * P = aP at ha ⊢
  generalize ct2 * P = tP at ht2 ⊢
  omega

private theorem comb_2r (an an2 en en2 t1 t2 t12 t22 c d s0 mj s0n mj2 ce1 ca1 ct21 ce2 ca2 ct22 P : Nat)
    (he1 : en + ce1 * P = d + t1) (ha1 : an + ca1 * P = t1 + t2) (ht21 : t2 + ct21 * P = s0 + mj)
    (he2 : en2 + ce2 * P = c + t12) (ha2 : an2 + ca2 * P = t12 + t22) (ht22 : t22 + ct22 * P = s0n + mj2) :
    (an + (an2 + d + c)) + (ca1 + ct21 + ca2 + ct22) * P =
      ((en + en2 + s0 + mj + mj2) + s0n) + (ce1 + ce2) * P := by
  have h1 := comb_1r an en t1 t2 d s0 mj ce1 ca1 ct21 P he1 ha1 ht21
  have h2 := comb_1r an2 en2 t12 t22 c s0n mj2 ce2 ca2 ct22 P he2 ha2 ht22
  have hsum : ((an + d) + (ca1 + ct21) * P) + ((an2 + c) + (ca2 + ct22) * P) =
      (((en + mj) + s0) + ce1 * P) + (((en2 + mj2) + s0n) + ce2 * P) := by rw [h1, h2]
  simp only [Nat.add_mul] at hsum ⊢
  generalize ce1 * P = e1P at hsum ⊢; generalize ca1 * P = a1P at hsum ⊢; generalize ct21 * P = t1P at hsum ⊢
  generalize ce2 * P = e2P at hsum ⊢; generalize ca2 * P = a2P at hsum ⊢; generalize ct22 * P = t2P at hsum ⊢
  omega

private theorem comb_e2r (en en2 s1n Lrest Rrest c1 c2 P : Nat)
    (h1 : en + c1 * P = Lrest) (h2 : en2 + c2 * P = Rrest + s1n) :
    (en2 + Lrest) + c2 * P = (en + s1n + Rrest) + c1 * P := by
  generalize c1 * P = c1P at h1 ⊢
  generalize c2 * P = c2P at h2 ⊢
  omega

theorem sha256_AE_comoving_exact_mod15 (a b c d t1 : BitVec 32) :
    let t2 := big0 a + maj a b c
    let e_new := d + t1
    let a_new := t1 + t2
    ∃ w : Nat, w ≤ 3 ∧
      (a_new.toNat + d.toNat + 2 * (o0 a).toNat + 2) % 15 =
      (e_new.toNat + a.toNat + (maj a b c).toNat + w) % 15 := by
  dsimp only
  obtain ⟨ce, hce, he⟩ := add2_wrap_exact d t1
  obtain ⟨ca, hca, ha⟩ := add2_wrap_exact t1 (big0 a + maj a b c)
  obtain ⟨ct2, hct2, ht2⟩ := add2_wrap_exact (big0 a) (maj a b c)
  have hs0 := sigma0_exact_mod15 a
  have hcomb := comb_1r _ _ _ _ _ _ _ ce ca ct2 (2 ^ 32) he ha ht2
  have hm := mod15_wrap_eq _ _ _ _ hcomb
  clear he ha ht2 hcomb
  refine ⟨2 + ce - ca - ct2, by omega, ?_⟩
  have hres := mod15_cancel_s0_1r ((t1 + (big0 a + maj a b c)).toNat + d.toNat)
      ((d + t1).toNat + (maj a b c).toNat) a.toNat (big0 a).toNat (o0 a).toNat (ca + ct2) ce (2 + ce - ca - ct2)
      hm hs0 (by omega)
  clear hm hs0 hce hca hct2
  have h1 : (t1 + (big0 a + maj a b c)).toNat + d.toNat + 2 * (o0 a).toNat + 2 =
      ((t1 + (big0 a + maj a b c)).toNat + d.toNat) + 2 * (o0 a).toNat + 2 := by ac_rfl
  have h2 : (d + t1).toNat + a.toNat + (maj a b c).toNat + (2 + ce - ca - ct2) =
      ((d + t1).toNat + (maj a b c).toNat) + a.toNat + (2 + ce - ca - ct2) := by ac_rfl
  rw [h1, h2]; exact hres

theorem sha256_2round_At_linear_cancel_mod15 (a b c d t1 t1_next : BitVec 32) :
    let t2 := big0 a + maj a b c
    let e_new := d + t1
    let a_new := t1 + t2
    let t2_next := big0 a_new + maj a_new a b
    let e_next := c + t1_next
    let a_next := t1_next + t2_next
    ∃ w : Nat, w ≤ 6 ∧
      (2 * (o0 a_new).toNat + a_next.toNat + d.toNat + c.toNat + 4) % 15 =
      (e_new.toNat + e_next.toNat + (big0 a).toNat + (maj a b c).toNat + (maj a_new a b).toNat + w) % 15 := by
  dsimp only
  let a_new := t1 + (big0 a + maj a b c)
  obtain ⟨ce1, hce1, he1⟩ := add2_wrap_exact d t1
  obtain ⟨ca1, hca1, ha1⟩ := add2_wrap_exact t1 (big0 a + maj a b c)
  obtain ⟨ct21, hct21, ht21⟩ := add2_wrap_exact (big0 a) (maj a b c)
  obtain ⟨ce2, hce2, he2⟩ := add2_wrap_exact c t1_next
  obtain ⟨ca2, hca2, ha2⟩ := add2_wrap_exact t1_next (big0 a_new + maj a_new a b)
  obtain ⟨ct22, hct22, ht22⟩ := add2_wrap_exact (big0 a_new) (maj a_new a b)
  have hs0 := sigma0_exact_mod15 a_new
  have hsum := comb_2r a_new.toNat _ _ _ _ _ _ _ c.toNat d.toNat _ _ _ _ ce1 ca1 ct21 ce2 ca2 ct22 (2 ^ 32)
      he1 ha1 ht21 he2 ha2 ht22
  have hm := mod15_wrap_eq _ _ _ _ hsum
  clear he1 ha1 ht21 he2 ha2 ht22 hsum
  refine ⟨4 + ce1 + ce2 - ca1 - ct21 - ca2 - ct22, by omega, ?_⟩
  let L := (t1_next + (big0 a_new + maj a_new a b)).toNat + d.toNat + c.toNat
  let R := (d + t1).toNat + (c + t1_next).toNat + (big0 a).toNat + (maj a b c).toNat + (maj a_new a b).toNat
  have hres := mod15_cancel_s0 L R a_new.toNat (big0 a_new).toNat (o0 a_new).toNat
      (ca1 + ct21 + ca2 + ct22) (ce1 + ce2) (4 + ce1 + ce2 - ca1 - ct21 - ca2 - ct22) hm hs0 (by omega)
  clear hm hs0 hce1 hca1 hct21 hce2 hca2 hct22
  have h1 : 2 * (o0 a_new).toNat + (t1_next + (big0 a_new + maj a_new a b)).toNat + d.toNat + c.toNat + 4 =
      2 * (o0 a_new).toNat + L + 4 := by dsimp only [L]; ac_rfl
  rw [h1]; exact hres

theorem sha256_2round_Et_linear_cancel_mod15
    (c d e f g h k w k2 w2 : BitVec 32) :
    let e_new := d + h + big1 e + ch e f g + k + w
    let e_next := c + g + big1 e_new + ch e_new e f + k2 + w2
    ∃ cw : Nat, cw ≤ 10 ∧
      (e_next.toNat + d.toNat + h.toNat + (big1 e).toNat + (ch e f g).toNat + k.toNat + w.toNat + 2 * (o1 e_new).toNat + 5) % 15 =
      (c.toNat + g.toNat + (ch e_new e f).toNat + k2.toNat + w2.toNat + cw) % 15 := by
  dsimp only
  let e_new := d + h + big1 e + ch e f g + k + w
  obtain ⟨c1, hc1, h1⟩ := add6_wrap_exact d h (big1 e) (ch e f g) k w
  obtain ⟨c2, hc2, h2⟩ := add6_wrap_exact c g (big1 e_new) (ch e_new e f) k2 w2
  have hs1 := sigma1_exact_mod15 e_new
  let Lrest := d.toNat + h.toNat + (big1 e).toNat + (ch e f g).toNat + k.toNat + w.toNat
  let Rrest := c.toNat + g.toNat + (ch e_new e f).toNat + k2.toNat + w2.toNat
  have h2' : (c + g + big1 e_new + ch e_new e f + k2 + w2).toNat + c2 * 2 ^ 32 = Rrest + (big1 e_new).toNat := by
    have hr : c.toNat + g.toNat + (big1 e_new).toNat + (ch e_new e f).toNat + k2.toNat + w2.toNat =
        Rrest + (big1 e_new).toNat := by dsimp only [Rrest]; ac_rfl
    rw [h2, hr]
  have hcomb := comb_e2r e_new.toNat (c + g + big1 e_new + ch e_new e f + k2 + w2).toNat (big1 e_new).toNat
      Lrest Rrest c1 c2 (2 ^ 32) h1 h2'
  have hm := mod15_wrap_eq _ _ _ _ hcomb
  clear h1 h2 h2' hcomb
  refine ⟨5 + c1 - c2, by omega, ?_⟩
  have hres := mod15_cancel_s1 ((c + g + big1 e_new + ch e_new e f + k2 + w2).toNat + Lrest)
      Rrest e_new.toNat (big1 e_new).toNat (o1 e_new).toNat c2 c1 (5 + c1 - c2) hm hs1 (by omega)
  clear hm hs1 hc1 hc2
  have hL : (c + g + big1 e_new + ch e_new e f + k2 + w2).toNat + d.toNat + h.toNat + (big1 e).toNat +
      (ch e f g).toNat + k.toNat + w.toNat + 2 * (o1 e_new).toNat + 5 =
      ((c + g + big1 e_new + ch e_new e f + k2 + w2).toNat + Lrest) + 2 * (o1 e_new).toNat + 5 := by
    dsimp only [Lrest]; ac_rfl
  rw [hL]; exact hres

end Sha256NoetherMod15

#print axioms Sha256NoetherMod15.rotr32_toNat_split
#print axioms Sha256NoetherMod15.rotr32_mod15_general
#print axioms Sha256NoetherMod15.rotr_2_mod15
#print axioms Sha256NoetherMod15.rotr_13_mod15
#print axioms Sha256NoetherMod15.rotr_22_mod15
#print axioms Sha256NoetherMod15.rotr_6_mod15
#print axioms Sha256NoetherMod15.rotr_11_mod15
#print axioms Sha256NoetherMod15.rotr_25_mod15
#print axioms Sha256NoetherMod15.xor3_exact_add_maj_nat
#print axioms Sha256NoetherMod15.sigma0_exact_mod15
#print axioms Sha256NoetherMod15.sigma0_exact_mod3
#print axioms Sha256NoetherMod15.sigma1_exact_mod15
#print axioms Sha256NoetherMod15.sigma1_exact_mod3
#print axioms Sha256NoetherMod15.sha256_T2_exact_mod15
#print axioms Sha256NoetherMod15.sha256_AE_comoving_exact_mod15
#print axioms Sha256NoetherMod15.sha256_2round_At_linear_cancel_mod15
#print axioms Sha256NoetherMod15.sha256_2round_Et_linear_cancel_mod15
