/-!
# Blake3ArxC3Algebra — Pure-Kernel Proofs of BLAKE3 ARX Quarter-Round `G`, Signed-Digit Zero-Carry, 2-Adic C3 Dichotomy, Closed-Form Fact-P Families, & Auto(2) Carry Saturation

Pure Lean 4 kernel proofs — ZERO external dependencies, ZERO `sorry`, ZERO `native_decide`,
ZERO `bv_decide` (`#print axioms` audited on every headline theorem).

## Contents

1. **Zero-Carry Signed-Digit Modular Difference & 2-Adic Valuation Identity (B1):**
   - `bitvec_mod_diff_zero_carry_exact`: `v - u = (u ^^^ v) - 2 * (u &&& (u ^^^ v))`
   - `bitvec_v2_sub_eq_xor`: lowest-set-bit `2`-adic valuation equality `v_2(v - u) = v_2(u ^^^ v)`
   - `ror7_xor_cancel`: rotation injectivity for XOR equality
2. **Exact BLAKE3 C3 (`Fact P`) 2-Adic Coupling Theorem (B2):**
   - `blake3_c3_v2_coupling_exact`: whenever `Y7 = Y7'`, `v_2(DY11) = v_2(DY3 + delta)` identically
     across all `2^224` quarter-round inputs
3. **Exact BLAKE3 C3 2-Adic Dichotomy Theorem (B3):**
   - `blake3_c3_2adic_dichotomy`: for `0 < |delta| ≤ 127`, `dd1 = ror16(a1 ^^^ (a1 - delta))`
     satisfies `dd1[0] = 1` OR `dd1[0..15] = 0` (excluding `1 ≤ v_2 ≤ 15`)
4. **Zero-Borrow Carry-Injection Full-`db1` Theorem (B4):**
   - `blake3_c3_full_db1_exact`: for all `d1` with `d1[16] = 0`, `X11 = 0x8000 | (x31[0] << 31)`
     forces `(X11 + d1) ^^^ (X11 + (d1 ^^^ 0xfffeffff)) = 0xffffffff` identically
5. **Universal Closed-Form Zero-Borrow C3 `G` Parametrizations (B5 & B6):**
   - `blake3_c3_closed_form_dy11_eq_dy3`: for all `2^63` pairs `(Y3, W4)` with `Y3[16] = 0`,
     exact Fact-P (`Y7 = Y7'`, `Y15 = Y15'`), `oA.1 = Y3`, and `DY11 = DY3`
   - `blake3_c3_closed_form_shift8`: `d1 = Y3 ^^^ 0x80` gives exact Fact-P and decouples
     `DY11 = DY3 ± 0x100` controlled by `Y3[7]`
6. **Exact Round-0 K2 Length Cancellation for `L = 2` (56 vs 58 B) (B7):**
   - `blake3_k2_len_cancel_56v58`: whenever `(IV[2] + IV[6] + w4)[1] = 0`, `(w4 + 2, w5 - 2)`
     cancels `block_len` `56` vs `58` identically in `blake3G`
7. **Auto(2) Carry-Difference Saturation & `7 + 8 + 16 = 31 ≡ -1` Rotation Identity (B8 & B9):**
   - `blake3_auto2_carry_saturation`, `blake3_7_8_16_31_rot_identity`, plus non-vacuity witnesses
-/

namespace Blake3ArxC3Algebra

def ror32 (x : BitVec 32) (n : Nat) : BitVec 32 := BitVec.rotateRight x n
def rol32 (x : BitVec 32) (n : Nat) : BitVec 32 := BitVec.rotateLeft x n

/-- Full BLAKE3 ARX Quarter-Round `G(a, b, c, d, x, y)` returning `(a2, b2, c2, d2)`. -/
def blake3G (a b c d x y : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a1 := a + b + x
  let d1 := ror32 (d ^^^ a1) 16
  let c1 := c + d1
  let b1 := ror32 (b ^^^ c1) 12
  let a2 := a1 + b1 + y
  let d2 := ror32 (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := ror32 (b1 ^^^ c2) 7
  (a2, b2, c2, d2)

/-! ### Constant Bit-Mask Characterizations (Kernel `decide`) -/

private theorem mask_ffff_bit : ∀ i : Fin 32, (0xffff#32)[i.val] = decide (i.val < 16) := by decide
private theorem mask_1_bit : ∀ i : Fin 32, (1#32)[i.val] = decide (i.val = 0) := by decide
private theorem mask_fffeffff_bit : ∀ i : Fin 32, (0xfffeffff#32)[i.val] = decide (i.val ≠ 16) := by decide
private theorem mask_ffffffff_bit : ∀ i : Fin 32, (0xffffffff#32)[i.val] = true := by decide
private theorem mask_80_bit : ∀ i : Fin 32, (0x00000080#32)[i.val] = decide (i.val = 7) := by decide
private theorem mask_2_bit : ∀ i : Fin 32, (2#32)[i.val] = decide (i.val = 1) := by decide

/-! ### Auxiliary Pure-Kernel `BitVec` Lemmas -/

private theorem bv_or_eq_add_of_disjoint {w : Nat} (x y : BitVec w) (h : x &&& y = 0#w) :
    x ||| y = x + y :=
  (BitVec.add_eq_or_of_and_eq_zero x y h).symm

private theorem bitvec_mod_diff_zero_carry_exact_gen {w : Nat} (u v : BitVec w) :
    v - u = (u ^^^ v) - 2#w * (u &&& (u ^^^ v)) := by
  let a := u &&& ~~~v
  let b := ~~~u &&& v
  let c := u &&& v
  have ha : u &&& (u ^^^ v) = a := by
    ext i hi; simp [a]; cases u[i] <;> cases v[i] <;> decide
  have hu_or : u = a ||| c := by
    ext i hi; simp [a, c]; cases u[i] <;> cases v[i] <;> decide
  have hv_or : v = b ||| c := by
    ext i hi; simp [b, c]; cases u[i] <;> cases v[i] <;> decide
  have hxor_or : u ^^^ v = a ||| b := by
    ext i hi; simp [a, b]; cases u[i] <;> cases v[i] <;> decide
  have dac : a &&& c = 0#w := by
    ext i hi; simp [a, c]; cases u[i] <;> cases v[i] <;> decide
  have dbc : b &&& c = 0#w := by
    ext i hi; simp [b, c]; cases u[i] <;> cases v[i] <;> decide
  have dab : a &&& b = 0#w := by
    ext i hi; simp [a, b]; cases u[i] <;> cases v[i] <;> decide
  have hu : u = a + c := hu_or.trans (bv_or_eq_add_of_disjoint a c dac)
  have hv : v = b + c := hv_or.trans (bv_or_eq_add_of_disjoint b c dbc)
  have hxor : u ^^^ v = a + b := hxor_or.trans (bv_or_eq_add_of_disjoint a b dab)
  have h2a : 2#w * a = a + a := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
    have : 2 % 2 ^ w * a.toNat % 2 ^ w = (2 * a.toNat) % 2 ^ w := by
      rw [Nat.mod_mul_mod]
    rw [this, Nat.two_mul]
  rw [ha, hxor, h2a, hu, hv]
  grind

private theorem toNat_mod_pow_succ_bit {w : Nat} (x : BitVec w) (k : Nat) :
    x.toNat % 2 ^ (k + 1) = x.toNat % 2 ^ k + 2 ^ k * (x.getLsbD k).toNat := by
  rw [Nat.mod_pow_succ]
  have hbit : x.getLsbD k = x.toNat.testBit k := rfl
  rw [hbit, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hlt : (x.toNat / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases hm : (x.toNat / 2 ^ k) % 2 with
  | zero => simp [hm]
  | succ m =>
    have hm0 : m = 0 := by omega
    subst hm0
    simp [hm]

private theorem lowest_set_bit_getLsbD {w : Nat} (x : BitVec w) {i : Nat} (hi : i < w) :
    (x &&& (0#w - x)).getLsbD i = (x.getLsbD i && decide (x.toNat % 2 ^ i = 0)) := by
  have hneg : 0#w - x = ~~~x + 1#w := by
    have h1 : ~~~x + 1#w = -x := (BitVec.neg_eq_not_add x).symm
    rw [h1, BitVec.zero_sub]
  rw [hneg, BitVec.getLsbD_and, BitVec.getLsbD_add hi, BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and]
  cases i with
  | zero =>
    have ht0 : Nat.testBit 1 0 = true := by decide
    simp only [BitVec.carry_zero, Nat.pow_zero, Nat.mod_one, decide_true, Bool.and_true, ht0]
    cases x.getLsbD 0 <;> decide
  | succ k =>
    have h1bit : Nat.testBit 1 (k + 1) = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have h2 : 2 ≤ 2 ^ (k + 1) := by
        have := Nat.two_pow_pos k
        rw [Nat.pow_succ]; omega
      rw [Nat.div_eq_of_lt (by omega)]
      decide
    rw [h1bit]
    have hcar : BitVec.carry (k + 1) (~~~x) 1#w false = decide (x.toNat % 2 ^ (k + 1) = 0) := by
      rw [BitVec.carry]
      simp only [Bool.toNat_false, Nat.add_zero, BitVec.toNat_not, BitVec.toNat_ofNat]
      have hle : k + 1 ≤ w := Nat.le_of_lt hi
      have h1_lt : 1 < 2 ^ w := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by decide) (by omega))
      have h1_lt_k : 1 < 2 ^ (k + 1) := by
        have := Nat.two_pow_pos k
        rw [Nat.pow_succ]; omega
      rw [Nat.mod_eq_of_lt h1_lt, Nat.mod_eq_of_lt h1_lt_k]
      have hxlt := x.isLt
      have hdvd : 2 ^ (k + 1) ∣ 2 ^ w := Nat.pow_dvd_pow 2 hle
      rcases hdvd with ⟨q, hq⟩
      have hqpos : 0 < q := by
        cases q with
        | zero => simp at hq
        | succ m => exact Nat.succ_pos m
      have hmod_not : (2 ^ w - 1 - x.toNat) % 2 ^ (k + 1) =
          if x.toNat % 2 ^ (k + 1) = 0 then 2 ^ (k + 1) - 1
          else 2 ^ (k + 1) - 1 - x.toNat % 2 ^ (k + 1) := by
        have hdiv_eq : x.toNat = 2 ^ (k + 1) * (x.toNat / 2 ^ (k + 1)) + x.toNat % 2 ^ (k + 1) :=
          (Nat.div_add_mod x.toNat (2 ^ (k + 1))).symm
        have hrem_lt : x.toNat % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hquot_lt : x.toNat / 2 ^ (k + 1) < q := by
          rw [hq] at hxlt
          exact Nat.div_lt_of_lt_mul hxlt
        have hmul_sum : 2 ^ (k + 1) * (q - 1 - x.toNat / 2 ^ (k + 1)) +
            2 ^ (k + 1) * (x.toNat / 2 ^ (k + 1)) + 2 ^ (k + 1) = 2 ^ w := by
          rw [← Nat.mul_add, hq]
          have : q - 1 - x.toNat / 2 ^ (k + 1) + x.toNat / 2 ^ (k + 1) = q - 1 := by omega
          rw [this]
          cases q with
          | zero => omega
          | succ m => simp [Nat.mul_succ]
        have hsub : 2 ^ w - 1 - x.toNat =
            2 ^ (k + 1) * (q - 1 - x.toNat / 2 ^ (k + 1)) + (2 ^ (k + 1) - 1 - x.toNat % 2 ^ (k + 1)) := by
          omega
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        split <;> omega
      rw [hmod_not]
      split
      · rename_i hz
        simp only [hz, decide_true]
        exact decide_eq_true (by omega)
      · rename_i hnz
        simp only [hnz, decide_false]
        exact decide_eq_false (by omega)
    rw [hcar]
    cases x.getLsbD (k + 1) <;> cases decide (x.toNat % 2 ^ (k + 1) = 0) <;> decide

private theorem mod_pow_eq_iff_bits_eq {w : Nat} (u v : BitVec w) {i : Nat} (hi : i ≤ w) :
    u.toNat % 2 ^ i = v.toNat % 2 ^ i ↔ ∀ j < i, u.getLsbD j = v.getLsbD j := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    have hle : k ≤ w := by omega
    rw [toNat_mod_pow_succ_bit u k, toNat_mod_pow_succ_bit v k]
    constructor
    · intro heq j hj
      have hremu : u.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hremv : v.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hlow : u.toNat % 2 ^ k = v.toNat % 2 ^ k := by
        cases hu : u.getLsbD k <;> cases hv : v.getLsbD k <;> simp [hu, hv] at heq <;> omega
      have hbit : u.getLsbD k = v.getLsbD k := by
        cases hu : u.getLsbD k <;> cases hv : v.getLsbD k <;> simp [hu, hv] at heq ⊢ <;> omega
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact (ih hle).mp hlow j hlt
      · exact hbit
    · intro hall
      have hlow : u.toNat % 2 ^ k = v.toNat % 2 ^ k := (ih hle).mpr (fun j hj => hall j (by omega))
      have hbit : u.getLsbD k = v.getLsbD k := hall k (Nat.lt_succ_self k)
      rw [hlow, hbit]

private theorem sub_mod_pow_zero_iff {w : Nat} (u v : BitVec w) {i : Nat} (hi : i ≤ w) :
    (v - u).toNat % 2 ^ i = 0 ↔ u.toNat % 2 ^ i = v.toNat % 2 ^ i := by
  have hdvd : 2 ^ i ∣ 2 ^ w := Nat.pow_dvd_pow 2 hi
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ hdvd]
  rcases hdvd with ⟨q, hq⟩
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
  have hqpos : 0 < q := by
    cases q with
    | zero => simp at hq
    | succ m => exact Nat.succ_pos m
  have hu := u.isLt
  have hv := v.isLt
  have hmod : (2 ^ w - u.toNat + v.toNat) % 2 ^ i =
      (2 ^ i - u.toNat % 2 ^ i + v.toNat % 2 ^ i) % 2 ^ i := by
    have hu_eq : u.toNat = 2 ^ i * (u.toNat / 2 ^ i) + u.toNat % 2 ^ i := (Nat.div_add_mod _ _).symm
    have hv_eq : v.toNat = 2 ^ i * (v.toNat / 2 ^ i) + v.toNat % 2 ^ i := (Nat.div_add_mod _ _).symm
    have hu_q : u.toNat / 2 ^ i < q := by rw [hq] at hu; exact Nat.div_lt_of_lt_mul hu
    have hru : u.toNat % 2 ^ i < 2 ^ i := Nat.mod_lt _ hpos
    have hstep : 2 ^ i * (q - 1 - u.toNat / 2 ^ i) + 2 ^ i * (u.toNat / 2 ^ i) + 2 ^ i = 2 ^ w := by
      rw [← Nat.mul_add, hq]
      have : q - 1 - u.toNat / 2 ^ i + u.toNat / 2 ^ i = q - 1 := by omega
      rw [this]
      cases q with
      | zero => omega
      | succ m => simp [Nat.mul_succ]
    have h1 : 2 ^ w - u.toNat + v.toNat =
        2 ^ i * (q - 1 - u.toNat / 2 ^ i + v.toNat / 2 ^ i) +
        (2 ^ i - u.toNat % 2 ^ i + v.toNat % 2 ^ i) := by
      rw [Nat.mul_add]
      omega
    rw [h1, Nat.mul_add_mod]
  rw [hmod]
  have hru : u.toNat % 2 ^ i < 2 ^ i := Nat.mod_lt _ hpos
  have hrv : v.toNat % 2 ^ i < 2 ^ i := Nat.mod_lt _ hpos
  constructor
  · intro h0
    by_cases hle : u.toNat % 2 ^ i ≤ v.toNat % 2 ^ i
    · have hsum : 2 ^ i - u.toNat % 2 ^ i + v.toNat % 2 ^ i = 2 ^ i + (v.toNat % 2 ^ i - u.toNat % 2 ^ i) := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h0
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h0
      omega
  · intro heq
    have : 2 ^ i - u.toNat % 2 ^ i + v.toNat % 2 ^ i = 2 ^ i := by omega
    rw [this, Nat.mod_self]

private theorem xor_mod_pow_zero_iff {w : Nat} (u v : BitVec w) {i : Nat} (hi : i ≤ w) :
    (u ^^^ v).toNat % 2 ^ i = 0 ↔ u.toNat % 2 ^ i = v.toNat % 2 ^ i := by
  have h0 : (0#w).toNat % 2 ^ i = 0 := by simp
  have hiff : (u ^^^ v).toNat % 2 ^ i = 0 ↔ (0#w).toNat % 2 ^ i = (u ^^^ v).toNat % 2 ^ i := by
    rw [h0, eq_comm]
  rw [hiff, mod_pow_eq_iff_bits_eq (0#w) (u ^^^ v) hi, mod_pow_eq_iff_bits_eq u v hi]
  constructor
  · intro h j hj
    have hj' := h j hj
    simp only [BitVec.getLsbD_zero, BitVec.getLsbD_xor] at hj'
    cases hu : u.getLsbD j <;> cases hv : v.getLsbD j <;> rw [hu, hv] at hj' <;> simp at hj' <;> rfl
  · intro h j hj
    simp only [BitVec.getLsbD_zero, BitVec.getLsbD_xor, h j hj]
    cases v.getLsbD j <;> decide

private theorem sub_getLsbD_eq_xor_of_mod_eq {w : Nat} (u v : BitVec w) {i : Nat} (hi : i < w)
    (heq : u.toNat % 2 ^ i = v.toNat % 2 ^ i) :
    (v - u).getLsbD i = (u ^^^ v).getLsbD i := by
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
  have h1 := toNat_mod_pow_succ_bit (v - u) i
  have hzero : (v - u).toNat % 2 ^ i = 0 := (sub_mod_pow_zero_iff u v (by omega)).mpr heq
  rw [hzero, Nat.zero_add] at h1
  have hdvd : 2 ^ (i + 1) ∣ 2 ^ w := Nat.pow_dvd_pow 2 hi
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ hdvd] at h1
  rcases hdvd with ⟨q, hq⟩
  have hqpos : 0 < q := by
    cases q with
    | zero => simp at hq
    | succ m => exact Nat.succ_pos m
  have hu := u.isLt
  have hv := v.isLt
  have hmod_sub : (2 ^ w - u.toNat + v.toNat) % 2 ^ (i + 1) =
      (2 ^ (i + 1) - u.toNat % 2 ^ (i + 1) + v.toNat % 2 ^ (i + 1)) % 2 ^ (i + 1) := by
    have hu_eq : u.toNat = 2 ^ (i + 1) * (u.toNat / 2 ^ (i + 1)) + u.toNat % 2 ^ (i + 1) := (Nat.div_add_mod _ _).symm
    have hv_eq : v.toNat = 2 ^ (i + 1) * (v.toNat / 2 ^ (i + 1)) + v.toNat % 2 ^ (i + 1) := (Nat.div_add_mod _ _).symm
    have hu_q : u.toNat / 2 ^ (i + 1) < q := by rw [hq] at hu; exact Nat.div_lt_of_lt_mul hu
    have hru : u.toNat % 2 ^ (i + 1) < 2 ^ (i + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hstep : 2 ^ (i + 1) * (q - 1 - u.toNat / 2 ^ (i + 1)) + 2 ^ (i + 1) * (u.toNat / 2 ^ (i + 1)) + 2 ^ (i + 1) = 2 ^ w := by
      rw [← Nat.mul_add, hq]
      have : q - 1 - u.toNat / 2 ^ (i + 1) + u.toNat / 2 ^ (i + 1) = q - 1 := by omega
      rw [this]
      cases q with
      | zero => omega
      | succ m => simp [Nat.mul_succ]
    have h2 : 2 ^ w - u.toNat + v.toNat =
        2 ^ (i + 1) * (q - 1 - u.toNat / 2 ^ (i + 1) + v.toNat / 2 ^ (i + 1)) +
        (2 ^ (i + 1) - u.toNat % 2 ^ (i + 1) + v.toNat % 2 ^ (i + 1)) := by
      rw [Nat.mul_add]
      omega
    rw [h2, Nat.mul_add_mod]
  rw [hmod_sub, toNat_mod_pow_succ_bit u i, toNat_mod_pow_succ_bit v i, heq] at h1
  rw [BitVec.getLsbD_xor]
  have hpow2 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; omega
  have hrem_lt : v.toNat % 2 ^ i < 2 ^ i := Nat.mod_lt _ hpos
  cases hsub_b : (v - u).getLsbD i <;> cases hu_b : u.getLsbD i <;> cases hv_b : v.getLsbD i <;>
    simp only [hsub_b, hu_b, hv_b, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one,
      Nat.add_zero] at h1 ⊢
  · rfl
  · have hlhs : 2 ^ (i + 1) - v.toNat % 2 ^ i + (v.toNat % 2 ^ i + 2 ^ i) = 2 ^ (i + 1) + 2 ^ i := by omega
    rw [hlhs, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h1; omega
  · have hlhs : 2 ^ (i + 1) - (v.toNat % 2 ^ i + 2 ^ i) + v.toNat % 2 ^ i = 2 ^ i := by omega
    rw [hlhs, Nat.mod_eq_of_lt (by omega)] at h1; omega
  · rfl
  · have hlhs : 2 ^ (i + 1) - v.toNat % 2 ^ i + v.toNat % 2 ^ i = 2 ^ (i + 1) := by omega
    rw [hlhs, Nat.mod_self] at h1; omega
  · rfl
  · rfl
  · have hlhs : 2 ^ (i + 1) - (v.toNat % 2 ^ i + 2 ^ i) + (v.toNat % 2 ^ i + 2 ^ i) = 2 ^ (i + 1) := by omega
    rw [hlhs, Nat.mod_self] at h1; omega

/-! ### Theorem B1: Zero-Carry Signed-Digit Modular Difference & 2-Adic Valuation Identity -/

theorem bitvec_mod_diff_zero_carry_exact (u v : BitVec 32) :
    v - u = (u ^^^ v) - 2#32 * (u &&& (u ^^^ v)) :=
  bitvec_mod_diff_zero_carry_exact_gen u v

theorem bitvec_v2_sub_eq_xor (u v : BitVec 32) :
    let d_sub := v - u
    let d_xor := u ^^^ v
    (d_sub &&& (0#32 - d_sub)) = (d_xor &&& (0#32 - d_xor)) := by
  dsimp only
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [lowest_set_bit_getLsbD (v - u) hi, lowest_set_bit_getLsbD (u ^^^ v) hi]
  simp only [sub_mod_pow_zero_iff u v (Nat.le_of_lt hi), xor_mod_pow_zero_iff u v (Nat.le_of_lt hi)]
  by_cases h : u.toNat % 2 ^ i = v.toNat % 2 ^ i
  · simp only [h, decide_true, Bool.and_true]
    exact sub_getLsbD_eq_xor_of_mod_eq u v hi h
  · simp [h]

/-- Helper: rotation injectivity for XOR equality. -/
theorem ror7_xor_cancel (u1 u2 v1 v2 : BitVec 32)
    (h : ror32 (u1 ^^^ v1) 7 = ror32 (u2 ^^^ v2) 7) :
    u1 ^^^ u2 = v1 ^^^ v2 := by
  have hrot : ∀ x : BitVec 32, rol32 (ror32 x 7) 7 = x := by
    intro x
    ext i hi
    simp only [rol32, ror32, BitVec.getElem_rotateLeft, BitVec.getElem_rotateRight]
    split <;> split <;> (try omega) <;> congr 1 <;> omega
  have heq : u1 ^^^ v1 = u2 ^^^ v2 := by
    have := congrArg (fun z => rol32 z 7) h
    simpa [hrot] using this
  ext i hi
  have hbit := congrArg (fun z : BitVec 32 => z[i]) heq
  simp only [BitVec.getElem_xor] at hbit ⊢
  cases h1 : u1[i] <;> cases h2 : u2[i] <;> cases h3 : v1[i] <;> cases h4 : v2[i] <;>
    rw [h1, h2, h3, h4] at hbit <;> simp at hbit ⊢

theorem bv32_b1_diff_from_a2 (p q w d b1A b1B : BitVec 32) :
    ((p + (q - d) + b1B + w) - (p + q + b1A + w)) + d = b1B - b1A := by
  grind

/-! ### Theorem B2: Exact BLAKE3 C3 (`Fact P`) 2-Adic Coupling Theorem -/

/-- In ANY concrete C3 execution with `Fact P` (`Y7 = Y7'`),
    `v_2(DY11) == v_2(DY3 + delta)` identically across all `2^224` inputs. -/
theorem blake3_c3_v2_coupling_exact (X3 X7 X11 X15 W4 W13 delta : BitVec 32)
    (hY7 : (blake3G X3 X7 X11 X15 W4 W13).2.1 = (blake3G X3 X7 X11 X15 (W4 - delta) W13).2.1) :
    let oA := blake3G X3 X7 X11 X15 W4 W13
    let oB := blake3G X3 X7 X11 X15 (W4 - delta) W13
    let DY3 := oB.1 - oA.1
    let DY11 := oB.2.2.1 - oA.2.2.1
    (DY11 &&& (0#32 - DY11)) = ((DY3 + delta) &&& (0#32 - (DY3 + delta))) := by
  dsimp only [blake3G] at hY7 ⊢
  have hxor := ror7_xor_cancel _ _ _ _ hY7
  have hsub := bv32_b1_diff_from_a2 (X3 + X7) W4 W13 delta
    (ror32 (X7 ^^^ (X11 + ror32 (X15 ^^^ (X3 + X7 + W4)) 16)) 12)
    (ror32 (X7 ^^^ (X11 + ror32 (X15 ^^^ (X3 + X7 + (W4 - delta))) 16)) 12)
  rw [hsub]
  rw [bitvec_v2_sub_eq_xor, bitvec_v2_sub_eq_xor]
  rw [hxor]

/-! ### Theorem B3: Exact BLAKE3 C3 2-Adic Dichotomy Theorem (`0 < |delta| ≤ 127`) -/

/-- For ANY nonzero difference `delta` with `|delta| ≤ 127`,
    `dd1 = ror16(a1 ^^^ (a1 - delta))` satisfies either `dd1[0] = 1` (odd)
    or `dd1[0..15] = 0` (multiple of `2^16`), excluding `1 ≤ v_2 ≤ 15`. -/
theorem blake3_c3_2adic_dichotomy (a1 delta : BitVec 32)
    (_hne : delta ≠ 0#32)
    (hsmall : delta < 128#32 ∨ delta > 0xffffff80#32) :
    let dd1 := ror32 (a1 ^^^ (a1 - delta)) 16
    ((dd1 &&& 1#32) = 1#32) ∨ ((dd1 &&& 0xffff#32) = 0#32) := by
  dsimp only
  have hsub_toNat : (a1 - delta).toNat = (2 ^ 32 - delta.toNat + a1.toNat) % 2 ^ 32 :=
    BitVec.toNat_sub a1 delta
  have ha := a1.isLt
  have hd := delta.isLt
  have hhi_cases :
      (a1 - delta).toNat / 2 ^ 16 = a1.toNat / 2 ^ 16 ∨
      ((a1 - delta).toNat / 2 ^ 16) % 2 ≠ (a1.toNat / 2 ^ 16) % 2 := by
    have hsm : delta.toNat < 128 ∨ delta.toNat > 0xffffff80 := by
      rcases hsmall with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2
    rcases hsm with hpos | hneg
    · by_cases hge : delta.toNat ≤ a1.toNat
      · have hval : (a1 - delta).toNat = a1.toNat - delta.toNat := by
          rw [hsub_toNat]
          have : 2 ^ 32 - delta.toNat + a1.toNat = 2 ^ 32 + (a1.toNat - delta.toNat) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hval]
        omega
      · have hval : (a1 - delta).toNat = 2 ^ 32 + a1.toNat - delta.toNat := by
          rw [hsub_toNat, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hval]
        omega
    · let k := 2 ^ 32 - delta.toNat
      have hk : k < 128 := by omega
      by_cases hwrap : a1.toNat + k < 2 ^ 32
      · have hval : (a1 - delta).toNat = a1.toNat + k := by
          rw [hsub_toNat]
          have : 2 ^ 32 - delta.toNat + a1.toNat = a1.toNat + k := by omega
          rw [this, Nat.mod_eq_of_lt hwrap]
        rw [hval]
        omega
      · have hval : (a1 - delta).toNat = a1.toNat + k - 2 ^ 32 := by
          rw [hsub_toNat]
          have : 2 ^ 32 - delta.toNat + a1.toNat = 2 ^ 32 + (a1.toNat + k - 2 ^ 32) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hval]
        omega
  rcases hhi_cases with heq | hne_par
  · right
    ext i hi
    simp only [ror32, BitVec.getElem_and, BitVec.getElem_rotateRight, BitVec.getElem_xor,
      BitVec.getElem_zero]
    rw [mask_ffff_bit ⟨i, hi⟩]
    by_cases hi16 : i < 16
    · have hbit_eq : a1[16 + i] = (a1 - delta)[16 + i] := by
        simp only [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ (16 + i) = 2 ^ 16 * 2 ^ i := Nat.pow_add 2 16 i
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, heq]
      simp [hi16, hbit_eq]
    · simp [hi16]
  · left
    ext i hi
    simp only [ror32, BitVec.getElem_and, BitVec.getElem_rotateRight, BitVec.getElem_xor]
    rw [mask_1_bit ⟨i, hi⟩]
    cases i with
    | zero =>
      simp only [decide_true, Bool.and_true]
      have hcond : ¬ (32 - 16 ≤ 0) := by decide
      simp only [Nat.add_zero]
      have hbit16 : a1[16] ≠ (a1 - delta)[16] := by
        simp only [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
        intro heqb
        apply hne_par
        rw [Nat.and_comm 1 _, Nat.and_comm 1 _, Nat.and_one_is_mod, Nat.and_one_is_mod] at heqb
        have h1lt : (a1.toNat / 2 ^ 16) % 2 < 2 := Nat.mod_lt _ (by decide)
        have h2lt : ((a1 - delta).toNat / 2 ^ 16) % 2 < 2 := Nat.mod_lt _ (by decide)
        cases h1m : (a1.toNat / 2 ^ 16) % 2 <;> cases h2m : ((a1 - delta).toNat / 2 ^ 16) % 2 <;>
          simp_all <;> omega
      cases hb1 : a1[16] <;> cases hb2 : (a1 - delta)[16] <;> simp_all
    | succ k =>
      simp

/-! ### Theorem B4: Zero-Borrow Carry-Injection Full-`db1` Theorem -/

private theorem blake3_c3_full_db1_not (d1 x31 : BitVec 32)
    (hd16 : (d1 >>> 16) &&& 1#32 = 0#32) :
    let X11 := 0x00008000#32 ||| ((x31 &&& 1#32) <<< 31)
    X11 + (d1 ^^^ 0xfffeffff#32) = ~~~(X11 + d1) := by
  dsimp only
  have hd16_bit : d1[16] = false := by
    have h0 := congrArg (fun z : BitVec 32 => z[0]) hd16
    simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight, BitVec.getElem_zero] at h0
    have h1 : (1#32)[0] = true := by decide
    simpa [h1] using h0
  have hd_disj : d1 &&& (d1 ^^^ 0xfffeffff#32) = 0#32 := by
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_xor, BitVec.getElem_zero]
    rw [mask_fffeffff_bit ⟨i, hi⟩]
    by_cases h16 : i = 16
    · subst h16; simp [hd16_bit]
    · simp [h16]
  have hd_or : d1 ||| (d1 ^^^ 0xfffeffff#32) = 0xfffeffff#32 := by
    ext i hi
    simp only [BitVec.getElem_or, BitVec.getElem_xor]
    rw [mask_fffeffff_bit ⟨i, hi⟩]
    by_cases h16 : i = 16
    · subst h16; simp [hd16_bit]
    · simp [h16]
  have hd_sum : d1 + (d1 ^^^ 0xfffeffff#32) = 0xfffeffff#32 := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ hd_disj, hd_or]
  have hX11_dbl : (0x00008000#32 ||| ((x31 &&& 1#32) <<< 31)) +
                  (0x00008000#32 ||| ((x31 &&& 1#32) <<< 31)) = 0x00010000#32 := by
    have hb : x31 &&& 1#32 = 0#32 ∨ x31 &&& 1#32 = 1#32 := by
      by_cases h0 : x31[0] = true
      · right
        ext i hi
        simp only [BitVec.getElem_and]
        rw [mask_1_bit ⟨i, hi⟩]
        cases i with
        | zero => simp [h0]
        | succ k => simp
      · left
        ext i hi
        simp only [BitVec.getElem_and, BitVec.getElem_zero]
        rw [mask_1_bit ⟨i, hi⟩]
        cases i with
        | zero => simp [h0]
        | succ k => simp
    rcases hb with h0 | h0 <;> rw [h0] <;> decide
  have hnot_add : ∀ z : BitVec 32, z + ~~~z = 0xffffffff#32 := by
    intro z
    have h := BitVec.neg_eq_not_add z
    grind
  have hsum : (0x00008000#32 ||| ((x31 &&& 1#32) <<< 31)) + d1 +
      ((0x00008000#32 ||| ((x31 &&& 1#32) <<< 31)) + (d1 ^^^ 0xfffeffff#32)) = 0xffffffff#32 := by
    have hrearr :
        (0x00008000#32 ||| ((x31 &&& 1#32) <<< 31)) + d1 +
        ((0x00008000#32 ||| ((x31 &&& 1#32) <<< 31)) + (d1 ^^^ 0xfffeffff#32)) =
        ((0x00008000#32 ||| ((x31 &&& 1#32) <<< 31)) + (0x00008000#32 ||| ((x31 &&& 1#32) <<< 31))) +
        (d1 + (d1 ^^^ 0xfffeffff#32)) := by grind
    rw [hrearr, hX11_dbl, hd_sum]
    decide
  have hnot := hnot_add ((0x00008000#32 ||| ((x31 &&& 1#32) <<< 31)) + d1)
  grind

theorem blake3_c3_full_db1_exact (d1 x31 : BitVec 32)
    (hd16 : (d1 >>> 16) &&& 1#32 = 0#32) :
    let X11 := 0x00008000#32 ||| ((x31 &&& 1#32) <<< 31)
    let c1  := X11 + d1
    let c1p := X11 + (d1 ^^^ 0xfffeffff#32)
    (c1 ^^^ c1p) = 0xffffffff#32 := by
  dsimp only
  rw [blake3_c3_full_db1_not d1 x31 hd16]
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_not]
  rw [mask_ffffffff_bit ⟨i, hi⟩]
  cases ((0x00008000#32 ||| ((x31 &&& 1#32) <<< 31)) + d1)[i] <;> decide

/-! ### Auxiliary Rotation & Arithmetic Helpers for B5 & B6 -/

private theorem ror32_rol32 (x : BitVec 32) (n : Nat) (_hn : n ≤ 32) :
    ror32 (rol32 x n) n = x := by
  ext i hi
  simp only [ror32, rol32, BitVec.getElem_rotateRight, BitVec.getElem_rotateLeft]
  split <;> split <;> (try omega) <;> congr 1 <;> omega

private theorem ror32_xor (x y : BitVec 32) (n : Nat) :
    ror32 (x ^^^ y) n = ror32 x n ^^^ ror32 y n := by
  ext i hi
  simp only [ror32, BitVec.getElem_rotateRight, BitVec.getElem_xor]
  split <;> rfl

private theorem ror32_not (x : BitVec 32) (n : Nat) :
    ror32 (~~~x) n = ~~~(ror32 x n) := by
  ext i hi
  simp only [ror32, BitVec.getElem_rotateRight, BitVec.getElem_not]
  split <;> rfl

private theorem not_xor_not (x y : BitVec 32) : (~~~x) ^^^ (~~~y) = x ^^^ y := by
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_not]
  cases x[i] <;> cases y[i] <;> decide

private theorem bitvec32_not_eq_sub (z : BitVec 32) : ~~~z = 0xffffffff#32 - z := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_not, BitVec.toNat_sub]
  have hff : (0xffffffff#32).toNat = 2 ^ 32 - 1 := by decide
  have hz := z.isLt
  rw [hff]
  cases hz0 : z.toNat with
  | zero => decide
  | succ m =>
    have hrew : 2 ^ 32 - (m + 1) + (2 ^ 32 - 1) = 2 ^ 32 + (2 ^ 32 - 1 - (m + 1)) := by omega
    rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem not_sub_self_half (dB : BitVec 32) (hodd : dB[0] = true) :
    let b1 := (0xffffffff#32 - dB) >>> 1
    ~~~b1 - b1 = dB := by
  dsimp only
  rw [bitvec32_not_eq_sub, ← bitvec32_not_eq_sub dB]
  have hdb0 : dB.toNat % 2 = 1 := by
    simp only [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero] at hodd
    have hlt := Nat.mod_lt dB.toNat (by decide : 2 > 0)
    have hb : (dB.toNat % 2 == 1) = true := by simpa [Nat.testBit_zero] using hodd
    simp_all
  have heven : (~~~dB).toNat % 2 = 0 := by
    rw [BitVec.toNat_not]; have := dB.isLt; omega
  have h2b : ((~~~dB) >>> 1) + ((~~~dB) >>> 1) = ~~~dB := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have hlt := (~~~dB).isLt
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h1 : ∀ a b : BitVec 32, a - b - b = a - (b + b) := by
    intro a b
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
        BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have h2 : ∀ a b : BitVec 32, a - (a - b) = b := by
    intro a b
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add,
        BitVec.sub_eq_add_neg, BitVec.neg_neg, ← BitVec.add_assoc,
        ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.zero_add]
  rw [h1, h2b, bitvec32_not_eq_sub, h2]

private theorem dy3_add_delta_odd (Y3 : BitVec 32) :
    (((Y3 ^^^ 0xfffeffff#32) - Y3) + 0xfffffffe#32)[0] = true := by
  have h0 : (((Y3 ^^^ 0xfffeffff#32) - Y3) + 0xfffffffe#32).toNat % 2 = 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_sub]
    have hxor0 : (Y3 ^^^ 0xfffeffff#32).toNat % 2 = 1 - Y3.toNat % 2 := by
      have hb : Nat.testBit (Y3 ^^^ 0xfffeffff#32).toNat 0 = !Nat.testBit Y3.toNat 0 := by
        simpa [BitVec.getElem_eq_testBit_toNat] using
          (show (Y3 ^^^ 0xfffeffff#32)[0] = !(Y3[0]) by
            simp only [BitVec.getElem_xor]
            have hm : (0xfffeffff#32)[0] = true := by decide
            rw [hm]; cases Y3[0] <;> decide)
      rw [Nat.testBit_zero, Nat.testBit_zero] at hb
      have h1 := Nat.mod_lt (Y3 ^^^ 0xfffeffff#32).toNat (by decide : 2 > 0)
      have h2 := Nat.mod_lt Y3.toNat (by decide : 2 > 0)
      cases hm1 : (Y3 ^^^ 0xfffeffff#32).toNat % 2 with
      | zero =>
        cases hm2 : Y3.toNat % 2 with
        | zero => rw [hm1, hm2] at hb; simp at hb
        | succ m2 => omega
      | succ m1 =>
        cases hm2 : Y3.toNat % 2 with
        | zero => omega
        | succ m2 =>
          have : m1 = 0 := by omega
          have : m2 = 0 := by omega
          subst_vars; rw [hm1, hm2] at hb; simp at hb
    have h2dvd : 2 ∣ 2 ^ 32 := by decide
    rw [Nat.mod_mod_of_dvd _ h2dvd, Nat.add_mod, Nat.mod_mod_of_dvd _ h2dvd]
    have hfe : (0xfffffffe#32).toNat % 2 = 0 := by decide
    rw [hfe, Nat.add_zero, Nat.mod_mod]
    have hy := Y3.isLt
    omega
  simp only [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, h0]; rfl

/-! ### Theorem B5: Universal Closed-Form Zero-Borrow C3 Quarter-Round `G` (`DY11 = DY3`) -/

/-- For ALL `2^63` pairs `(Y3, W4)` with `Y3[16] = 0` and `delta = -2`, the explicit closed-form
    `(X3, X7, X11, X15, W13)` satisfies `Fact P` (`Y7 = Y7'`, `Y15 = Y15'`), `oA.1 = Y3`,
    and `DY11 = DY3` identically with zero exceptions. -/
theorem blake3_c3_closed_form_dy11_eq_dy3 (Y3 W4 : BitVec 32)
    (hy16 : (Y3 >>> 16) &&& 1#32 = 0#32) :
    let delta := 0xfffffffe#32
    let a1    := 0xfffffffe#32
    let d1    := Y3
    let X11   := 0x00008000#32
    let c1    := X11 + d1
    let DY3   := (Y3 ^^^ 0xfffeffff#32) - Y3
    let dB    := DY3 + delta
    let b1    := (0xffffffff#32 - dB) >>> 1
    let X7    := rol32 b1 12 ^^^ c1
    let X15   := rol32 d1 16 ^^^ a1
    let X3    := a1 - X7 - W4
    let W13   := Y3 - a1 - b1
    let oA    := blake3G X3 X7 X11 X15 W4 W13
    let oB    := blake3G X3 X7 X11 X15 (W4 - delta) W13
    oA.1 = Y3 ∧ oA.2.1 = oB.2.1 ∧ oA.2.2.2 = oB.2.2.2 ∧ (oB.2.2.1 - oA.2.2.1) = (oB.1 - oA.1) := by
  intro delta a1 d1 X11 c1 DY3 dB b1 X7 X15 X3 W13 oA oB
  dsimp only [oA, oB, blake3G, delta, a1, d1, X11]
  have ha1A : X3 + X7 + W4 = 0xfffffffe#32 := by simp [X3]; grind
  have ha1B : X3 + X7 + (W4 - 0xfffffffe#32) = 0#32 := by simp [X3]; grind
  have hd1A : ror32 (X15 ^^^ 0xfffffffe#32) 16 = Y3 := by
    simp only [X15]
    have hcancel : rol32 Y3 16 ^^^ 0xfffffffe#32 ^^^ 0xfffffffe#32 = rol32 Y3 16 := by
      ext i hi; simp
    rw [hcancel, ror32_rol32 _ 16 (by decide)]
  have hd1B : ror32 (X15 ^^^ 0#32) 16 = Y3 ^^^ 0xfffeffff#32 := by
    rw [BitVec.xor_zero]; simp only [X15]
    rw [ror32_xor, ror32_rol32 _ 16 (by decide)]
    have hror : ror32 0xfffffffe#32 16 = 0xfffeffff#32 := by decide
    rw [hror]
  have hc1B : 0x00008000#32 + (Y3 ^^^ 0xfffeffff#32) = ~~~c1 := by
    have h := blake3_c3_full_db1_not Y3 0#32 hy16
    have hx : (0x00008000#32 ||| ((0#32 &&& 1#32) <<< 31)) = 0x00008000#32 := by decide
    simpa [hx, c1] using h
  have hb1A : ror32 (X7 ^^^ (0x00008000#32 + Y3)) 12 = b1 := by
    change ror32 (X7 ^^^ c1) 12 = b1
    simp only [X7]
    have hcancel : rol32 b1 12 ^^^ c1 ^^^ c1 = rol32 b1 12 := by
      ext i hi; simp
    rw [hcancel, ror32_rol32 _ 12 (by decide)]
  have hb1B : ror32 (X7 ^^^ (0x00008000#32 + (Y3 ^^^ 0xfffeffff#32))) 12 = ~~~b1 := by
    rw [hc1B]; simp only [X7]
    have hxor : rol32 b1 12 ^^^ c1 ^^^ ~~~c1 = ~~~(rol32 b1 12) := by
      ext i hi; simp
    rw [hxor, ror32_not, ror32_rol32 _ 12 (by decide)]
  have ha2A : 0xfffffffe#32 + b1 + W13 = Y3 := by simp [W13]; grind
  have ha2B : 0#32 + ~~~b1 + W13 = Y3 ^^^ 0xfffeffff#32 := by
    have hodd : dB[0] = true := dy3_add_delta_odd Y3
    have hnb : ~~~b1 - b1 = dB := not_sub_self_half dB hodd
    have : 0#32 + ~~~b1 + (Y3 - 0xfffffffe#32 - b1) = Y3 + (~~~b1 - b1) - 0xfffffffe#32 := by grind
    simp only [W13]
    rw [this, hnb]
    simp only [dB, DY3]
    grind
  rw [ha1A, ha1B, hd1A, hd1B, hb1A, hb1B, ha2A, ha2B]
  have hd2A : ror32 (Y3 ^^^ Y3) 8 = 0#32 := by
    rw [BitVec.xor_self]; decide
  have hd2B : ror32 ((Y3 ^^^ 0xfffeffff#32) ^^^ (Y3 ^^^ 0xfffeffff#32)) 8 = 0#32 := by
    rw [BitVec.xor_self]; decide
  rw [hd2A, hd2B, BitVec.add_zero, BitVec.add_zero]
  refine ⟨rfl, ?_, rfl, ?_⟩
  · rw [hc1B, not_xor_not]
  · grind

/-! ### Theorem B6: Universal Closed-Form Zero-Borrow C3 Quarter-Round `G` (`d2 = 0x80000000`) -/

private theorem xor80_diff_shift (Y3 : BitVec 32) :
    ((Y3 ^^^ 0x00000080#32) ^^^ 0xfffeffff#32) - (Y3 ^^^ 0x00000080#32) =
    ((Y3 ^^^ 0xfffeffff#32) - Y3) +
      (if ((Y3 >>> 7) &&& 1#32) = 1#32 then 0x00000100#32 else 0xffffff00#32) := by
  have hx_add : ∀ z : BitVec 32,
      z ^^^ 0x00000080#32 = if z[7] = true then z - 0x00000080#32 else z + 0x00000080#32 := by
    intro z
    by_cases h7 : z[7] = true
    · simp only [h7, ↓reduceIte]
      have hdisj : (z ^^^ 0x00000080#32) &&& 0x00000080#32 = 0#32 := by
        ext i hi
        simp only [BitVec.getElem_and, BitVec.getElem_xor, BitVec.getElem_zero]
        rw [mask_80_bit ⟨i, hi⟩]
        by_cases hi7 : i = 7
        · subst hi7; simp [h7]
        · simp [hi7]
      have hor : (z ^^^ 0x00000080#32) ||| 0x00000080#32 = z := by
        ext i hi
        simp only [BitVec.getElem_or, BitVec.getElem_xor]
        rw [mask_80_bit ⟨i, hi⟩]
        by_cases hi7 : i = 7
        · subst hi7; simp [h7]
        · simp [hi7]
      have hadd : (z ^^^ 0x00000080#32) + 0x00000080#32 = z := by
        rw [BitVec.add_eq_or_of_and_eq_zero _ _ hdisj, hor]
      grind
    · simp only [h7, ↓reduceIte]
      have hdisj : z &&& 0x00000080#32 = 0#32 := by
        ext i hi
        simp only [BitVec.getElem_and, BitVec.getElem_zero]
        rw [mask_80_bit ⟨i, hi⟩]
        by_cases hi7 : i = 7
        · subst hi7; simp [h7]
        · simp [hi7]
      have hor : z ||| 0x00000080#32 = z ^^^ 0x00000080#32 := by
        ext i hi
        simp only [BitVec.getElem_or, BitVec.getElem_xor]
        rw [mask_80_bit ⟨i, hi⟩]
        by_cases hi7 : i = 7
        · subst hi7; simp [h7]
        · simp [hi7]
      rw [← hor, BitVec.add_eq_or_of_and_eq_zero _ _ hdisj]; simp
  have hcomm : (Y3 ^^^ 0x00000080#32) ^^^ 0xfffeffff#32 = (Y3 ^^^ 0xfffeffff#32) ^^^ 0x00000080#32 := by
    ext i hi; simp; cases Y3[i] <;> cases (0x00000080#32)[i] <;> cases (0xfffeffff#32)[i] <;> decide
  rw [hcomm, hx_add (Y3 ^^^ 0xfffeffff#32), hx_add Y3]
  have h7flip : (Y3 ^^^ 0xfffeffff#32)[7] = !(Y3[7]) := by
    simp only [BitVec.getElem_xor]
    have hm : (0xfffeffff#32)[7] = true := by decide
    rw [hm]; cases Y3[7] <;> decide
  have hbit7_iff : (((Y3 >>> 7) &&& 1#32) = 1#32) ↔ (Y3[7] = true) := by
    constructor
    · intro h
      have h0 := congrArg (fun z : BitVec 32 => z[0]) h
      simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight] at h0
      have h1 : (1#32)[0] = true := by decide
      simpa [h1] using h0
    · intro h
      ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight]
      rw [mask_1_bit ⟨i, hi⟩]
      cases i with
      | zero => simp [h]
      | succ k => simp
  rw [h7flip]
  by_cases h7 : Y3[7] = true
  · have hcond : ((Y3 >>> 7) &&& 1#32) = 1#32 := hbit7_iff.mpr h7
    simp only [h7, hcond, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    grind
  · have hcond : ¬(((Y3 >>> 7) &&& 1#32) = 1#32) := fun hh => h7 (hbit7_iff.mp hh)
    have h7f : Y3[7] = false := Bool.eq_false_iff.mpr h7
    simp only [h7f, hcond, ↓reduceIte, Bool.not_false, Bool.false_eq_true]
    grind

private theorem add_msb_eq_not_add_msb (x : BitVec 32) :
    ~~~x + 0x80000000#32 = ~~~(x + 0x80000000#32) := by
  rw [bitvec32_not_eq_sub, bitvec32_not_eq_sub]
  have h2 : 0x80000000#32 + 0x80000000#32 = 0#32 := by decide
  grind

/-- Setting `d1 = Y3 ^^^ 0x80` gives `d2 = 0x80000000`, satisfying `Fact P` (`Y7 = Y7'`,
    `Y15 = Y15'`) and decoupling `DY11 = DY3 ± 0x100` determined by `Y3[7]`. -/
theorem blake3_c3_closed_form_shift8 (Y3 W4 : BitVec 32)
    (hy16 : (Y3 >>> 16) &&& 1#32 = 0#32) :
    let delta := 0xfffffffe#32
    let a1    := 0xfffffffe#32
    let d1    := Y3 ^^^ 0x00000080#32
    let X11   := 0x00008000#32
    let c1    := X11 + d1
    let DY3   := (Y3 ^^^ 0xfffeffff#32) - Y3
    let dB    := DY3 + delta
    let b1    := (0xffffffff#32 - dB) >>> 1
    let X7    := rol32 b1 12 ^^^ c1
    let X15   := rol32 d1 16 ^^^ a1
    let X3    := a1 - X7 - W4
    let W13   := Y3 - a1 - b1
    let oA    := blake3G X3 X7 X11 X15 W4 W13
    let oB    := blake3G X3 X7 X11 X15 (W4 - delta) W13
    let shift := if ((Y3 >>> 7) &&& 1#32) = 1#32 then 0x00000100#32 else 0xffffff00#32
    oA.1 = Y3 ∧ oA.2.1 = oB.2.1 ∧ oA.2.2.2 = oB.2.2.2 ∧ (oB.2.2.1 - oA.2.2.1) = (oB.1 - oA.1) + shift := by
  intro delta a1 d1 X11 c1 DY3 dB b1 X7 X15 X3 W13 oA oB shift
  dsimp only [oA, oB, blake3G, delta, a1, X11, shift]
  have hd1_16 : (d1 >>> 16) &&& 1#32 = 0#32 := by
    have h0 : (0x00000080#32 >>> 16) &&& 1#32 = 0#32 := by decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hy := congrArg (fun z : BitVec 32 => z.getLsbD i) hy16
    have hm := congrArg (fun z : BitVec 32 => z.getLsbD i) h0
    simp only [d1, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor,
      BitVec.getLsbD_zero] at hy hm ⊢
    cases h1 : Y3.getLsbD (16 + i) <;> cases h2 : (0x00000080#32).getLsbD (16 + i) <;>
      cases h3 : (1#32).getLsbD i <;> simp only [h1, h2, h3] at hy hm ⊢ <;> simp_all
  have ha1A : X3 + X7 + W4 = 0xfffffffe#32 := by simp [X3]; grind
  have ha1B : X3 + X7 + (W4 - 0xfffffffe#32) = 0#32 := by simp [X3]; grind
  have hd1A : ror32 (X15 ^^^ 0xfffffffe#32) 16 = d1 := by
    simp only [X15]
    have hcancel : rol32 d1 16 ^^^ 0xfffffffe#32 ^^^ 0xfffffffe#32 = rol32 d1 16 := by
      ext i hi; simp
    rw [hcancel, ror32_rol32 _ 16 (by decide)]
  have hd1B : ror32 (X15 ^^^ 0#32) 16 = d1 ^^^ 0xfffeffff#32 := by
    rw [BitVec.xor_zero]; simp only [X15]
    rw [ror32_xor, ror32_rol32 _ 16 (by decide)]
    have hror : ror32 0xfffffffe#32 16 = 0xfffeffff#32 := by decide
    rw [hror]
  have hc1B : 0x00008000#32 + (d1 ^^^ 0xfffeffff#32) = ~~~c1 := by
    have h := blake3_c3_full_db1_not d1 0#32 hd1_16
    have hx : (0x00008000#32 ||| ((0#32 &&& 1#32) <<< 31)) = 0x00008000#32 := by decide
    simpa [hx, c1] using h
  have hb1A : ror32 (X7 ^^^ (0x00008000#32 + d1)) 12 = b1 := by
    change ror32 (X7 ^^^ c1) 12 = b1
    simp only [X7]
    have hcancel : rol32 b1 12 ^^^ c1 ^^^ c1 = rol32 b1 12 := by
      ext i hi; simp
    rw [hcancel, ror32_rol32 _ 12 (by decide)]
  have hb1B : ror32 (X7 ^^^ (0x00008000#32 + (d1 ^^^ 0xfffeffff#32))) 12 = ~~~b1 := by
    rw [hc1B]; simp only [X7]
    have hxor : rol32 b1 12 ^^^ c1 ^^^ ~~~c1 = ~~~(rol32 b1 12) := by
      ext i hi; simp
    rw [hxor, ror32_not, ror32_rol32 _ 12 (by decide)]
  have ha2A : 0xfffffffe#32 + b1 + W13 = Y3 := by simp [W13]; grind
  have ha2B : 0#32 + ~~~b1 + W13 = Y3 ^^^ 0xfffeffff#32 := by
    have hodd : dB[0] = true := dy3_add_delta_odd Y3
    have hnb : ~~~b1 - b1 = dB := not_sub_self_half dB hodd
    have : 0#32 + ~~~b1 + (Y3 - 0xfffffffe#32 - b1) = Y3 + (~~~b1 - b1) - 0xfffffffe#32 := by grind
    simp only [W13]
    rw [this, hnb]
    simp only [dB, DY3]
    grind
  rw [ha1A, ha1B, hd1A, hd1B, hb1A, hb1B, ha2A, ha2B]
  have hd2A : ror32 (d1 ^^^ Y3) 8 = 0x80000000#32 := by
    have hx : d1 ^^^ Y3 = 0x00000080#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [d1, BitVec.getLsbD_xor]
      cases Y3.getLsbD i <;> cases (0x00000080#32).getLsbD i <;> rfl
    rw [hx]; decide
  have hd2B : ror32 ((d1 ^^^ 0xfffeffff#32) ^^^ (Y3 ^^^ 0xfffeffff#32)) 8 = 0x80000000#32 := by
    have hx : (d1 ^^^ 0xfffeffff#32) ^^^ (Y3 ^^^ 0xfffeffff#32) = 0x00000080#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [d1, BitVec.getLsbD_xor]
      cases Y3.getLsbD i <;> cases (0x00000080#32).getLsbD i <;>
        cases (0xfffeffff#32).getLsbD i <;> rfl
    rw [hx]; decide
  rw [hd2A, hd2B]
  refine ⟨rfl, ?_, rfl, ?_⟩
  · rw [hc1B, add_msb_eq_not_add_msb, not_xor_not]
  · have hdiff : (0x00008000#32 + (d1 ^^^ 0xfffeffff#32) + 0x80000000#32) -
        (0x00008000#32 + d1 + 0x80000000#32) = (d1 ^^^ 0xfffeffff#32) - d1 := by grind
    rw [hdiff]
    exact xor80_diff_shift Y3

/-! ### Theorem B7: Exact Round-0 K2 Length Cancellation for `L = 2` (56 vs 58 B) -/

/-- Whenever `(IV[2] + IV[6] + w4)[1] = 0`, `w4' = w4 + 2` and `w5' = w5 - 2` cancel
    `block_len` `56` vs `58` identically in `blake3G` (`w5` 100% free). -/
theorem blake3_k2_len_cancel_56v58 (w4 w5 : BitVec 32)
    (hbit1 : ((0x3c6ef372#32 + 0x1f83d9ab#32 + w4) >>> 1) &&& 1#32 = 0#32) :
    blake3G 0x3c6ef372#32 0x1f83d9ab#32 0x3c6ef372#32 56#32 w4 w5 =
    blake3G 0x3c6ef372#32 0x1f83d9ab#32 0x3c6ef372#32 58#32 (w4 + 2#32) (w5 - 2#32) := by
  let a1 : BitVec 32 := 0x3c6ef372#32 + 0x1f83d9ab#32 + w4
  have ha1_bit1 : a1[1] = false := by
    have h0 := congrArg (fun z : BitVec 32 => z[0]) hbit1
    simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight, BitVec.getElem_zero] at h0
    have h1 : (1#32)[0] = true := by decide
    simpa [a1, h1] using h0
  have ha1_add2 : a1 + 2#32 = a1 ^^^ 2#32 := by
    have hdisj : a1 &&& 2#32 = 0#32 := by
      ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_zero]
      rw [mask_2_bit ⟨i, hi⟩]
      by_cases hi1 : i = 1
      · subst hi1; simp [ha1_bit1]
      · simp [hi1]
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ hdisj]
    ext i hi
    simp only [BitVec.getElem_or, BitVec.getElem_xor]
    rw [mask_2_bit ⟨i, hi⟩]
    by_cases hi1 : i = 1
    · subst hi1; simp [ha1_bit1]
    · simp [hi1]
  have h58 : 58#32 ^^^ (a1 + 2#32) = 56#32 ^^^ a1 := by
    rw [ha1_add2]
    have h562 : 58#32 = 56#32 ^^^ 2#32 := by decide
    rw [h562]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor]
    cases (56#32).getLsbD i <;> cases (2#32).getLsbD i <;> cases a1.getLsbD i <;> rfl
  have ha1' : 0x3c6ef372#32 + 0x1f83d9ab#32 + (w4 + 2#32) = a1 + 2#32 := by simp [a1]; grind
  dsimp only [blake3G]
  rw [ha1', h58]
  have ha2_eq : ∀ b1 : BitVec 32, (a1 + 2#32) + b1 + (w5 - 2#32) = a1 + b1 + w5 := by
    intro b1; grind
  simp only [ha2_eq]
  rfl

/-! ### Theorem B8: Auto(2) Carry-Difference Saturation Transition Theorem -/

/-- When `sig[i] = 1` and `eps[i] = 0`, every valid bit-`i` carry pair `(c0, c1)` passing
    step `i` reaches BOTH carry-difference parities (`c0' ^^^ c1' ∈ {0, 1}`) at bit `i+1`. -/
theorem blake3_auto2_carry_saturation (om_i omp_i c0 c1 : BitVec 1)
    (hstep : (om_i ^^^ omp_i ^^^ 1#1 ^^^ c0 ^^^ c1) = 0#1) :
    let s0_0 : BitVec 2 := BitVec.zeroExtend 2 om_i + 0#2 + BitVec.zeroExtend 2 c0
    let s1_0 : BitVec 2 := BitVec.zeroExtend 2 omp_i + 1#2 + BitVec.zeroExtend 2 c1
    let s0_1 : BitVec 2 := BitVec.zeroExtend 2 om_i + 1#2 + BitVec.zeroExtend 2 c0
    let s1_1 : BitVec 2 := BitVec.zeroExtend 2 omp_i + 0#2 + BitVec.zeroExtend 2 c1
    let cd0 := (s0_0 >>> 1) ^^^ (s1_0 >>> 1)
    let cd1 := (s0_1 >>> 1) ^^^ (s1_1 >>> 1)
    (cd0 ^^^ cd1) = 1#2 := by
  revert om_i omp_i c0 c1 hstep
  decide

/-! ### Theorem B9: `7 + 8 + 16 = 31 ≡ -1 (mod 32)` Rotation Identity -/

theorem blake3_7_8_16_31_rot_identity (x : BitVec 32) :
    ror32 (ror32 (ror32 x 7) 8) 16 = rol32 x 1 := by
  ext i hi
  simp only [ror32, rol32, BitVec.getElem_rotateRight, BitVec.getElem_rotateLeft]
  split <;> split <;> split <;> split <;> (try omega) <;> congr 1 <;> omega

/-! ### Concrete Non-Vacuity Witnesses (Kernel `decide`) -/

theorem nonvacuity_closed_form_c3 :
    ∃ Y3 W4 : BitVec 32,
      ((Y3 >>> 16) &&& 1#32 = 0#32) ∧
      (((0x3c6ef372#32 + 0x1f83d9ab#32 + W4) >>> 1) &&& 1#32 = 0#32) := by
  refine ⟨0x12345678#32, 0xa40d32e3#32, ?_⟩
  decide

theorem nonvacuity_auto2_step :
    ∃ om_i omp_i c0 c1 : BitVec 1, (om_i ^^^ omp_i ^^^ 1#1 ^^^ c0 ^^^ c1) = 0#1 := by
  refine ⟨1#1, 0#1, 0#1, 0#1, ?_⟩
  decide

end Blake3ArxC3Algebra

#print axioms Blake3ArxC3Algebra.bitvec_mod_diff_zero_carry_exact
#print axioms Blake3ArxC3Algebra.bitvec_v2_sub_eq_xor
#print axioms Blake3ArxC3Algebra.ror7_xor_cancel
#print axioms Blake3ArxC3Algebra.blake3_c3_v2_coupling_exact
#print axioms Blake3ArxC3Algebra.blake3_c3_2adic_dichotomy
#print axioms Blake3ArxC3Algebra.blake3_c3_full_db1_exact
#print axioms Blake3ArxC3Algebra.blake3_c3_closed_form_dy11_eq_dy3
#print axioms Blake3ArxC3Algebra.blake3_c3_closed_form_shift8
#print axioms Blake3ArxC3Algebra.blake3_k2_len_cancel_56v58
#print axioms Blake3ArxC3Algebra.blake3_auto2_carry_saturation
#print axioms Blake3ArxC3Algebra.blake3_7_8_16_31_rot_identity
#print axioms Blake3ArxC3Algebra.nonvacuity_closed_form_c3
#print axioms Blake3ArxC3Algebra.nonvacuity_auto2_step
