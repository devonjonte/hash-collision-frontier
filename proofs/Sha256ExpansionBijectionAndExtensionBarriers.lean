/-
  Pure-kernel Lean 4 formalizations (zero `sorry`, zero `bv_decide`, zero `native_decide`,
  zero `Classical.choice` — standard `[propext, Quot.sound]` only):

  Part 1 — SHA-256 `σ_0` Exact GF(2) Inverse & Exact 5-Word / 7-Word Expansion Bijections:
    - `sha256_s0_right_inv` & `sha256_s0_left_inv`: exact `GF(2)` inverse of FIPS 180-4 `σ_0`.
    - `sha256_w2_6_to_w17_21_bijective`: for any fixed `(W_0, W_1, W_7..W_16)`, the map
      `(W_2..W_6) ↦ (W_17..W_21)` is an exact bijection on `(BitVec 32)^5`.
    - `sha256_w0_6_to_w16_22_bijective`: for any fixed `(W_7..W_15)`, the map
      `(W_0..W_6) ↦ (W_16..W_22)` is an exact bijection on `(BitVec 32)^7`.

  Part 2 — All-Width SHA-2 (`SHA-256` / `SHA-512`) Davies–Meyer & Step-(R+1) Extension Barriers:
    - `davies_meyer_eq_iff_state_eq`: identical Davies–Meyer outputs with equal IV hold
      iff all 8 internal state words match (for ALL bit widths `w`).
    - `sha2_step_eq_iff_w_eq`: from equal 8-word state at step R, step R+1 preserves state
      equality iff `W_R = W'_R` (for ALL bit widths `w` and all rotations).

  Part 3 — Poseidon Permutation Bijectivity & Concrete Pallas-Orchard Invertibility:
    - `poseidon_round_injective`, `poseidon_permute_list_injective`,
      `poseidon_no_full_state_collision`, `poseidon_truncated_collision_implies_tail_diff`.
    - `pallas_exp5_invertible` (`5 * inv5 ≡ 1 mod (PallasP - 1)`),
      `pallas_mds_right_inverse` & `pallas_mds_left_inverse` (`M * M_inv = I mod PallasP`).
-/

namespace HashFrontier.ExpansionBijectionAndExtensionBarriers

/-! ## Part 1: SHA-256 `σ_0` Exact GF(2) Inverse & Message-Expansion Bijections -/

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 := BitVec.rotateRight x n
def s0 (x : BitVec 32) : BitVec 32 := rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)
def s1 (x : BitVec 32) : BitVec 32 := rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

def selBit (y : BitVec 32) (j : Nat) (col : BitVec 32) : BitVec 32 :=
  if y.getLsbD j then col else 0#32

def s0_inv (y : BitVec 32) : BitVec 32 :=
  selBit y  0 0x185744e9#32 ^^^ selBit y  1 0x30ae89d2#32 ^^^
  selBit y  2 0x615d13a4#32 ^^^ selBit y  3 0xdaed63a1#32 ^^^
  selBit y  4 0x9cd03a8e#32 ^^^ selBit y  5 0x08fdcc39#32 ^^^
  selBit y  6 0x11fb9872#32 ^^^ selBit y  7 0x23f730e4#32 ^^^
  selBit y  8 0x5fb92521#32 ^^^ selBit y  9 0xbf724a42#32 ^^^
  selBit y 10 0x57ee6948#32 ^^^ selBit y 11 0xafdcd290#32 ^^^
  selBit y 12 0x76b358ec#32 ^^^ selBit y 13 0xf531f531#32 ^^^
  selBit y 14 0xc36917ae#32 ^^^ selBit y 15 0xb78f9679#32 ^^^
  selBit y 16 0x4615d13e#32 ^^^ selBit y 17 0x947ce695#32 ^^^
  selBit y 18 0x19a4740f#32 ^^^ selBit y 19 0x2b1facf7#32 ^^^
  selBit y 20 0x4e681d07#32 ^^^ selBit y 21 0x84877ee7#32 ^^^
  selBit y 22 0x385344eb#32 ^^^ selBit y 23 0x70a689d6#32 ^^^
  selBit y 24 0xf91a5745#32 ^^^ selBit y 25 0xc36917af#32 ^^^
  selBit y 26 0xb78f967b#32 ^^^ selBit y 27 0x4615d13a#32 ^^^
  selBit y 28 0x8c2ba274#32 ^^^ selBit y 29 0x290afdcd#32 ^^^
  selBit y 30 0x4a42bf73#32 ^^^ selBit y 31 0x94857ee6#32

private theorem rotr32_xor (a b : BitVec 32) (n : Nat) :
    rotr32 (a ^^^ b) n = rotr32 a n ^^^ rotr32 b n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [rotr32, BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight]
  split <;> simp [Bool.and_xor_distrib_left]

private theorem shr32_xor (a b : BitVec 32) (n : Nat) :
    (a ^^^ b) >>> n = (a >>> n) ^^^ (b >>> n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]

private theorem s0_xor (a b : BitVec 32) : s0 (a ^^^ b) = s0 a ^^^ s0 b := by
  unfold s0
  rw [rotr32_xor, rotr32_xor, shr32_xor]
  ac_rfl

private theorem s0_zero : s0 0#32 = 0#32 := by decide

private theorem s0_selBit (y : BitVec 32) (j : Nat) (c : BitVec 32) :
    s0 (selBit y j c) = selBit y j (s0 c) := by
  unfold selBit; split <;> simp [s0_zero]

private theorem getLsbD_selBit_unit (y : BitVec 32) (j i : Nat) (hi : i < 32) :
    (selBit y j (1#32 <<< j)).getLsbD i = (decide (i = j) && y.getLsbD j) := by
  unfold selBit
  by_cases hy : y.getLsbD j
  · simp only [hy, ↓reduceIte, Bool.and_true, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hlt : i < j
      · have hne : ¬ (j ≤ i) := by omega
        simp [hij, hne]
      · have hpos : i - j ≠ 0 := by omega
        simp [hij, BitVec.getLsbD_one, hpos]
  · simp [hy]

private theorem selBit_basis_sum (y : BitVec 32) :
    selBit y  0 (1#32 <<<  0) ^^^ selBit y  1 (1#32 <<<  1) ^^^
    selBit y  2 (1#32 <<<  2) ^^^ selBit y  3 (1#32 <<<  3) ^^^
    selBit y  4 (1#32 <<<  4) ^^^ selBit y  5 (1#32 <<<  5) ^^^
    selBit y  6 (1#32 <<<  6) ^^^ selBit y  7 (1#32 <<<  7) ^^^
    selBit y  8 (1#32 <<<  8) ^^^ selBit y  9 (1#32 <<<  9) ^^^
    selBit y 10 (1#32 <<< 10) ^^^ selBit y 11 (1#32 <<< 11) ^^^
    selBit y 12 (1#32 <<< 12) ^^^ selBit y 13 (1#32 <<< 13) ^^^
    selBit y 14 (1#32 <<< 14) ^^^ selBit y 15 (1#32 <<< 15) ^^^
    selBit y 16 (1#32 <<< 16) ^^^ selBit y 17 (1#32 <<< 17) ^^^
    selBit y 18 (1#32 <<< 18) ^^^ selBit y 19 (1#32 <<< 19) ^^^
    selBit y 20 (1#32 <<< 20) ^^^ selBit y 21 (1#32 <<< 21) ^^^
    selBit y 22 (1#32 <<< 22) ^^^ selBit y 23 (1#32 <<< 23) ^^^
    selBit y 24 (1#32 <<< 24) ^^^ selBit y 25 (1#32 <<< 25) ^^^
    selBit y 26 (1#32 <<< 26) ^^^ selBit y 27 (1#32 <<< 27) ^^^
    selBit y 28 (1#32 <<< 28) ^^^ selBit y 29 (1#32 <<< 29) ^^^
    selBit y 30 (1#32 <<< 30) ^^^ selBit y 31 (1#32 <<< 31) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, getLsbD_selBit_unit y _ i hi]
  match i, hi with
  |  0, _ |  1, _ |  2, _ |  3, _ |  4, _ |  5, _ |  6, _ |  7, _
  |  8, _ |  9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => simp
  | _ + 32, h => omega

private theorem s0_col00 : s0 0x185744e9#32 = (1#32 <<<  0) := by decide
private theorem s0_col01 : s0 0x30ae89d2#32 = (1#32 <<<  1) := by decide
private theorem s0_col02 : s0 0x615d13a4#32 = (1#32 <<<  2) := by decide
private theorem s0_col03 : s0 0xdaed63a1#32 = (1#32 <<<  3) := by decide
private theorem s0_col04 : s0 0x9cd03a8e#32 = (1#32 <<<  4) := by decide
private theorem s0_col05 : s0 0x08fdcc39#32 = (1#32 <<<  5) := by decide
private theorem s0_col06 : s0 0x11fb9872#32 = (1#32 <<<  6) := by decide
private theorem s0_col07 : s0 0x23f730e4#32 = (1#32 <<<  7) := by decide
private theorem s0_col08 : s0 0x5fb92521#32 = (1#32 <<<  8) := by decide
private theorem s0_col09 : s0 0xbf724a42#32 = (1#32 <<<  9) := by decide
private theorem s0_col10 : s0 0x57ee6948#32 = (1#32 <<< 10) := by decide
private theorem s0_col11 : s0 0xafdcd290#32 = (1#32 <<< 11) := by decide
private theorem s0_col12 : s0 0x76b358ec#32 = (1#32 <<< 12) := by decide
private theorem s0_col13 : s0 0xf531f531#32 = (1#32 <<< 13) := by decide
private theorem s0_col14 : s0 0xc36917ae#32 = (1#32 <<< 14) := by decide
private theorem s0_col15 : s0 0xb78f9679#32 = (1#32 <<< 15) := by decide
private theorem s0_col16 : s0 0x4615d13e#32 = (1#32 <<< 16) := by decide
private theorem s0_col17 : s0 0x947ce695#32 = (1#32 <<< 17) := by decide
private theorem s0_col18 : s0 0x19a4740f#32 = (1#32 <<< 18) := by decide
private theorem s0_col19 : s0 0x2b1facf7#32 = (1#32 <<< 19) := by decide
private theorem s0_col20 : s0 0x4e681d07#32 = (1#32 <<< 20) := by decide
private theorem s0_col21 : s0 0x84877ee7#32 = (1#32 <<< 21) := by decide
private theorem s0_col22 : s0 0x385344eb#32 = (1#32 <<< 22) := by decide
private theorem s0_col23 : s0 0x70a689d6#32 = (1#32 <<< 23) := by decide
private theorem s0_col24 : s0 0xf91a5745#32 = (1#32 <<< 24) := by decide
private theorem s0_col25 : s0 0xc36917af#32 = (1#32 <<< 25) := by decide
private theorem s0_col26 : s0 0xb78f967b#32 = (1#32 <<< 26) := by decide
private theorem s0_col27 : s0 0x4615d13a#32 = (1#32 <<< 27) := by decide
private theorem s0_col28 : s0 0x8c2ba274#32 = (1#32 <<< 28) := by decide
private theorem s0_col29 : s0 0x290afdcd#32 = (1#32 <<< 29) := by decide
private theorem s0_col30 : s0 0x4a42bf73#32 = (1#32 <<< 30) := by decide
private theorem s0_col31 : s0 0x94857ee6#32 = (1#32 <<< 31) := by decide

theorem sha256_s0_right_inv (y : BitVec 32) : s0 (s0_inv y) = y := by
  unfold s0_inv
  simp only [s0_xor, s0_selBit,
    s0_col00, s0_col01, s0_col02, s0_col03, s0_col04, s0_col05, s0_col06, s0_col07,
    s0_col08, s0_col09, s0_col10, s0_col11, s0_col12, s0_col13, s0_col14, s0_col15,
    s0_col16, s0_col17, s0_col18, s0_col19, s0_col20, s0_col21, s0_col22, s0_col23,
    s0_col24, s0_col25, s0_col26, s0_col27, s0_col28, s0_col29, s0_col30, s0_col31]
  exact selBit_basis_sum y

private theorem s0_inv_xor (a b : BitVec 32) : s0_inv (a ^^^ b) = s0_inv a ^^^ s0_inv b := by
  unfold s0_inv selBit
  have hb : ∀ (j : Nat) (c : BitVec 32),
      (if (a ^^^ b).getLsbD j then c else 0#32) =
      (if a.getLsbD j then c else 0#32) ^^^ (if b.getLsbD j then c else 0#32) := by
    intro j c; rw [BitVec.getLsbD_xor]
    cases a.getLsbD j <;> cases b.getLsbD j <;> simp
  simp only [hb]
  ac_rfl

private theorem s0_inv_zero : s0_inv 0#32 = 0#32 := by decide

private theorem s0_inv_selBit (x : BitVec 32) (j : Nat) (c : BitVec 32) :
    s0_inv (selBit x j c) = selBit x j (s0_inv c) := by
  unfold selBit; split <;> simp [s0_inv_zero]

private theorem sinv_e00 : s0_inv (s0 (1#32 <<<  0)) = (1#32 <<<  0) := by decide
private theorem sinv_e01 : s0_inv (s0 (1#32 <<<  1)) = (1#32 <<<  1) := by decide
private theorem sinv_e02 : s0_inv (s0 (1#32 <<<  2)) = (1#32 <<<  2) := by decide
private theorem sinv_e03 : s0_inv (s0 (1#32 <<<  3)) = (1#32 <<<  3) := by decide
private theorem sinv_e04 : s0_inv (s0 (1#32 <<<  4)) = (1#32 <<<  4) := by decide
private theorem sinv_e05 : s0_inv (s0 (1#32 <<<  5)) = (1#32 <<<  5) := by decide
private theorem sinv_e06 : s0_inv (s0 (1#32 <<<  6)) = (1#32 <<<  6) := by decide
private theorem sinv_e07 : s0_inv (s0 (1#32 <<<  7)) = (1#32 <<<  7) := by decide
private theorem sinv_e08 : s0_inv (s0 (1#32 <<<  8)) = (1#32 <<<  8) := by decide
private theorem sinv_e09 : s0_inv (s0 (1#32 <<<  9)) = (1#32 <<<  9) := by decide
private theorem sinv_e10 : s0_inv (s0 (1#32 <<< 10)) = (1#32 <<< 10) := by decide
private theorem sinv_e11 : s0_inv (s0 (1#32 <<< 11)) = (1#32 <<< 11) := by decide
private theorem sinv_e12 : s0_inv (s0 (1#32 <<< 12)) = (1#32 <<< 12) := by decide
private theorem sinv_e13 : s0_inv (s0 (1#32 <<< 13)) = (1#32 <<< 13) := by decide
private theorem sinv_e14 : s0_inv (s0 (1#32 <<< 14)) = (1#32 <<< 14) := by decide
private theorem sinv_e15 : s0_inv (s0 (1#32 <<< 15)) = (1#32 <<< 15) := by decide
private theorem sinv_e16 : s0_inv (s0 (1#32 <<< 16)) = (1#32 <<< 16) := by decide
private theorem sinv_e17 : s0_inv (s0 (1#32 <<< 17)) = (1#32 <<< 17) := by decide
private theorem sinv_e18 : s0_inv (s0 (1#32 <<< 18)) = (1#32 <<< 18) := by decide
private theorem sinv_e19 : s0_inv (s0 (1#32 <<< 19)) = (1#32 <<< 19) := by decide
private theorem sinv_e20 : s0_inv (s0 (1#32 <<< 20)) = (1#32 <<< 20) := by decide
private theorem sinv_e21 : s0_inv (s0 (1#32 <<< 21)) = (1#32 <<< 21) := by decide
private theorem sinv_e22 : s0_inv (s0 (1#32 <<< 22)) = (1#32 <<< 22) := by decide
private theorem sinv_e23 : s0_inv (s0 (1#32 <<< 23)) = (1#32 <<< 23) := by decide
private theorem sinv_e24 : s0_inv (s0 (1#32 <<< 24)) = (1#32 <<< 24) := by decide
private theorem sinv_e25 : s0_inv (s0 (1#32 <<< 25)) = (1#32 <<< 25) := by decide
private theorem sinv_e26 : s0_inv (s0 (1#32 <<< 26)) = (1#32 <<< 26) := by decide
private theorem sinv_e27 : s0_inv (s0 (1#32 <<< 27)) = (1#32 <<< 27) := by decide
private theorem sinv_e28 : s0_inv (s0 (1#32 <<< 28)) = (1#32 <<< 28) := by decide
private theorem sinv_e29 : s0_inv (s0 (1#32 <<< 29)) = (1#32 <<< 29) := by decide
private theorem sinv_e30 : s0_inv (s0 (1#32 <<< 30)) = (1#32 <<< 30) := by decide
private theorem sinv_e31 : s0_inv (s0 (1#32 <<< 31)) = (1#32 <<< 31) := by decide

theorem sha256_s0_left_inv (x : BitVec 32) : s0_inv (s0 x) = x := by
  have hsum := selBit_basis_sum x
  have hstep : s0_inv (s0 x) = s0_inv (s0 (
      selBit x  0 (1#32 <<<  0) ^^^ selBit x  1 (1#32 <<<  1) ^^^
      selBit x  2 (1#32 <<<  2) ^^^ selBit x  3 (1#32 <<<  3) ^^^
      selBit x  4 (1#32 <<<  4) ^^^ selBit x  5 (1#32 <<<  5) ^^^
      selBit x  6 (1#32 <<<  6) ^^^ selBit x  7 (1#32 <<<  7) ^^^
      selBit x  8 (1#32 <<<  8) ^^^ selBit x  9 (1#32 <<<  9) ^^^
      selBit x 10 (1#32 <<< 10) ^^^ selBit x 11 (1#32 <<< 11) ^^^
      selBit x 12 (1#32 <<< 12) ^^^ selBit x 13 (1#32 <<< 13) ^^^
      selBit x 14 (1#32 <<< 14) ^^^ selBit x 15 (1#32 <<< 15) ^^^
      selBit x 16 (1#32 <<< 16) ^^^ selBit x 17 (1#32 <<< 17) ^^^
      selBit x 18 (1#32 <<< 18) ^^^ selBit x 19 (1#32 <<< 19) ^^^
      selBit x 20 (1#32 <<< 20) ^^^ selBit x 21 (1#32 <<< 21) ^^^
      selBit x 22 (1#32 <<< 22) ^^^ selBit x 23 (1#32 <<< 23) ^^^
      selBit x 24 (1#32 <<< 24) ^^^ selBit x 25 (1#32 <<< 25) ^^^
      selBit x 26 (1#32 <<< 26) ^^^ selBit x 27 (1#32 <<< 27) ^^^
      selBit x 28 (1#32 <<< 28) ^^^ selBit x 29 (1#32 <<< 29) ^^^
      selBit x 30 (1#32 <<< 30) ^^^ selBit x 31 (1#32 <<< 31))) := by
    rw [hsum]
  rw [hstep]
  simp only [s0_xor, s0_selBit, s0_inv_xor, s0_inv_selBit,
    sinv_e00, sinv_e01, sinv_e02, sinv_e03, sinv_e04, sinv_e05, sinv_e06, sinv_e07,
    sinv_e08, sinv_e09, sinv_e10, sinv_e11, sinv_e12, sinv_e13, sinv_e14, sinv_e15,
    sinv_e16, sinv_e17, sinv_e18, sinv_e19, sinv_e20, sinv_e21, sinv_e22, sinv_e23,
    sinv_e24, sinv_e25, sinv_e26, sinv_e27, sinv_e28, sinv_e29, sinv_e30, sinv_e31]
  exact hsum

private theorem bv_add_sub_cancel_all {w : Nat} (a b c : BitVec w) :
    (a + b + c) - a - c = b := by
  have h : ((a + b + c) - a - c) + (a + c) = b + (a + c) := by
    calc ((a + b + c) - a - c) + (a + c)
        = (((a + b + c) - a - c) + c) + a := by ac_rfl
      _ = ((a + b + c) - a) + a := by rw [BitVec.sub_add_cancel]
      _ = a + b + c := by rw [BitVec.sub_add_cancel]
      _ = b + (a + c) := by ac_rfl
  have h2 := congrArg (fun z => z - (a + c)) h
  simpa [BitVec.add_sub_cancel] using h2

private theorem bv_sub_add_all {w : Nat} (a x c : BitVec w) :
    a + (x - a - c) + c = x := by
  calc a + (x - a - c) + c
      = ((x - a - c) + c) + a := by ac_rfl
    _ = (x - a) + a := by rw [BitVec.sub_add_cancel]
    _ = x := by rw [BitVec.sub_add_cancel]

private theorem bv_add4_inv {w : Nat} (a b c d : BitVec w) :
    ((a + b + c + d) - b - c - d) = a := by
  have h : ((a + b + c + d) - b - c - d) + (b + c + d) = a + (b + c + d) := by
    calc ((a + b + c + d) - b - c - d) + (b + c + d)
        = ((((a + b + c + d) - b - c - d) + d) + c) + b := by ac_rfl
      _ = (((a + b + c + d) - b - c) + c) + b := by rw [BitVec.sub_add_cancel]
      _ = ((a + b + c + d) - b) + b := by rw [BitVec.sub_add_cancel]
      _ = a + b + c + d := by rw [BitVec.sub_add_cancel]
      _ = a + (b + c + d) := by ac_rfl
  have h2 := congrArg (fun z => z - (b + c + d)) h
  simpa [BitVec.add_sub_cancel] using h2

private theorem bv_sub4_fwd {w : Nat} (x b c d : BitVec w) :
    (x - b - c - d) + b + c + d = x := by
  calc (x - b - c - d) + b + c + d
      = (((x - b - c - d) + d) + c) + b := by ac_rfl
    _ = ((x - b - c) + c) + b := by rw [BitVec.sub_add_cancel]
    _ = (x - b) + b := by rw [BitVec.sub_add_cancel]
    _ = x := by rw [BitVec.sub_add_cancel]

abbrev Tuple5 := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
abbrev Tuple7 := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32

def fwd5 (w1 w10 w11 w12 w13 w14 w15 w16 : BitVec 32) (x : Tuple5) : Tuple5 :=
  let (w2, w3, w4, w5, w6) := x
  let w17 := s1 w15 + w10 + s0 w2 + w1
  let w18 := s1 w16 + w11 + s0 w3 + w2
  let w19 := s1 w17 + w12 + s0 w4 + w3
  let w20 := s1 w18 + w13 + s0 w5 + w4
  let w21 := s1 w19 + w14 + s0 w6 + w5
  (w17, w18, w19, w20, w21)

def inv5 (w1 w10 w11 w12 w13 w14 w15 w16 : BitVec 32) (y : Tuple5) : Tuple5 :=
  let (w17, w18, w19, w20, w21) := y
  let w2 := s0_inv (w17 - s1 w15 - w10 - w1)
  let w3 := s0_inv (w18 - s1 w16 - w11 - w2)
  let w4 := s0_inv (w19 - s1 w17 - w12 - w3)
  let w5 := s0_inv (w20 - s1 w18 - w13 - w4)
  let w6 := s0_inv (w21 - s1 w19 - w14 - w5)
  (w2, w3, w4, w5, w6)

theorem sha256_w2_6_inv5_left (w1 w10 w11 w12 w13 w14 w15 w16 : BitVec 32) (x : Tuple5) :
    inv5 w1 w10 w11 w12 w13 w14 w15 w16 (fwd5 w1 w10 w11 w12 w13 w14 w15 w16 x) = x := by
  rcases x with ⟨w2, w3, w4, w5, w6⟩
  dsimp only [fwd5, inv5]
  have h1 : s0 w2 = (s1 w15 + w10 + s0 w2 + w1) - s1 w15 - w10 - w1 := by
    have := bv_add4_inv (s0 w2) (s1 w15) w10 w1
    have hcomm : s0 w2 + s1 w15 + w10 + w1 = s1 w15 + w10 + s0 w2 + w1 := by ac_rfl
    rw [hcomm] at this; exact this.symm
  have hw2 : s0_inv ((s1 w15 + w10 + s0 w2 + w1) - s1 w15 - w10 - w1) = w2 := by
    rw [← h1, sha256_s0_left_inv]
  have hstep : ∀ (a b c d : BitVec 32), s0_inv ((a + b + s0 c + d) - a - b - d) = c := by
    intro a b c d
    have h := bv_add4_inv (s0 c) a b d
    have hc : s0 c + a + b + d = a + b + s0 c + d := by ac_rfl
    rw [hc] at h; rw [h, sha256_s0_left_inv]
  simp only [hstep]

theorem sha256_w2_6_inv5_right (w1 w10 w11 w12 w13 w14 w15 w16 : BitVec 32) (y : Tuple5) :
    fwd5 w1 w10 w11 w12 w13 w14 w15 w16 (inv5 w1 w10 w11 w12 w13 w14 w15 w16 y) = y := by
  rcases y with ⟨w17, w18, w19, w20, w21⟩
  dsimp only [fwd5, inv5]
  have hstep : ∀ (a b d t : BitVec 32), a + b + s0 (s0_inv (t - a - b - d)) + d = t := by
    intro a b d t
    rw [sha256_s0_right_inv]
    have h := bv_sub4_fwd t a b d
    calc a + b + (t - a - b - d) + d = (t - a - b - d) + a + b + d := by ac_rfl
      _ = t := h
  simp only [hstep]

theorem sha256_w2_6_to_w17_21_bijective (w1 w10 w11 w12 w13 w14 w15 w16 : BitVec 32) :
    IsBijective (fwd5 w1 w10 w11 w12 w13 w14 w15 w16) := by
  refine ⟨?_, ?_⟩
  · intro x1 x2 h
    have := congrArg (inv5 w1 w10 w11 w12 w13 w14 w15 w16) h
    simpa [sha256_w2_6_inv5_left] using this
  · intro y
    exact ⟨inv5 w1 w10 w11 w12 w13 w14 w15 w16 y, sha256_w2_6_inv5_right _ _ _ _ _ _ _ _ y⟩

def fwd7 (w7 _w8 w9 w10 w11 w12 w13 w14 w15 : BitVec 32) (x : Tuple7) : Tuple7 :=
  let (w0, w1, w2, w3, w4, w5, w6) := x
  let w16 := s1 w14 + w9  + s0 w1 + w0
  let w17 := s1 w15 + w10 + s0 w2 + w1
  let w18 := s1 w16 + w11 + s0 w3 + w2
  let w19 := s1 w17 + w12 + s0 w4 + w3
  let w20 := s1 w18 + w13 + s0 w5 + w4
  let w21 := s1 w19 + w14 + s0 w6 + w5
  let w22 := s1 w20 + w15 + s0 w7 + w6
  (w16, w17, w18, w19, w20, w21, w22)

def inv7 (w7 _w8 w9 w10 w11 w12 w13 w14 w15 : BitVec 32) (y : Tuple7) : Tuple7 :=
  let (w16, w17, w18, w19, w20, w21, w22) := y
  let w6 := w22 - s1 w20 - w15 - s0 w7
  let w5 := w21 - s1 w19 - w14 - s0 w6
  let w4 := w20 - s1 w18 - w13 - s0 w5
  let w3 := w19 - s1 w17 - w12 - s0 w4
  let w2 := w18 - s1 w16 - w11 - s0 w3
  let w1 := w17 - s1 w15 - w10 - s0 w2
  let w0 := w16 - s1 w14 - w9  - s0 w1
  (w0, w1, w2, w3, w4, w5, w6)

theorem sha256_w0_6_to_w16_22_bijective (w7 w8 w9 w10 w11 w12 w13 w14 w15 : BitVec 32) :
    IsBijective (fwd7 w7 w8 w9 w10 w11 w12 w13 w14 w15) := by
  have hstepL : ∀ (a b c d : BitVec 32), (a + b + c + d) - a - b - c = d := by
    intro a b c d
    have h := bv_add4_inv d a b c
    have hc : d + a + b + c = a + b + c + d := by ac_rfl
    rw [hc] at h; exact h
  have hstepR : ∀ (a b c t : BitVec 32), a + b + c + (t - a - b - c) = t := by
    intro a b c t
    have h := bv_sub4_fwd t a b c
    calc a + b + c + (t - a - b - c) = (t - a - b - c) + a + b + c := by ac_rfl
      _ = t := h
  refine ⟨?_, ?_⟩
  · intro x1 x2 h
    have hinv := congrArg (inv7 w7 w8 w9 w10 w11 w12 w13 w14 w15) h
    rcases x1 with ⟨a0, a1, a2, a3, a4, a5, a6⟩
    rcases x2 with ⟨b0, b1, b2, b3, b4, b5, b6⟩
    dsimp only [fwd7, inv7] at hinv
    simp only [hstepL] at hinv
    exact hinv
  · intro y
    refine ⟨inv7 w7 w8 w9 w10 w11 w12 w13 w14 w15 y, ?_⟩
    rcases y with ⟨y16, y17, y18, y19, y20, y21, y22⟩
    dsimp only [fwd7, inv7]
    simp only [hstepR]

/-! ## Part 2: All-Width SHA-2 (`SHA-256` / `SHA-512`) Davies–Meyer & Step-(R+1) Barriers -/

structure Sha2State (w : Nat) where
  a : BitVec w
  b : BitVec w
  c : BitVec w
  d : BitVec w
  e : BitVec w
  f : BitVec w
  g : BitVec w
  h : BitVec w
  deriving DecidableEq

def daviesMeyer {w : Nat} (iv st : Sha2State w) : Sha2State w :=
  ⟨iv.a + st.a, iv.b + st.b, iv.c + st.c, iv.d + st.d,
   iv.e + st.e, iv.f + st.f, iv.g + st.g, iv.h + st.h⟩

private theorem add_left_inj_w {w : Nat} (k u v : BitVec w) (h : k + u = k + v) : u = v := by
  have h1 := congrArg (fun z => z - k) h
  simpa [BitVec.add_comm] using h1

theorem davies_meyer_eq_iff_state_eq {w : Nat} (iv s1 s2 : Sha2State w) :
    daviesMeyer iv s1 = daviesMeyer iv s2 ↔ s1 = s2 := by
  constructor
  · intro h
    cases s1; cases s2; cases iv
    simp only [daviesMeyer, Sha2State.mk.injEq] at h
    rcases h with ⟨ha, hb, hc, hd, he, hf, hg, hh⟩
    simp only [Sha2State.mk.injEq]
    exact ⟨add_left_inj_w _ _ _ ha, add_left_inj_w _ _ _ hb, add_left_inj_w _ _ _ hc,
           add_left_inj_w _ _ _ hd, add_left_inj_w _ _ _ he, add_left_inj_w _ _ _ hf,
           add_left_inj_w _ _ _ hg, add_left_inj_w _ _ _ hh⟩
  · intro h; rw [h]

def sha2Step {w : Nat} (sig0 sig1 : BitVec w → BitVec w) (st : Sha2State w) (k wk : BitVec w) : Sha2State w :=
  let ch  := (st.e &&& st.f) ^^^ ((~~~st.e) &&& st.g)
  let maj := (st.a &&& st.b) ^^^ (st.a &&& st.c) ^^^ (st.b &&& st.c)
  let t1  := st.h + sig1 st.e + ch + k + wk
  let t2  := sig0 st.a + maj
  ⟨t1 + t2, st.a, st.b, st.c, st.d + t1, st.e, st.f, st.g⟩

theorem sha2_step_eq_iff_w_eq {w : Nat} (sig0 sig1 : BitVec w → BitVec w)
    (st : Sha2State w) (k w1 w2 : BitVec w) :
    sha2Step sig0 sig1 st k w1 = sha2Step sig0 sig1 st k w2 ↔ w1 = w2 := by
  constructor
  · intro h
    have he := congrArg Sha2State.e h
    dsimp only [sha2Step] at he
    have ht1 := add_left_inj_w st.d _ _ he
    exact add_left_inj_w _ w1 w2 ht1
  · intro h; rw [h]

/-! ## Part 3: Poseidon Permutation Bijectivity & Concrete Pallas Invertibility -/

theorem poseidon_round_injective {F : Type}
    (addC sbox mds : F × F × F → F × F × F)
    (hAdd : Function.Injective addC) (hSbox : Function.Injective sbox) (hMds : Function.Injective mds) :
    Function.Injective (fun st => mds (sbox (addC st))) :=
  hMds.comp (hSbox.comp hAdd)

theorem poseidon_permute_list_injective {F : Type}
    (rounds : List (F × F × F → F × F × F))
    (hAll : ∀ r ∈ rounds, Function.Injective r) :
    Function.Injective (rounds.foldl (fun f g => fun x => g (f x)) id) := by
  suffices ∀ (acc : F × F × F → F × F × F), Function.Injective acc →
      Function.Injective (rounds.foldl (fun f g => fun x => g (f x)) acc) from
    this id Function.injective_id
  induction rounds with
  | nil => intro acc hAcc; exact hAcc
  | cons r rs ih =>
    intro acc hAcc
    have hr := hAll r List.mem_cons_self
    have hrs := fun g hg => hAll g (List.mem_cons_of_mem r hg)
    exact ih hrs (fun x => r (acc x)) (hr.comp hAcc)

theorem poseidon_no_full_state_collision {F : Type}
    (perm : F × F × F → F × F × F) (hInj : Function.Injective perm)
    {x y : F × F × F} (hNe : x ≠ y) : perm x ≠ perm y :=
  fun hEq => hNe (hInj hEq)

theorem poseidon_truncated_collision_implies_tail_diff {F : Type}
    (perm : F × F × F → F × F × F) (hInj : Function.Injective perm)
    {x y : F × F × F} (hNe : x ≠ y) (hDigest : (perm x).1 = (perm y).1) :
    (perm x).2 ≠ (perm y).2 := by
  intro hTail; apply hNe; apply hInj
  cases hx : perm x with
  | mk a1 t1 =>
    cases hy : perm y with
    | mk a2 t2 =>
      rw [hx, hy] at hDigest hTail; dsimp at hDigest hTail; subst hDigest hTail; rfl

def PallasP : Nat :=
  0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
def inv5_mod_Pm1 : Nat :=
  0x333333333333333333333333333333334e9ee0c9a10a60e2e0f0f3f0cccccccd

theorem pallas_exp5_invertible : (5 * inv5_mod_Pm1) % (PallasP - 1) = 1 := by decide

structure Mat3 where
  m00 : Nat
  m01 : Nat
  m02 : Nat
  m10 : Nat
  m11 : Nat
  m12 : Nat
  m20 : Nat
  m21 : Nat
  m22 : Nat
  deriving DecidableEq

def mdsM : Mat3 :=
  { m00 := 0x0ab5e5b874a68de7b3d59fbdc8c9ead497d7a0ab23850b56323f2486d7e11b63
    m01 := 0x31916628e58a5abb293f0f0d886c7954240d4a7cbf7357368eca5596e996ab5e
    m02 := 0x07c045d5f5e9e5a6d803952bbb364fdfa0a3b71a5fb1573519d1cf25d8e8345d
    m10 := 0x233162630ebf9ed7f8e24f66822c2d9f3a0a464048bd770ad049cdc8d085167c
    m11 := 0x25cae2599892a8b0b36664548d60957d78f8365c85bbab07402270113e047a2e
    m12 := 0x22f5b5e1e6081c9774938717989a19579aad3d8262efd83ff84d806f685f747a
    m20 := 0x2e29dd59c64b1037f333aa91c383346421680eabc56bc15dfee7a9944f84dbe4
    m21 := 0x1d1aab4ec1cd678892d15e7dceef1665cbeaf48b3a0624c3c771effa43263664
    m22 := 0x3bf763086a18936451e0cbead65516b975872c39b59a31f615639415f6e85ef1 }

def mdsMinv : Mat3 :=
  { m00 := 0x2cc057f3fa14687acc59ffd00de864434543705f35e98ab5c6de463cd1404e6b
    m01 := 0x32e7c439f2f967e55fd72b55df208385fadbf8ae7ae24796171840417cab7576
    m02 := 0x2eae5df8c3115969f461778abf6c91fa1403db6f50302040942645bd7d4464e0
    m10 := 0x07bf368481067199db18b4aefe68d26d13f074fde9a18b29a1ca1516a4a1a6a0
    m11 := 0x2aec6906c63f3cf1018a918b9dac5dadbb1d65040c85c1bfe82425bc1b23a059
    m12 := 0x0952e0243aec2af01215944a64a246b276b2a7139db71b36e0541adf238e0781
    m20 := 0x2fcbba6f9159a219723a63a0c09dab26aef9112e952fdbb52a418d8d73a7c908
    m21 := 0x1ec7372574f3851bb4ddd4b4d6452256c5e4960d7424cd3776efab42d4fba90b
    m22 := 0x0d0c2efd6472f12a3c26fa4b7d25b1e487a7435d30f8be81adc8933c6f3c72ee }

def matMulMod (A B : Mat3) : Mat3 :=
  { m00 := (A.m00 * B.m00 + A.m01 * B.m10 + A.m02 * B.m20) % PallasP
    m01 := (A.m00 * B.m01 + A.m01 * B.m11 + A.m02 * B.m21) % PallasP
    m02 := (A.m00 * B.m02 + A.m01 * B.m12 + A.m02 * B.m22) % PallasP
    m10 := (A.m10 * B.m00 + A.m11 * B.m10 + A.m12 * B.m20) % PallasP
    m11 := (A.m10 * B.m01 + A.m11 * B.m11 + A.m12 * B.m21) % PallasP
    m12 := (A.m10 * B.m02 + A.m11 * B.m12 + A.m12 * B.m22) % PallasP
    m20 := (A.m20 * B.m00 + A.m21 * B.m10 + A.m22 * B.m20) % PallasP
    m21 := (A.m20 * B.m01 + A.m21 * B.m11 + A.m22 * B.m21) % PallasP
    m22 := (A.m20 * B.m02 + A.m21 * B.m12 + A.m22 * B.m22) % PallasP }

def eye3 : Mat3 :=
  { m00 := 1, m01 := 0, m02 := 0
    m10 := 0, m11 := 1, m12 := 0
    m20 := 0, m21 := 0, m22 := 1 }

theorem pallas_mds_right_inverse : matMulMod mdsM mdsMinv = eye3 := by decide
theorem pallas_mds_left_inverse  : matMulMod mdsMinv mdsM = eye3 := by decide

#print axioms sha256_s0_right_inv
#print axioms sha256_s0_left_inv
#print axioms sha256_w2_6_to_w17_21_bijective
#print axioms sha256_w0_6_to_w16_22_bijective
#print axioms davies_meyer_eq_iff_state_eq
#print axioms sha2_step_eq_iff_w_eq
#print axioms poseidon_round_injective
#print axioms poseidon_permute_list_injective
#print axioms poseidon_no_full_state_collision
#print axioms poseidon_truncated_collision_implies_tail_diff
#print axioms pallas_exp5_invertible
#print axioms pallas_mds_right_inverse
#print axioms pallas_mds_left_inverse

end HashFrontier.ExpansionBijectionAndExtensionBarriers
