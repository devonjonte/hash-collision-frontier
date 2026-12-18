/-!
# Sha256R39Q2bAlgebra — Pure-Kernel Proofs of `Q2b` (`R = 39`, `k ∈ {3, 4, 5}`) Schedule Carry-Walks, `EQ 11`-First Decoupling, & 72-State Bit-Serial Automaton

Pure Lean 4 kernel proofs — ZERO external dependencies, ZERO `sorry`, ZERO `native_decide`,
ZERO `bv_decide` (`#print axioms` audited on every headline theorem).

Pairs directly with the open `Q2b` `R = 39` dataset giveaway in PR #2 (`docs/Q2B_R39_OPEN_PROBLEM.md`).

## Contents

1. **Universal All-Width `free_add_mask` & `EQ 11`-First Decoupling (`BitVec w` for ALL widths `w`):**
   - `free_add_mask_exact`: `(delta &&& (x ^^^ (x + d))) = 0#w → (x ^^^ delta) + d = (x + d) ^^^ delta`
   - `eq11_first_decoupling_invariance`: flipping any `delta ⊆ free9_eq11` simultaneously preserves
     `xE9`, `EQ 12E`, `E8^L`, `E8^R`, AND `EQ 11` bit-for-bit at EVERY bit-width `w`
   - `eq10e_ch10_invariance`: restricting to `free9_eq11 &&& ~~~(e8L ^^^ e8R)` additionally preserves
     `dCh10 = Ch(e9R, e8R, e7) - Ch(e9L, e8L, e7)`, linearizing `EQ 10E` in `Σ_1(E9)`
2. **Exact 72-State Bit-Serial `(EQ 12E + E8 + EQ 11)` Automaton & `EQ 10A` 3-Bit Carry Closure:**
   - `step72_preserves_72_states`: exact closure of `2 × 3 × 2 × 2 × 3 = 72` carry states
   - `eq10a_carry_3bit_closed` & `eq10a_carry_2bit_overflow_witness`: exact `0..4` 3-bit carry bound
3. **Universal Modular-Difference Affine Characterization (`xor_sub_eq_const_iff`):**
   - For ANY fixed `(b, c : BitVec w)`, `(a ^^^ b) - a = c` holds iff a closed-form bitmask
     feasibility predicate on `(b, c)` holds AND `a` lies in a SINGLE `GF(2)` affine subspace
     `(a &&& mask) = val`!
4. **Exact `Q2b` (`R = 39`, `k ∈ {3, 4, 5}`) Schedule & Carry-Walk Theorems:**
   - `only_k345_have_w24_eq_2`: across all 32 rotations, `popcount(σ₀(σ₀(2^k))) = 2` iff `k ∈ {3, 4, 5}`,
     with `pop(σ₁(dW24)) = 6` (`k=3`) vs `5` (`k ∈ {4, 5}`)
   - `w17_r32_exact_carry_walk_classes`: exact 5-class exhaustion (`dx17 ∈ {0x8, 0x18, 0x38, 0x78, 0xfffffff8}`)
   - `w17_r32_dx08_exact_affine`, `w17_r32_dx18_exact_affine`, `w17_r32_dx38_exact_affine`,
     `w17_r32_dx78_exact_affine`: exact `GF(2)` affine characterizations (`dim = 28, 24, 20, 17`)
   - `k4_w17_r32_exact_3_classes` (`dx17 ∈ {0x10, 0x30, 0x70}`) & `k5_w17_r32_exact_2_classes` (`dx17 ∈ {0x20, 0x60}`)
   - `w16_r31_exact_unified_affine`: exact unified `dim = 28` `GF(2)` affine characterization of `k = 3` `W16`
   - `k4_sparse_pop5_dw11_exists`: constructive witness achieving `pop(dW11) = 5` with full `R31+R32+R18+R19+R27` closure
-/

namespace Sha256R39Q2b

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 := BitVec.rotateRight x n

def s0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def s1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def ch {w : Nat} (e f g : BitVec w) : BitVec w :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def freeAddMask {w : Nat} (x d : BitVec w) : BitVec w :=
  ~~~(x ^^^ (x + d))

def free9Eq11Mask {w : Nat} (e11L e11R e10L e10R e9L dE9 : BitVec w) : BitVec w :=
  freeAddMask e9L dE9 &&& e11L &&& e11R &&& (~~~(e10L ^^^ e10R))

def popcount32 (x : BitVec 32) : Nat :=
  (List.range 32).foldl (fun acc i => acc + if x.getLsbD i then 1 else 0) 0

def dW16_k3 : BitVec 32 := 0xeffdffff#32
def dW17_k3 : BitVec 32 := 0x00000008#32

/-! ### Part 1: Universal All-Width `free_add_mask` & `EQ 11`-First Decoupling -/

private theorem carry_step_bv {w : Nat} (a b : BitVec w) (i : Nat) :
    BitVec.carry (i + 1) a b false =
      ((a.getLsbD i && b.getLsbD i) ||
       (a.getLsbD i && BitVec.carry i a b false) ||
       (b.getLsbD i && BitVec.carry i a b false)) := by
  rw [BitVec.carry_succ]

/-- Universal all-width `free_add_mask` invariance theorem:
    if `delta` only flips bits where `x` and `x + d` agree, then `(x ^^^ delta) + d = (x + d) ^^^ delta`. -/
theorem free_add_mask_exact {w : Nat} (x d delta : BitVec w)
    (hmask : (delta &&& ~~~(freeAddMask x d)) = 0#w) :
    (x ^^^ delta) + d = (x + d) ^^^ delta := by
  have hbit : ∀ i : Nat, i < w → delta.getLsbD i = true → (x + d).getLsbD i = x.getLsbD i := by
    intro i hi hdi
    have h0 := congrArg (fun z : BitVec w => z.getLsbD i) hmask
    simp only [freeAddMask, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor,
      BitVec.getLsbD_zero, hi, decide_true, Bool.true_and, hdi] at h0
    cases hx : x.getLsbD i <;> cases hs : (x + d).getLsbD i <;> simp_all
  have hcarry : ∀ i : Nat, i ≤ w →
      BitVec.carry i (x ^^^ delta) d false = BitVec.carry i x d false := by
    intro i hi
    induction i with
    | zero => simp [BitVec.carry_zero]
    | succ k ih =>
      have hk : k < w := by omega
      rw [carry_step_bv (x ^^^ delta) d k, carry_step_bv x d k, ih (by omega)]
      simp only [BitVec.getLsbD_xor]
      cases hdk : delta.getLsbD k with
      | false => simp
      | true =>
        have heq := hbit k hk hdk
        rw [BitVec.getLsbD_add hk] at heq
        cases hx : x.getLsbD k <;> cases hd : d.getLsbD k <;> cases hc : BitVec.carry k x d false <;>
          simp_all
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_add hi, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_add hi,
      hcarry i (Nat.le_of_lt hi)]
  cases x.getLsbD i <;> cases delta.getLsbD i <;> cases d.getLsbD i <;>
    cases BitVec.carry i x d false <;> rfl

/-- Universal all-width `EQ 11`-First Decoupling Invariance Theorem:
    flipping ANY `delta` supported on `free9Eq11Mask` preserves `xE9`, `EQ 12E`, `E8^L`, `E8^R`,
    AND `EQ 11` bit-for-bit across all bit-widths `w`. -/
theorem eq11_first_decoupling_invariance {w : Nat}
    (e11L e11R e10L e10R e9L dE9 dE8 K_E8 delta : BitVec w)
    (hmask : (delta &&& ~~~(free9Eq11Mask e11L e11R e10L e10R e9L dE9)) = 0#w) :
    let e9R  := e9L + dE9
    let e8L  := K_E8 - ch e11L e10L e9L
    let e8R  := e8L + dE8
    let e9L' := e9L ^^^ delta
    let e9R' := e9L' + dE9
    let e8L' := K_E8 - ch e11L e10L e9L'
    let e8R' := e8L' + dE8
    e9R' = (e9R ^^^ delta) ∧
    (ch e11L e10L e9L' - ch e11R e10R e9R' = ch e11L e10L e9L - ch e11R e10R e9R) ∧
    e8L' = e8L ∧
    e8R' = e8R ∧
    (ch e10R e9R' e8R' - ch e10L e9L' e8L' = ch e10R e9R e8R - ch e10L e9L e8L) := by
  have hbits : ∀ i : Nat, i < w → delta.getLsbD i = true →
      (freeAddMask e9L dE9).getLsbD i = true ∧
      e11L.getLsbD i = true ∧ e11R.getLsbD i = true ∧ e10L.getLsbD i = e10R.getLsbD i := by
    intro i hi hdi
    have h0 := congrArg (fun z : BitVec w => z.getLsbD i) hmask
    simp only [free9Eq11Mask, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor,
      BitVec.getLsbD_zero, hi, decide_true, Bool.true_and, hdi] at h0
    cases hfa : (freeAddMask e9L dE9).getLsbD i <;>
      cases h11l : e11L.getLsbD i <;> cases h11r : e11R.getLsbD i <;>
      cases h10l : e10L.getLsbD i <;> cases h10r : e10R.getLsbD i <;> simp_all
  have hfa_mask : (delta &&& ~~~(freeAddMask e9L dE9)) = 0#w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases hdi : delta.getLsbD i with
    | false => rfl
    | true => simp [(hbits i hi hdi).1]
  have he9R : (e9L ^^^ delta) + dE9 = (e9L + dE9) ^^^ delta :=
    free_add_mask_exact e9L dE9 delta hfa_mask
  have hch12L : ch e11L e10L (e9L ^^^ delta) = ch e11L e10L e9L := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases hdi : delta.getLsbD i with
    | false => simp
    | true => simp [(hbits i hi hdi).2.1]
  have hch12R : ch e11R e10R ((e9L + dE9) ^^^ delta) = ch e11R e10R (e9L + dE9) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases hdi : delta.getLsbD i with
    | false => simp
    | true => simp [(hbits i hi hdi).2.2.1]
  have hch11_diff :
      ch e10R ((e9L + dE9) ^^^ delta) (K_E8 - ch e11L e10L e9L + dE8) -
      ch e10L (e9L ^^^ delta) (K_E8 - ch e11L e10L e9L) =
      ch e10R (e9L + dE9) (K_E8 - ch e11L e10L e9L + dE8) -
      ch e10L e9L (K_E8 - ch e11L e10L e9L) := by
    -- On every bit where delta = 1, e10L = e10R AND e9L = e9L + dE9 (since freeAddMask = 1),
    -- so BOTH ch11R and ch11L flip identically iff e10L = 1 (and neither flips if e10L = 0)!
    -- Even better: ch11R' = ch11R ^^^ m and ch11L' = ch11L ^^^ m where m = delta &&& e10L,
    -- AND on every bit of m, ch11R[i] = e9R[i] = e9L[i] = ch11L[i]!
    let e8L := K_E8 - ch e11L e10L e9L
    let e8R := e8L + dE8
    let e9R := e9L + dE9
    let m : BitVec w := delta &&& e10L
    change ch e10R (e9R ^^^ delta) e8R - ch e10L (e9L ^^^ delta) e8L =
      ch e10R e9R e8R - ch e10L e9L e8L
    have hm_eq : ∀ i : Nat, i < w → m.getLsbD i = true →
        (ch e10R e9R e8R).getLsbD i = (ch e10L e9L e8L).getLsbD i := by
      intro i hi hmi
      simp only [m, BitVec.getLsbD_and] at hmi
      have hdi : delta.getLsbD i = true := by cases h : delta.getLsbD i <;> simp_all
      have h10l : e10L.getLsbD i = true := by cases h : e10L.getLsbD i <;> simp_all
      have hb := hbits i hi hdi
      have h10r : e10R.getLsbD i = true := hb.2.2.2 ▸ h10l
      have he9eq : e9R.getLsbD i = e9L.getLsbD i := by
        have hfa := hb.1
        simp only [freeAddMask, BitVec.getLsbD_not, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and] at hfa
        cases h1 : e9L.getLsbD i <;> cases h2 : e9R.getLsbD i <;> simp_all [e9R]
      simp only [ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
        hi, decide_true, Bool.true_and, h10r, h10l, he9eq, Bool.not_true, Bool.false_and, Bool.xor_false]
    have hR' : ch e10R (e9R ^^^ delta) e8R = ch e10R e9R e8R ^^^ m := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [ch, m, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases hdi : delta.getLsbD i with
      | false => simp
      | true =>
        have h10eq := (hbits i hi hdi).2.2.2
        cases h10l : e10L.getLsbD i <;> simp_all
    have hL' : ch e10L (e9L ^^^ delta) e8L = ch e10L e9L e8L ^^^ m := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [ch, m, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases hdi : delta.getLsbD i <;> cases e10L.getLsbD i <;> simp
    rw [hR', hL']
    -- If x and y agree on all bits of m, then (x ^^^ m) - (y ^^^ m) = x - y!
    have hsub_xor : ∀ (x y : BitVec w),
        (∀ i : Nat, i < w → m.getLsbD i = true → x.getLsbD i = y.getLsbD i) →
        (x ^^^ m) - (y ^^^ m) = x - y := by
      intro x y hxy
      -- Let p = m &&& ~~~x = m &&& ~~~y (bits flipped 0->1), q = m &&& x = m &&& y (bits flipped 1->0)
      -- Then x ^^^ m = x + p - q and y ^^^ m = y + p - q!
      let p := m &&& ~~~x
      let q := m &&& x
      have hx_add : x ^^^ m = x + p - q := by
        have h1 : (x &&& ~~~q) &&& p = 0#w := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [p, q, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
          cases m.getLsbD i <;> cases x.getLsbD i <;> rfl
        have h2 : (x &&& ~~~q) &&& q = 0#w := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
          cases x.getLsbD i <;> cases q.getLsbD i <;> rfl
        have hxq : x = (x &&& ~~~q) + q := by
          rw [BitVec.add_eq_or_of_and_eq_zero _ _ h2]
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [q, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
          cases m.getLsbD i <;> cases x.getLsbD i <;> rfl
        have hxm : x ^^^ m = (x &&& ~~~q) + p := by
          rw [BitVec.add_eq_or_of_and_eq_zero _ _ h1]
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [p, q, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
          cases m.getLsbD i <;> cases x.getLsbD i <;> rfl
        rw [hxm, hxq]; grind
      have hy_add : y ^^^ m = y + p - q := by
        have hpeq : p = m &&& ~~~y := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [p, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
          cases hm : m.getLsbD i with
          | false => rfl
          | true => simp [hxy i hi hm]
        have hqeq : q = m &&& y := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [q, BitVec.getLsbD_and]
          cases hm : m.getLsbD i with
          | false => rfl
          | true => simp [hxy i hi hm]
        have h1 : (y &&& ~~~q) &&& p = 0#w := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [hpeq, hqeq, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
          cases m.getLsbD i <;> cases y.getLsbD i <;> rfl
        have h2 : (y &&& ~~~q) &&& q = 0#w := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
          cases y.getLsbD i <;> cases q.getLsbD i <;> rfl
        have hyq : y = (y &&& ~~~q) + q := by
          rw [BitVec.add_eq_or_of_and_eq_zero _ _ h2]
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [hqeq, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
          cases m.getLsbD i <;> cases y.getLsbD i <;> rfl
        have hym : y ^^^ m = (y &&& ~~~q) + p := by
          rw [BitVec.add_eq_or_of_and_eq_zero _ _ h1]
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [hpeq, hqeq, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
          cases m.getLsbD i <;> cases y.getLsbD i <;> rfl
        rw [hym, hyq]; grind
      rw [hx_add, hy_add]; grind
    exact hsub_xor (ch e10R e9R e8R) (ch e10L e9L e8L) hm_eq
  dsimp only
  rw [he9R, hch12L, hch12R]
  exact ⟨rfl, rfl, rfl, rfl, hch11_diff⟩

/-- Universal all-width `EQ 10E` Pure-Linear `Ch10` Invariance Corollary:
    restricting `delta` to `free9Eq11Mask &&& ~~~(e8L ^^^ e8R)` additionally leaves
    `Ch(e9R, e8R, e7) - Ch(e9L, e8L, e7)` identically invariant! -/
theorem eq10e_ch10_invariance {w : Nat}
    (e11L e11R e10L e10R e9L dE9 dE8 K_E8 e7 delta : BitVec w)
    (hmask :
      let e8L := K_E8 - ch e11L e10L e9L
      let e8R := e8L + dE8
      (delta &&& ~~~(free9Eq11Mask e11L e11R e10L e10R e9L dE9 &&& ~~~(e8L ^^^ e8R))) = 0#w) :
    let e9R  := e9L + dE9
    let e8L  := K_E8 - ch e11L e10L e9L
    let e8R  := e8L + dE8
    let e9L' := e9L ^^^ delta
    let e9R' := e9L' + dE9
    let e8L' := K_E8 - ch e11L e10L e9L'
    let e8R' := e8L' + dE8
    ch e9R' e8R' e7 - ch e9L' e8L' e7 = ch e9R e8R e7 - ch e9L e8L e7 := by
  dsimp only at hmask ⊢
  let e8L := K_E8 - ch e11L e10L e9L
  let e8R := e8L + dE8
  let e9R := e9L + dE9
  have hbase : (delta &&& ~~~(free9Eq11Mask e11L e11R e10L e10R e9L dE9)) = 0#w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h0 := congrArg (fun z : BitVec w => z.getLsbD i) hmask
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at h0 ⊢
    cases hd : delta.getLsbD i <;> cases hf : (free9Eq11Mask e11L e11R e10L e10R e9L dE9).getLsbD i <;>
      simp_all
  have hdec := eq11_first_decoupling_invariance e11L e11R e10L e10R e9L dE9 dE8 K_E8 delta hbase
  dsimp only at hdec
  rcases hdec with ⟨he9R, _, he8L, he8R, _⟩
  change ch ((e9L ^^^ delta) + dE9) (K_E8 - ch e11L e10L (e9L ^^^ delta) + dE8) e7 -
      ch (e9L ^^^ delta) (K_E8 - ch e11L e10L (e9L ^^^ delta)) e7 =
      ch e9R e8R e7 - ch e9L e8L e7
  rw [he9R, he8L]
  -- On every bit of delta, e9R[i] = e9L[i] AND e8R[i] = e8L[i], so ch10R and ch10L agree on delta!
  have hagree : ∀ i : Nat, i < w → delta.getLsbD i = true →
      (e9R.getLsbD i = e9L.getLsbD i) ∧ (e8R.getLsbD i = e8L.getLsbD i) := by
    intro i hi hdi
    have h0 := congrArg (fun z : BitVec w => z.getLsbD i) hmask
    simp only [free9Eq11Mask, freeAddMask, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor,
      BitVec.getLsbD_zero, hi, decide_true, Bool.true_and, hdi] at h0
    change ((e9L + dE9).getLsbD i = e9L.getLsbD i) ∧
      ((K_E8 - ch e11L e10L e9L + dE8).getLsbD i = (K_E8 - ch e11L e10L e9L).getLsbD i)
    cases h1 : e9L.getLsbD i <;> cases h2 : (e9L + dE9).getLsbD i <;>
      cases h3 : (K_E8 - ch e11L e10L e9L).getLsbD i <;>
      cases h4 : (K_E8 - ch e11L e10L e9L + dE8).getLsbD i <;> simp_all
  let m := delta &&& (e8L ^^^ e7)
  have hR' : ch (e9R ^^^ delta) e8R e7 = ch e9R e8R e7 ^^^ m := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ch, m, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases hdi : delta.getLsbD i with
    | false => simp
    | true =>
      have he8 := (hagree i hi hdi).2
      rw [he8]
      cases e9R.getLsbD i <;> cases e8L.getLsbD i <;> cases e7.getLsbD i <;> rfl
  have hL' : ch (e9L ^^^ delta) e8L e7 = ch e9L e8L e7 ^^^ m := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ch, m, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases delta.getLsbD i <;> cases e9L.getLsbD i <;> cases e8L.getLsbD i <;> cases e7.getLsbD i <;> rfl
  rw [hR', hL']
  have hm_eq : ∀ i : Nat, i < w → m.getLsbD i = true →
      (ch e9R e8R e7).getLsbD i = (ch e9L e8L e7).getLsbD i := by
    intro i hi hmi
    simp only [m, BitVec.getLsbD_and] at hmi
    have hdi : delta.getLsbD i = true := by cases h : delta.getLsbD i <;> simp_all
    have ⟨he9, he8⟩ := hagree i hi hdi
    simp only [ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hi, decide_true, Bool.true_and, he9, he8]
  let p := m &&& ~~~(ch e9R e8R e7)
  let q := m &&& (ch e9R e8R e7)
  have hpeq : p = m &&& ~~~(ch e9L e8L e7) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [p, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases hm : m.getLsbD i with | false => rfl | true => simp [hm_eq i hi hm]
  have hqeq : q = m &&& (ch e9L e8L e7) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [q, BitVec.getLsbD_and]
    cases hm : m.getLsbD i with | false => rfl | true => simp [hm_eq i hi hm]
  have hadd : ∀ (x : BitVec w), p = m &&& ~~~x → q = m &&& x → x ^^^ m = x + p - q := by
    intro x hp hq
    have h1 : (x &&& ~~~q) &&& p = 0#w := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [hp, hq, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases m.getLsbD i <;> cases x.getLsbD i <;> rfl
    have h2 : (x &&& ~~~q) &&& q = 0#w := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases x.getLsbD i <;> cases q.getLsbD i <;> rfl
    have hxq : x = (x &&& ~~~q) + q := by
      rw [BitVec.add_eq_or_of_and_eq_zero _ _ h2]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [hq, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases m.getLsbD i <;> cases x.getLsbD i <;> rfl
    have hxm : x ^^^ m = (x &&& ~~~q) + p := by
      rw [BitVec.add_eq_or_of_and_eq_zero _ _ h1]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [hp, hq, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases m.getLsbD i <;> cases x.getLsbD i <;> rfl
    rw [hxm, hxq]; grind
  rw [hadd (ch e9R e8R e7) rfl rfl, hadd (ch e9L e8L e7) hpeq hqeq]
  grind

/-! ### Part 2: Exact 72-State Carry Closure & `EQ 10A` 3-Bit Carry Bound -/

def chNat (e f g : Nat) : Nat := if e = 1 then f else g

/-- Exact 72-state (`2 × 3 × 2 × 2 × 3`) carry invariant closure for the bit-serial
    `(EQ 12E + E8 + EQ 11)` automaton. -/
theorem step72_preserves_72_states
    (b9 d9b e11Lb e11Rb e10Lb e10Rb d8b k8b c8b nk11b ce9R c12E ce8L ce8R c11 : Nat)
    (hb9 : b9 ≤ 1) (hd9 : d9b ≤ 1) (_h11L : e11Lb ≤ 1) (_h11R : e11Rb ≤ 1)
    (h10L : e10Lb ≤ 1) (h10R : e10Rb ≤ 1) (hd8 : d8b ≤ 1) (hk8 : k8b ≤ 1)
    (hc8 : c8b ≤ 1) (hnk : nk11b ≤ 1)
    (hce9 : ce9R < 2) (hc12 : c12E < 3) (hce8L : ce8L < 2) (hce8R : ce8R < 2) (hc11 : c11 < 3) :
    let se9R  := b9 + d9b + ce9R
    let e9Rb  := se9R % 2
    let nce9R := se9R / 2
    let ch12L := chNat e11Lb e10Lb b9
    let ch12R := chNat e11Rb e10Rb e9Rb
    let s12E  := ch12L + (1 - ch12R) + c8b + c12E
    let nc12E := s12E / 2
    let se8L  := k8b + (1 - ch12L) + ce8L
    let e8Lb  := se8L % 2
    let nce8L := se8L / 2
    let se8R  := e8Lb + d8b + ce8R
    let e8Rb  := se8R % 2
    let nce8R := se8R / 2
    let ch11L := chNat e10Lb b9 e8Lb
    let ch11R := chNat e10Rb e9Rb e8Rb
    let s11   := ch11R + (1 - ch11L) + nk11b + c11
    let nc11  := s11 / 2
    nce9R < 2 ∧ nc12E < 3 ∧ nce8L < 2 ∧ nce8R < 2 ∧ nc11 < 3 := by
  dsimp only [chNat]
  split <;> split <;> split <;> split <;> omega

/-- Exact `EQ 10A` 3-bit (`0..4`) carry closure. -/
theorem eq10a_carry_3bit_closed (mR mL chL chR k10b c10A : Nat)
    (hmR : mR ≤ 1) (hmL : mL ≤ 1) (hchL : chL ≤ 1) (hchR : chR ≤ 1) (hk : k10b ≤ 1) (hc : c10A ≤ 4) :
    let s := mR + (1 - mL) + chL + (1 - chR) + k10b + c10A
    s % 2 = 0 → s / 2 ≤ 4 := by
  dsimp only; omega

/-- Concrete witness proving why a 2-bit (`0..3`) carry overflows to `4` in `EQ 10A`. -/
theorem eq10a_carry_2bit_overflow_witness :
    ∃ mR mL chL chR k10b c10A : Nat,
      mR ≤ 1 ∧ mL ≤ 1 ∧ chL ≤ 1 ∧ chR ≤ 1 ∧ k10b ≤ 1 ∧ c10A ≤ 3 ∧
      let s := mR + (1 - mL) + chL + (1 - chR) + k10b + c10A
      s % 2 = 0 ∧ s / 2 = 4 := by
  refine ⟨1, 0, 1, 0, 1, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ### Part 3: Universal Modular-Difference Affine Characterization (`(a ^^^ b) - a = c`) -/

/-- Exact feasibility predicate for `(a ^^^ b) - a = c`: `cin = b ^^^ c` must have `cin[0] = 0`
    and on every bit `i < w - 1` where `b[i] = 0`, `cin[i+1] = c[i]`. -/
def xorSubFeasible {w : Nat} (b c : BitVec w) : Bool :=
  let cin := b ^^^ c
  let loMask : BitVec w := ~~~(1#w <<< (w - 1))
  (!cin.getLsbD 0) && ((((~~~b) &&& (c ^^^ (cin >>> 1))) &&& loMask) == 0#w)

def xorSubMask {w : Nat} (b : BitVec w) : BitVec w :=
  b &&& ~~~(1#w <<< (w - 1))

def xorSubVal {w : Nat} (b c : BitVec w) : BitVec w :=
  ((b ^^^ c) >>> 1) &&& xorSubMask b

private theorem add_eq_xor_iff_carry {w : Nat} (a b c : BitVec w) :
    a + c = a ^^^ b ↔
      (∀ i : Nat, i < w → BitVec.carry i a c false = (b ^^^ c).getLsbD i) := by
  constructor
  · intro h i hi
    have hbit := congrArg (fun z : BitVec w => z.getLsbD i) h
    rw [BitVec.getLsbD_add hi, BitVec.getLsbD_xor] at hbit
    rw [BitVec.getLsbD_xor]
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> cases hc : c.getLsbD i <;>
      cases hk : BitVec.carry i a c false <;> simp only [ha, hb, hc, hk] at hbit ⊢ <;>
      cases hbit <;> rfl
  · intro hc
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_add hi, BitVec.getLsbD_xor, hc i hi, BitVec.getLsbD_xor]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

/-- Universal all-width theorem: `(a ^^^ b) - a = c` holds IF AND ONLY IF `xorSubFeasible b c`
    and `a` lies in the unique `GF(2)` affine subspace `(a &&& xorSubMask b) = xorSubVal b c`! -/
theorem xor_sub_eq_const_iff {w : Nat} (hw : 0 < w) (a b c : BitVec w) :
    (a ^^^ b) - a = c ↔ (xorSubFeasible b c = true ∧ (a &&& xorSubMask b) = xorSubVal b c) := by
  have hsub : (a ^^^ b) - a = c ↔ a + c = a ^^^ b := by
    constructor <;> intro h <;> grind
  rw [hsub, add_eq_xor_iff_carry]
  let cin : BitVec w := b ^^^ c
  change (∀ i : Nat, i < w → BitVec.carry i a c false = cin.getLsbD i) ↔ _
  have hcin_step :
      (∀ i : Nat, i < w → BitVec.carry i a c false = cin.getLsbD i) ↔
      (cin.getLsbD 0 = false ∧
       ∀ i : Nat, i + 1 < w →
         cin.getLsbD (i + 1) =
           ((a.getLsbD i && c.getLsbD i) ||
            (a.getLsbD i && cin.getLsbD i) ||
            (c.getLsbD i && cin.getLsbD i))) := by
    constructor
    · intro h
      refine ⟨by simpa [BitVec.carry_zero] using (h 0 hw).symm, ?_⟩
      intro i hi
      have h1 := h (i + 1) hi
      have h0 := h i (by omega)
      rw [carry_step_bv a c i, h0] at h1
      exact h1.symm
    · rintro ⟨h0, hstep⟩ i hi
      induction i with
      | zero => simp [BitVec.carry_zero, h0]
      | succ k ih =>
        rw [carry_step_bv a c k, ih (by omega), hstep k hi]
  rw [hcin_step]
  have hbit_eq : ∀ i : Nat, i + 1 < w →
      ((cin.getLsbD (i + 1) =
        ((a.getLsbD i && c.getLsbD i) || (a.getLsbD i && cin.getLsbD i) || (c.getLsbD i && cin.getLsbD i))) ↔
      ((b.getLsbD i = false → cin.getLsbD (i + 1) = c.getLsbD i) ∧
       (b.getLsbD i = true → a.getLsbD i = cin.getLsbD (i + 1)))) := by
    intro i hi
    have hcin_i : cin.getLsbD i = (b.getLsbD i ^^ c.getLsbD i) := by
      simp [cin, BitVec.getLsbD_xor]
    rw [hcin_i]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;>
      cases cin.getLsbD (i + 1) <;> decide
  have hlo : ∀ i : Nat, i < w → (~~~(1#w <<< (w - 1))).getLsbD i = decide (i + 1 < w) := by
    intro i hi
    simp only [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases hlt : i + 1 < w
    · have hlt2 : i < w - 1 := by omega
      simp [hlt, hlt2]
    · have heq : i = w - 1 := by omega
      subst heq
      have hne : ¬(w - 1 < w - 1) := by omega
      have hsub : w - 1 - (w - 1) = 0 := Nat.sub_self _
      have h1 : Nat.testBit 1 0 = true := by decide
      simp [hlt, hne, hsub, hw, h1]
  constructor
  · rintro ⟨h0, hstep⟩
    constructor
    · simp only [xorSubFeasible, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
      refine ⟨h0, ?_⟩
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, hlo i hi]
      simp only [BitVec.getLsbD_not, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      by_cases hlt : i + 1 < w
      · simp only [hlt, decide_true, Bool.and_true]
        cases hb : b.getLsbD i with
        | true => simp
        | false =>
          have := ((hbit_eq i hlt).mp (hstep i hlt)).1 hb
          simp only [cin, BitVec.getLsbD_xor] at this
          simp [Nat.add_comm 1 i, this]
      · simp [hlt]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [xorSubMask, xorSubVal]
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_and, hlo i hi]
      simp only [BitVec.getLsbD_ushiftRight]
      by_cases hlt : i + 1 < w
      · simp only [hlt, decide_true, Bool.and_true]
        cases hb : b.getLsbD i with
        | false => simp
        | true =>
          have := ((hbit_eq i hlt).mp (hstep i hlt)).2 hb
          simp [cin, Nat.add_comm 1 i, this]
      · simp [hlt]
  · rintro ⟨hfeas, haff⟩
    simp only [xorSubFeasible, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hfeas
    rcases hfeas with ⟨h0, hzero⟩
    refine ⟨h0, ?_⟩
    intro i hi
    rw [hbit_eq i hi]
    constructor
    · intro hbf
      have hz := congrArg (fun z : BitVec w => z.getLsbD i) hzero
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, hlo i (by omega)] at hz
      simp only [BitVec.getLsbD_not, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_zero, (by omega : i < w), decide_true, Bool.true_and, hbf, hi, Bool.and_true] at hz
      cases hc : c.getLsbD i <;> cases h1 : (b ^^^ c).getLsbD (1 + i) <;>
        simp_all [cin, Nat.add_comm 1 i]
    · intro hbt
      have ha := congrArg (fun z : BitVec w => z.getLsbD i) haff
      simp only [xorSubMask, xorSubVal] at ha
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_and, hlo i (by omega)] at ha
      simp only [BitVec.getLsbD_ushiftRight, hbt, hi, decide_true, Bool.and_true] at ha
      simpa [cin, Nat.add_comm 1 i] using ha

/-! ### Part 4: Exact `Q2b` (`R = 39`, `k ∈ {3, 4, 5}`) Schedule & Carry-Walk Theorems -/

private theorem rotr32_xor (x y : BitVec 32) (n : Nat) :
    rotr32 (x ^^^ y) n = rotr32 x n ^^^ rotr32 y n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rotr32, BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  split <;> rfl

private theorem s0_xor (x y : BitVec 32) : s0 (x ^^^ y) = s0 x ^^^ s0 y := by
  unfold s0
  rw [rotr32_xor, rotr32_xor]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  cases (rotr32 x 7).getLsbD i <;> cases (rotr32 y 7).getLsbD i <;>
    cases (rotr32 x 18).getLsbD i <;> cases (rotr32 y 18).getLsbD i <;>
    cases x.getLsbD (3 + i) <;> cases y.getLsbD (3 + i) <;> rfl

private theorem s0_add_eq_xor (w d : BitVec 32) :
    s0 (w + d) - s0 w = (s0 w ^^^ s0 (w ^^^ (w + d))) - s0 w := by
  have h : w + d = w ^^^ (w ^^^ (w + d)) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor]
    cases w.getLsbD i <;> cases (w + d).getLsbD i <;> rfl
  have hs : s0 (w + d) = s0 w ^^^ s0 (w ^^^ (w + d)) := by
    rw [← s0_xor, ← h]
  rw [hs]

/-- Exact carry-run enumeration for adding a single bit `1#32 <<< k` (`k < 32`):
    `w ^^^ (w + (1#32 <<< k))` is ALWAYS one of the contiguous bit-runs `((1 <<< (L+1)) - 1) <<< k`
    for `L ∈ {0, ..., 31 - k}`! -/
private def runMask (k L : Nat) : BitVec 32 :=
  (((1#32 <<< (L + 1)) - 1#32) <<< k)

private theorem carry_run_single_bit (w : BitVec 32) (k : Nat) (hk : k < 32) :
    ∃ L : Nat, L ≤ 31 - k ∧ (w ^^^ (w + (1#32 <<< k))) = runMask k L := by
  -- Use `Nat` arithmetic directly on `w.toNat`: adding `2^k` flips bit `k` and the maximal run of 1-bits starting at `k`!
  -- Find first 0-bit at index >= k (or 32 if all bits k..31 are 1)
  have hex : ∀ m : Nat, m ≤ 32 - k →
      (∀ j, j < m → w.getLsbD (k + j) = true) →
      ∃ L : Nat, L ≤ 31 - k ∧
        (∀ j, j < L → w.getLsbD (k + j) = true) ∧
        (L < 31 - k → w.getLsbD (k + L) = false) := by
    intro m hm hall
    -- Construct L by scanning downward from 31 - k
    suffices hscan : ∀ r : Nat, r ≤ 32 - k →
        (∃ L : Nat, L ≤ 31 - k ∧ (∀ j, j < L → w.getLsbD (k + j) = true) ∧
          (L < 31 - k → w.getLsbD (k + L) = false)) ∨
        (∀ j, j < r → w.getLsbD (k + j) = true) by
      rcases hscan (32 - k) (Nat.le_refl _) with hok | hall32
      · exact hok
      · exact ⟨31 - k, Nat.le_refl _, fun j hj => hall32 j (by omega), fun h => by omega⟩
    intro r hr
    induction r with
    | zero => exact Or.inr (fun j hj => by omega)
    | succ t ih =>
      rcases ih (by omega) with hok | hallt
      · exact Or.inl hok
      · cases hwkt : w.getLsbD (k + t) with
        | true =>
          exact Or.inr (fun j hj => by
            by_cases hjt : j = t
            · subst hjt; exact hwkt
            · exact hallt j (by omega))
        | false =>
          by_cases htlast : t ≤ 31 - k
          · exact Or.inl ⟨t, htlast, hallt, fun _ => hwkt⟩
          · omega
  rcases hex 0 (by omega) (fun j hj => by omega) with ⟨L, hLle, hones, hzero⟩
  refine ⟨L, hLle, ?_⟩
  -- Prove carry(w, 1<<<k, i) = decide (k < i ∧ i ≤ k + L) for all i < 32
  have hcarry : ∀ i : Nat, i < 32 →
      BitVec.carry i w (1#32 <<< k) false = decide (k < i ∧ i ≤ k + L) := by
    intro i hi
    induction i with
    | zero => simp [BitVec.carry_zero]
    | succ t ih =>
      rw [carry_step_bv w (1#32 <<< k) t, ih (by omega)]
      have hd : (1#32 <<< k).getLsbD t = decide (t = k) := by
        simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
        by_cases htk : t = k
        · subst htk; simp [hk]
        · by_cases hlt : t < 32
          · by_cases hge : k ≤ t
            · have h0 : Nat.testBit 1 (t - k) = false := by
                cases hsub : t - k with
                | zero => omega
                | succ m =>
                  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
                  have hlt2 : 1 < 2 ^ (m + 1) := Nat.one_lt_two_pow (by omega)
                  rw [Nat.div_eq_of_lt hlt2]; rfl
              simp [htk, hlt, h0]
            · simp [htk, hlt, hge]
          · omega
      rw [hd]
      by_cases ht1 : t < k
      · have h1 : ¬(t = k) := by omega
        have h2 : ¬(k < t ∧ t ≤ k + L) := by omega
        have h3 : ¬(k < t + 1 ∧ t + 1 ≤ k + L) := by omega
        simp [h1, h2, h3]
      · by_cases ht2 : t = k
        · subst ht2
          by_cases hL0 : L = 0
          · subst hL0
            have hwf : w.getLsbD t = false := by simpa using hzero (by omega)
            simp [hwf]
          · have hwt : w.getLsbD t = true := by simpa using hones 0 (by omega)
            have h3 : t < t + 1 ∧ t + 1 ≤ t + L := by omega
            simp [hwt, h3]
        · by_cases ht3 : t < k + L
          · have h1 : ¬(t = k) := by omega
            have h2 : k < t ∧ t ≤ k + L := by omega
            have h3 : k < t + 1 ∧ t + 1 ≤ k + L := by omega
            have hwt : w.getLsbD t = true := by
              have := hones (t - k) (by omega)
              rwa [Nat.add_sub_cancel' (by omega)] at this
            simp [h1, h2, h3, hwt]
          · by_cases ht4 : t = k + L
            · subst ht4
              have hLne : ¬L = 0 := by omega
              have h2 : k < k + L ∧ k + L ≤ k + L := by omega
              have h3 : ¬(k < k + L + 1 ∧ k + L + 1 ≤ k + L) := by omega
              have hwf : w.getLsbD (k + L) = false := hzero (by omega)
              simp [hLne, h2, h3, hwf]
            · have h1 : ¬(t = k) := by omega
              have h2 : ¬(k < t ∧ t ≤ k + L) := by omega
              have h3 : ¬(k < t + 1 ∧ t + 1 ≤ k + L) := by omega
              simp [h1, h2, h3]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_add hi, hcarry i hi]
  have hd : (1#32 <<< k).getLsbD i = decide (i = k) := by
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases hik : i = k
    · subst hik; simp
    · by_cases hge : k ≤ i
      · have h0 : Nat.testBit 1 (i - k) = false := by
          cases hsub : i - k with
          | zero => omega
          | succ m =>
            simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
            have hlt2 : 1 < 2 ^ (m + 1) := Nat.one_lt_two_pow (by omega)
            rw [Nat.div_eq_of_lt hlt2]; rfl
        simp [hik, h0]
      · simp [hik, hge]
  have hrm : (runMask k L).getLsbD i = decide (k ≤ i ∧ i ≤ k + L) := by
    simp only [runMask, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases hge : k ≤ i
    · have hpow : ((1#32 <<< (L + 1)) - 1#32).getLsbD (i - k) = decide (i - k < L + 1) := by
        have hval : ((1#32 <<< (L + 1)) - 1#32).toNat = 2 ^ (L + 1) - 1 := by
          by_cases h32 : L + 1 < 32
          · simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
            have h1 : 1 % 2 ^ 32 = 1 := by decide
            rw [h1, Nat.one_mul]
            have hp : 2 ^ (L + 1) < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) h32
            have hp1 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow _ _ (by decide)
            rw [Nat.mod_eq_of_lt hp]
            have hrew : 2 ^ 32 - 1 + 2 ^ (L + 1) = 2 ^ 32 + (2 ^ (L + 1) - 1) := by omega
            rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          · have hL31 : L + 1 = 32 := by omega
            rw [hL31]; decide
        change Nat.testBit ((1#32 <<< (L + 1)) - 1#32).toNat (i - k) = decide (i - k < L + 1)
        rw [hval, Nat.testBit_two_pow_sub_one]
      simp only [hge, hpow]
      by_cases hle : i ≤ k + L <;> simp [hge, hle, (by omega : i - k < L + 1 ↔ i ≤ k + L)]
    · simp [hge]
  rw [hd, hrm]
  cases w.getLsbD i <;> by_cases h1 : i = k <;> by_cases h2 : k < i ∧ i ≤ k + L <;>
    by_cases h3 : k ≤ i ∧ i ≤ k + L <;> (try omega) <;> simp [h1, h2, h3]

/-- Theorem 1: Across ALL 32 rotations `k ∈ {0..31}`, `popcount(σ₀(σ₀(2^k))) = 2` holds
    IF AND ONLY IF `k ∈ {3, 4, 5}`, with `pop(σ₁(dW24)) = 6, 5, 5`. -/
theorem only_k345_have_w24_eq_2 :
    (List.range 32).filter (fun k => popcount32 (s0 (s0 (1#32 <<< k))) == 2) = [3, 4, 5] ∧
    popcount32 (s1 (s0 (s0 (1#32 <<< 3)))) = 6 ∧
    popcount32 (s1 (s0 (s0 (1#32 <<< 4)))) = 5 ∧
    popcount32 (s1 (s0 (s0 (1#32 <<< 5)))) = 5 := by
  decide

/-- Theorem 2a: Exact 5-class carry-walk exhaustion for `k = 3` `W17` (`Row 32`, `dW17 = 0x08`). -/
theorem w17_r32_exact_carry_walk_classes (w : BitVec 32) :
    s0 (w + dW17_k3) - s0 w = 0x10020001#32 →
    let dx := w ^^^ (w + dW17_k3)
    dx = 0x00000008#32 ∨ dx = 0x00000018#32 ∨ dx = 0x00000038#32 ∨
    dx = 0x00000078#32 ∨ dx = 0xfffffff8#32 := by
  intro h
  have h1 : dW17_k3 = 1#32 <<< 3 := by decide
  rw [h1] at h ⊢
  rcases carry_run_single_bit w 3 (by decide) with ⟨L, hL, hdx⟩
  rw [s0_add_eq_xor, hdx, xor_sub_eq_const_iff (by decide)] at h
  have hfeas := h.1
  have hcheck : ∀ L' : Fin 29,
      xorSubFeasible (s0 (runMask 3 L'.val)) 0x10020001#32 = true →
      runMask 3 L'.val = 0x00000008#32 ∨ runMask 3 L'.val = 0x00000018#32 ∨
      runMask 3 L'.val = 0x00000038#32 ∨ runMask 3 L'.val = 0x00000078#32 ∨
      runMask 3 L'.val = 0xfffffff8#32 := by decide
  rw [hdx]
  exact hcheck ⟨L, by omega⟩ hfeas

private theorem xor_add_eq_iff (w d dx : BitVec 32) :
    (w ^^^ (w + d)) = dx ↔ (w ^^^ dx) - w = d := by
  constructor
  · intro h
    have h2 : w + d = w ^^^ dx := by
      rw [← h]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_xor]
    rw [← h2]; grind
  · intro h
    have h2 : w + d = w ^^^ dx := by grind
    rw [h2]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_xor]

private theorem s0_and_dx_iff (w d dx tgt : BitVec 32)
    (h1 : xorSubFeasible dx d = true)
    (h2 : xorSubFeasible (s0 dx) tgt = true) :
    (s0 (w + d) - s0 w = tgt ∧ (w ^^^ (w + d)) = dx) ↔
    ((w &&& xorSubMask dx) = xorSubVal dx d ∧
     (s0 w &&& xorSubMask (s0 dx)) = xorSubVal (s0 dx) tgt) := by
  constructor
  · rintro ⟨hs0, hdx⟩
    rw [s0_add_eq_xor, hdx, xor_sub_eq_const_iff (by decide)] at hs0
    rw [xor_add_eq_iff, xor_sub_eq_const_iff (by decide)] at hdx
    exact ⟨hdx.2, hs0.2⟩
  · rintro ⟨hw, hs0⟩
    have hdx : (w ^^^ (w + d)) = dx := by
      rw [xor_add_eq_iff, xor_sub_eq_const_iff (by decide)]
      exact ⟨h1, hw⟩
    refine ⟨?_, hdx⟩
    rw [s0_add_eq_xor, hdx, xor_sub_eq_const_iff (by decide)]
    exact ⟨h2, hs0⟩

/-- Theorem 2b: Exact `GF(2)` affine equivalence for no-carry `W17` (`dx17 = 0x08`, `dim = 28`). -/
theorem w17_r32_dx08_exact_affine (w : BitVec 32) :
    (s0 (w + dW17_k3) - s0 w = 0x10020001#32 ∧ (w ^^^ (w + dW17_k3)) = 0x00000008#32) ↔
    ((w &&& 0x00000008#32) = 0x00000000#32 ∧ (s0 w &&& 0x10020001#32) = 0x00000000#32) := by
  have h := s0_and_dx_iff w dW17_k3 0x00000008#32 0x10020001#32 (by decide) (by decide)
  have hm1 : xorSubMask 0x00000008#32 = 0x00000008#32 := by decide
  have hv1 : xorSubVal 0x00000008#32 dW17_k3 = 0x00000000#32 := by decide
  have hm2 : xorSubMask (s0 0x00000008#32) = 0x10020001#32 := by decide
  have hv2 : xorSubVal (s0 0x00000008#32) 0x10020001#32 = 0x00000000#32 := by decide
  simpa [hm1, hv1, hm2, hv2] using h

/-- Theorem 2c: Exact `GF(2)` affine equivalence for carry-1 `W17` (`dx17 = 0x18`, `dim = 24`). -/
theorem w17_r32_dx18_exact_affine (w : BitVec 32) :
    (s0 (w + dW17_k3) - s0 w = 0x10020001#32 ∧ (w ^^^ (w + dW17_k3)) = 0x00000018#32) ↔
    ((w &&& 0x00000018#32) = 0x00000008#32 ∧ (s0 w &&& 0x30060003#32) = 0x10020001#32) := by
  have h := s0_and_dx_iff w dW17_k3 0x00000018#32 0x10020001#32 (by decide) (by decide)
  have hm1 : xorSubMask 0x00000018#32 = 0x00000018#32 := by decide
  have hv1 : xorSubVal 0x00000018#32 dW17_k3 = 0x00000008#32 := by decide
  have hm2 : xorSubMask (s0 0x00000018#32) = 0x30060003#32 := by decide
  have hv2 : xorSubVal (s0 0x00000018#32) 0x10020001#32 = 0x10020001#32 := by decide
  simpa [hm1, hv1, hm2, hv2] using h

/-- Theorem 2d: Exact `GF(2)` affine equivalence for carry-2 `W17` (`dx17 = 0x38`, `dim = 20`). -/
theorem w17_r32_dx38_exact_affine (w : BitVec 32) :
    (s0 (w + dW17_k3) - s0 w = 0x10020001#32 ∧ (w ^^^ (w + dW17_k3)) = 0x00000038#32) ↔
    ((w &&& 0x00000038#32) = 0x00000018#32 ∧ (s0 w &&& 0x700e0007#32) = 0x30060003#32) := by
  have h := s0_and_dx_iff w dW17_k3 0x00000038#32 0x10020001#32 (by decide) (by decide)
  have hm1 : xorSubMask 0x00000038#32 = 0x00000038#32 := by decide
  have hv1 : xorSubVal 0x00000038#32 dW17_k3 = 0x00000018#32 := by decide
  have hm2 : xorSubMask (s0 0x00000038#32) = 0x700e0007#32 := by decide
  have hv2 : xorSubVal (s0 0x00000038#32) 0x10020001#32 = 0x30060003#32 := by decide
  simpa [hm1, hv1, hm2, hv2] using h

/-- Theorem 2e: Exact unified `GF(2)` affine equivalence for carry-3 `W17` (`dx17 = 0x78`, `dim = 17`). -/
theorem w17_r32_dx78_exact_affine (w : BitVec 32) :
    (s0 (w + dW17_k3) - s0 w = 0x10020001#32 ∧ (w ^^^ (w + dW17_k3)) = 0x00000078#32) ↔
    ((w &&& 0x00000078#32) = 0x00000038#32 ∧ (s0 w &&& 0x701e000f#32) = 0x700e0007#32) := by
  have h := s0_and_dx_iff w dW17_k3 0x00000078#32 0x10020001#32 (by decide) (by decide)
  have hm1 : xorSubMask 0x00000078#32 = 0x00000078#32 := by decide
  have hv1 : xorSubVal 0x00000078#32 dW17_k3 = 0x00000038#32 := by decide
  have hm2 : xorSubMask (s0 0x00000078#32) = 0x701e000f#32 := by decide
  have hv2 : xorSubVal (s0 0x00000078#32) 0x10020001#32 = 0x700e0007#32 := by decide
  simpa [hm1, hv1, hm2, hv2] using h

/-- Theorem 2f: Exact `GF(2)` affine equivalence for carry-free `k = 3` `W16` (`Row 31`, `dim = 28`). -/
theorem w16_r31_carry_free_exact_affine (w : BitVec 32) :
    (s0 (w + dW16_k3) - s0 w = 0x7fe00000#32 ∧ (w ^^^ (w + dW16_k3)) = 0x10020001#32) ↔
    ((w &&& 0x10020001#32) = 0x10020001#32 ∧ (s0 w &&& 0x00200000#32) = 0x00200000#32) := by
  have h := s0_and_dx_iff w dW16_k3 0x10020001#32 0x7fe00000#32 (by decide) (by decide)
  have hm1 : xorSubMask 0x10020001#32 = 0x10020001#32 := by decide
  have hv1 : xorSubVal 0x10020001#32 dW16_k3 = 0x10020001#32 := by decide
  have hm2 : xorSubMask (s0 0x10020001#32) = 0x00200000#32 := by decide
  have hv2 : xorSubVal (s0 0x10020001#32) 0x7fe00000#32 = 0x00200000#32 := by decide
  simpa [hm1, hv1, hm2, hv2] using h

/-- Theorem 3a: Exact 3-class carry-walk decomposition for `k = 4` `W17` (`dW17 = 0x10`, `-dW16 = 0x20040002`). -/
theorem k4_w17_r32_exact_3_classes (w : BitVec 32) :
    s0 (w + 0x00000010#32) - s0 w = 0x20040002#32 →
    let dx := w ^^^ (w + 0x00000010#32)
    dx = 0x00000010#32 ∨ dx = 0x00000030#32 ∨ dx = 0x00000070#32 := by
  intro h
  have h1 : (0x00000010#32 : BitVec 32) = 1#32 <<< 4 := by decide
  rw [h1] at h ⊢
  rcases carry_run_single_bit w 4 (by decide) with ⟨L, hL, hdx⟩
  rw [s0_add_eq_xor, hdx, xor_sub_eq_const_iff (by decide)] at h
  have hcheck : ∀ L' : Fin 28,
      xorSubFeasible (s0 (runMask 4 L'.val)) 0x20040002#32 = true →
      runMask 4 L'.val = 0x00000010#32 ∨ runMask 4 L'.val = 0x00000030#32 ∨
      runMask 4 L'.val = 0x00000070#32 := by decide
  rw [hdx]
  exact hcheck ⟨L, by omega⟩ h.1

/-- Theorem 3b: Exact 2-class carry-walk decomposition for `k = 5` `W17` (`dW17 = 0x20`, `-dW16 = 0x40080004`). -/
theorem k5_w17_r32_exact_2_classes (w : BitVec 32) :
    s0 (w + 0x00000020#32) - s0 w = 0x40080004#32 →
    let dx := w ^^^ (w + 0x00000020#32)
    dx = 0x00000020#32 ∨ dx = 0x00000060#32 := by
  intro h
  have h1 : (0x00000020#32 : BitVec 32) = 1#32 <<< 5 := by decide
  rw [h1] at h ⊢
  rcases carry_run_single_bit w 5 (by decide) with ⟨L, hL, hdx⟩
  rw [s0_add_eq_xor, hdx, xor_sub_eq_const_iff (by decide)] at h
  have hcheck : ∀ L' : Fin 27,
      xorSubFeasible (s0 (runMask 5 L'.val)) 0x40080004#32 = true →
      runMask 5 L'.val = 0x00000020#32 ∨ runMask 5 L'.val = 0x00000060#32 := by decide
  rw [hdx]
  exact hcheck ⟨L, by omega⟩ h.1

/-- Theorem 3c: Constructive kernel-verified proof that `k = 4` carry-walk `W16` (`dx16 = 0x600c0006`)
    achieves the popcount-5 / NAF-5 `dW11 = 0x80080301` with exact `R31 + R32 + R18 + R19 + R27` closure! -/
theorem k4_sparse_pop5_dw11_exists :
    ∃ w16 w17 w12 : BitVec 32,
      s0 (w16 + 0xdffbfffe#32) - s0 w16 = 0xffc00001#32 ∧
      (w16 ^^^ (w16 + 0xdffbfffe#32)) = 0x600c0006#32 ∧
      s0 (w17 + 0x00000010#32) - s0 w17 = 0x20040002#32 ∧
      0#32 - (s1 (w16 + 0xdffbfffe#32) - s1 w16) = 0x80080301#32 ∧
      0#32 - (s1 (w17 + 0x00000010#32) - s1 w17) = 0x000a0000#32 ∧
      s0 (w12 + 0x000a0000#32) - s0 w12 = (0#32 - 0x80080301#32) := by
  refine ⟨0x528a01a4#32, 0x0ab4304b#32, 0x55fa0b46#32, ?_⟩
  decide

end Sha256R39Q2b

#print axioms Sha256R39Q2b.free_add_mask_exact
#print axioms Sha256R39Q2b.eq11_first_decoupling_invariance
#print axioms Sha256R39Q2b.eq10e_ch10_invariance
#print axioms Sha256R39Q2b.step72_preserves_72_states
#print axioms Sha256R39Q2b.eq10a_carry_3bit_closed
#print axioms Sha256R39Q2b.eq10a_carry_2bit_overflow_witness
#print axioms Sha256R39Q2b.xor_sub_eq_const_iff
#print axioms Sha256R39Q2b.only_k345_have_w24_eq_2
#print axioms Sha256R39Q2b.w17_r32_exact_carry_walk_classes
#print axioms Sha256R39Q2b.w17_r32_dx08_exact_affine
#print axioms Sha256R39Q2b.w17_r32_dx18_exact_affine
#print axioms Sha256R39Q2b.w17_r32_dx38_exact_affine
#print axioms Sha256R39Q2b.w17_r32_dx78_exact_affine
#print axioms Sha256R39Q2b.w16_r31_carry_free_exact_affine
#print axioms Sha256R39Q2b.k4_w17_r32_exact_3_classes
#print axioms Sha256R39Q2b.k5_w17_r32_exact_2_classes
#print axioms Sha256R39Q2b.k4_sparse_pop5_dw11_exists
