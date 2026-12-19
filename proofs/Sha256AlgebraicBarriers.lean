/-!
# Machine-Checked Pure-Kernel Algebraic & Structural Barriers for SHA-256

Pure Lean 4 kernel proofs — ZERO external dependencies, ZERO `sorry`, ZERO `native_decide`,
ZERO `bv_decide` (`#print axioms` audited on every headline theorem).

## Contents

1. **Bidirectional Compression Step Bijection & `W`-Free/`K`-Free `(A, E)` Invariant:**
   - `sha256_step_left_inv`, `sha256_step_injective`, `sha256_run_injective`
   - `sha256_backward_left_inverse`, `sha256_backward_right_inverse`
   - `sha256_ae_derived_invariant`: `a_new - e_new = (Σ₀(a) + Maj(a, b, c)) - d (mod 2^32)`
   - `sha256_quiet_tail_iff`: common tail words `W[t..R-1]` make `S_t^L = S_t^R ↔ S_R^L = S_R^R`

2. **Exact Cyclic Bit-Shift Equivariance & Modular Carry-Boundary Break:**
   - `sigma0_cyclic_equivariant`, `sigma1_cyclic_equivariant`,
     `ch32_cyclic_equivariant`, `maj32_cyclic_equivariant`: all four SHA-256 bitwise/rotation
     primitives commute identically with arbitrary cyclic bit-shift `rotl32 (·) k`
   - `add32_breaks_cyclic_equivariance`: explicit witness (`0x80000000 + 0x80000000`) proving
     32-bit modular addition breaks cyclic shift equivariance at the MSB/LSB carry boundary

3. **Exact `σ₀`/`σ₁` Commutator Defect Across All 32 Bit Rotations `k ∈ {0..31}`:**
   - `comm_defect_zero_iff`: for `dx16 = σ₀(2^k)`, `(σ₀(σ₁(dx16)) ⊕ σ₁(σ₀(dx16))) ⊕ 2^{k+1} = 0`
     if and only if `k ∈ {29, 30, 31}`
   - `q2b_comm_defect_weights`: for the three unique `w(σ₀(σ₀(2^k))) = 2` rotations (`k = 3, 4, 5`),
     the `GF(2)` Row-26 commutator defect has Hamming weight `4, 5, 6` respectively (vs `0` at `k = 30`),
     explaining why Row 26 cannot be satisfied carry-free on the `Q2b` (`k ∈ {3, 4, 5}`) family

4. **Same-CV Quiet-Head Impossibility & Davies-Meyer `Δh` Obstruction for `K[t+1]`-Shifted Schedules:**
   - `step0_common_cv_ne`: distinct `W_0^L ≠ W_0^R` from any common CV forces `S_1^L ≠ S_1^R`
   - `kshift_same_cv_no_quiet_step9`: for any common CV, `ΔW_9 ∈ {+2^30, -2^30}`, `ΔW_16 = ΔW_14 = 0`,
     and any common `W[1..8]`, every state `S_t` (`1 ≤ t ≤ 9`) differs across the two lanes
   - `kshift_free_start_step0_forces_dh`: absorbing `ΔW_0 = -ΔW_9` at step 0 via free-start `h_0`
     (holding `a..g` equal) uniquely forces `h_0^R - h_0^L = ΔW_9 ≠ 0`, so Davies-Meyer feed-forward
     `S_R.h + cv.h` still differs even when `S_R^L = S_R^R`
-/

namespace Sha256AlgebraicBarriers

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 := BitVec.rotateRight x n
def rotl32 (x : BitVec 32) (n : Nat) : BitVec 32 := BitVec.rotateLeft x n

def big0 (x : BitVec 32) : BitVec 32 := rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22
def big1 (x : BitVec 32) : BitVec 32 := rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25
def s0   (x : BitVec 32) : BitVec 32 := rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)
def s1   (x : BitVec 32) : BitVec 32 := rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)
def ch   (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (~~~x &&& z)
def maj  (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-! ## Part 1: FIPS-180-4 Step Bijection & `W`-Free/`K`-Free `(A, E)` Invariant -/

structure State where
  a : BitVec 32
  b : BitVec 32
  c : BitVec 32
  d : BitVec 32
  e : BitVec 32
  f : BitVec 32
  g : BitVec 32
  h : BitVec 32
  deriving DecidableEq

def sha256Step (k w : BitVec 32) (s : State) : State :=
  let t1 := s.h + big1 s.e + ch s.e s.f s.g + k + w
  let t2 := big0 s.a + maj s.a s.b s.c
  { a := t1 + t2
    b := s.a
    c := s.b
    d := s.c
    e := s.d + t1
    f := s.e
    g := s.f
    h := s.g }

def sha256StepInv (k w : BitVec 32) (s' : State) : State :=
  let a := s'.b
  let b := s'.c
  let c := s'.d
  let e := s'.f
  let f := s'.g
  let g := s'.h
  let t2 := big0 a + maj a b c
  let t1 := s'.a - t2
  let d := s'.e - t1
  let h := t1 - big1 e - ch e f g - k - w
  { a := a, b := b, c := c, d := d, e := e, f := f, g := g, h := h }

def sha256Forward (a1 a2 a3 a4 e1 e2 e3 e4 K W : BitVec 32) : BitVec 32 × BitVec 32 :=
  let t1 := e4 + big1 e1 + ch e1 e2 e3 + K + W
  let t2 := big0 a1 + maj a1 a2 a3
  (t1 + t2, a4 + t1)

def sha256Backward (a1 a2 a3 a_new e1 e2 e3 e_new K W : BitVec 32) : BitVec 32 × BitVec 32 :=
  let t2 := big0 a1 + maj a1 a2 a3
  let t1 := a_new - t2
  let a4 := e_new - t1
  let e4 := t1 - big1 e1 - ch e1 e2 e3 - K - W
  (a4, e4)

private theorem bv32_add_sub_cancel (x y : BitVec 32) : x + y - y = x := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_sub]
  omega

private theorem bv32_sub_add_cancel (x y : BitVec 32) : x - y + y = x := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_sub]
  omega

private theorem bv32_ae_cancel (t1 t2 a4 : BitVec 32) : (t1 + t2) - (a4 + t1) = t2 - a4 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_sub]
  omega

private theorem bv32_five_add_sub (e4 sg1 chv K W : BitVec 32) :
    e4 + sg1 + chv + K + W - sg1 - chv - K - W = e4 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_sub]
  omega

private theorem bv32_five_sub_add (t1 sg1 chv K W : BitVec 32) :
    t1 - sg1 - chv - K - W + sg1 + chv + K + W = t1 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_sub]
  omega

theorem sha256_step_left_inv (k w : BitVec 32) (s : State) :
    sha256StepInv k w (sha256Step k w s) = s := by
  cases s with
  | mk a b c d e f g h =>
    simp only [sha256Step, sha256StepInv]
    congr 1 <;> grind

theorem sha256_step_injective (k w : BitVec 32) {s1 s2 : State}
    (h : sha256Step k w s1 = sha256Step k w s2) : s1 = s2 := by
  have h' := congrArg (sha256StepInv k w) h
  rw [sha256_step_left_inv, sha256_step_left_inv] at h'
  exact h'

def sha256Run : List (BitVec 32 × BitVec 32) → State → State
  | [], s => s
  | (k, w) :: rest, s => sha256Run rest (sha256Step k w s)

theorem sha256_run_injective (kw : List (BitVec 32 × BitVec 32)) {s1 s2 : State}
    (h : sha256Run kw s1 = sha256Run kw s2) : s1 = s2 := by
  induction kw generalizing s1 s2 with
  | nil => exact h
  | cons p rest ih =>
    cases p with
    | mk k w =>
      exact sha256_step_injective k w (ih h)

theorem sha256_backward_left_inverse (a1 a2 a3 a4 e1 e2 e3 e4 K W : BitVec 32) :
    let (a_new, e_new) := sha256Forward a1 a2 a3 a4 e1 e2 e3 e4 K W
    sha256Backward a1 a2 a3 a_new e1 e2 e3 e_new K W = (a4, e4) := by
  simp only [sha256Forward, sha256Backward]
  rw [bv32_add_sub_cancel]
  exact Prod.ext (bv32_add_sub_cancel _ _) (bv32_five_add_sub _ _ _ _ _)

theorem sha256_backward_right_inverse (a1 a2 a3 a_new e1 e2 e3 e_new K W : BitVec 32) :
    let (a4, e4) := sha256Backward a1 a2 a3 a_new e1 e2 e3 e_new K W
    sha256Forward a1 a2 a3 a4 e1 e2 e3 e4 K W = (a_new, e_new) := by
  simp only [sha256Forward, sha256Backward]
  rw [bv32_five_sub_add]
  exact Prod.ext (bv32_sub_add_cancel _ _) (bv32_sub_add_cancel _ _)

/-- Exact `W`-free, `K`-free `(A, E)` derived invariant mod `2^32`. -/
theorem sha256_ae_derived_invariant (a1 a2 a3 a4 e1 e2 e3 e4 K W : BitVec 32) :
    let (a_new, e_new) := sha256Forward a1 a2 a3 a4 e1 e2 e3 e4 K W
    a_new - e_new = (big0 a1 + maj a1 a2 a3) - a4 := by
  simp only [sha256Forward]
  exact bv32_ae_cancel _ _ _

/-- Quiet-tail equivalence: with common tail words `kwQuiet`, `S_t^L = S_t^R ↔ S_R^L = S_R^R`. -/
theorem sha256_quiet_tail_iff
    (kwQuiet : List (BitVec 32 × BitVec 32)) (sL sR : State) :
    sha256Run kwQuiet sL = sha256Run kwQuiet sR ↔ sL = sR :=
  ⟨sha256_run_injective kwQuiet, fun h => h ▸ rfl⟩

/-! ## Part 2: Cyclic Bit-Shift Equivariance & Modular Carry-Boundary Break -/

theorem rotl32_rotr32_comm (x : BitVec 32) (k n : Nat) :
    rotl32 (rotr32 x n) k = rotr32 (rotl32 x k) n := by
  ext i hi
  simp only [rotl32, rotr32, BitVec.getElem_rotateLeft, BitVec.getElem_rotateRight]
  split <;> split <;> split <;> split <;> (try omega) <;> congr 1 <;> omega

theorem rotl32_xor (x y : BitVec 32) (k : Nat) :
    rotl32 (x ^^^ y) k = rotl32 x k ^^^ rotl32 y k := by
  ext i hi
  simp only [rotl32, BitVec.getElem_rotateLeft, BitVec.getElem_xor]
  split <;> rfl

theorem rotl32_and (x y : BitVec 32) (k : Nat) :
    rotl32 (x &&& y) k = rotl32 x k &&& rotl32 y k := by
  ext i hi
  simp only [rotl32, BitVec.getElem_rotateLeft, BitVec.getElem_and]
  split <;> rfl

theorem rotl32_not (x : BitVec 32) (k : Nat) :
    rotl32 (~~~x) k = ~~~(rotl32 x k) := by
  ext i hi
  simp only [rotl32, BitVec.getElem_rotateLeft, BitVec.getElem_not]
  split <;> rfl

theorem sigma0_cyclic_equivariant (a : BitVec 32) (k : Nat) :
    rotl32 (big0 a) k = big0 (rotl32 a k) := by
  simp only [big0, rotl32_xor, rotl32_rotr32_comm]

theorem sigma1_cyclic_equivariant (e : BitVec 32) (k : Nat) :
    rotl32 (big1 e) k = big1 (rotl32 e k) := by
  simp only [big1, rotl32_xor, rotl32_rotr32_comm]

theorem ch32_cyclic_equivariant (e f g : BitVec 32) (k : Nat) :
    rotl32 (ch e f g) k = ch (rotl32 e k) (rotl32 f k) (rotl32 g k) := by
  simp only [ch, rotl32_xor, rotl32_and, rotl32_not]

theorem maj32_cyclic_equivariant (a b c : BitVec 32) (k : Nat) :
    rotl32 (maj a b c) k = maj (rotl32 a k) (rotl32 b k) (rotl32 c k) := by
  simp only [maj, rotl32_xor, rotl32_and]

theorem add32_breaks_cyclic_equivariance :
    ∃ x y : BitVec 32, rotl32 (x + y) 1 ≠ rotl32 x 1 + rotl32 y 1 := by
  refine ⟨BitVec.ofNat 32 0x80000000, BitVec.ofNat 32 0x80000000, ?_⟩
  decide

/-! ## Part 3: Exact `σ₀`/`σ₁` Commutator Defect Across All 32 Rotations `k ∈ {0..31}` -/

def popcount32 (x : BitVec 32) : Nat :=
  (List.range 32).foldl (fun acc i => acc + if x.getLsbD i then 1 else 0) 0

def row26Defect (k : Nat) : BitVec 32 :=
  let dx16 := s0 (1#32 <<< k)
  let comm := s0 (s1 dx16) ^^^ s1 (s0 dx16)
  let base := if k < 31 then 1#32 <<< (k + 1) else 0#32
  comm ^^^ base

/-- For `k : Fin 32`, the `GF(2)` Row-26 commutator defect vanishes iff `k ∈ {29, 30, 31}`. -/
theorem comm_defect_zero_iff :
    ∀ k : Fin 32, (row26Defect k.val == 0#32) = (k.val == 29 || k.val == 30 || k.val == 31) := by
  decide

/-- For the three unique `w(σ₀(σ₀(2^k))) = 2` rotations (`Q2b`: `k = 3, 4, 5`),
    the `GF(2)` Row-26 commutator defect has Hamming weight `4, 5, 6` (vs `0` at `k = 30`). -/
theorem q2b_comm_defect_weights :
    popcount32 (row26Defect 3) = 4 ∧
    popcount32 (row26Defect 4) = 5 ∧
    popcount32 (row26Defect 5) = 6 ∧
    popcount32 (row26Defect 30) = 0 := by
  decide

/-! ## Part 4: Same-CV Quiet-Head & Davies-Meyer `Δh` Barriers for `K[t+1]`-Shifted Schedules -/

theorem step0_common_cv_ne (cv : State) (k0 w0L w0R : BitVec 32) (hw : w0R ≠ w0L) :
    sha256Step k0 w0L cv ≠ sha256Step k0 w0R cv := by
  intro heq
  have ha := congrArg State.a heq
  simp only [sha256Step] at ha
  have hdiff : w0R = w0L := by grind
  exact hw hdiff

/-- For ANY common CV, BOTH signs `ΔW_9 ∈ {+2^30, -2^30}`, `ΔW_16 = ΔW_14 = 0`,
    and ANY common prefix `W[1..t]`, the `K[t+1]`-shifted skeleton forces `S_t^L ≠ S_t^R`
    for EVERY step `t ≥ 1` (ruling out any `first = 9` same-CV quiet-head transplant). -/
theorem kshift_same_cv_no_quiet_step9
    (cv : State) (k0 w0L w0R w1 w9L w9R w14 : BitVec 32)
    (kwTail : List (BitVec 32 × BitVec 32))
    (hdw9 : w9R - w9L = 0x40000000#32 ∨ w9R - w9L = 0xc0000000#32)
    (h16 : s1 w14 + w9R + s0 w1 + w0R = s1 w14 + w9L + s0 w1 + w0L) :
    let s1L := sha256Step k0 w0L cv
    let s1R := sha256Step k0 w0R cv
    s1L ≠ s1R ∧
    sha256Run kwTail s1L ≠ sha256Run kwTail s1R := by
  dsimp only
  have hwne : w0R ≠ w0L := by
    intro heq
    have h9 : w9R - w9L = 0#32 := by grind
    rcases hdw9 with hpos | hneg
    · rw [h9] at hpos; exact absurd hpos (by decide)
    · rw [h9] at hneg; exact absurd hneg (by decide)
  have hs1 : sha256Step k0 w0L cv ≠ sha256Step k0 w0R cv :=
    step0_common_cv_ne cv k0 w0L w0R hwne
  refine ⟨hs1, ?_⟩
  intro hrun
  exact hs1 (sha256_run_injective kwTail hrun)

/-- Canceling `ΔW_0 = -ΔW_9` at step 0 via free-start `h_0` (holding `a..g` equal)
    uniquely forces `h_0^R - h_0^L = ΔW_9 ≠ 0`, so Davies-Meyer feed-forward `S_R.h + cv.h`
    still differs across the two lanes even when `S_R^L = S_R^R`. -/
theorem kshift_free_start_step0_forces_dh
    (a b c d e f g h0L h0R k0 w0L w0R w1 w9L w9R w14 sRh : BitVec 32)
    (hdw9 : w9R - w9L = 0x40000000#32 ∨ w9R - w9L = 0xc0000000#32)
    (h16 : s1 w14 + w9R + s0 w1 + w0R = s1 w14 + w9L + s0 w1 + w0L)
    (hStep0 : sha256Step k0 w0L { a, b, c, d, e, f, g, h := h0L } =
              sha256Step k0 w0R { a, b, c, d, e, f, g, h := h0R }) :
    (h0R - h0L = w9R - w9L) ∧ (sRh + h0L ≠ sRh + h0R) := by
  have ha := congrArg State.a hStep0
  simp only [sha256Step] at ha
  have hdh : h0R - h0L = w9R - w9L := by grind
  refine ⟨hdh, ?_⟩
  intro hdm
  have h0 : h0R - h0L = 0#32 := by grind
  rw [h0] at hdh
  rcases hdw9 with hpos | hneg
  · rw [← hdh] at hpos; exact absurd hpos (by decide)
  · rw [← hdh] at hneg; exact absurd hneg (by decide)

end Sha256AlgebraicBarriers

#print axioms Sha256AlgebraicBarriers.sha256_step_left_inv
#print axioms Sha256AlgebraicBarriers.sha256_step_injective
#print axioms Sha256AlgebraicBarriers.sha256_run_injective
#print axioms Sha256AlgebraicBarriers.sha256_backward_left_inverse
#print axioms Sha256AlgebraicBarriers.sha256_backward_right_inverse
#print axioms Sha256AlgebraicBarriers.sha256_ae_derived_invariant
#print axioms Sha256AlgebraicBarriers.sha256_quiet_tail_iff
#print axioms Sha256AlgebraicBarriers.sigma0_cyclic_equivariant
#print axioms Sha256AlgebraicBarriers.sigma1_cyclic_equivariant
#print axioms Sha256AlgebraicBarriers.ch32_cyclic_equivariant
#print axioms Sha256AlgebraicBarriers.maj32_cyclic_equivariant
#print axioms Sha256AlgebraicBarriers.add32_breaks_cyclic_equivariance
#print axioms Sha256AlgebraicBarriers.comm_defect_zero_iff
#print axioms Sha256AlgebraicBarriers.q2b_comm_defect_weights
#print axioms Sha256AlgebraicBarriers.kshift_same_cv_no_quiet_step9
#print axioms Sha256AlgebraicBarriers.kshift_free_start_step0_forces_dh
