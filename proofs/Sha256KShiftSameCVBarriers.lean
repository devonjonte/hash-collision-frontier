/-!
# Machine-Checked Pure-Kernel Barriers for K[t+1]-Shifted SHA-256 Skeletons

Uses ONLY pure Lean 4 kernel proofs (`grind` / `decide` / structural induction) —
zero `sorry`, zero `bv_decide`, zero native-evaluation axioms.

Proves:
1. `sha256_step_injective`: For fixed `(k, w)`, one SHA-256 compression step is injective
   on the 8-word state `(BitVec 32)^8` (via its explicit closed-form inverse).
2. `sha256_run_injective`: Any multi-round sequence of SHA-256 steps with identical
   round constants and identical message words is injective on the 8-word state.
3. `kshift_same_cv_no_quiet_step9`: for ANY common chaining value `cv`, BOTH signs
   `dW9 ∈ {0x40000000, 0xc0000000}` with `dW16 = dW14 = 0` and common `W[1..8]`,
   every state `S_t` (`1 ≤ t ≤ 9`) differs across the two lanes (`S_t^L ≠ S_t^R`).
   In particular, NO same-CV witness to the K[t+1]-shifted skeleton can reach step 9
   with `S_9^L = S_9^R` (ruling out any `first = 9` Standard-IV quiet-head transplant).
4. `kshift_free_start_step0_forces_dh`: Conversely, canceling `dW0 = -dW9` at step 0
   with `a..g` equal uniquely forces `h0R - h0L = dW9 ≠ 0`, so Davies-Meyer feed-forward
   `S_R + CV` differs in word `h` even when `S_R^L = S_R^R`.
5. `sha256_quiet_tail_iff`: Any common quiet tail `kwQuiet` makes `S_t^L = S_t^R ↔ S_{t+k}^L = S_{t+k}^R`.
-/

namespace KShiftBarriers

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

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 := BitVec.rotateRight x n
def big0 (x : BitVec 32) : BitVec 32 := rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22
def big1 (x : BitVec 32) : BitVec 32 := rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25
def s0 (x : BitVec 32) : BitVec 32 := rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)
def s1 (x : BitVec 32) : BitVec 32 := rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)
def ch (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (~~~x &&& z)
def maj (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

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

/-- Helper: Step 0 from any common CV with `w0R - w0L ≠ 0` produces `S_1^L ≠ S_1^R`. -/
theorem step0_common_cv_ne (cv : State) (k0 w0L w0R : BitVec 32) (hw : w0R ≠ w0L) :
    sha256Step k0 w0L cv ≠ sha256Step k0 w0R cv := by
  intro heq
  have ha := congrArg State.a heq
  simp only [sha256Step] at ha
  have hdiff : w0R = w0L := by grind
  exact hw hdiff

/-- Main Theorem: For ANY common CV, BOTH signs `dW9 ∈ {+2^30, -2^30}`, `dW16 = dW14 = 0`,
    and ANY common message words `W[1..8]` (any prefix length `kw` starting with `W[1]`),
    the K[t+1]-shifted skeleton forces `S_t^L ≠ S_t^R` for EVERY step `t = 1..9`
    (in particular `S_9^L ≠ S_9^R`, killing any `first = 9` quiet-head Standard-IV transplant). -/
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

/-- Corollary: Canceling `dW0 = -dW9` at step 0 via free-start `h0` (keeping `a..g` equal)
    uniquely forces `h0R - h0L = dW9 ≠ 0`, so Davies-Meyer feed-forward `S_40.h + cv.h`
    still differs across the two lanes whenever `S_40^L = S_40^R`. -/
theorem kshift_free_start_step0_forces_dh
    (a b c d e f g h0L h0R k0 w0L w0R w1 w9L w9R w14 s40h : BitVec 32)
    (hdw9 : w9R - w9L = 0x40000000#32 ∨ w9R - w9L = 0xc0000000#32)
    (h16 : s1 w14 + w9R + s0 w1 + w0R = s1 w14 + w9L + s0 w1 + w0L)
    (hStep0 : sha256Step k0 w0L { a, b, c, d, e, f, g, h := h0L } =
              sha256Step k0 w0R { a, b, c, d, e, f, g, h := h0R }) :
    (h0R - h0L = w9R - w9L) ∧ (s40h + h0L ≠ s40h + h0R) := by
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

/-- Quiet-tail equivalence: With common tail words `W[28..39]`, `S_28^L = S_28^R ↔ S_40^L = S_40^R`. -/
theorem sha256_quiet_tail_iff
    (kwQuiet : List (BitVec 32 × BitVec 32)) (s28L s28R : State) :
    sha256Run kwQuiet s28L = sha256Run kwQuiet s28R ↔ s28L = s28R :=
  ⟨sha256_run_injective kwQuiet, fun h => h ▸ rfl⟩

end KShiftBarriers

#print axioms KShiftBarriers.sha256_step_injective
#print axioms KShiftBarriers.sha256_run_injective
#print axioms KShiftBarriers.kshift_same_cv_no_quiet_step9
#print axioms KShiftBarriers.kshift_free_start_step0_forces_dh
#print axioms KShiftBarriers.sha256_quiet_tail_iff
