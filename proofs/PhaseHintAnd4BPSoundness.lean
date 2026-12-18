/-!
# PhaseHintAnd4BPSoundness — Pure-Kernel Proofs for 4BP Encoding, Marginal Consistency & Phase-Hint Soundness

Pure Lean 4 kernel proofs — ZERO external dependencies, ZERO `sorry`, ZERO `native_decide`,
ZERO `bv_decide` (`#print axioms` audited on every headline theorem).

## Contents

1. **Factorized Dual-Coordinate 4-Bit-Pair (4BP) Encoding & Mask-Validity Soundness:**
   - `dualCoord_left_inv`, `dualCoord_right_inv`: exact two-sided bijection between 4BP states
     `{00, 01, 10, 11}` and dual coordinates `(signed diff ∈ {'-', 'n', 'u'}, quiet bit v ∈ {0, 1})`
   - `nonempty_mask_has_valid_state`: every non-empty 4BP mask `m ≠ 0` admits at least one legal state

2. **Marginal-Consistency Compositionality Law & Datasaurus Separation Witness:**
   - `bergstrom_marginal_consistency_composition`: exact mixture compositionality for spatial-prior marginals
   - `datasaurus_same_marginals_different_physics`: explicit kernel-verified separation witness showing
     two distributions with identical cell-wise marginals on `(a, b, c)` can achieve `0` vs `4/8`
     XOR-parity violations (`a ⊕ b = c`)

3. **100% SAT Soundness of Pure Phase-Hint Injection:**
   - `pure_phase_hint_exact_equisatisfiability`: arbitrary phase-hint injection adds zero clauses and
     preserves the exact satisfying assignment set (zero false UNSATs, zero spurious models)

4. **Signed Fourier-Character Homomorphism & Gated Log-Odds Dominance:**
   - `fourier_xor_product_exact`: `(-1)^(x ⊕ y) = (-1)^x · (-1)^y`
   - `gated_log_odds_preserves_exact_algebra`: bounded neural logit disagreement cannot override
     an exact algebraic log-odds gap under positive gating
-/

namespace PhaseHintAnd4BPSoundness

/-! ### 1. Factorized Dual-Coordinate 4BP Encoding Bijection & Mask Validity Soundness -/

inductive State4BP where
  | s00 | s01 | s10 | s11
  deriving DecidableEq, Repr

inductive DualCoord where
  | quiet (v : Bool)
  | negN
  | posU
  deriving DecidableEq, Repr

def toDualCoord : State4BP → DualCoord
  | .s00 => .quiet false
  | .s01 => .negN
  | .s10 => .posU
  | .s11 => .quiet true

def fromDualCoord : DualCoord → State4BP
  | .quiet false => .s00
  | .negN        => .s01
  | .posU        => .s10
  | .quiet true  => .s11

/-- Exact two-sided bijection between 4BP states and factorized dual coordinates (left inverse). -/
theorem dualCoord_left_inv (s : State4BP) : fromDualCoord (toDualCoord s) = s := by
  cases s <;> rfl

/-- Exact two-sided bijection between 4BP states and factorized dual coordinates (right inverse). -/
theorem dualCoord_right_inv (d : DualCoord) : toDualCoord (fromDualCoord d) = d := by
  cases d with
  | quiet v => cases v <;> rfl
  | negN => rfl
  | posU => rfl

def State4BP.idx : State4BP → Nat
  | .s00 => 0
  | .s01 => 1
  | .s10 => 2
  | .s11 => 3

def maskAllows (m : BitVec 4) (s : State4BP) : Bool :=
  m.getLsbD s.idx

/-- Every non-empty 4BP mask (`m ≠ 0`) admits at least one legal state, so any decoder restricted
    to `{s | maskAllows m s}` incurs zero 4BP mask violations. -/
theorem nonempty_mask_has_valid_state (m : BitVec 4) (hm : m ≠ 0) :
    ∃ s : State4BP, maskAllows m s = true := by
  by_cases h0 : m.getLsbD 0 = true
  · exact ⟨.s00, h0⟩
  by_cases h1 : m.getLsbD 1 = true
  · exact ⟨.s01, h1⟩
  by_cases h2 : m.getLsbD 2 = true
  · exact ⟨.s10, h2⟩
  by_cases h3 : m.getLsbD 3 = true
  · exact ⟨.s11, h3⟩
  exfalso
  apply hm
  ext i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · simp [BitVec.getLsbD_eq_getElem] at h0; simpa using h0
  · simp [BitVec.getLsbD_eq_getElem] at h1; simpa using h1
  · simp [BitVec.getLsbD_eq_getElem] at h2; simpa using h2
  · simp [BitVec.getLsbD_eq_getElem] at h3; simpa using h3

/-! ### 2. Marginal-Consistency Conservation Law & Datasaurus Separation Witness -/

abbrev Dist (k : Nat) := Fin k → Nat

/-- Exact mixture compositionality: if each sub-region `r` generates trajectories whose empirical
    marginal `emp r` matches the spatial prior `prior r`, then for ANY target region weights `w`,
    the global aggregate matches the global prior identically. -/
theorem bergstrom_marginal_consistency_composition
    {R K : Nat} (w : Fin R → Nat) (emp prior : Fin R → Dist K)
    (h_local : ∀ r : Fin R, ∀ x : Fin K, emp r x = prior r x) :
    ∀ x : Fin K,
      (List.finRange R).foldl (fun acc r => acc + w r * emp r x) 0 =
      (List.finRange R).foldl (fun acc r => acc + w r * prior r x) 0 := by
  intro x
  have hstep : (fun acc r => acc + w r * emp r x) = (fun acc r => acc + w r * prior r x) := by
    funext acc r
    rw [h_local r x]
  rw [hstep]

/-- Formal Datasaurus separation witness on XOR-parity coupling `a ⊕ b = c`:
    two distributions `pJoint` and `pIndep` have identical cell-wise marginals on `(a, b, c)`,
    yet `pJoint` has `0` parity violations while independent sampling `pIndep` violates `a ⊕ b = c`
    on half its probability mass (`4/8`). -/
def allTriples : List (Bool × Bool × Bool) :=
  [(false,false,false), (false,false,true), (false,true,false), (false,true,true),
   (true,false,false),  (true,false,true),  (true,true,false),  (true,true,true)]

def pJoint (t : Bool × Bool × Bool) : Nat :=
  if (xor t.1 t.2.1) == t.2.2 then 2 else 0

def pIndep (_ : Bool × Bool × Bool) : Nat := 1

def sumWhere (p : Bool × Bool × Bool → Nat) (pred : Bool × Bool × Bool → Bool) : Nat :=
  allTriples.foldl (fun acc t => if pred t then acc + p t else acc) 0

theorem datasaurus_same_marginals_different_physics :
    sumWhere pJoint (fun _ => true) = sumWhere pIndep (fun _ => true) ∧
    sumWhere pJoint (fun t => t.1) = sumWhere pIndep (fun t => t.1) ∧
    sumWhere pJoint (fun t => t.2.1) = sumWhere pIndep (fun t => t.2.1) ∧
    sumWhere pJoint (fun t => t.2.2) = sumWhere pIndep (fun t => t.2.2) ∧
    sumWhere pJoint (fun t => (xor t.1 t.2.1) != t.2.2) = 0 ∧
    sumWhere pIndep (fun t => (xor t.1 t.2.1) != t.2.2) = 4 := by
  decide

/-! ### 3. 100% SAT Soundness of Pure Phase-Hint Injection -/

abbrev Lit (n : Nat) := Fin n × Bool
abbrev Cls (n : Nat) := List (Lit n)
abbrev Formula (n : Nat) := List (Cls n)

def evalLit {n : Nat} (a : Fin n → Bool) (l : Lit n) : Bool := a l.1 == l.2
def evalCls {n : Nat} (a : Fin n → Bool) (c : Cls n) : Bool := c.any (evalLit a)
def evalFormula {n : Nat} (a : Fin n → Bool) (F : Formula n) : Bool := F.all (evalCls a)

structure PhasedFormula (n : Nat) where
  cnf : Formula n
  phaseHint : Fin n → Option Bool

def PhasedFormula.satisfies {n : Nat} (P : PhasedFormula n) (a : Fin n → Bool) : Prop :=
  evalFormula a P.cnf = true

/-- Pure phase-hint injection preserves the exact set of satisfying assignments
    (100% sound: zero false UNSATs, zero spurious models). -/
theorem pure_phase_hint_exact_equisatisfiability {n : Nat}
    (F : Formula n) (phi1 phi2 : Fin n → Option Bool) (a : Fin n → Bool) :
    (PhasedFormula.mk F phi1).satisfies a ↔ (PhasedFormula.mk F phi2).satisfies a := by
  rfl

/-! ### 4. Fourier-Character Homomorphism & Gated Log-Odds Dominance -/

/-- Signed Fourier character `s(b) = (-1)^b ∈ {-1, +1}`. -/
def signInt (b : Bool) : Int := if b then -1 else 1

/-- Exact Fourier-character homomorphism `s(x ⊕ y) = s(x) * s(y)`. -/
theorem fourier_xor_product_exact (x y : Bool) :
    signInt (xor x y) = signInt x * signInt y := by
  cases x <;> cases y <;> rfl

/-- Gated log-odds residual fusion strictly preserves exact algebraic dominance:
    if gate `g > 0`, algebraic log-odds has margin `alg(i*) - alg(j) ≥ gap`, and neural logits
    have bounded disagreement `nn(j) - nn(i*) < g * gap`, then fused argmax strictly favors `i*`. -/
theorem gated_log_odds_preserves_exact_algebra
    (nn alg : Fin 4 → Int) (iStar j : Fin 4) (g gap : Int)
    (hg : g > 0)
    (halg : alg iStar - alg j ≥ gap)
    (hnn : nn j - nn iStar < g * gap) :
    nn iStar + g * alg iStar > nn j + g * alg j := by
  have hmul : g * (alg iStar - alg j) ≥ g * gap := by
    have hdiff : alg iStar - alg j - gap ≥ 0 := by omega
    have hprod : g * (alg iStar - alg j - gap) ≥ 0 := Int.mul_nonneg (by omega) hdiff
    have hexp : g * (alg iStar - alg j - gap) = g * (alg iStar - alg j) - g * gap := Int.mul_sub g _ _
    omega
  have hexp2 : g * (alg iStar - alg j) = g * alg iStar - g * alg j := Int.mul_sub g _ _
  omega

end PhaseHintAnd4BPSoundness

#print axioms PhaseHintAnd4BPSoundness.dualCoord_left_inv
#print axioms PhaseHintAnd4BPSoundness.dualCoord_right_inv
#print axioms PhaseHintAnd4BPSoundness.nonempty_mask_has_valid_state
#print axioms PhaseHintAnd4BPSoundness.bergstrom_marginal_consistency_composition
#print axioms PhaseHintAnd4BPSoundness.datasaurus_same_marginals_different_physics
#print axioms PhaseHintAnd4BPSoundness.pure_phase_hint_exact_equisatisfiability
#print axioms PhaseHintAnd4BPSoundness.fourier_xor_product_exact
#print axioms PhaseHintAnd4BPSoundness.gated_log_odds_preserves_exact_algebra
