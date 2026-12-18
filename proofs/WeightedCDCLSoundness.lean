/-!
# WeightedCDCLSoundness — Machine-Checked Pure-Kernel Soundness Proofs for Weighted CDCL

Machine-checked Lean 4 formal soundness proofs for Weighted CDCL + Optimistic Pruning
(Spallitta & Vardi, arXiv:2603.10236) adapted to exact integer millibit minimization
with disjoint-group admissible residual lower bounds, eager weight propagation,
greedy minimal weight-conflict clause learning, and monotone anytime bound tightening.

Zero external dependencies (pure Lean 4 core), zero `sorry`, zero `native_decide`,
zero `bv_decide`, `#print axioms` audited on every headline theorem.
-/

namespace WeightedCDCL

/-! ### Core Propositional Syntax and Exact Integer Cost Model -/

/-- A literal over `n` Boolean variables: `(v, true)` is `+v`, `(v, false)` is `¬v`. -/
abbrev Literal (n : Nat) := Fin n × Bool

/-- Negate a literal. -/
def Lit.neg {n : Nat} (l : Literal n) : Literal n := (l.1, !l.2)

/-- Evaluate a literal under a total assignment `η`. -/
def Lit.eval {n : Nat} (η : Fin n → Bool) (l : Literal n) : Bool :=
  η l.1 == l.2

/-- A clause is a disjunction of literals. -/
abbrev Clause (n : Nat) := List (Literal n)

/-- Evaluate a clause under a total assignment `η`. -/
def Clause.eval {n : Nat} (η : Fin n → Bool) (C : Clause n) : Bool :=
  C.any (Lit.eval η)

/-- A CNF formula is a conjunction of clauses. -/
abbrev CNF (n : Nat) := List (Clause n)

/-- Evaluate a CNF formula under a total assignment `η`. -/
def CNF.eval {n : Nat} (η : Fin n → Bool) (F : CNF n) : Bool :=
  F.all (Clause.eval η)

/-- Exact non-negative integer (millibit) literal cost function `c(v, b) ∈ ℕ`.
    Corresponds to `-⌊1000 · log₂ w(v, b)⌋` in Spallitta & Vardi Remark 1. -/
abbrev CostFn (n : Nat) := Fin n → Bool → Nat

/-- Minimum achievable cost `best(v) = min(c(v, true), c(v, false))` for variable `v`. -/
def bestCost {n : Nat} (c : CostFn n) (v : Fin n) : Nat :=
  min (c v true) (c v false)

/-- Non-negative excess cost (regret) of choosing literal `l`:
    `regret(v, b) = c(v, b) - best(v)`. -/
def regret {n : Nat} (c : CostFn n) (l : Literal n) : Nat :=
  c l.1 l.2 - bestCost c l.1

theorem bestCost_le {n : Nat} (c : CostFn n) (v : Fin n) (b : Bool) :
    bestCost c v ≤ c v b := by
  cases b with
  | true => exact Nat.min_le_left _ _
  | false => exact Nat.min_le_right _ _

theorem bestCost_add_regret {n : Nat} (c : CostFn n) (l : Literal n) :
    bestCost c l.1 + regret c l = c l.1 l.2 := by
  have h := bestCost_le c l.1 l.2
  unfold regret
  omega

/-- Sum of a list of natural numbers. -/
def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

theorem sumNat_append (xs ys : List Nat) : sumNat (xs ++ ys) = sumNat xs + sumNat ys := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih, Nat.add_assoc]

theorem sumNat_map_add {α : Type} (f g : α → Nat) (xs : List α) :
    sumNat (xs.map fun x => f x + g x) = sumNat (xs.map f) + sumNat (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [sumNat, ih]
    omega

theorem sumNat_map_le {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    sumNat (xs.map f) ≤ sumNat (xs.map g) := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have hx := h x (List.Mem.head _)
    have hxs := ih (fun y hy => h y (List.Mem.tail _ hy))
    simp [sumNat]
    omega

theorem sumNat_filter_partition {α : Type} (p : α → Bool) (f : α → Nat) (xs : List α) :
    sumNat ((xs.filter p).map f) + sumNat ((xs.filter fun x => !p x).map f) =
      sumNat (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x with
    | true =>
      simp [List.filter, hp, sumNat]
      omega
    | false =>
      simp [List.filter, hp, sumNat]
      omega

theorem sumNat_mem_le {α : Type} [DecidableEq α] (f : α → Nat) (xs : List α)
    (hnd : xs.Nodup) (ys : List α) (hsub : ∀ y ∈ ys, y ∈ xs) (hndy : ys.Nodup) :
    sumNat (ys.map f) ≤ sumNat (xs.map f) := by
  induction ys generalizing xs with
  | nil => simp [sumNat]
  | cons y ys ih =>
    have hndy' := List.nodup_cons.mp hndy
    have hy_in : y ∈ xs := hsub y (List.Mem.head _)
    have hsplit := List.mem_iff_append.mp hy_in
    rcases hsplit with ⟨xs₁, xs₂, rfl⟩
    have hxs_nd : (xs₁ ++ xs₂).Nodup := by
      have h1 := List.nodup_append.mp hnd
      have h2 := List.nodup_cons.mp h1.2.1
      refine List.nodup_append.mpr ⟨h1.1, h2.2, ?_⟩
      intro a ha b hb
      exact h1.2.2 a ha b (List.Mem.tail _ hb)
    have hsub' : ∀ z ∈ ys, z ∈ xs₁ ++ xs₂ := by
      intro z hz
      have hmem := hsub z (List.Mem.tail _ hz)
      have hne : z ≠ y := fun h => hndy'.1 (h ▸ hz)
      rcases List.mem_append.mp hmem with h1 | h2
      · exact List.mem_append.mpr (Or.inl h1)
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · exact List.mem_append.mpr (Or.inr h2')
    have hrec := ih (xs₁ ++ xs₂) hxs_nd hsub' hndy'.2
    simp only [List.map_cons, List.map_append, sumNat, sumNat_append] at hrec ⊢
    omega

theorem sumNat_eq_of_subset_eq {α : Type} [DecidableEq α] (f : α → Nat)
    (xs ys : List α) (hndx : xs.Nodup) (hndy : ys.Nodup)
    (hxy : ∀ x ∈ xs, x ∈ ys) (hyx : ∀ y ∈ ys, y ∈ xs) :
    sumNat (xs.map f) = sumNat (ys.map f) := by
  exact Nat.le_antisymm
    (sumNat_mem_le f ys hndy xs hxy hndx)
    (sumNat_mem_le f xs hndx ys hyx hndy)

/-- Total exact cost of a complete assignment `η : Fin n → Bool`. -/
def totalCost {n : Nat} (c : CostFn n) (η : Fin n → Bool) : Nat :=
  sumNat ((List.finRange n).map fun v => c v (η v))

/-- Global optimistic base cost `∑_v best(v)`. -/
def baseCost {n : Nat} (c : CostFn n) : Nat :=
  sumNat ((List.finRange n).map fun v => bestCost c v)

/-- Partial cost accumulated along a trail `μ`. -/
def partialCost {n : Nat} (c : CostFn n) (μ : List (Literal n)) : Nat :=
  sumNat (μ.map fun l => c l.1 l.2)

/-- Total regret accumulated along a trail `μ` (maintained in O(1) incremental integer arithmetic). -/
def totalRegret {n : Nat} (c : CostFn n) (μ : List (Literal n)) : Nat :=
  sumNat (μ.map fun l => regret c l)

/-- Whether variable `v` is assigned in trail `μ`. -/
def isAssigned {n : Nat} (μ : List (Literal n)) (v : Fin n) : Bool :=
  μ.any fun l => l.1 == v

/-- Optimistic per-variable residual lower bound over unassigned variables. -/
def residualLB {n : Nat} (c : CostFn n) (μ : List (Literal n)) : Nat :=
  sumNat (((List.finRange n).filter fun v => !isAssigned μ v).map fun v => bestCost c v)

/-- A trail is valid iff it assigns each variable at most once. -/
def ValidTrail {n : Nat} (μ : List (Literal n)) : Prop :=
  (μ.map Prod.fst).Nodup

/-- A total assignment `η` extends partial trail `μ` iff every literal in `μ` is true under `η`. -/
def Extends {n : Nat} (η : Fin n → Bool) (μ : List (Literal n)) : Prop :=
  ∀ l ∈ μ, Lit.eval η l = true

theorem Lit.eval_iff {n : Nat} (η : Fin n → Bool) (l : Literal n) :
    Lit.eval η l = true ↔ η l.1 = l.2 := by
  unfold Lit.eval
  exact beq_iff_eq

theorem Lit.eval_neg {n : Nat} (η : Fin n → Bool) (l : Literal n) :
    Lit.eval η (Lit.neg l) = !(Lit.eval η l) := by
  unfold Lit.eval Lit.neg
  cases η l.1 <;> cases l.2 <;> rfl

/-! ### Theorem 1: Exact Regret Identity (Drift-Free O(1) Integer Maintenance) -/

theorem mem_finRange_all {n : Nat} (v : Fin n) : v ∈ List.finRange n :=
  List.mem_finRange v

theorem nodup_finRange (n : Nat) : (List.finRange n).Nodup :=
  List.nodup_finRange n

theorem isAssigned_iff {n : Nat} (μ : List (Literal n)) (v : Fin n) :
    isAssigned μ v = true ↔ v ∈ μ.map Prod.fst := by
  unfold isAssigned
  simp [List.any_eq_true, List.mem_map]

/-- **Theorem 1 (Exact Additive Regret Identity):**
    For any valid partial trail `μ`,
    `partialCost c μ + residualLB c μ = baseCost c + totalRegret c μ`.
    Thus tracking `totalRegret` via `O(1)` integer `+= regret(l)` on assign and
    `-= regret(l)` on backtrack yields the exact Spallitta–Vardi optimistic bound
    with zero floating-point drift. -/
theorem partialCost_add_residualLB_eq {n : Nat} (c : CostFn n)
    (μ : List (Literal n)) (hvalid : ValidTrail μ) :
    partialCost c μ + residualLB c μ = baseCost c + totalRegret c μ := by
  have hpart :
      sumNat (((List.finRange n).filter (isAssigned μ)).map fun v => bestCost c v) +
      residualLB c μ = baseCost c := by
    exact sumNat_filter_partition (isAssigned μ) (bestCost c) (List.finRange n)
  have hbase_eq :
      sumNat (((List.finRange n).filter (isAssigned μ)).map fun v => bestCost c v) =
      sumNat ((μ.map Prod.fst).map fun v => bestCost c v) := by
    apply sumNat_eq_of_subset_eq
    · exact (nodup_finRange n).filter _
    · exact hvalid
    · intro x hx
      have hf := List.mem_filter.mp hx
      exact (isAssigned_iff μ x).mp hf.2
    · intro x hx
      exact List.mem_filter.mpr ⟨mem_finRange_all x, (isAssigned_iff μ x).mpr hx⟩
  have hpc : partialCost c μ =
      sumNat ((μ.map Prod.fst).map fun v => bestCost c v) + totalRegret c μ := by
    unfold partialCost totalRegret
    have hmap : (μ.map fun l => c l.1 l.2) =
        μ.map (fun l => bestCost c l.1 + regret c l) := by
      congr 1
      funext l
      exact (bestCost_add_regret c l).symm
    rw [hmap, sumNat_map_add, List.map_map]
    rfl
  omega

/-- O(1) incremental assign update on `totalRegret`. -/
theorem totalRegret_cons {n : Nat} (c : CostFn n) (l : Literal n) (μ : List (Literal n)) :
    totalRegret c (l :: μ) = regret c l + totalRegret c μ := rfl

/-! ### Theorem 2: Optimistic Residual Pruning Soundness (Spallitta–Vardi Prop. 1) -/

private theorem totalRegret_eq_map_eval {n : Nat} (c : CostFn n)
    (η : Fin n → Bool) (μ : List (Literal n)) (hext : Extends η μ) :
    totalRegret c μ = sumNat ((μ.map Prod.fst).map fun v => regret c (v, η v)) := by
  unfold totalRegret
  rw [List.map_map]
  congr 1
  induction μ with
  | nil => rfl
  | cons l rest ih =>
    have hl : η l.1 = l.2 := (Lit.eval_iff η l).mp (hext l (List.Mem.head _))
    have hrest := ih (fun l' hl' => hext l' (List.Mem.tail _ hl'))
    simp only [List.map_cons, Function.comp_apply, hrest]
    congr 1
    rcases l with ⟨v, b⟩
    simp only at hl ⊢
    rw [hl]

/-- Every total extension `η` of a valid partial trail `μ` has `totalCost c η` at least
    `baseCost c + totalRegret c μ` (and equivalently `partialCost c μ + residualLB c μ`). -/
theorem baseCost_add_totalRegret_le_totalCost {n : Nat} (c : CostFn n)
    (μ : List (Literal n)) (hvalid : ValidTrail μ)
    (η : Fin n → Bool) (hext : Extends η μ) :
    baseCost c + totalRegret c μ ≤ totalCost c η := by
  have hsplit : totalCost c η =
      baseCost c + sumNat ((List.finRange n).map fun v => regret c (v, η v)) := by
    unfold totalCost baseCost
    have hmap : ((List.finRange n).map fun v => c v (η v)) =
        (List.finRange n).map (fun v => bestCost c v + regret c (v, η v)) := by
      congr 1
      funext v
      exact (bestCost_add_regret c (v, η v)).symm
    rw [hmap, sumNat_map_add]
  rw [hsplit, totalRegret_eq_map_eval c η μ hext]
  have hle := sumNat_mem_le (fun v => regret c (v, η v)) (List.finRange n)
    (nodup_finRange n) (μ.map Prod.fst) (fun v _ => mem_finRange_all v) hvalid
  omega

/-- Corollary: `partialCost c μ + residualLB c μ ≤ totalCost c η`. -/
theorem partialCost_add_residualLB_le_totalCost {n : Nat} (c : CostFn n)
    (μ : List (Literal n)) (hvalid : ValidTrail μ)
    (η : Fin n → Bool) (hext : Extends η μ) :
    partialCost c μ + residualLB c μ ≤ totalCost c η := by
  rw [partialCost_add_residualLB_eq c μ hvalid]
  exact baseCost_add_totalRegret_le_totalCost c μ hvalid η hext

/-- General admissibility predicate for any residual lower bound `lb` with respect to CNF `F`. -/
def IsAdmissibleLB {n : Nat} (F : CNF n) (c : CostFn n)
    (lb : List (Literal n) → Nat) : Prop :=
  ∀ μ : List (Literal n), ValidTrail μ →
    ∀ η : Fin n → Bool, F.eval η = true → Extends η μ →
      partialCost c μ + lb μ ≤ totalCost c η

/-- The standard per-variable optimistic residual bound `residualLB` is unconditionally admissible. -/
theorem residualLB_admissible {n : Nat} (F : CNF n) (c : CostFn n) :
    IsAdmissibleLB F c (residualLB c) := by
  intro μ hvalid η _ hext
  exact partialCost_add_residualLB_le_totalCost c μ hvalid η hext

/-- **Theorem 2 (Optimistic Residual Pruning Soundness):**
    If `lb` is admissible for `(F, c)` and `partialCost c μ + lb μ > budget`,
    then NO satisfying extension `η` of `μ` has `totalCost c η ≤ budget`. -/
theorem optimistic_pruning_sound {n : Nat} (F : CNF n) (c : CostFn n)
    (lb : List (Literal n) → Nat) (hadm : IsAdmissibleLB F c lb)
    (μ : List (Literal n)) (hvalid : ValidTrail μ) (budget : Nat)
    (hgt : partialCost c μ + lb μ > budget) :
    ∀ η : Fin n → Bool, F.eval η = true → Extends η μ → ¬(totalCost c η ≤ budget) := by
  intro η hF hext hle
  have hlb := hadm μ hvalid η hF hext
  omega

/-! ### Theorem 3: Disjoint-Group Admissible Lower Bounds (Active-Word / AtLeast-1 Groups) -/

/-- A variable group `G : List (Fin n)` with an AtLeast-1 constraint `∃ v ∈ G, η v = true`. -/
def GroupAtLeastOne {n : Nat} (G : List (Fin n)) (η : Fin n → Bool) : Prop :=
  ∃ v ∈ G, η v = true

/-- Minimum positive-polarity regret among variables in `G` that are not falsified in `μ`.
    Returns `0` if either (a) some variable in `G` is already assigned `true` in `μ`,
    or (b) no non-falsified variable remains in `G`. -/
def minListNat : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: rest => min x (minListNat (y :: rest))

theorem minListNat_le_of_mem {xs : List Nat} {x : Nat} (hx : x ∈ xs) :
    minListNat xs ≤ x := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases hx with
      | head => exact Nat.le_refl _
      | tail _ h => cases h
    | cons b rest' =>
      cases hx with
      | head => exact Nat.min_le_left _ _
      | tail _ htail =>
        exact Nat.le_trans (Nat.min_le_right _ _) (ih htail)

def groupHasTrue {n : Nat} (μ : List (Literal n)) (G : List (Fin n)) : Bool :=
  G.any fun v => μ.any fun l => l.1 == v && l.2 == true

def groupUnfalsified {n : Nat} (μ : List (Literal n)) (G : List (Fin n)) : List (Fin n) :=
  G.filter fun v => !(μ.any fun l => l.1 == v && l.2 == false)

/-- Admissible group residual lower bound for an AtLeast-1 group `G`:
    if no literal in `G` is assigned `true` in `μ`, every model extending `μ` must set
    some non-falsified `v ∈ G` to `true`, paying at least `min_{v ∈ avail(G)} regret(v, true)`. -/
def groupResidualLB {n : Nat} (c : CostFn n) (μ : List (Literal n)) (G : List (Fin n)) : Nat :=
  if groupHasTrue μ G then 0
  else minListNat ((groupUnfalsified μ G).map fun v => regret c (v, true))

/-- Key single-group lemma: for any `η` extending `μ` and satisfying `GroupAtLeastOne G η`,
    there is an unassigned variable `v ∈ G` (when `¬groupHasTrue μ G`) with
    `groupResidualLB c μ G ≤ regret c (v, η v)`. -/
theorem groupResidualLB_witness {n : Nat} (c : CostFn n)
    (μ : List (Literal n)) (G : List (Fin n))
    (η : Fin n → Bool) (hext : Extends η μ) (hG : GroupAtLeastOne G η)
    (hno : groupHasTrue μ G = false) :
    ∃ v ∈ G, !isAssigned μ v = true ∧ groupResidualLB c μ G ≤ regret c (v, η v) := by
  rcases hG with ⟨v, hvG, hv_true⟩
  have hnot_false : (μ.any fun l => l.1 == v && l.2 == false) = false := by
    cases h : μ.any (fun l => l.1 == v && l.2 == false) with
    | false => rfl
    | true =>
      rcases List.any_eq_true.mp h with ⟨l, hlμ, hcond⟩
      have hev := (Lit.eval_iff η l).mp (hext l hlμ)
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨hl1, hl2⟩
      rw [hl1, hv_true, hl2] at hev
      cases hev
  have hnot_true : (μ.any fun l => l.1 == v && l.2 == true) = false := by
    cases h : μ.any (fun l => l.1 == v && l.2 == true) with
    | false => rfl
    | true =>
      have hgt : groupHasTrue μ G = true :=
        List.any_eq_true.mpr ⟨v, hvG, h⟩
      rw [hno] at hgt
      cases hgt
  have hunass : isAssigned μ v = false := by
    cases h : isAssigned μ v with
    | false => rfl
    | true =>
      unfold isAssigned at h
      rcases List.any_eq_true.mp h with ⟨l, hlμ, hl1⟩
      have hl1' : l.1 = v := beq_iff_eq.mp hl1
      cases hb : l.2 with
      | true =>
        have ht : (μ.any fun l => l.1 == v && l.2 == true) = true :=
          List.any_eq_true.mpr ⟨l, hlμ, by simp [hl1', hb]⟩
        rw [hnot_true] at ht
        cases ht
      | false =>
        have hf : (μ.any fun l => l.1 == v && l.2 == false) = true :=
          List.any_eq_true.mpr ⟨l, hlμ, by simp [hl1', hb]⟩
        rw [hnot_false] at hf
        cases hf
  have hv_unf : v ∈ groupUnfalsified μ G := by
    unfold groupUnfalsified
    exact List.mem_filter.mpr ⟨hvG, by rw [hnot_false]; rfl⟩
  refine ⟨v, hvG, by simp [hunass], ?_⟩
  unfold groupResidualLB
  rw [hno]
  simp only [Bool.false_eq_true, ↓reduceIte, hv_true]
  exact minListNat_le_of_mem (List.mem_map.mpr ⟨v, hv_unf, rfl⟩)

/-- Helper: pairwise variable-disjointness of AtLeast-1 groups. -/
def PairwiseDisjoint {α : Type} : List (List α) → Prop
  | [] => True
  | G :: Gs => (∀ v ∈ G, ∀ G' ∈ Gs, v ∉ G') ∧ PairwiseDisjoint Gs

/-- Sum of `groupResidualLB` over a list of variable-disjoint groups. -/
def totalGroupLB {n : Nat} (c : CostFn n) (μ : List (Literal n)) (Gs : List (List (Fin n))) : Nat :=
  sumNat (Gs.map fun G => groupResidualLB c μ G)

/-- Auxiliary lemma: given a list of pairwise-disjoint groups `Gs` and a list `U` of distinct
    unassigned variables, if every group `G ∈ Gs` with `groupHasTrue = false` has a witness `v ∈ G`
    in `U`, then `totalGroupLB c μ Gs ≤ sumNat (U.map f)`. -/
private theorem totalGroupLB_le_unassigned_sum {n : Nat} (c : CostFn n)
    (μ : List (Literal n)) (η : Fin n → Bool) (hext : Extends η μ) :
    ∀ (Gs : List (List (Fin n))) (U : List (Fin n)),
      PairwiseDisjoint Gs →
      (∀ G ∈ Gs, GroupAtLeastOne G η) →
      U.Nodup →
      (∀ G ∈ Gs, ∀ v ∈ G, !isAssigned μ v = true → v ∈ U) →
      totalGroupLB c μ Gs ≤ sumNat (U.map fun v => regret c (v, η v))
  | [], U, _, _, _, _ => by simp [totalGroupLB, sumNat]
  | G :: Gs, U, ⟨hdisj_G, hdisj_rest⟩, hallG, hUnd, hUcov => by
    simp only [totalGroupLB, List.map_cons, sumNat]
    cases hht : groupHasTrue μ G with
    | true =>
      have hg0 : groupResidualLB c μ G = 0 := by simp [groupResidualLB, hht]
      rw [hg0, Nat.zero_add]
      exact totalGroupLB_le_unassigned_sum c μ η hext Gs U hdisj_rest
        (fun G' hG' => hallG G' (List.Mem.tail _ hG')) hUnd
        (fun G' hG' v hv hu => hUcov G' (List.Mem.tail _ hG') v hv hu)
    | false =>
      have hG_sat := hallG G (List.Mem.head _)
      rcases groupResidualLB_witness c μ G η hext hG_sat hht with ⟨v, hvG, hvU_flag, hv_le⟩
      have hv_in_U : v ∈ U := hUcov G (List.Mem.head _) v hvG hvU_flag
      rcases List.mem_iff_append.mp hv_in_U with ⟨U₁, U₂, rfl⟩
      have hU'_nd : (U₁ ++ U₂).Nodup := by
        have h1 := List.nodup_append.mp hUnd
        have h2 := List.nodup_cons.mp h1.2.1
        refine List.nodup_append.mpr ⟨h1.1, h2.2, ?_⟩
        intro a ha b hb
        exact h1.2.2 a ha b (List.Mem.tail _ hb)
      have hU'_cov : ∀ G' ∈ Gs, ∀ w ∈ G', !isAssigned μ w = true → w ∈ U₁ ++ U₂ := by
        intro G' hG' w hwG' hwu
        have hw_in : w ∈ U₁ ++ v :: U₂ := hUcov G' (List.Mem.tail _ hG') w hwG' hwu
        have hne : w ≠ v := fun h => hdisj_G v hvG G' hG' (h ▸ hwG')
        rcases List.mem_append.mp hw_in with h1 | h2
        · exact List.mem_append.mpr (Or.inl h1)
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact List.mem_append.mpr (Or.inr h2')
      have hrec := totalGroupLB_le_unassigned_sum c μ η hext Gs (U₁ ++ U₂) hdisj_rest
        (fun G' hG' => hallG G' (List.Mem.tail _ hG')) hU'_nd hU'_cov
      unfold totalGroupLB at hrec
      simp only [List.map_append, List.map_cons, sumNat, sumNat_append] at hrec ⊢
      omega

/-- **Theorem 3 (Disjoint-Group Admissible Lower Bound Soundness):**
    For any valid trail `μ` and any collection of pairwise variable-disjoint AtLeast-1 groups `Gs`
    satisfied by `η`,
    `baseCost c + totalRegret c μ + totalGroupLB c μ Gs ≤ totalCost c η`
    (equivalently `partialCost c μ + (residualLB c μ + totalGroupLB c μ Gs) ≤ totalCost c η`). -/
theorem disjoint_group_lb_sound {n : Nat} (c : CostFn n)
    (Gs : List (List (Fin n))) (hdisj : PairwiseDisjoint Gs)
    (μ : List (Literal n)) (hvalid : ValidTrail μ)
    (η : Fin n → Bool) (hext : Extends η μ)
    (hallG : ∀ G ∈ Gs, GroupAtLeastOne G η) :
    baseCost c + totalRegret c μ + totalGroupLB c μ Gs ≤ totalCost c η := by
  have hsplit : totalCost c η =
      baseCost c + sumNat ((List.finRange n).map fun v => regret c (v, η v)) := by
    unfold totalCost baseCost
    have hmap : ((List.finRange n).map fun v => c v (η v)) =
        (List.finRange n).map (fun v => bestCost c v + regret c (v, η v)) := by
      congr 1; funext v; exact (bestCost_add_regret c (v, η v)).symm
    rw [hmap, sumNat_map_add]
  have hpart := sumNat_filter_partition (isAssigned μ) (fun v => regret c (v, η v)) (List.finRange n)
  have hass_eq :
      sumNat (((List.finRange n).filter (isAssigned μ)).map fun v => regret c (v, η v)) =
      totalRegret c μ := by
    have h1 :
        sumNat (((List.finRange n).filter (isAssigned μ)).map fun v => regret c (v, η v)) =
        sumNat ((μ.map Prod.fst).map fun v => regret c (v, η v)) := by
      apply sumNat_eq_of_subset_eq
      · exact (nodup_finRange n).filter _
      · exact hvalid
      · intro x hx
        exact (isAssigned_iff μ x).mp (List.mem_filter.mp hx).2
      · intro x hx
        exact List.mem_filter.mpr ⟨mem_finRange_all x, (isAssigned_iff μ x).mpr hx⟩
    rw [h1, ← totalRegret_eq_map_eval c η μ hext]
  have hunass_le := totalGroupLB_le_unassigned_sum c μ η hext Gs
    ((List.finRange n).filter fun v => !isAssigned μ v) hdisj hallG
    ((nodup_finRange n).filter _)
    (fun _ _ v _ hu => List.mem_filter.mpr ⟨mem_finRange_all v, hu⟩)
  omega

/-! ### Theorem 4: Greedy Minimal Weight-Conflict Clause & Eager Propagation Soundness -/

/-- The weight-conflict clause `⋁_{l ∈ S} ¬l` blocking the simultaneous assignment of `S`. -/
def conflictClause {n : Nat} (S : List (Literal n)) : Clause n :=
  S.map Lit.neg

theorem conflictClause_false_iff {n : Nat} (η : Fin n → Bool) (S : List (Literal n)) :
    Clause.eval η (conflictClause S) = false ↔ Extends η S := by
  unfold Clause.eval conflictClause Extends
  induction S with
  | nil => simp
  | cons l rest ih =>
    simp only [List.map_cons, List.any_cons, Bool.or_eq_false_iff, Lit.eval_neg,
      Bool.not_eq_false', List.mem_cons, forall_eq_or_imp]
    rw [ih]

/-- **Theorem 4A (Greedy Minimal Weight-Conflict Clause Soundness — Spallitta–Vardi Prop. 2):**
    For ANY valid literal subset `S` (in particular, any greedy minimal prefix of assigned
    positive-regret literals sorted by descending regret) whose lower bound exceeds `budget`
    (`baseCost c + totalRegret c S + totalGroupLB c S Gs > budget`),
    the learned clause `C_w = ⋁_{l ∈ S} ¬l` is satisfied by EVERY model `η` of `F` with
    `totalCost c η ≤ budget` (satisfying the AtLeast-1 groups `Gs`). -/
theorem weight_conflict_clause_sound {n : Nat} (c : CostFn n)
    (Gs : List (List (Fin n))) (hdisj : PairwiseDisjoint Gs)
    (S : List (Literal n)) (hvalid : ValidTrail S) (budget : Nat)
    (hgt : baseCost c + totalRegret c S + totalGroupLB c S Gs > budget) :
    ∀ η : Fin n → Bool,
      (∀ G ∈ Gs, GroupAtLeastOne G η) →
      totalCost c η ≤ budget →
      Clause.eval η (conflictClause S) = true := by
  intro η hallG hcost
  cases hev : Clause.eval η (conflictClause S) with
  | true => rfl
  | false =>
    have hext : Extends η S := (conflictClause_false_iff η S).mp hev
    have hlb := disjoint_group_lb_sound c Gs hdisj S hvalid η hext hallG
    omega

/-- Specialization to pure per-variable optimistic pruning (`Gs = []`), directly matching
    Spallitta & Vardi Proposition 2 without any group constraints. -/
theorem greedy_conflict_clause_sound_pure {n : Nat} (c : CostFn n)
    (S : List (Literal n)) (hvalid : ValidTrail S) (budget : Nat)
    (hgt : baseCost c + totalRegret c S > budget) :
    ∀ η : Fin n → Bool, totalCost c η ≤ budget → Clause.eval η (conflictClause S) = true := by
  intro η hcost
  have h := weight_conflict_clause_sound c [] trivial S hvalid budget (by simpa [totalGroupLB, sumNat] using hgt) η
    (fun _ hm => nomatch hm) hcost
  exact h

/-- **Theorem 4B (Eager Weight-Propagation Reason Clause Soundness):**
    If `S` is a valid partial trail not assigning `l.1`, and `l` alone pushes the optimistic
    lower bound strictly above `budget` (`baseCost c + totalRegret c S + regret c l > budget`),
    then the reason clause `(Lit.neg l) :: conflictClause S` forcing `¬l` via IPASIR-UP
    `cb_propagate` is satisfied by EVERY assignment `η` with `totalCost c η ≤ budget`. -/
theorem eager_propagation_reason_sound {n : Nat} (c : CostFn n)
    (S : List (Literal n)) (hvalid : ValidTrail S)
    (l : Literal n) (hfresh : l.1 ∉ S.map Prod.fst) (budget : Nat)
    (hgt : baseCost c + totalRegret c S + regret c l > budget) :
    ∀ η : Fin n → Bool, totalCost c η ≤ budget →
      Clause.eval η (Lit.neg l :: conflictClause S) = true := by
  have hvalid' : ValidTrail (l :: S) := List.nodup_cons.mpr ⟨hfresh, hvalid⟩
  have hgt' : baseCost c + totalRegret c (l :: S) > budget := by
    rw [totalRegret_cons]
    omega
  exact greedy_conflict_clause_sound_pure c (l :: S) hvalid' budget hgt'

/-! ### Theorem 5: Anytime Monotone Branch-and-Bound Tightening Soundness -/

/-- A clause `C` is `budget`-sound for `(F, c)` if it preserves every model of `F` of cost `≤ budget`. -/
def BudgetSound {n : Nat} (F : CNF n) (c : CostFn n) (budget : Nat) (C : Clause n) : Prop :=
  ∀ η : Fin n → Bool, F.eval η = true → totalCost c η ≤ budget → Clause.eval η C = true

/-- **Theorem 5 (Monotone Bound Tightening Preserves Learned Clauses):**
    Whenever the anytime branch-and-bound budget tightens (`budget₂ ≤ budget₁`, e.g.,
    `budget ← best_found - 1`), every previously learned structural or weight-conflict clause
    that was `budget₁`-sound remains `budget₂`-sound — so the solver NEVER needs to purge
    learned clauses or restart from scratch. -/
theorem budgetSound_mono {n : Nat} (F : CNF n) (c : CostFn n)
    {budget₁ budget₂ : Nat} (hle : budget₂ ≤ budget₁)
    {C : Clause n} (hs : BudgetSound F c budget₁ C) :
    BudgetSound F c budget₂ C := by
  intro η hF hcost
  exact hs η hF (Nat.le_trans hcost hle)

/-! ### Theorem 6: Weight-Irrelevant Variable Partition (Spallitta–Vardi Section 3.4) -/

/-- **Theorem 6 (Zero Regret for Weight-Irrelevant / Tseitin Auxiliary Variables):**
    If both polarities of variable `v` have equal cost (`c v true = c v false`), then
    `regret c (v, b) = 0` for both `b : Bool`. Hence omitting weight-irrelevant Tseitin
    variables from IPASIR-UP observation leaves `totalRegret` and all pruning bounds exact. -/
theorem regret_eq_zero_of_irrelevant {n : Nat} (c : CostFn n) (v : Fin n)
    (hirr : c v true = c v false) (b : Bool) :
    regret c (v, b) = 0 := by
  unfold regret bestCost
  simp only [hirr, Nat.min_self]
  cases b with
  | true => simp [hirr]
  | false => simp

/-! ### Non-Vacuity Concrete Witness Check (Executed in Lean Kernel via `decide`) -/

private def sampleCost : CostFn 4
  | ⟨0, _⟩, true => 3000 | ⟨0, _⟩, false => 0
  | ⟨1, _⟩, true => 4000 | ⟨1, _⟩, false => 0
  | ⟨2, _⟩, true => 1000 | ⟨2, _⟩, false => 0
  | ⟨3, _⟩, true => 500  | ⟨3, _⟩, false => 500 -- weight-irrelevant auxiliary

theorem witness_sample_checks :
    baseCost sampleCost = 500 ∧
    regret sampleCost (⟨3, by decide⟩, true) = 0 ∧
    regret sampleCost (⟨3, by decide⟩, false) = 0 ∧
    baseCost sampleCost + totalRegret sampleCost [(⟨1, by decide⟩, true), (⟨0, by decide⟩, true)] = 7500 ∧
    groupResidualLB sampleCost [(⟨2, by decide⟩, false)] [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] = 3000 := by
  decide

end WeightedCDCL

-- Axiom audit on every main theorem: standard Lean axioms only (zero sorryAx).
#print axioms WeightedCDCL.partialCost_add_residualLB_eq
#print axioms WeightedCDCL.optimistic_pruning_sound
#print axioms WeightedCDCL.disjoint_group_lb_sound
#print axioms WeightedCDCL.weight_conflict_clause_sound
#print axioms WeightedCDCL.greedy_conflict_clause_sound_pure
#print axioms WeightedCDCL.eager_propagation_reason_sound
#print axioms WeightedCDCL.budgetSound_mono
#print axioms WeightedCDCL.regret_eq_zero_of_irrelevant
#print axioms WeightedCDCL.witness_sample_checks
