/-!
# SolverArenaSoundness — Pure-Kernel Formal Guarantees for Solver Portfolios, Curricula, Elo/Fisher Rating, Priority Filters, and Bit-Slice Modular Addition

Self-contained Lean 4 core proofs (zero Mathlib, zero external dependencies, zero `sorry`,
zero `native_decide`, zero `bv_decide`, `#print axioms` audited on headline theorems).

## Contents

1. **Integer & Ordered-Field Elo Conservation and Monotonicity:**
   - Exact zero-sum conservation (`elo_zero_sum`, `eloStep_zero_sum`, `elo_zero_sum_iter`)
   - Arbitrary linearly ordered field (`OrderedField`, instantiated by `Rat`) Elo updates and
     odds-form expected score monotonicity (`Elo.zero_sum`, `Elo.expectedOdds_strictMono`,
     `Elo.expectedDiff_strictMono`, `Elo.win_strictly_increases_odds`)
2. **Fisher Information Curriculum Optimum (`Fisher.curriculum_optimum`):**
   - `1/4 - p(1 - p) = (p - 1/2)^2 ≥ 0`, proving `p = 1/2` (`R_puzzle = R_solver`) uniquely
     maximizes per-match Fisher information
3. **Portfolio / Virtual Best Solver (VBS) Dominance:**
   - Total `Nat` runtime dominance & strict-improvement characterization (`vbsSum_cons_le`,
     `vbsSum_cons_lt_iff`, `vbsSum_cons_eq_iff`)
   - General linear-order VBS membership-invariance and union dominance (`GeneralVBS.vbs_congr_members`,
     `GeneralVBS.vbs_union_le`, `GeneralVBS.vbs_union_lt`)
4. **Priority-Filter Completeness & Monotone-Rescaling Invariance:**
   - Zero false negatives under arbitrary score ranking (`rankBy_complete`, `rankBy_find_isSome`,
     `rankBy_sorted`)
   - Threshold recall and top-k invariance under strictly monotone score rescaling
     (`PriorityFilter.keep_recall`, `PriorityFilter.keep_rescale`, `PriorityFilter.topK_rescale`)
5. **Curriculum Promotion Monotonicity & Stabilization:**
   - Bounded monotone tier ratchet with strict difficulty progress and eventual stabilization
     (`tierSeq_mono`, `tierSeq_lt`, `tierSeq_stabilizes`, `difficulty_mono`)
6. **Multi-Operand Bit-Slice Carry Closure, Word-Level Carry Bridge, & `BitVec` Carry Identities:**
   - Generic `n`-operand carry closure/pruning (`carry_closed`, `carry_prune_zero`, `carry_prune_top`),
     explicit 2..5-operand corollaries, and exact bridge to word-level carry (`wordCarry_le`, `wordCarry_succ`)
   - All-width & 32-bit `BitVec` ripple-carry, `a + b = (a ⊕ b) + ((a ∧ b) <<< 1)`, parity, and
     exact wrap-around identities (`BitVecCarry.carry_vector`, `BitVecCarry.toNat_add_eq_xor_add_and`,
     `BitVecCarry.add_eq_xor_add_and_shl`, `BitVecCarry.add_wraparound`, `parity_odd_operand`)
-/

set_option autoImplicit false

namespace SolverArena

/-! ## 1. Integer Elo: Exact Zero-Sum Conservation -/

/-- A two-sided update: side A receives `d`, side B receives `-d`. -/
def eloUpdate (rA rB d : Int) : Int × Int := (rA + d, rB - d)

/-- Total rating is conserved by any antisymmetric (two-sided) update. -/
theorem elo_zero_sum (rA rB d : Int) :
    (eloUpdate rA rB d).1 + (eloUpdate rA rB d).2 = rA + rB := by
  simp only [eloUpdate]; omega

/-- Standard Elo step on a fixed-point scale `S` (`sA + sB = S`, `eA + eB = S`). -/
def eloStep (K S rA rB sA eA : Int) : Int × Int :=
  (rA + K * (sA - eA), rB + K * ((S - sA) - (S - eA)))

/-- The textbook Elo update is zero-sum: `rA' + rB' = rA + rB`. -/
theorem eloStep_zero_sum (K S rA rB sA eA : Int) :
    (eloStep K S rA rB sA eA).1 + (eloStep K S rA rB sA eA).2 = rA + rB := by
  have h : (S - sA) - (S - eA) = -(sA - eA) := by omega
  simp only [eloStep]
  rw [h, Int.mul_neg]
  omega

/-- Conservation extends to arbitrary sequences of two-sided updates. -/
theorem elo_zero_sum_iter (rA rB : Int) (ds : List Int) :
    (ds.foldl (fun (p : Int × Int) d => eloUpdate p.1 p.2 d) (rA, rB)).1 +
    (ds.foldl (fun (p : Int × Int) d => eloUpdate p.1 p.2 d) (rA, rB)).2 = rA + rB := by
  have key : ∀ (ds : List Int) (p : Int × Int),
      (ds.foldl (fun (q : Int × Int) d => eloUpdate q.1 q.2 d) p).1 +
      (ds.foldl (fun (q : Int × Int) d => eloUpdate q.1 q.2 d) p).2 = p.1 + p.2 := by
    intro ds
    induction ds with
    | nil => intro p; rfl
    | cons d ds ih =>
      intro p
      simp only [List.foldl_cons]
      rw [ih]
      simp only [eloUpdate]
      omega
  exact key ds (rA, rB)

/-! ## 2. Portfolio VBS Dominance (`Nat` Runtime Sum) -/

section Portfolio

variable {M X : Type}

/-- Virtual best solver of portfolio `P` on instance `x`: pointwise minimum runtime,
    capped by timeout `cap`. -/
def vbs (t : M → X → Nat) (cap : Nat) : List M → X → Nat
  | [], _ => cap
  | m :: ms, x => min (t m x) (vbs t cap ms x)

/-- Total VBS runtime over an instance list. -/
def vbsSum (t : M → X → Nat) (cap : Nat) (P : List M) (xs : List X) : Nat :=
  (xs.map (vbs t cap P)).sum

theorem vbs_cons (t : M → X → Nat) (cap : Nat) (m : M) (P : List M) (x : X) :
    vbs t cap (m :: P) x = min (t m x) (vbs t cap P x) := rfl

theorem vbs_le_cap (t : M → X → Nat) (cap : Nat) (P : List M) (x : X) :
    vbs t cap P x ≤ cap := by
  induction P with
  | nil => exact Nat.le_refl _
  | cons m ms ih => simp only [vbs_cons]; omega

theorem vbs_le_member (t : M → X → Nat) (cap : Nat) (P : List M) (x : X) {m : M}
    (hm : m ∈ P) : vbs t cap P x ≤ t m x := by
  induction P with
  | nil => cases hm
  | cons a as ih =>
    simp only [vbs_cons]
    rcases List.mem_cons.mp hm with h | h
    · subst h; omega
    · have := ih h; omega

/-- The VBS value is always attained: by the cap or by some member. -/
theorem vbs_witness (t : M → X → Nat) (cap : Nat) (P : List M) (x : X) :
    vbs t cap P x = cap ∨ ∃ m ∈ P, vbs t cap P x = t m x := by
  induction P with
  | nil => exact Or.inl rfl
  | cons a as ih =>
    simp only [vbs_cons]
    rcases ih with h | ⟨m, hm, h⟩
    · by_cases hc : t a x ≤ vbs t cap as x
      · exact Or.inr ⟨a, List.mem_cons_self .., by omega⟩
      · exact Or.inl (by omega)
    · by_cases hc : t a x ≤ vbs t cap as x
      · exact Or.inr ⟨a, List.mem_cons_self .., by omega⟩
      · exact Or.inr ⟨m, List.mem_cons_of_mem _ hm, by omega⟩

theorem vbs_pos (t : M → X → Nat) (cap : Nat) (hcap : 0 < cap)
    (hpos : ∀ m x, 0 < t m x) (P : List M) (x : X) : 0 < vbs t cap P x := by
  induction P with
  | nil => exact hcap
  | cons a as ih => have := hpos a x; simp only [vbs_cons]; omega

theorem vbs_cons_le (t : M → X → Nat) (cap : Nat) (m : M) (P : List M) (x : X) :
    vbs t cap (m :: P) x ≤ vbs t cap P x := by
  simp only [vbs_cons]; omega

theorem vbs_append_le (t : M → X → Nat) (cap : Nat) (Q P : List M) (x : X) :
    vbs t cap (Q ++ P) x ≤ vbs t cap P x := by
  induction Q with
  | nil => exact Nat.le_refl _
  | cons a as ih => simp only [List.cons_append, vbs_cons]; omega

theorem vbs_cons_lt_iff (t : M → X → Nat) (cap : Nat) (m : M) (P : List M) (x : X) :
    vbs t cap (m :: P) x < vbs t cap P x ↔ t m x < vbs t cap P x := by
  simp only [vbs_cons]; omega

theorem sum_map_le {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons]; omega

theorem sum_map_lt_iff {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum < (xs.map g).sum ↔ ∃ x ∈ xs, f x < g x := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have h3 := sum_map_le f g as (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons]
    constructor
    · intro hlt
      by_cases ha : f a < g a
      · exact ⟨a, List.mem_cons_self .., ha⟩
      · have : (as.map f).sum < (as.map g).sum := by omega
        obtain ⟨x, hx, hxl⟩ := h2.mp this
        exact ⟨x, List.mem_cons_of_mem _ hx, hxl⟩
    · rintro ⟨x, hx, hxl⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · have := h2.mpr ⟨x, hx', hxl⟩; omega

/-- Portfolio VBS dominance (total): adding specialist `m` never increases total VBS runtime. -/
theorem vbsSum_cons_le (t : M → X → Nat) (cap : Nat) (m : M) (P : List M) (xs : List X) :
    vbsSum t cap (m :: P) xs ≤ vbsSum t cap P xs :=
  sum_map_le _ _ xs (fun x _ => vbs_cons_le t cap m P x)

/-- Strict improvement iff witnessed on some instance. -/
theorem vbsSum_cons_lt_iff (t : M → X → Nat) (cap : Nat) (m : M) (P : List M) (xs : List X) :
    vbsSum t cap (m :: P) xs < vbsSum t cap P xs ↔ ∃ x ∈ xs, t m x < vbs t cap P x := by
  unfold vbsSum
  rw [sum_map_lt_iff _ _ xs (fun x _ => vbs_cons_le t cap m P x)]
  constructor
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (vbs_cons_lt_iff t cap m P x).mp h⟩
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (vbs_cons_lt_iff t cap m P x).mpr h⟩

/-- Equality case: no instance is improved iff the totals are equal. -/
theorem vbsSum_cons_eq_iff (t : M → X → Nat) (cap : Nat) (m : M) (P : List M) (xs : List X) :
    vbsSum t cap (m :: P) xs = vbsSum t cap P xs ↔ ∀ x ∈ xs, vbs t cap P x ≤ t m x := by
  have hle := vbsSum_cons_le t cap m P xs
  have hlt := vbsSum_cons_lt_iff t cap m P xs
  constructor
  · intro heq x hx
    by_cases h : t m x < vbs t cap P x
    · have := hlt.mpr ⟨x, hx, h⟩; omega
    · omega
  · intro hall
    by_cases h : vbsSum t cap (m :: P) xs < vbsSum t cap P xs
    · obtain ⟨x, hx, hx'⟩ := hlt.mp h
      have := hall x hx; omega
    · omega

theorem vbsSum_pos (t : M → X → Nat) (cap : Nat) (hcap : 0 < cap)
    (hpos : ∀ m x, 0 < t m x) (P : List M) (xs : List X) (hxs : xs ≠ []) :
    0 < vbsSum t cap P xs := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons a as =>
    unfold vbsSum
    have := vbs_pos t cap hcap hpos P a
    have h0 : 0 ≤ ((as.map (vbs t cap P)).sum) := Nat.zero_le _
    simp only [List.map_cons, List.sum_cons]; omega

end Portfolio

/-! ## 3. Priority-Filter Completeness (Zero False Negatives) -/

section Priority

variable {α : Type}

/-- Rank candidates by a score (stable merge sort, ascending score). -/
def rankBy (score : α → Nat) (xs : List α) : List α :=
  xs.mergeSort (fun a b => decide (score a ≤ score b))

theorem rankBy_perm (score : α → Nat) (xs : List α) : (rankBy score xs).Perm xs :=
  List.mergeSort_perm xs _

theorem rankBy_length (score : α → Nat) (xs : List α) :
    (rankBy score xs).length = xs.length := (rankBy_perm score xs).length_eq

theorem mem_rankBy (score : α → Nat) (xs : List α) (x : α) :
    x ∈ rankBy score xs ↔ x ∈ xs := (rankBy_perm score xs).mem_iff

theorem count_rankBy [BEq α] [LawfulBEq α] (score : α → Nat) (xs : List α) (x : α) :
    (rankBy score xs).count x = xs.count x := (rankBy_perm score xs).count_eq x

/-- Zero false negatives: every valid witness stays in the ranked list for any score function. -/
theorem rankBy_complete (score : α → Nat) (valid : α → Bool) (xs : List α) (x : α)
    (hx : x ∈ xs) (hv : valid x = true) : x ∈ (rankBy score xs).filter valid := by
  rw [List.mem_filter]
  exact ⟨(mem_rankBy score xs x).mpr hx, hv⟩

theorem rankBy_filter_perm (score : α → Nat) (valid : α → Bool) (xs : List α) :
    ((rankBy score xs).filter valid).Perm (xs.filter valid) :=
  (rankBy_perm score xs).filter valid

/-- Scanning the ranked list finds a witness iff one exists at all. -/
theorem rankBy_find_isSome (score : α → Nat) (valid : α → Bool) (xs : List α) :
    ((rankBy score xs).find? valid).isSome = (xs.find? valid).isSome := by
  have h : (((rankBy score xs).find? valid).isSome = true) ↔ ((xs.find? valid).isSome = true) := by
    rw [List.find?_isSome, List.find?_isSome]
    constructor
    · rintro ⟨x, hx, hv⟩; exact ⟨x, (mem_rankBy score xs x).mp hx, hv⟩
    · rintro ⟨x, hx, hv⟩; exact ⟨x, (mem_rankBy score xs x).mpr hx, hv⟩
  cases h1 : (rankBy score xs).find? valid <;> cases h2 : xs.find? valid <;>
    simp_all

theorem perm_complete (valid : α → Bool) {xs ys : List α} (hp : xs.Perm ys) (x : α)
    (hx : x ∈ xs) (hv : valid x = true) : x ∈ ys.filter valid := by
  rw [List.mem_filter]
  exact ⟨hp.mem_iff.mp hx, hv⟩

/-- The ranked list is ordered by the score. -/
theorem rankBy_sorted (score : α → Nat) (xs : List α) :
    (rankBy score xs).Pairwise (fun a b => score a ≤ score b) := by
  have h := List.pairwise_mergeSort (le := fun a b => decide (score a ≤ score b))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) xs
  exact h.imp (fun hab => by simpa using hab)

end Priority

/-! ## 4. Curriculum Promotion Monotonicity & Stabilization -/

section Curriculum

/-- One scheduler step on the tier index: promote iff `ok = true` and `i + 1 < L`. -/
def promoteStep (L : Nat) (ok : Bool) (i : Nat) : Nat :=
  if ok = true ∧ i + 1 < L then i + 1 else i

/-- Tier index after `k` steps under an arbitrary stream of promotion verdicts. -/
def tierSeq (L : Nat) (ok : Nat → Bool) (i0 : Nat) : Nat → Nat
  | 0 => i0
  | k + 1 => promoteStep L (ok k) (tierSeq L ok i0 k)

theorem promoteStep_ge (L : Nat) (ok : Bool) (i : Nat) : i ≤ promoteStep L ok i := by
  unfold promoteStep; split <;> omega

theorem promoteStep_le_succ (L : Nat) (ok : Bool) (i : Nat) : promoteStep L ok i ≤ i + 1 := by
  unfold promoteStep; split <;> omega

theorem promoteStep_lt (L : Nat) (ok : Bool) (i : Nat) (h : i < L) : promoteStep L ok i < L := by
  unfold promoteStep; split <;> omega

theorem promoteStep_advances_iff (L : Nat) (ok : Bool) (i : Nat) :
    promoteStep L ok i = i + 1 ↔ (ok = true ∧ i + 1 < L) := by
  unfold promoteStep
  split
  · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h; exact ⟨fun e => by omega, fun hh => absurd hh h⟩

theorem tierSeq_step_ge (L : Nat) (ok : Nat → Bool) (i0 k : Nat) :
    tierSeq L ok i0 k ≤ tierSeq L ok i0 (k + 1) :=
  promoteStep_ge L (ok k) _

theorem mono_of_step (f : Nat → Nat) (hs : ∀ k, f k ≤ f (k + 1)) {j k : Nat} (h : j ≤ k) :
    f j ≤ f k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans (ih (by omega)) (hs (j + d))

/-- Monotone: the curriculum ratchet never demotes. -/
theorem tierSeq_mono (L : Nat) (ok : Nat → Bool) (i0 : Nat) {j k : Nat} (h : j ≤ k) :
    tierSeq L ok i0 j ≤ tierSeq L ok i0 k :=
  mono_of_step (tierSeq L ok i0) (tierSeq_step_ge L ok i0) h

theorem tierSeq_lt (L : Nat) (ok : Nat → Bool) (i0 : Nat) (h0 : i0 < L) (k : Nat) :
    tierSeq L ok i0 k < L := by
  induction k with
  | zero => exact h0
  | succ k ih => exact promoteStep_lt L (ok k) _ ih

theorem tierSeq_succ_le (L : Nat) (ok : Nat → Bool) (i0 k : Nat) :
    tierSeq L ok i0 (k + 1) ≤ tierSeq L ok i0 k + 1 :=
  promoteStep_le_succ L (ok k) _

theorem tierSeq_le_add (L : Nat) (ok : Nat → Bool) (i0 k : Nat) :
    tierSeq L ok i0 k ≤ i0 + k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => have := tierSeq_succ_le L ok i0 k; omega

theorem tierSeq_always (L : Nat) (i0 : Nat) (h0 : i0 < L) (k : Nat) :
    tierSeq L (fun _ => true) i0 k = min (i0 + k) (L - 1) := by
  induction k with
  | zero => simp only [tierSeq]; omega
  | succ k ih =>
    show promoteStep L true (tierSeq L (fun _ => true) i0 k) = _
    rw [ih]
    unfold promoteStep
    simp only [eq_self, true_and]
    split <;> omega

theorem tierSeq_never (L : Nat) (i0 k : Nat) :
    tierSeq L (fun _ => false) i0 k = i0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tierSeq, promoteStep, ih]

/-- Termination: every bounded monotone tier sequence eventually stabilizes. -/
theorem tierSeq_stabilizes (L : Nat) (ok : Nat → Bool) (i0 : Nat) (h0 : i0 < L) :
    ∃ K, ∀ k, K ≤ k → tierSeq L ok i0 k = tierSeq L ok i0 K := by
  have main : ∀ n k0, L - tierSeq L ok i0 k0 ≤ n →
      ∃ K, ∀ k, K ≤ k → tierSeq L ok i0 k = tierSeq L ok i0 K := by
    intro n
    induction n with
    | zero =>
      intro k0 hn
      have hlt := tierSeq_lt L ok i0 h0 k0
      omega
    | succ n ih =>
      intro k0 hn
      by_cases hall : ∀ k, k0 ≤ k → tierSeq L ok i0 k = tierSeq L ok i0 k0
      · exact ⟨k0, hall⟩
      · have : ∃ k1, k0 ≤ k1 ∧ tierSeq L ok i0 k1 ≠ tierSeq L ok i0 k0 :=
          Classical.byContradiction (fun hne =>
            hall (fun k hk => Classical.byContradiction (fun hh => hne ⟨k, hk, hh⟩)))
        obtain ⟨k1, hk1, hne⟩ := this
        have hge := tierSeq_mono L ok i0 hk1
        have hlt := tierSeq_lt L ok i0 h0 k1
        apply ih k1
        omega
  exact main L 0 (by omega)

theorem ladder_strictMono (diff : Nat → Nat) (hd : ∀ i, diff i < diff (i + 1)) {i j : Nat}
    (h : i < j) : diff i < diff j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  induction d with
  | zero => exact hd i
  | succ d ih => exact Nat.lt_trans (ih (by omega)) (hd (i + d + 1))

theorem difficulty_mono (diff : Nat → Nat) (hd : ∀ i, diff i < diff (i + 1))
    (L : Nat) (ok : Nat → Bool) (i0 : Nat) {j k : Nat} (h : j ≤ k) :
    diff (tierSeq L ok i0 j) ≤ diff (tierSeq L ok i0 k) := by
  have hm := tierSeq_mono L ok i0 h
  rcases Nat.lt_or_eq_of_le hm with hlt | heq
  · exact Nat.le_of_lt (ladder_strictMono diff hd hlt)
  · rw [heq]; exact Nat.le_refl _

theorem difficulty_strict_on_promotion (diff : Nat → Nat) (hd : ∀ i, diff i < diff (i + 1))
    (L : Nat) (ok : Nat → Bool) (i0 k : Nat)
    (hk : ok k = true) (hi : tierSeq L ok i0 k + 1 < L) :
    diff (tierSeq L ok i0 k) < diff (tierSeq L ok i0 (k + 1)) := by
  have : tierSeq L ok i0 (k + 1) = tierSeq L ok i0 k + 1 := by
    simp only [tierSeq]
    exact (promoteStep_advances_iff L (ok k) _).mpr ⟨hk, hi⟩
  rw [this]; exact hd _

end Curriculum

/-! ## 5. Carry Bounds for n-Operand Bit-Slice Modular Addition & Word-Level Bridge -/

section Carry

def sliceTotal (bits : List Nat) (cin : Nat) : Nat := bits.sum + cin
def sliceOut (bits : List Nat) (cin : Nat) : Nat := sliceTotal bits cin % 2
def sliceCout (bits : List Nat) (cin : Nat) : Nat := sliceTotal bits cin / 2

theorem bits_sum_le (bits : List Nat) (h : ∀ b ∈ bits, b ≤ 1) : bits.sum ≤ bits.length := by
  induction bits with
  | nil => simp
  | cons a as ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.sum_cons, List.length_cons]; omega

theorem slice_exact (bits : List Nat) (cin : Nat) :
    2 * sliceCout bits cin + sliceOut bits cin = sliceTotal bits cin := by
  unfold sliceCout sliceOut; omega

/-- Generic carry closure: with `n ≥ 1` operand bits, `cin ≤ n-1` implies `cout ≤ n-1`. -/
theorem carry_closed (bits : List Nat) (h : ∀ b ∈ bits, b ≤ 1) (cin : Nat)
    (hpos : 0 < bits.length) (hc : cin ≤ bits.length - 1) :
    sliceCout bits cin ≤ bits.length - 1 := by
  have := bits_sum_le bits h
  unfold sliceCout sliceTotal; omega

/-- Generic upper pruning: `cout = 0` forces `cin ≤ 1`. -/
theorem carry_prune_zero (bits : List Nat) (cin : Nat) (h : sliceCout bits cin = 0) :
    cin ≤ 1 := by
  unfold sliceCout sliceTotal at h; omega

/-- Generic lower pruning: maximal carry `n-1` forces `cin ≥ n-2`. -/
theorem carry_prune_top (bits : List Nat) (hb : ∀ b ∈ bits, b ≤ 1) (cin : Nat)
    (h : sliceCout bits cin = bits.length - 1) :
    bits.length - 2 ≤ cin := by
  have := bits_sum_le bits hb
  unfold sliceCout sliceTotal at h; omega

def cout2 (a b cin : Nat) : Nat := (a + b + cin) / 2
def cout3 (a b c cin : Nat) : Nat := (a + b + c + cin) / 2
def cout4 (a b c d cin : Nat) : Nat := (a + b + c + d + cin) / 2
def cout5 (a b c d e cin : Nat) : Nat := (a + b + c + d + e + cin) / 2

theorem carry_closed_2 (a b cin : Nat) (ha : a ≤ 1) (hb : b ≤ 1) (hc : cin ≤ 1) :
    cout2 a b cin ≤ 1 := by unfold cout2; omega

theorem carry_closed_3 (a b c cin : Nat) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hcin : cin ≤ 2) : cout3 a b c cin ≤ 2 := by unfold cout3; omega

theorem carry_closed_4 (a b c d cin : Nat) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hd : d ≤ 1) (hcin : cin ≤ 3) : cout4 a b c d cin ≤ 3 := by unfold cout4; omega

theorem carry_closed_5 (a b c d e cin : Nat) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hd : d ≤ 1) (he : e ≤ 1) (hcin : cin ≤ 4) : cout5 a b c d e cin ≤ 4 := by
  unfold cout5; omega

theorem carry_prune5_zero (a b c d e cin : Nat) (h : cout5 a b c d e cin = 0) : cin ≤ 1 := by
  unfold cout5 at h; omega

theorem carry_prune5_top (a b c d e cin : Nat) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hd : d ≤ 1) (he : e ≤ 1) (h : cout5 a b c d e cin = 4) : 3 ≤ cin := by
  unfold cout5 at h; omega

theorem cout5_eq_slice (a b c d e cin : Nat) :
    cout5 a b c d e cin = sliceCout [a, b, c, d, e] cin := by
  simp only [cout5, sliceCout, sliceTotal, List.sum_cons, List.sum_nil]; omega

/-- Carry into bit `k` of the sum of `ops`. -/
def wordCarry (ops : List Nat) (k : Nat) : Nat := (ops.map (· % 2 ^ k)).sum / 2 ^ k

/-- Bit `k` of `x`. -/
def bitAt (x k : Nat) : Nat := (x / 2 ^ k) % 2

theorem bitAt_le_one (x k : Nat) : bitAt x k ≤ 1 := by
  unfold bitAt; have := Nat.mod_lt (x / 2 ^ k) (by decide : 2 > 0); omega

theorem sum_mod_le (ops : List Nat) (p : Nat) (hp : 0 < p) :
    (ops.map (· % p)).sum ≤ ops.length * (p - 1) := by
  induction ops with
  | nil => simp
  | cons a as ih =>
    have h1 : a % p < p := Nat.mod_lt a hp
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The true carry of n-operand word addition into any bit is `≤ n-1`. -/
theorem wordCarry_le (ops : List Nat) (k : Nat) (hpos : 0 < ops.length) :
    wordCarry ops k ≤ ops.length - 1 := by
  unfold wordCarry
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have h1 := sum_mod_le ops (2 ^ k) hp
  have h2 : ops.length * (2 ^ k - 1) < 2 ^ k * ops.length := by
    rw [Nat.mul_comm (2 ^ k)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
  have h3 := Nat.div_lt_of_lt_mul (Nat.lt_of_le_of_lt h1 h2)
  omega

theorem mod_pow_succ_split (x k : Nat) :
    x % 2 ^ (k + 1) = x % 2 ^ k + 2 ^ k * bitAt x k := by
  unfold bitAt
  exact Nat.mod_pow_succ

/-- The word-level carry obeys the bit-slice recurrence identically. -/
theorem wordCarry_succ (ops : List Nat) (k : Nat) :
    wordCarry ops (k + 1) = ((ops.map (bitAt · k)).sum + wordCarry ops k) / 2 := by
  have hsplit : ∀ (l : List Nat),
      (l.map (· % 2 ^ (k + 1))).sum = (l.map (· % 2 ^ k)).sum + 2 ^ k * (l.map (bitAt · k)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [mod_pow_succ_split a k, ih, Nat.mul_add]
      omega
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  unfold wordCarry
  rw [hsplit ops, Nat.pow_succ]
  rw [← Nat.div_div_eq_div_mul]
  have : ((ops.map (· % 2 ^ k)).sum + 2 ^ k * (ops.map (bitAt · k)).sum) / 2 ^ k
      = (ops.map (· % 2 ^ k)).sum / 2 ^ k + (ops.map (bitAt · k)).sum := by
    rw [Nat.add_comm _ (2 ^ k * _), Nat.mul_add_div hp]
    omega
  rw [this]; omega

end Carry

/-! ## 6. `BitVec 32` Odd/Even Operand Parity -/

theorem parity_odd_operand (a2 k11 : BitVec 32) (h : k11.getLsbD 0 = true) :
    (a2 + (~~~k11) + 1#32).getLsbD 0 = !(a2.getLsbD 0) := by
  have h' : k11[0] = true := h
  rw [BitVec.getLsbD_add (by decide), BitVec.getLsbD_add (by decide)]
  simp only [BitVec.carry_zero]
  cases ha : a2.getLsbD 0 <;> simp_all

theorem parity_even_operand (a2 k11 : BitVec 32) (h : k11.getLsbD 0 = false) :
    (a2 + (~~~k11) + 1#32).getLsbD 0 = a2.getLsbD 0 := by
  have h' : k11[0] = false := h
  rw [BitVec.getLsbD_add (by decide), BitVec.getLsbD_add (by decide)]
  simp only [BitVec.carry_zero]
  cases ha : a2.getLsbD 0 <;> simp_all

/-! ## 7. Ordered-Field Elo & Fisher Information Optimum (Zero Mathlib) -/

section OrderedFieldAlgebra

open Lean.Grind

/-- A linearly ordered field assembled from core `Lean.Grind` classes (`Rat` is an instance). -/
class OrderedField (R : Type) extends Field R, LE R, LT R where
  [lawfulLT : Std.LawfulOrderLT R]
  [linear : Std.IsLinearOrder R]
  [ordered : OrderedRing R]

attribute [instance] OrderedField.lawfulLT OrderedField.linear OrderedField.ordered

instance : OrderedField Rat where

namespace Elo

variable {R : Type} [OrderedField R]

def update (K ra rb sa ea : R) : R × R :=
  (ra + K * (sa - ea), rb + K * ((1 - sa) - (1 - ea)))

theorem zero_sum (K ra rb sa ea : R) :
    (update K ra rb sa ea).1 + (update K ra rb sa ea).2 = ra + rb := by
  simp only [update]; grind

theorem delta_antisymm (K ra rb sa ea : R) :
    (update K ra rb sa ea).2 - rb = -((update K ra rb sa ea).1 - ra) := by
  simp only [update]; grind

theorem win_strictly_increases {K ra rb ea : R} (hK : 0 < K) (he : ea < 1) :
    ra < (update K ra rb 1 ea).1 := by
  have h : 0 < K * (1 - ea) := OrderedRing.mul_pos hK (by grind)
  simp only [update]; grind

theorem loss_strictly_decreases {K ra rb ea : R} (hK : 0 < K) (he : 0 < ea) :
    (update K ra rb 0 ea).1 < ra := by
  have h : 0 < K * ea := OrderedRing.mul_pos hK he
  simp only [update]; grind

theorem update_strictMono_score {K ra rb ea s t : R} (hK : 0 < K) (hst : s < t) :
    (update K ra rb s ea).1 < (update K ra rb t ea).1 := by
  have h : 0 < K * (t - s) := OrderedRing.mul_pos hK (by grind)
  simp only [update]; grind

def expectedOdds (qa qb : R) : R := qa / (qa + qb)

theorem inv_pos {x : R} (hx : 0 < x) : 0 < x⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hx

theorem expectedOdds_pos {qa qb : R} (ha : 0 < qa) (hb : 0 < qb) : 0 < expectedOdds qa qb := by
  unfold expectedOdds
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos ha (inv_pos (by grind))

theorem expectedOdds_symm {qa qb : R} (ha : 0 < qa) (hb : 0 < qb) :
    expectedOdds qa qb + expectedOdds qb qa = 1 := by
  unfold expectedOdds
  have hs : qa + qb ≠ 0 := by grind
  have hs' : qb + qa ≠ 0 := by grind
  grind

theorem expectedOdds_lt_one {qa qb : R} (ha : 0 < qa) (hb : 0 < qb) : expectedOdds qa qb < 1 := by
  have := expectedOdds_symm ha hb
  have := expectedOdds_pos hb ha
  grind

theorem expectedOdds_strictMono {x y z : R} (hx : 0 < x) (hz : 0 < z) (hxy : x < y) :
    expectedOdds x z < expectedOdds y z := by
  unfold expectedOdds
  have hxz : 0 < x + z := by grind
  have hyz : 0 < y + z := by grind
  have hpos : 0 < z * (y - x) * ((x + z)⁻¹ * (y + z)⁻¹) :=
    OrderedRing.mul_pos (OrderedRing.mul_pos hz (by grind))
      (OrderedRing.mul_pos (inv_pos hxz) (inv_pos hyz))
  have hne1 : x + z ≠ 0 := by grind
  have hne2 : y + z ≠ 0 := by grind
  have key : y / (y + z) - x / (x + z) = z * (y - x) * ((x + z)⁻¹ * (y + z)⁻¹) := by grind
  grind

def expectedDiff (Q : R → R) (d : R) : R := expectedOdds (Q d) 1

theorem expectedDiff_strictMono {Q : R → R} (hQpos : ∀ d, 0 < Q d)
    (hQmono : ∀ a b, a < b → Q a < Q b) {d d' : R} (h : d < d') :
    expectedDiff Q d < expectedDiff Q d' :=
  expectedOdds_strictMono (hQpos d) OrderedRing.zero_lt_one (hQmono d d' h)

theorem expectedDiff_mono {Q : R → R} (hQpos : ∀ d, 0 < Q d)
    (hQmono : ∀ a b, a < b → Q a < Q b) {d d' : R} (h : d ≤ d') :
    expectedDiff Q d ≤ expectedDiff Q d' := by
  rcases Std.le_iff_lt_or_eq.mp h with h | h
  · exact Std.le_of_lt (expectedDiff_strictMono hQpos hQmono h)
  · subst h; exact Std.le_refl _

theorem expectedDiff_zero {Q : R → R} (hQ0 : Q 0 = 1) : expectedDiff Q 0 = 1 / 2 := by
  unfold expectedDiff expectedOdds
  rw [hQ0]
  grind

theorem win_strictly_increases_odds {K ra rb qa qb : R} (hK : 0 < K) (ha : 0 < qa) (hb : 0 < qb) :
    ra < (update K ra rb 1 (expectedOdds qa qb)).1 :=
  win_strictly_increases hK (expectedOdds_lt_one ha hb)

end Elo

namespace Fisher

open Elo

variable {R : Type} [OrderedField R]

/-- Bernoulli variance / per-match Fisher information `p(1 - p)`. -/
def info (p : R) : R := p * (1 - p)

theorem info_identity (p : R) : 1 / 4 - p * (1 - p) = (p - 1 / 2) ^ 2 := by grind

theorem gap_nonneg (p : R) : 0 ≤ 1 / 4 - p * (1 - p) := by
  rw [info_identity]; exact OrderedRing.sq_nonneg

theorem info_le_quarter (p : R) : info p ≤ 1 / 4 := by
  have := gap_nonneg p; unfold info; grind

theorem info_half : info (1 / 2 : R) = 1 / 4 := by unfold info; grind

theorem info_eq_quarter_iff (p : R) : p * (1 - p) = 1 / 4 ↔ p = 1 / 2 := by
  constructor
  · intro h
    have hsq : (p - 1 / 2) ^ 2 = 0 := by rw [← info_identity]; grind
    apply Classical.byContradiction
    intro hne
    have hpos : 0 < (p - 1 / 2) ^ 2 := OrderedRing.sq_pos (by grind)
    grind
  · intro h; subst h; grind

theorem info_lt_of_ne {p : R} (h : p ≠ 1 / 2) : info p < info (1 / 2 : R) := by
  rw [info_half]
  have hpos : 0 < (p - 1 / 2) ^ 2 := OrderedRing.sq_pos (by grind)
  have := info_identity p
  unfold info; grind

theorem info_le_half (p : R) : info p ≤ info (1 / 2 : R) := by
  rw [info_half]; exact info_le_quarter p

theorem expectedDiff_eq_half_iff {Q : R → R} (hQpos : ∀ d, 0 < Q d)
    (hQmono : ∀ a b, a < b → Q a < Q b) (hQ0 : Q 0 = 1) (d : R) :
    expectedDiff Q d = 1 / 2 ↔ d = 0 := by
  constructor
  · intro h
    rcases Std.lt_trichotomy d 0 with hlt | heq | hgt
    · have := expectedDiff_strictMono hQpos hQmono hlt
      rw [expectedDiff_zero hQ0] at this; grind
    · exact heq
    · have := expectedDiff_strictMono hQpos hQmono hgt
      rw [expectedDiff_zero hQ0] at this; grind
  · intro h; subst h; exact expectedDiff_zero hQ0

/-- Curriculum optimum: match Fisher information is maximal (`1/4`) iff `R_puzzle = R_solver`. -/
theorem curriculum_optimum {Q : R → R} (hQpos : ∀ d, 0 < Q d)
    (hQmono : ∀ a b, a < b → Q a < Q b) (hQ0 : Q 0 = 1) (rSolver rPuzzle : R) :
    (info (expectedDiff Q (rSolver - rPuzzle)) = 1 / 4 ↔ rPuzzle = rSolver) ∧
    (rPuzzle ≠ rSolver → info (expectedDiff Q (rSolver - rPuzzle)) < 1 / 4) := by
  have key : info (expectedDiff Q (rSolver - rPuzzle)) = 1 / 4 ↔ rPuzzle = rSolver := by
    unfold info
    rw [info_eq_quarter_iff, expectedDiff_eq_half_iff hQpos hQmono hQ0]
    grind
  refine ⟨key, fun hne => ?_⟩
  have hle := info_le_quarter (expectedDiff Q (rSolver - rPuzzle))
  rcases Std.le_iff_lt_or_eq.mp hle with hlt | heq
  · exact hlt
  · exact absurd (key.mp heq) hne

end Fisher

end OrderedFieldAlgebra

/-! ## 8. Monotone Priority Filters & Top-k Rescaling Invariance -/

namespace PriorityFilter

variable {X β γ : Type}

section Threshold

variable [LE β] [DecidableLE β]

def keep (score : X → β) (τ : β) (xs : List X) : List X :=
  xs.filter (fun x => decide (τ ≤ score x))

theorem mem_keep {score : X → β} {τ : β} {xs : List X} {x : X} :
    x ∈ keep score τ xs ↔ x ∈ xs ∧ τ ≤ score x := by
  simp [keep, List.mem_filter]

theorem keep_complete {score : X → β} {τ : β} {xs : List X} {x : X}
    (hx : x ∈ xs) (hs : τ ≤ score x) : x ∈ keep score τ xs :=
  mem_keep.mpr ⟨hx, hs⟩

theorem keep_sound {score : X → β} {τ : β} {xs : List X} {x : X}
    (hx : x ∈ keep score τ xs) : τ ≤ score x := (mem_keep.mp hx).2

theorem keep_recall (pos : X → Bool) (score : X → β) (τ : β) (xs : List X) :
    (keep score τ xs).filter pos = xs.filter (fun x => pos x && decide (τ ≤ score x)) := by
  simp only [keep, List.filter_filter]

theorem keep_recall_length (pos : X → Bool) (score : X → β) (τ : β) (xs : List X) :
    ((keep score τ xs).filter pos).length =
      (xs.filter (fun x => pos x && decide (τ ≤ score x))).length := by
  rw [keep_recall]

end Threshold

section Rescale

variable [LE β] [LT β] [Std.IsLinearOrder β] [Std.LawfulOrderLT β]
variable [LE γ] [LT γ] [Std.IsLinearOrder γ] [Std.LawfulOrderLT γ]

def StrictMono (f : β → γ) : Prop := ∀ a b, a < b → f a < f b

variable {f : β → γ}

theorem StrictMono.lt_iff (hf : StrictMono f) {a b : β} : f a < f b ↔ a < b := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hab
    have hba : b ≤ a := Std.not_lt.mp hab
    rcases Std.le_iff_lt_or_eq.mp hba with hlt | heq
    · exact Std.lt_irrefl (Std.lt_of_lt_of_le h (Std.le_of_lt (hf b a hlt)))
    · subst heq; exact Std.lt_irrefl h
  · exact hf a b

theorem StrictMono.le_iff (hf : StrictMono f) {a b : β} : f a ≤ f b ↔ a ≤ b := by
  rw [← Std.not_lt, ← Std.not_lt (a := b), hf.lt_iff]

theorem rank_preserved (hf : StrictMono f) (score : X → β) (x y : X) :
    (f (score x) < f (score y) ↔ score x < score y) ∧
    (f (score x) ≤ f (score y) ↔ score x ≤ score y) :=
  ⟨hf.lt_iff, hf.le_iff⟩

theorem keep_rescale [DecidableLE β] [DecidableLE γ] (hf : StrictMono f) (score : X → β) (τ : β) (xs : List X) :
    keep (fun x => f (score x)) (f τ) xs = keep score τ xs := by
  unfold keep
  apply List.filter_congr
  intro x _
  simp [hf.le_iff]

end Rescale

section TopK

variable [LT β] [DecidableLT β]

def above (score : X → β) (xs : List X) (x : X) : Nat :=
  (xs.filter (fun y => decide (score x < score y))).length

def topK (score : X → β) (k : Nat) (xs : List X) : List X :=
  xs.filter (fun x => decide (above score xs x < k))

theorem length_filter_mono {p q : X → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ xs : List X, (xs.filter p).length ≤ (xs.filter q).length
  | [] => Nat.le_refl _
  | y :: ys => by
      have ih := length_filter_mono h ys
      simp only [List.filter_cons]
      cases hp : p y <;> cases hq : q y <;> simp_all <;> omega

theorem topK_upward [LE β] [Std.IsLinearOrder β] [Std.LawfulOrderLT β] (score : X → β) (k : Nat) (xs : List X) {x y : X}
    (hx : x ∈ topK score k xs) (hy : y ∈ xs) (hxy : score x ≤ score y) :
    y ∈ topK score k xs := by
  simp only [topK, List.mem_filter, decide_eq_true_eq] at hx ⊢
  refine ⟨hy, Nat.lt_of_le_of_lt ?_ hx.2⟩
  apply length_filter_mono
  intro z hz
  simp only [decide_eq_true_eq] at hz ⊢
  exact Std.lt_of_le_of_lt hxy hz

theorem above_rescale [LE β] [Std.IsLinearOrder β] [Std.LawfulOrderLT β] [LE γ] [LT γ] [DecidableLT γ]
    [Std.IsLinearOrder γ] [Std.LawfulOrderLT γ] {f : β → γ}
    (hf : StrictMono f) (score : X → β) (xs : List X) (x : X) :
    above (fun z => f (score z)) xs x = above score xs x := by
  unfold above
  congr 1
  apply List.filter_congr
  intro y _
  simp [hf.lt_iff]

theorem topK_rescale [LE β] [Std.IsLinearOrder β] [Std.LawfulOrderLT β] [LE γ] [LT γ] [DecidableLT γ]
    [Std.IsLinearOrder γ] [Std.LawfulOrderLT γ] {f : β → γ}
    (hf : StrictMono f) (score : X → β) (k : Nat) (xs : List X) :
    topK (fun z => f (score z)) k xs = topK score k xs := by
  unfold topK
  apply List.filter_congr
  intro x _
  rw [above_rescale hf]

end TopK

end PriorityFilter

/-! ## 9. General Linear-Order VBS Portfolio Dominance -/

namespace GeneralVBS

variable {S X α : Type} [Min α]

def vbs (cost : S → X → α) (x : X) : S → List S → α
  | s₀, [] => cost s₀ x
  | s₀, t :: ts => min (cost s₀ x) (vbs cost x t ts)

variable (cost : S → X → α) (x : X)

theorem vbs_cons (s s₀ : S) (ts : List S) :
    vbs cost x s (s₀ :: ts) = min (cost s x) (vbs cost x s₀ ts) := rfl

variable [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderMin α]

theorem min_eq_left_of_le {a b : α} (h : a ≤ b) : min a b = a :=
  Std.le_antisymm Std.min_le_left (Std.le_min_iff.mpr ⟨Std.le_refl _, h⟩)

theorem min_eq_right_of_le {a b : α} (h : b ≤ a) : min a b = b :=
  Std.le_antisymm Std.min_le_right (Std.le_min_iff.mpr ⟨h, Std.le_refl _⟩)

theorem vbs_le_mem : ∀ (s₀ : S) (ts : List S) (t : S), t ∈ s₀ :: ts → vbs cost x s₀ ts ≤ cost t x
  | s₀, [], t, h => by
      simp only [List.mem_singleton] at h; subst h; exact Std.le_refl _
  | s₀, u :: us, t, h => by
      simp only [vbs]
      rcases List.mem_cons.mp h with h | h
      · subst h; exact Std.min_le_left
      · exact Std.le_trans Std.min_le_right (vbs_le_mem u us t h)

theorem vbs_attained : ∀ (s₀ : S) (ts : List S), ∃ t ∈ s₀ :: ts, vbs cost x s₀ ts = cost t x
  | s₀, [] => ⟨s₀, List.mem_singleton.mpr rfl, rfl⟩
  | s₀, u :: us => by
      simp only [vbs]
      rcases Std.min_eq_or (a := cost s₀ x) (b := vbs cost x u us) with h | h
      · exact ⟨s₀, List.mem_cons_self, h⟩
      · obtain ⟨t, ht, he⟩ := vbs_attained u us
        exact ⟨t, List.mem_cons_of_mem _ ht, h.trans he⟩

theorem vbs_eq_of_isLeast (s₀ : S) (ts : List S) (m : α)
    (hmem : ∃ t ∈ s₀ :: ts, m = cost t x) (hlow : ∀ t ∈ s₀ :: ts, m ≤ cost t x) :
    vbs cost x s₀ ts = m := by
  obtain ⟨t, ht, rfl⟩ := hmem
  obtain ⟨u, hu, hv⟩ := vbs_attained cost x s₀ ts
  apply Std.le_antisymm
  · exact vbs_le_mem cost x s₀ ts t ht
  · rw [hv]; exact hlow u hu

theorem vbs_congr_members {s₀ t₀ : S} {ts us : List S}
    (h : ∀ s, s ∈ s₀ :: ts ↔ s ∈ t₀ :: us) :
    vbs cost x s₀ ts = vbs cost x t₀ us := by
  obtain ⟨t, ht, he⟩ := vbs_attained cost x t₀ us
  apply vbs_eq_of_isLeast cost x s₀ ts
  · exact ⟨t, (h t).mpr ht, he⟩
  · intro u hu; exact vbs_le_mem cost x t₀ us u ((h u).mp hu)

theorem vbs_union_le (s s₀ : S) (ts : List S) {u₀ : S} {us : List S}
    (hU : ∀ t, t ∈ u₀ :: us ↔ t ∈ s₀ :: ts ∨ t = s) :
    vbs cost x u₀ us ≤ vbs cost x s₀ ts := by
  rw [vbs_congr_members cost x (s₀ := u₀) (t₀ := s) (ts := us) (us := s₀ :: ts)
    (fun t => by rw [hU]; simp only [List.mem_cons]; grind)]
  exact Std.min_le_right

theorem vbs_union_lt [LT α] [Std.LawfulOrderLT α] (s s₀ : S) (ts : List S) {u₀ : S} {us : List S}
    (hU : ∀ t, t ∈ u₀ :: us ↔ t ∈ s₀ :: ts ∨ t = s)
    (hs : cost s x < vbs cost x s₀ ts) :
    vbs cost x u₀ us < vbs cost x s₀ ts ∧ vbs cost x u₀ us = cost s x := by
  rw [vbs_congr_members cost x (s₀ := u₀) (t₀ := s) (ts := us) (us := s₀ :: ts)
    (fun t => by rw [hU]; simp only [List.mem_cons]; grind)]
  rw [vbs_cons, min_eq_left_of_le (Std.le_of_lt hs)]
  exact ⟨hs, rfl⟩

theorem vbs_union_eq_of_ge (s s₀ : S) (ts : List S) {u₀ : S} {us : List S}
    (hU : ∀ t, t ∈ u₀ :: us ↔ t ∈ s₀ :: ts ∨ t = s)
    (hs : vbs cost x s₀ ts ≤ cost s x) :
    vbs cost x u₀ us = vbs cost x s₀ ts := by
  rw [vbs_congr_members cost x (s₀ := u₀) (t₀ := s) (ts := us) (us := s₀ :: ts)
    (fun t => by rw [hU]; simp only [List.mem_cons]; grind)]
  rw [vbs_cons, min_eq_right_of_le hs]

theorem vbs_le_single_best (s₀ : S) (ts : List S) (t : S) (ht : t ∈ s₀ :: ts) :
    vbs cost x s₀ ts ≤ cost t x := vbs_le_mem cost x s₀ ts t ht

end GeneralVBS

/-! ## 10. All-Width & 32-Bit `BitVec` Ripple-Carry, Parity, & Wrap-Around Invariants -/

namespace BitVecCarry

open BitVec

variable {w : Nat}

theorem getLsbD_add_zero (a b : BitVec w) (hw : 0 < w) :
    (a + b).getLsbD 0 = (a.getLsbD 0 != b.getLsbD 0) := by
  rw [getLsbD_add hw, carry_zero]
  cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> rfl

theorem add_lsb_32 (a b : BitVec 32) :
    (a + b).getLsbD 0 = (a.getLsbD 0 != b.getLsbD 0) :=
  getLsbD_add_zero a b (by decide)

/-- `(a + b) ^^^ a ^^^ b` holds, in bit `i`, the carry into position `i`. -/
theorem carry_vector (a b : BitVec w) {i : Nat} (hi : i < w) :
    ((a + b) ^^^ a ^^^ b).getLsbD i = carry i a b false := by
  simp only [getLsbD_xor, getLsbD_add hi]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases carry i a b false <;> rfl

theorem carry_closed_form (a b : BitVec w) (i : Nat) :
    carry i a b false = decide (2 ^ i ≤ a.toNat % 2 ^ i + b.toNat % 2 ^ i) := by
  simp [carry]

theorem carry_vector_zero (a b : BitVec w) (hw : 0 < w) :
    ((a + b) ^^^ a ^^^ b).getLsbD 0 = false := by
  rw [carry_vector a b hw]; simp

theorem carry_majority (a b : BitVec w) (i : Nat) :
    carry (i + 1) a b false =
      ((a.getLsbD i && b.getLsbD i) || (a.getLsbD i && carry i a b false) ||
        (b.getLsbD i && carry i a b false)) := by
  rw [carry_succ]

theorem sum_bit (a b : BitVec w) {i : Nat} (hi : i < w) :
    (a + b).getLsbD i = (a.getLsbD i ^^ b.getLsbD i ^^ carry i a b false) := by
  rw [getLsbD_add hi]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases carry i a b false <;> rfl

theorem carry_vector_32 (a b : BitVec 32) (i : Nat) (hi : i < 32) :
    ((a + b) ^^^ a ^^^ b).getLsbD i =
      decide (2 ^ i ≤ a.toNat % 2 ^ i + b.toNat % 2 ^ i) := by
  rw [carry_vector a b hi, carry_closed_form]

private theorem toNat_or_of_disjoint {x y : BitVec w} (h : x &&& y = 0#w) :
    (x ||| y).toNat = x.toNat + y.toNat := by
  rw [← add_eq_or_of_and_eq_zero x y h, toNat_add_of_and_eq_zero h]

set_option linter.unusedSimpArgs false in
/-- Integer identity behind every carry: `a + b = (a ⊕ b) + 2 (a ∧ b)`. -/
theorem toNat_add_eq_xor_add_and (a b : BitVec w) :
    a.toNat + b.toNat = (a ^^^ b).toNat + 2 * (a &&& b).toNat := by
  have ha : a = (a &&& ~~~b) ||| (a &&& b) := by
    ext i hi
    simp only [getElem_and, getElem_or, getElem_not, getElem_xor, getElem_zero]
    cases a[i] <;> cases b[i] <;> decide
  have hb : b = (b &&& ~~~a) ||| (a &&& b) := by
    ext i hi
    simp only [getElem_and, getElem_or, getElem_not, getElem_xor, getElem_zero]
    cases a[i] <;> cases b[i] <;> decide
  have hx : a ^^^ b = (a &&& ~~~b) ||| (b &&& ~~~a) := by
    ext i hi
    simp only [getElem_and, getElem_or, getElem_not, getElem_xor, getElem_zero]
    cases a[i] <;> cases b[i] <;> decide
  have da : (a &&& ~~~b) &&& (a &&& b) = 0#w := by
    ext i hi
    simp only [getElem_and, getElem_or, getElem_not, getElem_xor, getElem_zero]
    cases a[i] <;> cases b[i] <;> decide
  have db : (b &&& ~~~a) &&& (a &&& b) = 0#w := by
    ext i hi
    simp only [getElem_and, getElem_or, getElem_not, getElem_xor, getElem_zero]
    cases a[i] <;> cases b[i] <;> decide
  have dx : (a &&& ~~~b) &&& (b &&& ~~~a) = 0#w := by
    ext i hi
    simp only [getElem_and, getElem_or, getElem_not, getElem_xor, getElem_zero]
    cases a[i] <;> cases b[i] <;> decide
  have e1 := toNat_or_of_disjoint da
  have e2 := toNat_or_of_disjoint db
  have e3 := toNat_or_of_disjoint dx
  rw [← ha] at e1; rw [← hb] at e2; rw [← hx] at e3
  omega

theorem toNat_xor_le_add (a b : BitVec w) : (a ^^^ b).toNat ≤ a.toNat + b.toNat := by
  have := toNat_add_eq_xor_add_and a b; omega

theorem toNat_add_le (a b : BitVec w) : (a + b).toNat ≤ a.toNat + b.toNat := by
  rw [toNat_add]; exact Nat.mod_le _ _

/-- Bitvector form: `a + b = (a ^^^ b) + ((a &&& b) <<< 1)`. -/
theorem add_eq_xor_add_and_shl (a b : BitVec w) :
    a + b = (a ^^^ b) + ((a &&& b) <<< 1) := by
  apply eq_of_toNat_eq
  have key := toNat_add_eq_xor_add_and a b
  simp only [toNat_add, toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
  rw [key, Nat.add_mod_mod, Nat.mul_comm]

theorem add_parity_eq_xor_parity (a b : BitVec w) :
    (a + b).getLsbD 0 = (a ^^^ b).getLsbD 0 := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · rw [getLsbD_add_zero a b hw, getLsbD_xor]

theorem toNat_add_mod_two (a b : BitVec w) (hw : 0 < w) :
    (a + b).toNat % 2 = (a.toNat + b.toNat) % 2 := by
  rw [toNat_add]
  have h2 : 2 ∣ 2 ^ w := by
    obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
    exact ⟨2 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  exact Nat.mod_mod_of_dvd _ h2

theorem toNat_xor_mod_two (a b : BitVec w) :
    (a ^^^ b).toNat % 2 = (a.toNat + b.toNat) % 2 := by
  have := toNat_add_eq_xor_add_and a b; omega

theorem add_wraparound (a b : BitVec w) :
    a.toNat + b.toNat = (a + b).toNat + 2 ^ w * (carry w a b false).toNat := by
  have ha := a.isLt
  have hb := b.isLt
  rw [carry_width, toNat_add]
  simp only [Bool.toNat_false, Nat.add_zero]
  by_cases h : a.toNat + b.toNat ≥ 2 ^ w
  · rw [decide_eq_true h, Bool.toNat_true, Nat.mul_one, Nat.mod_eq_sub_mod h,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [decide_eq_false h, Bool.toNat_false, Nat.mul_zero, Nat.add_zero,
      Nat.mod_eq_of_lt (by omega)]

theorem add_eq_xor_add_and_shl_32 (a b : BitVec 32) :
    a + b = (a ^^^ b) + ((a &&& b) <<< 1) := add_eq_xor_add_and_shl a b

theorem parity_32 (a b : BitVec 32) :
    (a + b).getLsbD 0 = (a ^^^ b).getLsbD 0 ∧
    (a + b).toNat % 2 = (a ^^^ b).toNat % 2 := by
  refine ⟨add_parity_eq_xor_parity a b, ?_⟩
  rw [toNat_add_mod_two a b (by decide), toNat_xor_mod_two]

theorem bounds_32 (a b : BitVec 32) :
    (a ^^^ b).toNat ≤ a.toNat + b.toNat ∧ (a + b).toNat ≤ a.toNat + b.toNat ∧
    (a + b).toNat < 2 ^ 32 ∧ a.toNat + b.toNat < 2 ^ 33 :=
  ⟨toNat_xor_le_add a b, toNat_add_le a b, (a + b).isLt, by have := a.isLt; have := b.isLt; omega⟩

theorem wraparound_32 (a b : BitVec 32) :
    a.toNat + b.toNat = (a + b).toNat + 2 ^ 32 * (carry 32 a b false).toNat :=
  add_wraparound a b

end BitVecCarry

end SolverArena

#print axioms SolverArena.elo_zero_sum
#print axioms SolverArena.eloStep_zero_sum
#print axioms SolverArena.elo_zero_sum_iter
#print axioms SolverArena.vbsSum_cons_le
#print axioms SolverArena.vbsSum_cons_lt_iff
#print axioms SolverArena.vbsSum_cons_eq_iff
#print axioms SolverArena.rankBy_complete
#print axioms SolverArena.rankBy_find_isSome
#print axioms SolverArena.rankBy_sorted
#print axioms SolverArena.tierSeq_mono
#print axioms SolverArena.tierSeq_stabilizes
#print axioms SolverArena.difficulty_mono
#print axioms SolverArena.carry_closed
#print axioms SolverArena.wordCarry_le
#print axioms SolverArena.wordCarry_succ
#print axioms SolverArena.parity_odd_operand
#print axioms SolverArena.parity_even_operand
#print axioms SolverArena.Elo.zero_sum
#print axioms SolverArena.Elo.expectedOdds_strictMono
#print axioms SolverArena.Elo.expectedDiff_strictMono
#print axioms SolverArena.Elo.win_strictly_increases_odds
#print axioms SolverArena.Fisher.info_eq_quarter_iff
#print axioms SolverArena.Fisher.curriculum_optimum
#print axioms SolverArena.PriorityFilter.keep_recall
#print axioms SolverArena.PriorityFilter.keep_rescale
#print axioms SolverArena.PriorityFilter.topK_rescale
#print axioms SolverArena.GeneralVBS.vbs_congr_members
#print axioms SolverArena.GeneralVBS.vbs_union_le
#print axioms SolverArena.GeneralVBS.vbs_union_lt
#print axioms SolverArena.BitVecCarry.carry_vector
#print axioms SolverArena.BitVecCarry.toNat_add_eq_xor_add_and
#print axioms SolverArena.BitVecCarry.add_eq_xor_add_and_shl
#print axioms SolverArena.BitVecCarry.add_wraparound
