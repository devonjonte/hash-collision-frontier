/-
  PoseidonOrchardBarriers.lean — Machine-checked Lean 4 formalization of Claw Existence &
  Impossibility Barriers on Poseidon-Orchard (P128Pow5T3 over 255-bit Pallas).

  Pure Lean 4 core (ZERO external dependencies, ZERO sorry, 100% kernel-checked).

  Theorems proved:
    1. `no_injective_fin_lt` — Elementary pigeonhole principle on `Fin n → Fin m` (m < n).
    2. `no_rank5_bilinear_claw_of_right_inv` — Any 6x6 matrix E over Z/pZ (p >= 2) with
       a modular right inverse E * W ≡ I_6 (mod p) CANNOT admit ANY rank-<=5 bilinear
       claw ∑_{r<5} f_r(i) g_r(j) (mod p).
    3. `no_additive_claw_of_right_inv` — Corollary: NO additive claw f(i) + g(j) (mod p).
    4. `round0_exact_additive_claw` & `round0_claw_collision_iff` — Positive theorem:
       1-round Orchard Poseidon (1F) DOES separate into an exact rank-2 additive claw.
    5. `quintic_eval_scaled_right_inv` — Exact universal Z[a, b, c] polynomial identity:
       E(i, j) = (a*i + b*j + c)^5 (0 <= i, j < 6) satisfies E * W = (144000 * a^5 * b^5) * I_6.
    6. `quintic_sbox_no_rank5_claw` & `quintic_sbox_no_additive_claw` — Universal barrier:
       Over EVERY modulus p >= 2 where 144000 * a^5 * b^5 is invertible mod p (in particular
       every prime p > 5 with p ∤ a, b), NO rank-<=5 bilinear claw and NO additive claw
       can represent a single Round-1 S-box (a*u + b*v + c)^5 (mod p).
    7. `pallas_2F_right_inv_verified` & `pallas_2F_no_rank5_claw` & `pallas_2F_no_additive_claw` —
       Concrete deployed 255-bit Pallas barrier: 2-round deployed Orchard Poseidon H_2F(U, V)
       has an explicit verified 6x6 inverse mod PallasP (`by decide`), hence admits NO rank-<=5
       bilinear claw and NO additive claw (even after absorbing Round-0 S-boxes via x^5!).
    8. `pallas_m_hat_eigen_verified` — Concrete deployed 255-bit Pallas verification (`by decide`)
       that M_hat splits into distinct eigenvalues lam1 != lam2 in F_p, with ALL FOUR coupling
       constants alpha1, alpha2, beta1, beta2 != 0 and Krylov det beta1*beta2*(lam2-lam1) != 0.
    9. `partial_round_eigen_decoupling` & `krylov_3round_zero_trail_impossible` —
       In eigen-coordinates (s0, e1, e2), passive lanes decouple across partial rounds, YET
       any 3-consecutive-partial-round S-box-bypassing linear claw trail (Δs0^(0)=Δs0^(1)=Δs0^(2)=0)
       forces Δe1^(0) ≡ Δe2^(0) ≡ 0 (mod p) whenever the Krylov determinant is invertible!
   10. `middle_out_no_intermediate_full_collision` & `middle_out_unique_preimage_pair` —
       Bijective middle-out barrier: distinct colliding inputs can NEVER collide on all 3 lanes
       at any intermediate round k.
-/

namespace PoseidonClawBarriers

/-! ## Helper: Core `Fin 6` Case Splitter (No Mathlib Required) -/

theorem fin6_forall {P : Fin 6 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩)
    (h3 : P ⟨3, by decide⟩) (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩) :
    ∀ i : Fin 6, P i := by
  intro i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4
  | ⟨5, _⟩ => exact h5

/-! ## Part 1: Finite-Field Pigeonhole Principle & Rank-<=5 Bilinear Claw Barrier -/

section PigeonholeRankBarrier

/-- Helper: punch out one value `y0` from `Fin (m + 1)` to land in `Fin m`. -/
def punchOut {m : Nat} (y0 : Fin (m + 1)) (y : Fin (m + 1)) (hne : y ≠ y0) : Fin m :=
  if hlt : y.val < y0.val then
    ⟨y.val, by omega⟩
  else
    ⟨y.val - 1, by
      have hne_val : y.val ≠ y0.val := fun h => hne (Fin.ext h)
      omega⟩

theorem punchOut_injective {m : Nat} (y0 : Fin (m + 1))
    {y1 y2 : Fin (m + 1)} (h1 : y1 ≠ y0) (h2 : y2 ≠ y0)
    (heq : punchOut y0 y1 h1 = punchOut y0 y2 h2) : y1 = y2 := by
  have h1v : y1.val ≠ y0.val := fun h => h1 (Fin.ext h)
  have h2v : y2.val ≠ y0.val := fun h => h2 (Fin.ext h)
  have hv : (punchOut y0 y1 h1).val = (punchOut y0 y2 h2).val := congrArg Fin.val heq
  by_cases c1 : y1.val < y0.val <;> by_cases c2 : y2.val < y0.val
  · simp [punchOut, c1, c2] at hv; exact Fin.ext hv
  · simp [punchOut, c1, c2] at hv; omega
  · simp [punchOut, c1, c2] at hv; omega
  · simp [punchOut, c1, c2] at hv; exact Fin.ext (by omega)

/-- Elementary pigeonhole principle: no function `Fin n → Fin m` with `m < n` is injective. -/
theorem no_injective_fin_lt : ∀ {m n : Nat}, m < n → ∀ (f : Fin n → Fin m), ¬ Function.Injective f
  | 0, n, hlt, f, _ =>
    Nat.not_lt_zero (f ⟨0, hlt⟩).val (f ⟨0, hlt⟩).isLt
  | m + 1, 0, hlt, _, _ =>
    Nat.not_lt_zero (m + 1) hlt
  | m + 1, n + 1, hlt, f, hinj => by
    have hlt' : m < n := Nat.lt_of_succ_lt_succ hlt
    let y0 : Fin (m + 1) := f ⟨n, Nat.lt_succ_self n⟩
    let lift : Fin n → Fin (n + 1) := fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hne_fn : ∀ i : Fin n, f (lift i) ≠ y0 := by
      intro i heq
      have hidx : lift i = ⟨n, Nat.lt_succ_self n⟩ := hinj heq
      have hv : i.val = n := congrArg Fin.val hidx
      omega
    let g : Fin n → Fin m := fun i => punchOut y0 (f (lift i)) (hne_fn i)
    have hg : Function.Injective g := by
      intro i1 i2 heq
      have hf : f (lift i1) = f (lift i2) := punchOut_injective y0 (hne_fn i1) (hne_fn i2) heq
      have hidx : lift i1 = lift i2 := hinj hf
      have hv : (lift i1).val = (lift i2).val := congrArg Fin.val hidx
      exact Fin.ext hv
    exact no_injective_fin_lt hlt' g hg

/-- Base-p encoding of a 5-tuple in `Fin p` into `Fin (p ^ 5)`. -/
def encode5 (p : Nat) (_hp : 0 < p) (v : Fin 5 → Fin p) : Fin (p ^ 5) :=
  let a0 := (v 0).val
  let a1 := (v 1).val
  let a2 := (v 2).val
  let a3 := (v 3).val
  let a4 := (v 4).val
  ⟨a0 + p * (a1 + p * (a2 + p * (a3 + p * a4))), by
    have h0 := (v 0).isLt
    have h1 := (v 1).isLt
    have h2 := (v 2).isLt
    have h3 := (v 3).isLt
    have h4 := (v 4).isLt
    have step : ∀ a b B : Nat, a < p → b < B → a + p * b < p * B := by
      intro a b B ha hb
      have hb1 : b + 1 ≤ B := hb
      have hmul : p * (b + 1) ≤ p * B := Nat.mul_le_mul_left p hb1
      have hdist : p * (b + 1) = p * b + p := by rw [Nat.mul_add, Nat.mul_one]
      omega
    have l3 : a3 + p * a4 < p * p := step a3 a4 p h3 h4
    have l2 : a2 + p * (a3 + p * a4) < p * (p * p) := step a2 _ _ h2 l3
    have l1 : a1 + p * (a2 + p * (a3 + p * a4)) < p * (p * (p * p)) := step a1 _ _ h1 l2
    have l0 : a0 + p * (a1 + p * (a2 + p * (a3 + p * a4))) < p * (p * (p * (p * p))) := step a0 _ _ h0 l1
    have hp5 : p ^ 5 = p * (p * (p * (p * p))) := by
      simp [Nat.pow_succ, Nat.mul_comm]
    omega⟩

theorem div_mod_unique {p a b q1 q2 : Nat} (ha : a < p) (hb : b < p)
    (h : a + p * q1 = b + p * q2) : a = b ∧ q1 = q2 := by
  have hm : (a + p * q1) % p = (b + p * q2) % p := congrArg (· % p) h
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hm
  refine ⟨hm, ?_⟩
  subst hm
  have hmul : p * q1 = p * q2 := Nat.add_left_cancel h
  exact Nat.eq_of_mul_eq_mul_left (Nat.lt_of_le_of_lt (Nat.zero_le a) ha) hmul

theorem encode5_injective (p : Nat) (hp : 0 < p) : Function.Injective (encode5 p hp) := by
  intro u v heq
  have hv := congrArg Fin.val heq
  dsimp [encode5] at hv
  have ⟨e0, r0⟩ := div_mod_unique (u 0).isLt (v 0).isLt hv
  have ⟨e1, r1⟩ := div_mod_unique (u 1).isLt (v 1).isLt r0
  have ⟨e2, r2⟩ := div_mod_unique (u 2).isLt (v 2).isLt r1
  have ⟨e3, e4⟩ := div_mod_unique (u 3).isLt (v 3).isLt r2
  funext i
  match i with
  | ⟨0, _⟩ => exact Fin.ext e0
  | ⟨1, _⟩ => exact Fin.ext e1
  | ⟨2, _⟩ => exact Fin.ext e2
  | ⟨3, _⟩ => exact Fin.ext e3
  | ⟨4, _⟩ => exact Fin.ext e4

/-- Base-p decoding of `Fin (p ^ 6)` into a 6-tuple in `Fin p`. -/
def decode6 (p : Nat) (hp : 0 < p) (x : Fin (p ^ 6)) : Fin 6 → Fin p :=
  fun i =>
    match i with
    | ⟨0, _⟩ => ⟨x.val % p, Nat.mod_lt _ hp⟩
    | ⟨1, _⟩ => ⟨(x.val / p) % p, Nat.mod_lt _ hp⟩
    | ⟨2, _⟩ => ⟨(x.val / p / p) % p, Nat.mod_lt _ hp⟩
    | ⟨3, _⟩ => ⟨(x.val / p / p / p) % p, Nat.mod_lt _ hp⟩
    | ⟨4, _⟩ => ⟨(x.val / p / p / p / p) % p, Nat.mod_lt _ hp⟩
    | ⟨5, _⟩ => ⟨(x.val / p / p / p / p / p) % p, Nat.mod_lt _ hp⟩

theorem decode6_injective (p : Nat) (hp : 0 < p) : Function.Injective (decode6 p hp) := by
  intro x y heq
  have d0 : x.val % p = y.val % p := congrArg Fin.val (congrFun heq 0)
  have d1 : (x.val / p) % p = (y.val / p) % p := congrArg Fin.val (congrFun heq 1)
  have d2 : (x.val / p / p) % p = (y.val / p / p) % p := congrArg Fin.val (congrFun heq 2)
  have d3 : (x.val / p / p / p) % p = (y.val / p / p / p) % p := congrArg Fin.val (congrFun heq 3)
  have d4 : (x.val / p / p / p / p) % p = (y.val / p / p / p / p) % p := congrArg Fin.val (congrFun heq 4)
  have d5 : (x.val / p / p / p / p / p) % p = (y.val / p / p / p / p / p) % p := congrArg Fin.val (congrFun heq 5)
  have hlt_step : ∀ a b : Nat, a < b * p → a / p < b := fun a b h => Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hpow : p ^ 6 = p * p * p * p * p * p := by simp [Nat.pow_succ]
  have hx0 : x.val < p * p * p * p * p * p := by have h := x.isLt; omega
  have hy0 : y.val < p * p * p * p * p * p := by have h := y.isLt; omega
  have hx5 : x.val / p / p / p / p / p < p :=
    hlt_step _ _ (hlt_step _ _ (hlt_step _ _ (hlt_step _ _ (hlt_step _ _ hx0))))
  have hy5 : y.val / p / p / p / p / p < p :=
    hlt_step _ _ (hlt_step _ _ (hlt_step _ _ (hlt_step _ _ (hlt_step _ _ hy0))))
  have q5 : x.val / p / p / p / p / p = y.val / p / p / p / p / p := by
    rw [← Nat.mod_eq_of_lt hx5, ← Nat.mod_eq_of_lt hy5, d5]
  have recon : ∀ u v : Nat, u / p = v / p → u % p = v % p → u = v := by
    intro u v hd hm
    have hu := Nat.div_add_mod u p
    have hv := Nat.div_add_mod v p
    rw [hd, hm] at hu
    omega
  have q4 := recon _ _ q5 d4
  have q3 := recon _ _ q4 d3
  have q2 := recon _ _ q3 d2
  have q1 := recon _ _ q2 d1
  exact Fin.ext (recon _ _ q1 d0)

/-- Sum of 5 terms (indexed by `Fin 5`) in `Int`. -/
def sum5 (g : Fin 5 → Int) : Int :=
  g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩ + g ⟨3, by decide⟩ + g ⟨4, by decide⟩

/-- Sum of 6 terms (indexed by `Fin 6`) in `Int`. -/
def sum6 (g : Fin 6 → Int) : Int :=
  g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩ + g ⟨3, by decide⟩ + g ⟨4, by decide⟩ + g ⟨5, by decide⟩

theorem sum6_mul_left (c : Int) (g : Fin 6 → Int) :
    c * sum6 g = sum6 (fun j => c * g j) := by
  unfold sum6; grind

theorem sum5_mul_left (c : Int) (g : Fin 5 → Int) :
    c * sum5 g = sum5 (fun r => c * g r) := by
  unfold sum5; grind

theorem sum6_mul_right (g : Fin 6 → Int) (c : Int) :
    sum6 g * c = sum6 (fun j => g j * c) := by
  unfold sum6; grind

theorem sum5_mul_right (g : Fin 5 → Int) (c : Int) :
    sum5 g * c = sum5 (fun r => g r * c) := by
  unfold sum5; grind

theorem sum6_sum5_swap (h : Fin 6 → Fin 5 → Int) :
    sum6 (fun j => sum5 (fun r => h j r)) = sum5 (fun r => sum6 (fun j => h j r)) := by
  unfold sum6 sum5; grind

theorem sum6_sum6_swap (h : Fin 6 → Fin 6 → Int) :
    sum6 (fun j => sum6 (fun m => h j m)) = sum6 (fun m => sum6 (fun j => h j m)) := by
  unfold sum6; grind

theorem sum6_congr_mod (p : Int) (f g : Fin 6 → Int) (h : ∀ j, f j % p = g j % p) :
    sum6 f % p = sum6 g % p := by
  unfold sum6
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have h3 := h 3; have h4 := h 4; have h5 := h 5
  have addm : ∀ a b c d : Int, a % p = c % p → b % p = d % p → (a + b) % p = (c + d) % p := by
    intro a b c d h1 h2
    rw [Int.add_emod, h1, h2, ← Int.add_emod]
  exact addm _ _ _ _ (addm _ _ _ _ (addm _ _ _ _ (addm _ _ _ _ (addm _ _ _ _ h0 h1) h2) h3) h4) h5

theorem sum5_congr_mod (p : Int) (f g : Fin 5 → Int) (h : ∀ r, f r % p = g r % p) :
    sum5 f % p = sum5 g % p := by
  unfold sum5
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have addm : ∀ a b c d : Int, a % p = c % p → b % p = d % p → (a + b) % p = (c + d) % p := by
    intro a b c d h1 h2
    rw [Int.add_emod, h1, h2, ← Int.add_emod]
  exact addm _ _ _ _ (addm _ _ _ _ (addm _ _ _ _ (addm _ _ _ _ h0 h1) h2) h3) h4

/-- Kronecker delta on `Fin 6`. -/
def delta6 (i m : Fin 6) : Int := if i = m then 1 else 0

theorem sum6_delta_mul (i : Fin 6) (x : Fin 6 → Int) :
    sum6 (fun m => delta6 i m * x m) = x i := by
  unfold sum6 delta6
  match i with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp
  | ⟨2, _⟩ => simp
  | ⟨3, _⟩ => simp
  | ⟨4, _⟩ => simp
  | ⟨5, _⟩ => simp

/-- CORE RANK-BARRIER THEOREM:
    Let `p ≥ 2` and let `E : Fin 6 → Fin 6 → Int` admit a modular right inverse `W` mod `p`,
    i.e., `(∑_{j<6} E i j * W j m) % p = delta6 i m` for all `i, m : Fin 6`.
    Then `E` CANNOT be represented by ANY rank-≤5 bilinear claw
    `E i j ≡ ∑_{r<5} f r i * g r j (mod p)`. -/
theorem no_rank5_bilinear_claw_of_right_inv
    (p : Nat) (hp : 2 ≤ p)
    (E W : Fin 6 → Fin 6 → Int)
    (hInv : ∀ i m : Fin 6, sum6 (fun j => E i j * W j m) % (p : Int) = delta6 i m)
    (f g : Fin 5 → Fin 6 → Int)
    (hClaw : ∀ i j : Fin 6, E i j % (p : Int) = sum5 (fun r => f r i * g r j) % (p : Int)) :
    False := by
  have hp0 : 0 < p := by omega
  have hpZ : (0 : Int) < (p : Int) := by omega
  have hpZne : (p : Int) ≠ 0 := by omega
  let Phi : (Fin 6 → Fin p) → (Fin 5 → Fin p) := fun x r =>
    let val : Int := sum6 (fun j => g r j * sum6 (fun m => W j m * ((x m).val : Int))) % (p : Int)
    ⟨val.toNat, by
      have hnn : 0 ≤ val := Int.emod_nonneg _ hpZne
      have hlt : val < (p : Int) := Int.emod_lt_of_pos _ hpZ
      omega⟩
  let Psi : (Fin 5 → Fin p) → (Fin 6 → Fin p) := fun y i =>
    let val : Int := sum5 (fun r => f r i * ((y r).val : Int)) % (p : Int)
    ⟨val.toNat, by
      have hnn : 0 ≤ val := Int.emod_nonneg _ hpZne
      have hlt : val < (p : Int) := Int.emod_lt_of_pos _ hpZ
      omega⟩
  have hLeftInv : ∀ x : Fin 6 → Fin p, Psi (Phi x) = x := by
    intro x
    funext i
    apply Fin.ext
    have hMod : sum5 (fun r => f r i * ((Phi x r).val : Int)) % (p : Int) = ((x i).val : Int) := by
      have hPhiVal : ∀ r : Fin 5, ((Phi x r).val : Int) =
          sum6 (fun j => g r j * sum6 (fun m => W j m * ((x m).val : Int))) % (p : Int) := by
        intro r
        dsimp [Phi]
        exact Int.toNat_of_nonneg (Int.emod_nonneg _ hpZne)
      have step1 : sum5 (fun r => f r i * ((Phi x r).val : Int)) % (p : Int) =
          sum5 (fun r => f r i * sum6 (fun j => g r j * sum6 (fun m => W j m * ((x m).val : Int)))) % (p : Int) := by
        apply sum5_congr_mod
        intro r
        rw [hPhiVal r, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      rw [step1]
      have hRearr1 :
          sum5 (fun r => f r i * sum6 (fun j => g r j * sum6 (fun m => W j m * ((x m).val : Int)))) =
          sum6 (fun j => sum5 (fun r => f r i * g r j) * sum6 (fun m => W j m * ((x m).val : Int))) := by
        have e1 : ∀ r, f r i * sum6 (fun j => g r j * sum6 (fun m => W j m * ((x m).val : Int))) =
            sum6 (fun j => (f r i * g r j) * sum6 (fun m => W j m * ((x m).val : Int))) := by
          intro r
          rw [sum6_mul_left]
          congr 1; funext j; rw [Int.mul_assoc]
        have hsum : sum5 (fun r => f r i * sum6 (fun j => g r j * sum6 (fun m => W j m * ((x m).val : Int)))) =
            sum5 (fun r => sum6 (fun j => (f r i * g r j) * sum6 (fun m => W j m * ((x m).val : Int)))) := by
          congr 1; funext r; exact e1 r
        rw [hsum, ← sum6_sum5_swap]
        congr 1; funext j
        rw [← sum5_mul_right]
      rw [hRearr1]
      have step2 :
          sum6 (fun j => sum5 (fun r => f r i * g r j) * sum6 (fun m => W j m * ((x m).val : Int))) % (p : Int) =
          sum6 (fun j => E i j * sum6 (fun m => W j m * ((x m).val : Int))) % (p : Int) := by
        apply sum6_congr_mod
        intro j
        rw [Int.mul_emod, ← hClaw i j, ← Int.mul_emod]
      rw [step2]
      have hRearr2 :
          sum6 (fun j => E i j * sum6 (fun m => W j m * ((x m).val : Int))) =
          sum6 (fun m => sum6 (fun j => E i j * W j m) * ((x m).val : Int)) := by
        have e2 : ∀ j, E i j * sum6 (fun m => W j m * ((x m).val : Int)) =
            sum6 (fun m => (E i j * W j m) * ((x m).val : Int)) := by
          intro j
          rw [sum6_mul_left]
          congr 1; funext m; rw [Int.mul_assoc]
        have hsum : sum6 (fun j => E i j * sum6 (fun m => W j m * ((x m).val : Int))) =
            sum6 (fun j => sum6 (fun m => (E i j * W j m) * ((x m).val : Int))) := by
          congr 1; funext j; exact e2 j
        rw [hsum, sum6_sum6_swap]
        congr 1; funext m
        rw [← sum6_mul_right]
      rw [hRearr2]
      have step3 :
          sum6 (fun m => sum6 (fun j => E i j * W j m) * ((x m).val : Int)) % (p : Int) =
          sum6 (fun m => delta6 i m * ((x m).val : Int)) % (p : Int) := by
        apply sum6_congr_mod
        intro m
        have hdm : delta6 i m % (p : Int) = delta6 i m := by
          unfold delta6
          split
          · exact Int.emod_eq_of_lt (by omega) (by omega)
          · exact Int.zero_emod _
        calc (sum6 (fun j => E i j * W j m) * ((x m).val : Int)) % (p : Int)
            = ((sum6 (fun j => E i j * W j m) % (p : Int)) * (((x m).val : Int) % (p : Int))) % (p : Int) :=
                Int.mul_emod _ _ _
          _ = ((delta6 i m % (p : Int)) * (((x m).val : Int) % (p : Int))) % (p : Int) := by
                rw [hInv i m, hdm]
          _ = (delta6 i m * ((x m).val : Int)) % (p : Int) := (Int.mul_emod _ _ _).symm
      rw [step3, sum6_delta_mul]
      have hxi : (0 : Int) ≤ ((x i).val : Int) ∧ ((x i).val : Int) < (p : Int) := by
        have := (x i).isLt; omega
      exact Int.emod_eq_of_lt hxi.1 hxi.2
    dsimp [Psi]
    rw [hMod]
    exact Int.toNat_natCast _
  have hPhiInj : Function.Injective Phi := by
    intro x1 x2 hEq
    have := congrArg Psi hEq
    rwa [hLeftInv x1, hLeftInv x2] at this
  let F : Fin (p ^ 6) → Fin (p ^ 5) := fun z => encode5 p hp0 (Phi (decode6 p hp0 z))
  have hFInj : Function.Injective F :=
    (encode5_injective p hp0).comp (hPhiInj.comp (decode6_injective p hp0))
  have hLt : p ^ 5 < p ^ 6 := by
    have hpow : p ^ 6 = p ^ 5 * p := Nat.pow_succ p 5
    rw [hpow]
    have hp5pos : 0 < p ^ 5 := Nat.pow_pos hp0
    calc p ^ 5 = p ^ 5 * 1 := (Nat.mul_one _).symm
      _ < p ^ 5 * p := Nat.mul_lt_mul_of_pos_left (by omega) hp5pos
  exact no_injective_fin_lt hLt F hFInj

/-- Corollary: NO additive claw `f(i) + g(j) ≡ E i j (mod p)` exists whenever `E` has a 6x6 right inverse. -/
theorem no_additive_claw_of_right_inv
    (p : Nat) (hp : 2 ≤ p)
    (E W : Fin 6 → Fin 6 → Int)
    (hInv : ∀ i m : Fin 6, sum6 (fun j => E i j * W j m) % (p : Int) = delta6 i m)
    (f g : Fin 6 → Int)
    (hAdd : ∀ i j : Fin 6, E i j % (p : Int) = (f i + g j) % (p : Int)) :
    False := by
  let F : Fin 5 → Fin 6 → Int := fun r i =>
    match r.val with
    | 0 => f i
    | 1 => 1
    | _ => 0
  let G : Fin 5 → Fin 6 → Int := fun r j =>
    match r.val with
    | 0 => 1
    | 1 => g j
    | _ => 0
  apply no_rank5_bilinear_claw_of_right_inv p hp E W hInv F G
  intro i j
  have hs : sum5 (fun r => F r i * G r j) = f i + g j := by
    unfold sum5 F G
    simp
  rw [hs]
  exact hAdd i j

end PigeonholeRankBarrier

/-! ## Part 2: Positive Theorem — Round 0 (1F) DOES Separate into an Exact Additive Claw -/

section Round0PositiveClaw

/-- 1-round Orchard Poseidon digest (universal Z-identity, valid in every commutative ring / F_p). -/
def orchard1F (M00 M01 M02 c0 c1 c2 cap u v : Int) : Int :=
  M00 * (u + c0) ^ 5 + M01 * (v + c1) ^ 5 + M02 * (cap + c2) ^ 5

/-- Theorem (Positive Claw): 1-round Orchard Poseidon H_1F(u, v) separates EXACTLY into f(u) + g(v). -/
theorem round0_exact_additive_claw (M00 M01 M02 c0 c1 c2 cap : Int) :
    ∃ (f g : Int → Int), ∀ u v : Int, orchard1F M00 M01 M02 c0 c1 c2 cap u v = f u + g v := by
  refine ⟨fun u => M00 * (u + c0) ^ 5 + M02 * (cap + c2) ^ 5, fun v => M01 * (v + c1) ^ 5, ?_⟩
  intro u v
  unfold orchard1F
  grind

/-- Exact claw collision equivalence for 1F: H_1F(u1, v1) = H_1F(u2, v2) ↔ f(u1) - f(u2) = g(v2) - g(v1). -/
theorem round0_claw_collision_iff (M00 M01 M02 c0 c1 c2 cap u1 v1 u2 v2 : Int) :
    orchard1F M00 M01 M02 c0 c1 c2 cap u1 v1 = orchard1F M00 M01 M02 c0 c1 c2 cap u2 v2 ↔
    M00 * (u1 + c0) ^ 5 - M00 * (u2 + c0) ^ 5 = M01 * (v2 + c1) ^ 5 - M01 * (v1 + c1) ^ 5 := by
  unfold orchard1F
  grind

/-- Mixed 2nd finite difference vanishes identically for ANY additive claw f(u) + g(v). -/
theorem additive_claw_mixed_diff_zero (f g : Int → Int) (u1 u2 v1 v2 : Int) :
    (f u1 + g v1) - (f u1 + g v2) - (f u2 + g v1) + (f u2 + g v2) = 0 := by
  omega

end Round0PositiveClaw

/-! ## Part 3: Universal Symbolic Rank-6 Barrier for a Single Round-1 Quintic S-Box (a*u + b*v + c)^5 -/

section UniversalQuinticBarrier

/-- 6x6 matrix multiplication over `Int`. -/
def mm6 (A B : Fin 6 → Fin 6 → Int) : Fin 6 → Fin 6 → Int :=
  fun i j => sum6 (fun k => A i k * B k j)

theorem mm6_assoc (A B C : Fin 6 → Fin 6 → Int) :
    mm6 (mm6 A B) C = mm6 A (mm6 B C) := by
  funext i j
  unfold mm6
  have h1 : sum6 (fun k => sum6 (fun m => A i m * B m k) * C k j) =
      sum6 (fun k => sum6 (fun m => A i m * B m k * C k j)) := by
    congr 1; funext k; rw [sum6_mul_right]
  have h2 : sum6 (fun m => A i m * sum6 (fun k => B m k * C k j)) =
      sum6 (fun m => sum6 (fun k => A i m * (B m k * C k j))) := by
    congr 1; funext m; rw [sum6_mul_left]
  rw [h1, h2, sum6_sum6_swap]
  congr 1; funext m; congr 1; funext k; rw [Int.mul_assoc]

/-- Scalar times identity matrix `s * I_6`. -/
def scI6 (s : Int) : Fin 6 → Fin 6 → Int := fun i j => s * delta6 i j

theorem mm6_scI6_right (A : Fin 6 → Fin 6 → Int) (s : Int) :
    mm6 A (scI6 s) = fun i j => s * A i j := by
  funext i j
  unfold mm6 scI6 delta6 sum6
  match j with
  | ⟨0, _⟩ => simp [Int.mul_comm]
  | ⟨1, _⟩ => simp [Int.mul_comm]
  | ⟨2, _⟩ => simp [Int.mul_comm]
  | ⟨3, _⟩ => simp [Int.mul_comm]
  | ⟨4, _⟩ => simp [Int.mul_comm]
  | ⟨5, _⟩ => simp [Int.mul_comm]

theorem mm6_scale_left (s : Int) (A B : Fin 6 → Fin 6 → Int) :
    mm6 (fun i j => s * A i j) B = fun i j => s * mm6 A B i j := by
  funext i j
  unfold mm6
  rw [sum6_mul_left]
  congr 1; funext k; rw [Int.mul_assoc]

/-- 6x6 Vandermonde matrix V_{i,k} = i^k on {0,1,2,3,4,5}. -/
def matVu : Fin 6 → Fin 6 → Int := fun i k => (i.val : Int) ^ k.val
def matVuT : Fin 6 → Fin 6 → Int := fun k j => matVu j k

/-- Exact integer matrix 120 * V^{-1}. -/
def matVuInv120 : Fin 6 → Fin 6 → Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 120 | 0, _ => 0
  | 1, 0 => -274 | 1, 1 => 600 | 1, 2 => -600 | 1, 3 => 400 | 1, 4 => -150 | 1, 5 => 24
  | 2, 0 => 225  | 2, 1 => -770 | 2, 2 => 1070 | 2, 3 => -780 | 2, 4 => 305 | 2, 5 => -50
  | 3, 0 => -85  | 3, 1 => 355 | 3, 2 => -590 | 3, 3 => 490 | 3, 4 => -205 | 3, 5 => 35
  | 4, 0 => 15   | 4, 1 => -70 | 4, 2 => 130 | 4, 3 => -120 | 4, 4 => 55 | 4, 5 => -10
  | 5, 0 => -1   | 5, 1 => 5 | 5, 2 => -10 | 5, 3 => 10 | 5, 4 => -5 | 5, 5 => 1
  | _, _ => 0

def matVuInv120T : Fin 6 → Fin 6 → Int := fun i j => matVuInv120 j i

theorem vu_mul_inv120 : mm6 matVu matVuInv120 = scI6 120 := by
  funext i j
  revert j; revert i
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

theorem vuT_mul_inv120T : mm6 matVuT matVuInv120T = scI6 120 := by
  funext i j
  revert j; revert i
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Diagonal power matrices D_x = diag(1, x, x^2, x^3, x^4, x^5) and its x^5-scaled inverse. -/
def matDiagPow (x : Int) : Fin 6 → Fin 6 → Int :=
  fun i j => if i = j then x ^ i.val else 0

def matDiagPowInv (x : Int) : Fin 6 → Fin 6 → Int :=
  fun i j => if i = j then x ^ (5 - i.val) else 0

theorem diagPow_mul_inv (x : Int) :
    mm6 (matDiagPow x) (matDiagPowInv x) = scI6 (x ^ 5) := by
  funext i j
  revert j; revert i
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only [mm6, matDiagPow, matDiagPowInv, scI6, delta6, sum6]; simp; try grind)

/-- Diagonal binomial matrix diag(1, 5, 10, 10, 5, 1) and its 10-scaled inverse diag(10, 2, 1, 1, 2, 10). -/
def matDbin : Fin 6 → Fin 6 → Int := fun i j =>
  if i = j then match i.val with | 0 => 1 | 1 => 5 | 2 => 10 | 3 => 10 | 4 => 5 | _ => 1 else 0

def matDbinInv10 : Fin 6 → Fin 6 → Int := fun i j =>
  if i = j then match i.val with | 0 => 10 | 1 => 2 | 2 => 1 | 3 => 1 | 4 => 2 | _ => 10 else 0

theorem dbin_mul_inv10 : mm6 matDbin matDbinInv10 = scI6 10 := by
  funext i j
  revert j; revert i
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Anti-upper-triangular Pascal matrix P(c)_{k,l} = binom(5-k, l) * c^(5-k-l) (k+l <= 5). -/
def matPascal (c : Int) : Fin 6 → Fin 6 → Int := fun k l =>
  match k.val, l.val with
  | 0, 0 => c ^ 5 | 0, 1 => 5 * c ^ 4 | 0, 2 => 10 * c ^ 3 | 0, 3 => 10 * c ^ 2 | 0, 4 => 5 * c | 0, 5 => 1
  | 1, 0 => c ^ 4 | 1, 1 => 4 * c ^ 3 | 1, 2 => 6 * c ^ 2  | 1, 3 => 4 * c      | 1, 4 => 1     | 1, 5 => 0
  | 2, 0 => c ^ 3 | 2, 1 => 3 * c ^ 2 | 2, 2 => 3 * c      | 2, 3 => 1          | 2, _ => 0
  | 3, 0 => c ^ 2 | 3, 1 => 2 * c     | 3, 2 => 1          | 3, _ => 0
  | 4, 0 => c     | 4, 1 => 1         | 4, _ => 0
  | 5, 0 => 1     | 5, _ => 0
  | _, _ => 0

/-- Exact integer-polynomial inverse P(c)^{-1}_{r,s} = (-c)^(r+s-5) * binom(r, 5-s) (r+s >= 5). -/
def matPascalInv (c : Int) : Fin 6 → Fin 6 → Int := fun r s =>
  match r.val, s.val with
  | 0, 5 => 1
  | 1, 4 => 1 | 1, 5 => -c
  | 2, 3 => 1 | 2, 4 => -2 * c | 2, 5 => c ^ 2
  | 3, 2 => 1 | 3, 3 => -3 * c | 3, 4 => 3 * c ^ 2  | 3, 5 => -(c ^ 3)
  | 4, 1 => 1 | 4, 2 => -4 * c | 4, 3 => 6 * c ^ 2  | 4, 4 => -4 * c ^ 3  | 4, 5 => c ^ 4
  | 5, 0 => 1 | 5, 1 => -5 * c | 5, 2 => 10 * c ^ 2 | 5, 3 => -10 * c ^ 3 | 5, 4 => 5 * c ^ 4 | 5, 5 => -(c ^ 5)
  | _, _ => 0

private theorem pascal_row0 (c : Int) : ∀ j : Fin 6, mm6 (matPascal c) (matPascalInv c) ⟨0, by decide⟩ j = scI6 1 ⟨0, by decide⟩ j := by
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> (dsimp only [mm6, matPascal, matPascalInv, scI6, delta6, sum6]; simp; try grind)

private theorem pascal_row1 (c : Int) : ∀ j : Fin 6, mm6 (matPascal c) (matPascalInv c) ⟨1, by decide⟩ j = scI6 1 ⟨1, by decide⟩ j := by
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> (dsimp only [mm6, matPascal, matPascalInv, scI6, delta6, sum6]; simp; try grind)

private theorem pascal_row2 (c : Int) : ∀ j : Fin 6, mm6 (matPascal c) (matPascalInv c) ⟨2, by decide⟩ j = scI6 1 ⟨2, by decide⟩ j := by
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> (dsimp only [mm6, matPascal, matPascalInv, scI6, delta6, sum6]; simp; try grind)

private theorem pascal_row3 (c : Int) : ∀ j : Fin 6, mm6 (matPascal c) (matPascalInv c) ⟨3, by decide⟩ j = scI6 1 ⟨3, by decide⟩ j := by
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> (dsimp only [mm6, matPascal, matPascalInv, scI6, delta6, sum6]; simp; try grind)

private theorem pascal_row4 (c : Int) : ∀ j : Fin 6, mm6 (matPascal c) (matPascalInv c) ⟨4, by decide⟩ j = scI6 1 ⟨4, by decide⟩ j := by
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> (dsimp only [mm6, matPascal, matPascalInv, scI6, delta6, sum6]; simp; try grind)

private theorem pascal_row5 (c : Int) : ∀ j : Fin 6, mm6 (matPascal c) (matPascalInv c) ⟨5, by decide⟩ j = scI6 1 ⟨5, by decide⟩ j := by
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> (dsimp only [mm6, matPascal, matPascalInv, scI6, delta6, sum6]; simp; try grind)

/-- Universal identity: P(c) * P(c)^{-1} = I_6 in Z[c]. -/
theorem pascal_mul_inv (c : Int) : mm6 (matPascal c) (matPascalInv c) = scI6 1 := by
  funext i j
  match i with
  | ⟨0, _⟩ => exact pascal_row0 c j
  | ⟨1, _⟩ => exact pascal_row1 c j
  | ⟨2, _⟩ => exact pascal_row2 c j
  | ⟨3, _⟩ => exact pascal_row3 c j
  | ⟨4, _⟩ => exact pascal_row4 c j
  | ⟨5, _⟩ => exact pascal_row5 c j

/-- The 6x6 evaluation matrix of a single quintic S-box E(i, j) = (a*i + b*j + c)^5. -/
def quinticEval (a b c : Int) : Fin 6 → Fin 6 → Int :=
  fun i j => (a * (i.val : Int) + b * (j.val : Int) + c) ^ 5

/-- Universal scalar binomial identity `(u + v + c)^5` in expanded Horner/Pascal form. -/
private theorem trinomial_pow5 (u v c : Int) :
    (u + v + c) ^ 5 =
      1 * (c ^ 5 + 5 * c ^ 4 * v + 10 * c ^ 3 * v ^ 2 + 10 * c ^ 2 * v ^ 3 + 5 * c * v ^ 4 + v ^ 5)
    + 5 * u * (c ^ 4 + 4 * c ^ 3 * v + 6 * c ^ 2 * v ^ 2 + 4 * c * v ^ 3 + v ^ 4)
    + 10 * u ^ 2 * (c ^ 3 + 3 * c ^ 2 * v + 3 * c * v ^ 2 + v ^ 3)
    + 10 * u ^ 3 * (c ^ 2 + 2 * c * v + v ^ 2)
    + 5 * u ^ 4 * (c + v)
    + u ^ 5 := by
  grind

/-- Helper: evaluate `matDiagPow x * B` at `(i, j)`. -/
private theorem mm6_diagPow_left (x : Int) (B : Fin 6 → Fin 6 → Int) (i j : Fin 6) :
    mm6 (matDiagPow x) B i j = x ^ i.val * B i j := by
  revert i
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only [mm6, matDiagPow, sum6]; simp)

/-- Helper: evaluate `matDbin * B` at `(i, j)`. -/
private theorem mm6_dbin_left (B : Fin 6 → Fin 6 → Int) (i j : Fin 6) :
    mm6 matDbin B i j = (match i.val with | 0 => 1 | 1 => 5 | 2 => 10 | 3 => 10 | 4 => 5 | _ => 1) * B i j := by
  revert i
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only [mm6, matDbin, sum6]; simp)

/-- Helper: right-hand product of the 6-matrix factorization for arbitrary `(i, j)`. -/
private theorem quintic_rhs_eval (a b c : Int) (i j : Fin 6) :
    mm6 matVu (mm6 (matDiagPow a) (mm6 matDbin (mm6 (matPascal c) (mm6 (matDiagPow b) matVuT)))) i j =
      let u : Int := a * (i.val : Int)
      let v : Int := b * (j.val : Int)
      1 * (c ^ 5 + 5 * c ^ 4 * v + 10 * c ^ 3 * v ^ 2 + 10 * c ^ 2 * v ^ 3 + 5 * c * v ^ 4 + v ^ 5)
    + 5 * u * (c ^ 4 + 4 * c ^ 3 * v + 6 * c ^ 2 * v ^ 2 + 4 * c * v ^ 3 + v ^ 4)
    + 10 * u ^ 2 * (c ^ 3 + 3 * c ^ 2 * v + 3 * c * v ^ 2 + v ^ 3)
    + 10 * u ^ 3 * (c ^ 2 + 2 * c * v + v ^ 2)
    + 5 * u ^ 4 * (c + v)
    + u ^ 5 := by
  let v : Int := b * (j.val : Int)
  let M_b := mm6 (matDiagPow b) matVuT
  let M_P := mm6 (matPascal c) M_b
  let M_bin := mm6 matDbin M_P
  let M_a := mm6 (matDiagPow a) M_bin
  have hb : ∀ l : Fin 6, M_b l j = v ^ l.val := by
    intro l
    change mm6 (matDiagPow b) matVuT l j = v ^ l.val
    rw [mm6_diagPow_left]
    dsimp [matVuT, matVu, v]
    rw [Int.mul_pow]
  have hp : ∀ k : Fin 6, M_P k j =
      match k.val with
      | 0 => c ^ 5 + 5 * c ^ 4 * v + 10 * c ^ 3 * v ^ 2 + 10 * c ^ 2 * v ^ 3 + 5 * c * v ^ 4 + v ^ 5
      | 1 => c ^ 4 + 4 * c ^ 3 * v + 6 * c ^ 2 * v ^ 2 + 4 * c * v ^ 3 + v ^ 4
      | 2 => c ^ 3 + 3 * c ^ 2 * v + 3 * c * v ^ 2 + v ^ 3
      | 3 => c ^ 2 + 2 * c * v + v ^ 2
      | 4 => c + v
      | _ => 1 := by
    refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> (
      change sum6 (fun l => matPascal c _ l * M_b l j) = _
      unfold sum6
      dsimp only []
      rw [hb, hb, hb, hb, hb, hb]
      dsimp only [matPascal]
      simp
      try grind)
  have hbin : ∀ k : Fin 6, M_bin k j =
      (match k.val with | 0 => 1 | 1 => 5 | 2 => 10 | 3 => 10 | 4 => 5 | _ => 1) * M_P k j :=
    fun k => mm6_dbin_left M_P k j
  have ha : ∀ k : Fin 6, M_a k j = a ^ k.val * M_bin k j :=
    fun k => mm6_diagPow_left a M_bin k j
  change sum6 (fun k => matVu i k * M_a k j) = _
  unfold sum6
  dsimp only []
  rw [ha, ha, ha, ha, ha, ha]
  rw [hbin, hbin, hbin, hbin, hbin, hbin]
  rw [hp, hp, hp, hp, hp, hp]
  dsimp only [matVu]
  simp
  try grind

/-- Exact universal matrix factorization of `quinticEval a b c` over `Z[a, b, c]`. -/
theorem quintic_eval_factorization (a b c : Int) :
    quinticEval a b c =
      mm6 matVu (mm6 (matDiagPow a) (mm6 matDbin (mm6 (matPascal c) (mm6 (matDiagPow b) matVuT)))) := by
  funext i j
  rw [quintic_rhs_eval]
  exact trinomial_pow5 (a * (i.val : Int)) (b * (j.val : Int)) c

/-- Explicit scaled right inverse W(a, b, c) of `quinticEval a b c` in Z[a, b, c]. -/
def quinticScaledInv (a b c : Int) : Fin 6 → Fin 6 → Int :=
  mm6 matVuInv120T (mm6 (matDiagPowInv b) (mm6 (matPascalInv c) (mm6 matDbinInv10 (mm6 (matDiagPowInv a) matVuInv120))))

/-- UNIVERSAL SYMBOLIC RIGHT-INVERSE THEOREM:
    `quinticEval a b c * quinticScaledInv a b c = (144000 * a^5 * b^5) * I_6` in `Z[a, b, c]`. -/
theorem quintic_eval_scaled_right_inv (a b c : Int) :
    mm6 (quinticEval a b c) (quinticScaledInv a b c) = scI6 (144000 * a ^ 5 * b ^ 5) := by
  rw [quintic_eval_factorization]
  unfold quinticScaledInv
  simp only [← mm6_assoc]
  have t1 : mm6 (mm6 (mm6 (mm6 (mm6 (mm6 matVu (matDiagPow a)) matDbin) (matPascal c)) (matDiagPow b)) matVuT) matVuInv120T =
      fun i j => 120 * mm6 (mm6 (mm6 (mm6 matVu (matDiagPow a)) matDbin) (matPascal c)) (matDiagPow b) i j := by
    rw [mm6_assoc, vuT_mul_inv120T, mm6_scI6_right]
  rw [t1]
  simp only [mm6_scale_left]
  have t2 : mm6 (mm6 (mm6 (mm6 (mm6 matVu (matDiagPow a)) matDbin) (matPascal c)) (matDiagPow b)) (matDiagPowInv b) =
      fun i j => b ^ 5 * mm6 (mm6 (mm6 matVu (matDiagPow a)) matDbin) (matPascal c) i j := by
    rw [mm6_assoc, diagPow_mul_inv, mm6_scI6_right]
  rw [t2]
  simp only [mm6_scale_left]
  have t3 : mm6 (mm6 (mm6 (mm6 matVu (matDiagPow a)) matDbin) (matPascal c)) (matPascalInv c) =
      fun i j => 1 * mm6 (mm6 matVu (matDiagPow a)) matDbin i j := by
    rw [mm6_assoc, pascal_mul_inv, mm6_scI6_right]
  rw [t3]
  simp only [mm6_scale_left]
  have t4 : mm6 (mm6 (mm6 matVu (matDiagPow a)) matDbin) matDbinInv10 =
      fun i j => 10 * mm6 matVu (matDiagPow a) i j := by
    rw [mm6_assoc, dbin_mul_inv10, mm6_scI6_right]
  rw [t4]
  simp only [mm6_scale_left]
  have t5 : mm6 (mm6 matVu (matDiagPow a)) (matDiagPowInv a) =
      fun i j => a ^ 5 * matVu i j := by
    rw [mm6_assoc, diagPow_mul_inv, mm6_scI6_right]
  rw [t5]
  simp only [mm6_scale_left]
  rw [vu_mul_inv120]
  funext i j
  unfold scI6 delta6
  grind

/-- UNIVERSAL RANK-6 CLAW BARRIER FOR A SINGLE ROUND-1 S-BOX `(a*u + b*v + c)^5`:
    Over EVERY modulus `p >= 2` where `144000 * a^5 * b^5` has a modular inverse `sInv` mod `p`
    (which holds for EVERY prime `p > 5` with `p ∤ a` and `p ∤ b`, including Pallas!),
    NO rank-<=5 bilinear claw `∑_{r<5} f_r(u) g_r(v)` can represent `(a*u + b*v + c)^5 (mod p)`. -/
theorem quintic_sbox_no_rank5_claw
    (p : Nat) (hp : 2 ≤ p) (a b c sInv : Int)
    (hUnit : (144000 * a ^ 5 * b ^ 5 * sInv) % (p : Int) = 1)
    (f g : Fin 5 → Int → Int)
    (hClaw : ∀ u v : Int, ((a * u + b * v + c) ^ 5) % (p : Int) = sum5 (fun r => f r u * g r v) % (p : Int)) :
    False := by
  let W : Fin 6 → Fin 6 → Int := fun j m => quinticScaledInv a b c j m * sInv
  have hInv : ∀ i m : Fin 6, sum6 (fun j => quinticEval a b c i j * W j m) % (p : Int) = delta6 i m := by
    intro i m
    have hmul : sum6 (fun j => quinticEval a b c i j * (quinticScaledInv a b c j m * sInv)) =
        mm6 (quinticEval a b c) (quinticScaledInv a b c) i m * sInv := by
      unfold mm6
      rw [sum6_mul_right]
      congr 1; funext j; rw [Int.mul_assoc]
    change sum6 (fun j => quinticEval a b c i j * (quinticScaledInv a b c j m * sInv)) % (p : Int) = delta6 i m
    rw [hmul, quintic_eval_scaled_right_inv]
    unfold scI6 delta6
    split
    · simp only [Int.mul_one]; exact hUnit
    · simp only [Int.mul_zero, Int.zero_mul, Int.zero_emod]
  apply no_rank5_bilinear_claw_of_right_inv p hp (quinticEval a b c) W hInv
      (fun r i => f r (i.val : Int)) (fun r j => g r (j.val : Int))
  intro i j
  exact hClaw (i.val : Int) (j.val : Int)

/-- Corollary: NO additive claw `f(u) + g(v)` can represent `(a*u + b*v + c)^5 (mod p)`
    for any prime `p > 5` with `p ∤ a, p ∤ b`. -/
theorem quintic_sbox_no_additive_claw
    (p : Nat) (hp : 2 ≤ p) (a b c sInv : Int)
    (hUnit : (144000 * a ^ 5 * b ^ 5 * sInv) % (p : Int) = 1)
    (f g : Int → Int)
    (hAdd : ∀ u v : Int, ((a * u + b * v + c) ^ 5) % (p : Int) = (f u + g v) % (p : Int)) :
    False := by
  let F : Fin 5 → Int → Int := fun r u =>
    match r.val with | 0 => f u | 1 => 1 | _ => 0
  let G : Fin 5 → Int → Int := fun r v =>
    match r.val with | 0 => 1 | 1 => g v | _ => 0
  apply quintic_sbox_no_rank5_claw p hp a b c sInv hUnit F G
  intro u v
  have hs : sum5 (fun r => F r u * G r v) = f u + g v := by
    unfold sum5 F G; simp
  rw [hs]
  exact hAdd u v

end UniversalQuinticBarrier

/-! ## Part 4: Concrete Deployed 255-Bit Pallas 2-Round Orchard Poseidon Rank-6 Barrier -/

section Pallas2FBarrier

/-- Deployed Orchard Pallas prime p = 2^254 + 0x224698fc094cf91b992d30ed00000001. -/
def PallasP : Nat :=
  0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001

def PallasPZ : Int := (PallasP : Int)

/-- Deployed Orchard 3x3 MDS entries (Zcash Orchard P128Pow5T3 specification). -/
def m00 : Int := 0x0ab5e5b874a68de7b3d59fbdc8c9ead497d7a0ab23850b56323f2486d7e11b63
def m01 : Int := 0x31916628e58a5abb293f0f0d886c7954240d4a7cbf7357368eca5596e996ab5e
def m02 : Int := 0x07c045d5f5e9e5a6d803952bbb364fdfa0a3b71a5fb1573519d1cf25d8e8345d
def m10 : Int := 0x233162630ebf9ed7f8e24f66822c2d9f3a0a464048bd770ad049cdc8d085167c
def m11 : Int := 0x25cae2599892a8b0b36664548d60957d78f8365c85bbab07402270113e047a2e
def m12 : Int := 0x22f5b5e1e6081c9774938717989a19579aad3d8262efd83ff84d806f685f747a
def m20 : Int := 0x2e29dd59c64b1037f333aa91c383346421680eabc56bc15dfee7a9944f84dbe4
def m21 : Int := 0x1d1aab4ec1cd678892d15e7dceef1665cbeaf48b3a0624c3c771effa43263664
def m22 : Int := 0x3bf763086a18936451e0cbead65516b975872c39b59a31f615639415f6e85ef1

/-- Deployed Orchard Round-0 & Round-1 constants and capacity 2^65. -/
def rc0_0 : Int := 0x360d7470611e473d353f628f76d110f34e71162f31003b7057538c2596426303
def rc0_1 : Int := 0x2bab94d7ae222d135dc3c6c5febfaa314908ac2f12ebe06fbdb74213bf63188b
def rc0_2 : Int := 0x150c93fef652fb1c2bf03e1a29aa871fef77e7d736766c5d0939d92753cc5dc8
def rc1_0 : Int := 0x3270661e68928b3a955d55db56dc57c103cc0a60141e894e14259dce537782b2
def rc1_1 : Int := 0x073f116f04122e25a0b7afe4e2057299b407c370f2b5a1ccce9fb9ffc345afb3
def rc1_2 : Int := 0x2a32ec5c4ee5b1837affd09c1f53f5fd55c9cd2061ae93ca8ebad76fc71554d8
def capVal : Int := (1 : Int) <<< 65

def pow5ModP (x : Int) : Int :=
  let a := x % PallasPZ
  let a2 := (a * a) % PallasPZ
  let a4 := (a2 * a2) % PallasPZ
  (a4 * a) % PallasPZ

/-- Exact 2-round deployed Orchard Poseidon H_2F(U, V) parameterized by Round-0 S-box outputs
    U = (nk + rc0_0)^5, V = (rho + rc0_1)^5 (exact bijection on F_p^2 since gcd(5, P-1) = 1). -/
def pallasH2F_UV (U V : Int) : Int :=
  let cap5 := pow5ModP (capVal + rc0_2)
  let x0 := (m00 * U + m01 * V + m02 * cap5 + rc1_0) % PallasPZ
  let x1 := (m10 * U + m11 * V + m12 * cap5 + rc1_1) % PallasPZ
  let x2 := (m20 * U + m21 * V + m22 * cap5 + rc1_2) % PallasPZ
  (m00 * pow5ModP x0 + m01 * pow5ModP x1 + m02 * pow5ModP x2) % PallasPZ

/-- Exact 2-round deployed Orchard Poseidon H_2F(nk, rho) directly on raw inputs (nk, rho). -/
def pallasH2F_raw (nk rho : Int) : Int :=
  pallasH2F_UV (pow5ModP (nk + rc0_0)) (pow5ModP (rho + rc0_1))

/-- 6x6 evaluation matrix E_Pallas2F(i, j) = pallasH2F_UV(i, j) for i, j ∈ {0..5}. -/
def pallasE2F : Fin 6 → Fin 6 → Int :=
  fun i j => pallasH2F_UV (i.val : Int) (j.val : Int)

/-- Explicit 6x6 inverse matrix of pallasE2F mod PallasP. -/
def pallasE2FInv : Fin 6 → Fin 6 → Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 0x13a40b2b92e5e238c0f261ce43ea658202972c7bb9d5d221c7b4ec5ee9fd44d6
  | 0, 1 => 0x00b16ffe24c80ad7d9c83dc704127af9a7e90c09df9a4e2c983d3cded8e3400c
  | 0, 2 => 0x0656a6626dee6bd584d457a7a666aa380aca21d6fedb75beca5ccc6d7b1556a3
  | 0, 3 => 0x3cbd8e090ab8f6976046ba63378f36e113291263220c676f6c00d7d6c3d23991
  | 0, 4 => 0x04252af48b28f3f3f16f8fd83a014074fa6ab2c1cd03eb9c8f8bf6236636cfa0
  | 0, 5 => 0x301d843060bdb5cf7fbe87d73f53b94d8040410b7e4c1f480c62c7065d0c8fb9
  | 1, 0 => 0x015b59b37365bfb3ac6fc010b0dd9409366aa9a4ad6f1e132937e577ac1d5bf19
  | 1, 1 => 0x2cc3d182266211acdccdb08ecfdc0658831a62069154ad07757c8e940b3156cc
  | 1, 2 => 0x36831ecf0e5c4293f8081711ba6ae6a00654e8fcfde3529264964e5a96a7f81c
  | 1, 3 => 0x26f0f9c0e32a98944d626b7ee8faa26d42985b8a029f3777f99c7772fdda7644
  | 1, 4 => 0x278feef5561e16cfa28e2fd56c674bd594c42f07e76800168f09f06221d97453
  | 1, 5 => 0x3e24b21ece7122dbbf2aad71f6173b7eeb14a4231f09565d08358c49a363c14c
  | 2, 0 => 0x2abb1565ef7a9549c3c2b83217b1c468984fd3d98386bbdd07e968213f475e73
  | 2, 1 => 0x0e5d902400e4bde85677dc33f632cca72b00f544bb41c529834fa27ff3ef89de
  | 2, 2 => 0x0e133a9f64d9e266c1135766f8a3c646e55d6204f55b35142b3b55d1c659a06b
  | 2, 3 => 0x217fed28aea275c97796626098c65db6c1636840f7f98cdddcea576bab246f62
  | 2, 4 => 0x0920a23b679f41c0774ea819ca259ab4a9d4391a5b38059042bc028c9e9b8aca
  | 2, 5 => 0x2ef43b7aedccf669ff2e6d4cf5901a3ddc60552f737951b28ceddc66f22095a
  | 3, 0 => 0x2af3a665cb025a18213128f765b90d16c989cef3dd593e812d2c4fecea06a35c
  | 3, 1 => 0x26d27429a226a1aa0060b02cc96cdaf79f93d6014f015d60532d1978acb0c293
  | 3, 2 => 0x31bcc9b2764464bc8527c7bedb436193fe646d959998779401edf6a12bb5e174
  | 3, 3 => 0x1877699a638185403e892f23eb2d1f8a44fe8fed14bf198782a55942e5cf32e8
  | 3, 4 => 0x0bb1f51d2bfd93daa81c9c4927304a00cba5d9bfd52aacb1e73be9141542661f
  | 3, 5 => 0x239809c172bbc9dd087ab693aa6bfb6d418eaee30017263712cfba11900e9359
  | 4, 0 => 0x286c9ff1d7ee10d62efb863d743255fe21f4c738fe95d1eb259004e5b621bde9
  | 4, 1 => 0x0e85ba71267fe3f8a09ee000e4e4a4d22bd0f594514bef8f1600db9edd14380
  | 4, 2 => 0x0c3f27824f61e7d00bb1a3d426b21243466dcdb2fc32ee4076260c519590366e
  | 4, 3 => 0x176097798203747cdd96dc5b14e013181d9605b8f07b3706a1d0c5004bda7781
  | 4, 4 => 0x1821aa2764e4216ac75be6d717de97ec038ad98d8c2488c70a31a9a30ebbd992
  | 4, 5 => 0x154774e66c8c51774b69134a46754b206edbfe590c1628fb5f896f71451fbd38
  | 5, 0 => 0x14f25c7df93864e9e06978607a5d9cd667d448e0c2bddf7aacb669bcfe63bf3b
  | 5, 1 => 0x2e6d857356e838bdfb234a25a96b78b585e47fa85eecd2a4699c95e2dd394ade
  | 5, 2 => 0x1320c129aa29bc7a0bff68940e055d23782bf6127ace0dd0df938cddc72415ad
  | 5, 3 => 0x2eefd7ca2d006776e3d7d1f6dd326e3fa0738be0133ae9477e3b602b010419ad
  | 5, 4 => 0x155b7dadceb24b21f29f623c051b0b20e2accd66950d0e56d2c21ce265967fef
  | 5, 5 => 0x1987a8b2edc6fa0450f8d7634c9c58997f3d847ce4181d9a84bf606a3198d234
  | _, _ => 0

/-- Machine-checked verification that the actual deployed 255-bit Pallas 2-round
    Orchard Poseidon 6x6 evaluation matrix is invertible mod PallasP! -/
theorem pallas_2F_right_inv_verified :
    ∀ i m : Fin 6, sum6 (fun j => pallasE2F i j * pallasE2FInv j m) % PallasPZ = delta6 i m := by
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- DEPLOYED 255-BIT PALLAS BARRIER THEOREM:
    Deployed 2-round Orchard Poseidon H_2F(U, V) over Pallas F_p CANNOT be decomposed into
    ANY rank-<=5 bilinear claw ∑_{r<5} f_r(U) * g_r(V) (mod PallasP). -/
theorem pallas_2F_no_rank5_claw
    (f g : Fin 5 → Int → Int)
    (hClaw : ∀ U V : Int, pallasH2F_UV U V % PallasPZ = sum5 (fun r => f r U * g r V) % PallasPZ) :
    False := by
  have hp2 : 2 ≤ PallasP := by decide
  apply no_rank5_bilinear_claw_of_right_inv PallasP hp2 pallasE2F pallasE2FInv
      pallas_2F_right_inv_verified
      (fun r i => f r (i.val : Int)) (fun r j => g r (j.val : Int))
  intro i j
  exact hClaw (i.val : Int) (j.val : Int)

/-- DEPLOYED 255-BIT PALLAS ADDITIVE-CLAW BARRIER:
    Deployed 2-round Orchard Poseidon H_2F(U, V) admits NO additive claw f(U) + g(V) mod PallasP. -/
theorem pallas_2F_no_additive_claw
    (f g : Int → Int)
    (hAdd : ∀ U V : Int, pallasH2F_UV U V % PallasPZ = (f U + g V) % PallasPZ) :
    False := by
  have hp2 : 2 ≤ PallasP := by decide
  exact no_additive_claw_of_right_inv PallasP hp2 pallasE2F pallasE2FInv
    pallas_2F_right_inv_verified
    (fun i => f (i.val : Int)) (fun j => g (j.val : Int))
    (fun i j => hAdd (i.val : Int) (j.val : Int))

end Pallas2FBarrier

/-! ## Part 5: Pallas M_hat Eigen-Splitting, Partial-Round Decoupling & 2-Round Krylov Barrier -/

section PartialRoundEigenClaw

/-- Exact 255-bit eigenvalues and eigenvectors of deployed Pallas M_hat = [[m11, m12], [m21, m22]]. -/
def lam1 : Int := 0x3e1a9ebfb87cd8910df38e06cce0ec27e42931e0a6ad65fb11ce875073069854
def lam2 : Int := 0x23a7a6a24a2e6383f753a23896d4c00f0a5630b594a8770243b77cd6c1e640cb
def v1_0 : Int := 0x22f5b5e1e6081c9774938717989a19579aad3d8262efd83ff84d806f685f747a
def v1_1 : Int := 0x184fbc661fea2fe05a8d29b23f8056aa6b30fb8420f1baf3d1ac173f35021e26
def v2_0 : Int := 0x22f5b5e1e6081c9774938717989a19579aad3d8262efd83ff84d806f685f747a
def v2_1 : Int := 0x3ddcc448b19bbad343ed3de409742a91b3a493551839c5169cc23db283e1c69e
def alpha1 : Int := 0x2abb4107fd2693da51098931d83b44417af9baabaf5550b15dc9f8b6ab2bdcee
def alpha2 : Int := 0x2394ffc1cf288781cc93caadf2984039536c338ac38a5bc01b4087afb9312844
def beta1  : Int := 0x3f613596562e4fbcb457f999047005afc2a8fbeca401fe2e85f33fa92ba2a6de
def beta2  : Int := 0x008281e9fc6b684032f18941b1170aa4d076872db6c1e71f24fa375c80c3deb3

/-- Machine-checked verification on deployed 255-bit Pallas MDS:
    1. M_hat * v1 ≡ lam1 * v1 (mod P) and M_hat * v2 ≡ lam2 * v2 (mod P).
    2. lam1 ≠ lam2 (mod P).
    3. Injection vector [m10, m20]^T = alpha1 * v1 + alpha2 * v2 (mod P) with alpha1, alpha2 ≠ 0.
    4. Feedback row [m01, m02] * [v1, v2] = [beta1, beta2] (mod P) with beta1, beta2 ≠ 0.
    5. The 2x2 Krylov determinant beta1 * beta2 * (lam2 - lam1) ≠ 0 (mod P). -/
theorem pallas_m_hat_eigen_verified :
    (m11 * v1_0 + m12 * v1_1) % PallasPZ = (lam1 * v1_0) % PallasPZ ∧
    (m21 * v1_0 + m22 * v1_1) % PallasPZ = (lam1 * v1_1) % PallasPZ ∧
    (m11 * v2_0 + m12 * v2_1) % PallasPZ = (lam2 * v2_0) % PallasPZ ∧
    (m21 * v2_0 + m22 * v2_1) % PallasPZ = (lam2 * v2_1) % PallasPZ ∧
    lam1 % PallasPZ ≠ lam2 % PallasPZ ∧
    (alpha1 * v1_0 + alpha2 * v2_0) % PallasPZ = m10 % PallasPZ ∧
    (alpha1 * v1_1 + alpha2 * v2_1) % PallasPZ = m20 % PallasPZ ∧
    (m01 * v1_0 + m02 * v1_1) % PallasPZ = beta1 % PallasPZ ∧
    (m01 * v2_0 + m02 * v2_1) % PallasPZ = beta2 % PallasPZ ∧
    alpha1 % PallasPZ ≠ 0 ∧ alpha2 % PallasPZ ≠ 0 ∧
    beta1 % PallasPZ ≠ 0 ∧ beta2 % PallasPZ ≠ 0 ∧
    (beta1 * beta2 * (lam2 - lam1)) % PallasPZ ≠ 0 := by
  decide

/-- Positive algebraic identity: Partial-round eigen-decoupling of passive lanes (e1, e2).
    Given (s1, s2) = e1 * v1 + e2 * v2 with M_hat * vi = lami * vi and w = alpha1 * v1 + alpha2 * v2,
    one partial round maps (s0, e1, e2) to (s0', e1', e2') where e1' depends ONLY on (e1, y)
    and e2' depends ONLY on (e2, y)! -/
theorem partial_round_eigen_decoupling
    (M00 M01 M02 M10 M11 M12 M20 M21 M22 : Int)
    (l1 l2 u10 u11 u20 u21 a1 a2 b1 b2 : Int)
    (he10 : M11 * u10 + M12 * u11 = l1 * u10)
    (he11 : M21 * u10 + M22 * u11 = l1 * u11)
    (he20 : M11 * u20 + M12 * u21 = l2 * u20)
    (he21 : M21 * u20 + M22 * u21 = l2 * u21)
    (hw0  : M10 = a1 * u10 + a2 * u20)
    (hw1  : M20 = a1 * u11 + a2 * u21)
    (hb1  : M01 * u10 + M02 * u11 = b1)
    (hb2  : M01 * u20 + M02 * u21 = b2)
    (y e1 e2 : Int) :
    let s1 := e1 * u10 + e2 * u20
    let s2 := e1 * u11 + e2 * u21
    let e1' := l1 * e1 + a1 * y
    let e2' := l2 * e2 + a2 * y
    (M00 * y + M01 * s1 + M02 * s2 = M00 * y + b1 * e1 + b2 * e2) ∧
    (M10 * y + M11 * s1 + M12 * s2 = e1' * u10 + e2' * u20) ∧
    (M20 * y + M21 * s1 + M22 * s2 = e1' * u11 + e2' * u21) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have h : M01 * (e1 * u10 + e2 * u20) + M02 * (e1 * u11 + e2 * u21) =
        e1 * (M01 * u10 + M02 * u11) + e2 * (M01 * u20 + M02 * u21) := by grind
    rw [Int.add_assoc, h, hb1, hb2]; grind
  · rw [hw0]
    have h : M11 * (e1 * u10 + e2 * u20) + M12 * (e1 * u11 + e2 * u21) =
        e1 * (M11 * u10 + M12 * u11) + e2 * (M11 * u20 + M12 * u21) := by grind
    rw [Int.add_assoc, h, he10, he20]; grind
  · rw [hw1]
    have h : M21 * (e1 * u10 + e2 * u20) + M22 * (e1 * u11 + e2 * u21) =
        e1 * (M21 * u10 + M22 * u11) + e2 * (M21 * u20 + M22 * u21) := by grind
    rw [Int.add_assoc, h, he11, he21]; grind

/-- 2-ROUND MAX SUBSPACE TRAIL / KRYLOV CLAW BARRIER:
    If two partial-round trajectories have zero lane-0 difference across 3 consecutive
    partial rounds (so Δy^(0) = 0, Δs0^(1) = 0 -> Δy^(1) = 0, and Δs0^(2) = 0),
    then `b1 * de1 + b2 * de2 ≡ 0 (mod p)` AND `b1 * l1 * de1 + b2 * l2 * de2 ≡ 0 (mod p)`.
    Whenever the Krylov determinant `K = b1 * b2 * (l2 - l1)` is invertible mod `p`
    (verified above for real Pallas!), this forces `de1 ≡ 0` AND `de2 ≡ 0 (mod p)` —
    so NO 3-partial-round S-box-bypassing linear claw trail exists! -/
theorem krylov_3round_zero_trail_impossible
    (p : Int) (l1 l2 b1 b2 kInv de1 de2 : Int)
    (hKinv : (b1 * b2 * (l2 - l1) * kInv) % p = 1 % p)
    (hStep1 : (b1 * de1 + b2 * de2) % p = 0)
    (hStep2 : (b1 * l1 * de1 + b2 * l2 * de2) % p = 0) :
    de1 % p = 0 ∧ de2 % p = 0 := by
  have hElim1 : (b1 * b2 * (l2 - l1) * de1) % p = 0 := by
    have id1 : b1 * b2 * (l2 - l1) * de1 =
        (b2 * l2) * (b1 * de1 + b2 * de2) - b2 * (b1 * l1 * de1 + b2 * l2 * de2) := by grind
    rw [id1, Int.sub_emod, Int.mul_emod, hStep1, Int.mul_zero, Int.zero_emod,
        Int.mul_emod, hStep2, Int.mul_zero, Int.zero_emod, Int.sub_self, Int.zero_emod]
  have hElim2 : (b1 * b2 * (l2 - l1) * de2) % p = 0 := by
    have id2 : b1 * b2 * (l2 - l1) * de2 =
        b1 * (b1 * l1 * de1 + b2 * l2 * de2) - (b1 * l1) * (b1 * de1 + b2 * de2) := by grind
    rw [id2, Int.sub_emod, Int.mul_emod, hStep2, Int.mul_zero, Int.zero_emod,
        Int.mul_emod, hStep1, Int.mul_zero, Int.zero_emod, Int.sub_self, Int.zero_emod]
  constructor
  · have m1 : ((b1 * b2 * (l2 - l1) * kInv) * de1) % p = 0 := by
      have assoc1 : b1 * b2 * (l2 - l1) * kInv * de1 = kInv * (b1 * b2 * (l2 - l1) * de1) := by grind
      rw [assoc1, Int.mul_emod, hElim1, Int.mul_zero, Int.zero_emod]
    rw [Int.mul_emod, hKinv, ← Int.mul_emod, Int.one_mul] at m1
    exact m1
  · have m2 : ((b1 * b2 * (l2 - l1) * kInv) * de2) % p = 0 := by
      have assoc2 : b1 * b2 * (l2 - l1) * kInv * de2 = kInv * (b1 * b2 * (l2 - l1) * de2) := by grind
      rw [assoc2, Int.mul_emod, hElim2, Int.mul_zero, Int.zero_emod]
    rw [Int.mul_emod, hKinv, ← Int.mul_emod, Int.one_mul] at m2
    exact m2

end PartialRoundEigenClaw

/-! ## Part 6: Bijective Middle-Out Claw & Differential Non-Uniformity Barrier -/

section MiddleOutBarrier

/-- If a Poseidon permutation splits as `Pi = Pi_back ∘ Pi_fwd` with `Pi_fwd` injective,
    then two distinct inputs `(x1, y1, c) ≠ (x2, y2, c)` can NEVER collide on all 3 lanes
    at the intermediate round k — blocking forward-vs-forward intermediate claws. -/
theorem middle_out_no_intermediate_full_collision
    {F : Type}
    (piFwd : F × F × F → F × F × F)
    (hFwdInj : Function.Injective piFwd)
    {x1 y1 x2 y2 c : F}
    (hDiff : (x1, y1) ≠ (x2, y2)) :
    piFwd (x1, y1, c) ≠ piFwd (x2, y2, c) := by
  intro hEq
  have hIn := hFwdInj hEq
  apply hDiff
  cases hIn
  rfl

/-- Conversely, any middle-out preimage/collision match at round k via `Pi_fwd(u, v, c) = Pi_back^{-1}(h, z1, z2)`
    uniquely determines BOTH `(u, v)` AND `(z1, z2)` once the full 3-lane intermediate state is fixed,
    since both `Pi_fwd` and `Pi_back` are injective. -/
theorem middle_out_unique_preimage_pair
    {F : Type}
    (piFwd piBackInv : F × F × F → F × F × F)
    (hFwdInj : Function.Injective piFwd)
    (hBackInj : Function.Injective piBackInv)
    {st : F × F × F} {a1 a2 b1 b2 : F × F × F}
    (ha1 : piFwd a1 = st) (ha2 : piFwd a2 = st)
    (hb1 : piBackInv b1 = st) (hb2 : piBackInv b2 = st) :
    a1 = a2 ∧ b1 = b2 :=
  ⟨hFwdInj (ha1.trans ha2.symm), hBackInj (hb1.trans hb2.symm)⟩

end MiddleOutBarrier

end PoseidonClawBarriers

/-! ## Part 7: Universal Poseidon-Orchard Algebraic Identities (2-Round Bypass, Round-63 Swap, Grassi Absorption) -/

section PoseidonOrchardAlgebra

-- We work over an abstract CommRing-like type via Int (universal polynomial identities in Z[...],
-- hence valid in EVERY commutative ring including Pallas F_p!).

/-- Theorem 1: 2-Round Homogeneous Line Bypass Identity.
    On v1 = (k, t, lam * t) with T = t^5, the Round-1 S-box output (k^5, t^5, (lam*t)^5)
    is strictly affine-linear in T = t^5. -/
theorem two_round_bypass_affine (k t lam : Int) :
    let T := t ^ 5
    (k ^ 5, t ^ 5, (lam * t) ^ 5) = (k ^ 5 + 0 * T, 0 + 1 * T, 0 + (lam ^ 5) * T) := by
  dsimp only
  have h1 : (lam * t) ^ 5 = lam ^ 5 * t ^ 5 := by
    rw [Int.mul_pow]
  rw [h1]
  simp

/-- Theorem 2: Round-63 Fermat Quintic Swap-Symmetry Identity.
    Over any commutative ring (in particular Pallas F_p where gcd(5, p-1) = 1 guarantees
    unique 5th roots mu = (M02 / M01)^(1/5), nu = mu^(-1)), the 3 linear equations
    a0 = b0, a1 = mu * b2, a2 = nu * b1 annihilate Round 63 identically. -/
theorem round63_swap_symmetry
    (M00 M01 M02 a0 a1 a2 b0 b1 b2 mu nu : Int)
    (hmu : M01 * mu ^ 5 = M02)
    (hnu : M02 * nu ^ 5 = M01)
    (h0 : a0 = b0)
    (h1 : a1 = mu * b2)
    (h2 : a2 = nu * b1) :
    M00 * a0 ^ 5 + M01 * a1 ^ 5 + M02 * a2 ^ 5 =
    M00 * b0 ^ 5 + M01 * b1 ^ 5 + M02 * b2 ^ 5 := by
  subst h0 h1 h2
  rw [Int.mul_pow, Int.mul_pow]
  have e1 : M01 * (mu ^ 5 * b2 ^ 5) = M02 * b2 ^ 5 := by
    rw [← Int.mul_assoc, hmu]
  have e2 : M02 * (nu ^ 5 * b1 ^ 5) = M01 * b1 ^ 5 := by
    rw [← Int.mul_assoc, hnu]
  rw [e1, e2]
  omega

/-- Theorem 3: Grassi Appendix B Constant-Shift Absorption Identity.
    Shifting (s1, s2) -> (s1 - u1, s2 - u2) across all R partial rounds preserves the
    sparse update identically while eliminating the 2 post-partial-round additions. -/
theorem grassi_shift_absorption
    (y s1 s2 u1 u2 vh1 vh2 w1 w2 k : Int) :
    let s1' := s1 - u1
    let s2' := s2 - u2
    let k'  := k + vh1 * u1 + vh2 * u2
    (y + vh1 * s1' + vh2 * s2' + k' = y + vh1 * s1 + vh2 * s2 + k) ∧
    (s1' + w1 * y = (s1 + w1 * y) - u1) ∧
    (s2' + w2 * y = (s2 + w2 * y) - u2) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Int.mul_sub, Int.mul_sub]; omega
  · omega
  · omega

end PoseidonOrchardAlgebra

#print axioms PoseidonClawBarriers.no_injective_fin_lt
#print axioms PoseidonClawBarriers.no_rank5_bilinear_claw_of_right_inv
#print axioms PoseidonClawBarriers.no_additive_claw_of_right_inv
#print axioms PoseidonClawBarriers.round0_exact_additive_claw
#print axioms PoseidonClawBarriers.round0_claw_collision_iff
#print axioms PoseidonClawBarriers.quintic_eval_factorization
#print axioms PoseidonClawBarriers.quintic_eval_scaled_right_inv
#print axioms PoseidonClawBarriers.quintic_sbox_no_rank5_claw
#print axioms PoseidonClawBarriers.quintic_sbox_no_additive_claw
#print axioms PoseidonClawBarriers.pallas_2F_right_inv_verified
#print axioms PoseidonClawBarriers.pallas_2F_no_rank5_claw
#print axioms PoseidonClawBarriers.pallas_2F_no_additive_claw
#print axioms PoseidonClawBarriers.pallas_m_hat_eigen_verified
#print axioms PoseidonClawBarriers.partial_round_eigen_decoupling
#print axioms PoseidonClawBarriers.krylov_3round_zero_trail_impossible
#print axioms PoseidonClawBarriers.middle_out_no_intermediate_full_collision
#print axioms PoseidonClawBarriers.middle_out_unique_preimage_pair
#print axioms two_round_bypass_affine
#print axioms round63_swap_symmetry
#print axioms grassi_shift_absorption
