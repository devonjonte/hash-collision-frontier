/-!
# Sha256R39ModeCAndStep17Barriers — Pure-Kernel Proofs of Mode-C Quotient Collapse, Step-17 Conservation, R19 MSB Guard, `0xC0` Coset Lock, & `EL15[2]` Masking

Pure Lean 4 kernel proofs — ZERO external imports, ZERO `sorry`, ZERO `native_decide`,
ZERO `bv_decide`, compatible with both Lean `v4.34.1` and `v4.35.0`.

## Proven Theorems

1. **Mode-C Quotient Collapse (All-Width `BitVec w` & `BitVec 32`):**
   - `modeC_A13_invariant_bv` & `modeC_A13_invariant`: shifting `(A17, EL17, ER17)` jointly by `+dw`
     leaves `A17 - EL17` and `A17 - ER17` (and hence `AL13, AR13` for fixed `T2_17`) identically invariant.
   - `modeC_E13_invariant_bv` & `modeC_E13_invariant`: shifting `(EL17, ER17, W17L)` jointly by `+dw`
     leaves `EL17 - W17L` and `ER17 - (W17L + H)` (and hence `EL13, ER13` for fixed `AL13, AR13, E14..E16`)
     identically invariant, collapsing Mode-C moves to `<= 8` `dW12` coset calls.
2. **Opposite-Sign Step-17 Conservation vs. Same-Sign `T2_12` Alignment:**
   - `step17_opposite_sign_conservation`: `R17` with `dA17 = 0, dW17 = 0x80000000` enforces
     `dA13 + dE13 = dE17 - dS1_E16 - dCh17 + 0x80000000`.
   - `t2_12_same_sign_alignment_gen` & `t2_12_same_sign_alignment`: `T2_12` with `dA8 = 0x80000000` enforces
     `dE12 = dA12 - dT2_12 + 0x80000000` (and `dE12 = dA12 - dMaj12 + 0x80000000` when `dS0_A12 = 0`),
     coupling `(dA12, dE12)` with opposite sign (`+1`) to Step 17 (`-1`).
3. **Exact R19 MSB Guard & `W17` Bit-31 Coset Unlock:**
   - `msb_add_eq_guard_iff` & `nw17L_msb_r19_guard_iff`:
     `(ka + nw17L).getLsbD 31 = al16.getLsbD 31 ↔ nw17L.getLsbD 31 = (ka.getLsbD 31 ^^ al16.getLsbD 31 ^^ BitVec.carry 31 ka nw17L false)`.
   - `w17_b31_flip_preserves_dW17`: flipping bit 31 preserves `dW17 = 0x80000000`.
   - `s1_xor_msb31` & `w17_b31_flip_toggles_s1_bit21`: flipping bit 31 toggles `s1(w)[12, 14, 21]`
     simultaneously (in particular bit 21 via `>>> 10`), unlocking all `8/8` `dW12` cosets.
4. **Carry-Lock, Bit-2 Masking, Commutator & `W16` Bit-9 Parity Wall:**
   - `el15_bit2_masks_ch16_bit2`: when `e15.getLsbD 2 = true` (Round-16 `Ch(e15, e14, e13)`),
     bit 2 equals `e14.getLsbD 2` independently of `e13.getLsbD 2`.
   - `w17_0xC0_coset_lock_iff`: 2-bit carry lockstep characterization
     `(((ka ^^^ (ka + w)) &&& 0xC0#32) = 0#32) ↔ (w.getLsbD 6 = carry 6 ∧ w.getLsbD 7 = carry 7)`.
   - `commutator_0x14044aa8`: `s0 (s1 0x80000000#32) = s1 (s0 0x80000000#32) = 0x14044aa8#32`.
   - `w16_parity_trap_bit9`: for every sign assignment on `{4, 6, 8}`, `|±2^4 ± 2^6 ± 2^8| < 2^9`,
     and every partial sum over `{4, 6, 8}` is divisible by `16`, making `±2^9` unreachable
     via `W16`-only moves on `xW16 = 0x11002000`.

## Attribution

Dariia Porechna (`@dariolina`, valid Yukon submission `ef0e26f8-c821-488c-9326-8eaf0b223028`),
Lamb (`@lamb356`), Jeremy Benisek (CyberAxe, `@Jbenisek`), Devon Jonte (`@devonjonte`), and `@omergoldz`.
-/

namespace Sha256R39ModeCAndStep17Barriers

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 := BitVec.rotateRight x n

def s0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def s1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def ch {w : Nat} (e f g : BitVec w) : BitVec w :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def H32 : BitVec 32 := 0x80000000#32

private theorem bitvec_hlo (j : Nat) (hj : j < 31) : H32.getLsbD j = false := by
  have hfin : ∀ k : Fin 31, (0x80000000#32 : BitVec 32).getLsbD k.val = false := by decide
  exact hfin ⟨j, hj⟩

private theorem xor_H32_eq_add_H32 (x : BitVec 32) : x ^^^ H32 = x + H32 := by
  have hcl : ∀ j : Nat, j ≤ 31 → BitVec.carry j x H32 false = false := by
    intro j hj
    induction j with
    | zero => simp [BitVec.carry_zero]
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega), bitvec_hlo k (by omega)]
      simp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_add hi, hcl i (by omega)]
  simp

private theorem bv_add_neg_zero {w : Nat} (x : BitVec w) : x + (-x) = 0#w := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv_neg_add_zero {w : Nat} (x : BitVec w) : -x + x = 0#w := by
  rw [BitVec.add_comm, bv_add_neg_zero]

private theorem bv_add_sub_cancel_r {w : Nat} (a b : BitVec w) : (a + b) - b = a := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, bv_add_neg_zero, BitVec.add_zero]

private theorem bv_add_sub_add {w : Nat} (a b c d : BitVec w) :
    (a + b) - (c + d) = (a - c) + (b - d) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

private theorem sub_add_cancel_right_bv {w : Nat} (a b dw : BitVec w) :
    (a + dw) - (b + dw) = a - b := by
  rw [bv_add_sub_add, BitVec.sub_self, BitVec.add_zero]

private theorem sub_add_cancel_pair_bv {w : Nat} (a b h dw : BitVec w) :
    (a + dw) - ((b + dw) + h) = a - (b + h) := by
  have h1 : (b + dw) + h = (b + h) + dw := by ac_rfl
  rw [h1]
  exact sub_add_cancel_right_bv a (b + h) dw

private theorem rotr32_xor (a b : BitVec 32) (n : Nat) :
    rotr32 (a ^^^ b) n = rotr32 a n ^^^ rotr32 b n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [rotr32, BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  split <;> rfl

private theorem ushr32_xor (a b : BitVec 32) (n : Nat) :
    (a ^^^ b) >>> n = (a >>> n) ^^^ (b >>> n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]

private theorem bool_xor6 (a b c d e f : Bool) :
    (((a ^^ b) ^^ (c ^^ d)) ^^ (e ^^ f)) = (((a ^^ c) ^^ e) ^^ ((b ^^ d) ^^ f)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

/-! ### Part 1: Mode-C Quotient Collapse -/

/-- All-width Mode-C `A13` invariance: shifting `(a17, eL17, eR17)` jointly by `+dw`
    preserves both `a17 - eL17` and `a17 - eR17`, leaving `AL13, AR13` identical for fixed `T2_17`. -/
theorem modeC_A13_invariant_bv {w : Nat} (a17 eL17 eR17 t2L t2R dw : BitVec w) :
    t2L - ((a17 + dw) - (eL17 + dw)) = t2L - (a17 - eL17) ∧
    t2R - ((a17 + dw) - (eR17 + dw)) = t2R - (a17 - eR17) :=
  ⟨congrArg (t2L - ·) (sub_add_cancel_right_bv a17 eL17 dw),
   congrArg (t2R - ·) (sub_add_cancel_right_bv a17 eR17 dw)⟩

/-- 32-bit specialization of `modeC_A13_invariant_bv`. -/
theorem modeC_A13_invariant (a17 eL17 eR17 t2L t2R dw : BitVec 32) :
    t2L - ((a17 + dw) - (eL17 + dw)) = t2L - (a17 - eL17) ∧
    t2R - ((a17 + dw) - (eR17 + dw)) = t2R - (a17 - eR17) :=
  modeC_A13_invariant_bv a17 eL17 eR17 t2L t2R dw

/-- All-width Mode-C `E13` invariance: shifting `(eL17, eR17, w17L)` jointly by `+dw`
    preserves `eL17 - w17L` and `eR17 - (w17L + h)`, leaving `EL13, ER13` identical for fixed
    `AL13, AR13, E14..E16, K17`. -/
theorem modeC_E13_invariant_bv {w : Nat} (eL17 eR17 w17L h remL remR dw : BitVec w) :
    ((eL17 + dw) - (w17L + dw)) - remL = (eL17 - w17L) - remL ∧
    ((eR17 + dw) - ((w17L + dw) + h)) - remR = (eR17 - (w17L + h)) - remR :=
  ⟨congrArg (· - remL) (sub_add_cancel_right_bv eL17 w17L dw),
   congrArg (· - remR) (sub_add_cancel_pair_bv eR17 w17L h dw)⟩

/-- 32-bit specialization of `modeC_E13_invariant_bv` with `dW17 = 0x80000000` (`w17R = w17L ^^^ H32`). -/
theorem modeC_E13_invariant (eL17 eR17 w17L remL remR dw : BitVec 32) :
    ((eL17 + dw) - (w17L + dw)) - remL = (eL17 - w17L) - remL ∧
    ((eR17 + dw) - ((w17L + dw) ^^^ H32)) - remR = (eR17 - (w17L ^^^ H32)) - remR := by
  rw [xor_H32_eq_add_H32 (w17L + dw), xor_H32_eq_add_H32 w17L]
  exact modeC_E13_invariant_bv eL17 eR17 w17L H32 remL remR dw

/-! ### Part 2: Step-17 Opposite-Sign Conservation vs. `T2_12` Same-Sign Alignment -/

/-- Exact Step-17 opposite-sign conservation law: whenever `R17` holds on both lanes with
    `dW17 = 0x80000000` (and `dA17 = 0` fixing `dT1_17 = -dT2_17`), `dA13 + dE13` is conserved. -/
theorem step17_opposite_sign_conservation
    (aL13 aR13 eL13 eR13 eL17 eR17 s1L s1R chL chR k17 wL17 wR17 t2L t2R : BitVec 32)
    (hL : eL17 = aL13 + (eL13 + s1L + chL + k17 + wL17))
    (hR : eR17 = aR13 + (eR13 + s1R + chR + k17 + wR17))
    (hdW : wR17 - wL17 = H32)
    (hA17 : (eL17 - aL13) + t2L = (eR17 - aR13) + t2R) :
    (aR13 - aL13) + (eR13 - eL13) =
      (eR17 - eL17) - (s1R - s1L) - (chR - chL) + H32 ∧
    (eR17 - eL17) = (aR13 - aL13) - (t2R - t2L) := by
  have hHH : H32 + H32 = 0#32 := by decide
  constructor
  · have hsum :
        eR17 - eL17 =
        (aR13 - aL13) + (eR13 - eL13) + (s1R - s1L) + (chR - chL) + H32 := by
      rw [hR, hL, bv_add_sub_add, bv_add_sub_add, bv_add_sub_add,
          bv_add_sub_add, bv_add_sub_add, BitVec.sub_self, hdW]
      rw [BitVec.add_zero]
      ac_rfl
    rw [hsum]
    have h1 : (s1R - s1L) + -(s1R - s1L) = 0#32 := bv_add_neg_zero _
    have h2 : (chR - chL) + -(chR - chL) = 0#32 := bv_add_neg_zero _
    calc
      (aR13 - aL13) + (eR13 - eL13)
          = (aR13 - aL13) + (eR13 - eL13) + (H32 + H32) +
            ((s1R - s1L) + -(s1R - s1L)) + ((chR - chL) + -(chR - chL)) := by
              rw [hHH, h1, h2, BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
      _ = (aR13 - aL13) + (eR13 - eL13) + (s1R - s1L) + (chR - chL) + H32 -
          (s1R - s1L) - (chR - chL) + H32 := by
            simp only [BitVec.sub_eq_add_neg]
            ac_rfl
  · have hsub : ((eR17 - aR13) + t2R) - ((eL17 - aL13) + t2L) = 0#32 := by
      rw [hA17, BitVec.sub_self]
    rw [bv_add_sub_add] at hsub
    have hdiff : (eR17 - aR13) - (eL17 - aL13) = -(t2R - t2L) := by
      have h1 := congrArg (· - (t2R - t2L)) hsub
      rw [bv_add_sub_cancel_r] at h1
      simpa [BitVec.sub_eq_add_neg] using h1
    have hrel : (eR17 - eL17) - (aR13 - aL13) = (eR17 - aR13) - (eL17 - aL13) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      ac_rfl
    have hstep := congrArg (· + (aR13 - aL13)) (hrel.trans hdiff)
    have hLcancel : ((eR17 - eL17) - (aR13 - aL13)) + (aR13 - aL13) = eR17 - eL17 := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, bv_neg_add_zero, BitVec.add_zero]
    rw [hLcancel] at hstep
    rw [hstep, BitVec.add_comm, ← BitVec.sub_eq_add_neg]

/-- General `T2_12` same-sign alignment law: with `dA8 = 0x80000000`, `dE12 = dA12 - dT2_12 + 0x80000000`,
    coupling `(dA12, dE12)` with opposite sign (`+1`) to Step 17 (`dA13 + dE13`). -/
theorem t2_12_same_sign_alignment_gen
    (aL12 aR12 eL12 eR12 aL8 aR8 t1L t1R s0L s0R majL majR : BitVec 32)
    (haL : aL12 = t1L + (s0L + majL))
    (haR : aR12 = t1R + (s0R + majR))
    (heL : eL12 = aL8 + t1L)
    (heR : eR12 = aR8 + t1R)
    (hdA8 : aR8 - aL8 = H32) :
    (eR12 - eL12) = (aR12 - aL12) - ((s0R - s0L) + (majR - majL)) + H32 := by
  rw [haL, haR, heL, heR, bv_add_sub_add, bv_add_sub_add, hdA8, bv_add_sub_add,
      bv_add_sub_add s0R majR s0L majL, bv_add_sub_cancel_r,
      BitVec.sub_eq_add_neg (t1R - t1L) (s0R - s0L),
      BitVec.add_assoc (t1R - t1L),
      bv_neg_add_zero, BitVec.add_zero, BitVec.add_comm]

/-- Exact `T2_12` same-sign alignment when `dS0(A12) = 0` and `dA8 = 0x80000000`:
    `dE12 = dA12 - dMaj12 + 0x80000000`. -/
theorem t2_12_same_sign_alignment
    (aL12 aR12 eL12 eR12 aL8 aR8 t1L t1R s0L s0R majL majR : BitVec 32)
    (haL : aL12 = t1L + (s0L + majL))
    (haR : aR12 = t1R + (s0R + majR))
    (heL : eL12 = aL8 + t1L)
    (heR : eR12 = aR8 + t1R)
    (hdA8 : aR8 - aL8 = H32)
    (hdS0 : s0R - s0L = 0#32) :
    (eR12 - eL12) = (aR12 - aL12) - (majR - majL) + H32 := by
  have h := t2_12_same_sign_alignment_gen aL12 aR12 eL12 eR12 aL8 aR8 t1L t1R s0L s0R majL majR
    haL haR heL heR hdA8
  simpa [hdS0] using h

/-! ### Part 3: Exact R19 Bit-31 Guard & `W17` Bit-31 Coset Unlock -/

/-- All-width MSB addition guard: `(ka + nw).getLsbD i = target` iff
    `nw.getLsbD i = (ka.getLsbD i ^^ target ^^ BitVec.carry i ka nw false)`. -/
theorem msb_add_eq_guard_iff {w : Nat} (ka nw : BitVec w) (i : Nat) (hi : i < w) (target : Bool) :
    (ka + nw).getLsbD i = target ↔
    nw.getLsbD i = (ka.getLsbD i ^^ target ^^ BitVec.carry i ka nw false) := by
  rw [BitVec.getLsbD_add hi]
  cases ka.getLsbD i <;> cases nw.getLsbD i <;> cases BitVec.carry i ka nw false <;> cases target <;> decide

/-- Exact R19-preserving bit-31 guard for the 32-state coupled `W17` DFA:
    `nA17[31] == AL16[31] ↔ nw17L[31] == (K_a[31] ^ AL16[31] ^ ca_31)`. -/
theorem nw17L_msb_r19_guard_iff (ka nw17L al16 : BitVec 32) :
    (ka + nw17L).getLsbD 31 = al16.getLsbD 31 ↔
    nw17L.getLsbD 31 = (ka.getLsbD 31 ^^ al16.getLsbD 31 ^^ BitVec.carry 31 ka nw17L false) :=
  msb_add_eq_guard_iff ka nw17L 31 (by omega) (al16.getLsbD 31)

/-- Flipping bit 31 of `w17L` preserves `dW17 = (w17L ^^^ H32) - w17L = 0x80000000`. -/
theorem w17_b31_flip_preserves_dW17 (w : BitVec 32) :
    let w' := w ^^^ H32
    (w' ^^^ H32) - w' = H32 ∧ (w ^^^ H32) - w = H32 := by
  have hdiff : ∀ x : BitVec 32, (x ^^^ H32) - x = H32 := by
    intro x
    rw [xor_H32_eq_add_H32 x, BitVec.add_comm x H32, bv_add_sub_cancel_r]
  exact ⟨hdiff (w ^^^ H32), hdiff w⟩

/-- `s1` linearity under bit-31 flip: `s1 (w ^^^ 0x80000000) = s1 w ^^^ 0x00205000`,
    simultaneously toggling bits `12`, `14`, and `21` (`coset ↦ coset ^^^ 7`). -/
theorem s1_xor_msb31 (w : BitVec 32) :
    s1 (w ^^^ H32) = s1 w ^^^ 0x00205000#32 := by
  have hs1H : s1 H32 = 0x00205000#32 := by decide
  have hlin : ∀ a b : BitVec 32, s1 (a ^^^ b) = s1 a ^^^ s1 b := by
    intro a b
    unfold s1
    rw [rotr32_xor, rotr32_xor, ushr32_xor]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor]
    exact bool_xor6 _ _ _ _ _ _
  rw [hlin w H32, hs1H]

/-- Flipping bit 31 of `w17L` flips `s1(w)[21]` (via `>>> 10`), plus bits `12` and `14`. -/
theorem w17_b31_flip_toggles_s1_bit21 (w : BitVec 32) :
    (s1 (w ^^^ H32)).getLsbD 21 = !(s1 w).getLsbD 21 ∧
    (s1 (w ^^^ H32)).getLsbD 14 = !(s1 w).getLsbD 14 ∧
    (s1 (w ^^^ H32)).getLsbD 12 = !(s1 w).getLsbD 12 := by
  rw [s1_xor_msb31 w]
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.getLsbD_xor, show (0x00205000#32 : BitVec 32).getLsbD 21 = true by decide]
    cases (s1 w).getLsbD 21 <;> rfl
  · rw [BitVec.getLsbD_xor, show (0x00205000#32 : BitVec 32).getLsbD 14 = true by decide]
    cases (s1 w).getLsbD 14 <;> rfl
  · rw [BitVec.getLsbD_xor, show (0x00205000#32 : BitVec 32).getLsbD 12 = true by decide]
    cases (s1 w).getLsbD 12 <;> rfl

/-! ### Part 4: `EL15[2]` Bit-2 Masking, `0xC0` Coset Lock, `0x14044aa8` Commutator & `W16` Bit-9 Wall -/

/-- Round-16 `Ch16 = Ch(E15, E14, E13)` bit-2 masking: whenever `e15[2] = true`
    (which holds on both lanes for `EL15[2] = 1` on `xE15 = 0x20040000`), bit 2 equals `e14[2]`,
    completely masking any difference in `e13[2]`. -/
theorem el15_bit2_masks_ch16_bit2 {w : Nat} (e15 e14 e13 e13' : BitVec w) (hw : 2 < w)
    (he15 : e15.getLsbD 2 = true) :
    (ch e15 e14 e13).getLsbD 2 = e14.getLsbD 2 ∧
    (ch e15 e14 e13).getLsbD 2 = (ch e15 e14 e13').getLsbD 2 := by
  have h1 : ∀ g : BitVec w, (ch e15 e14 g).getLsbD 2 = e14.getLsbD 2 := by
    intro g
    rw [ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, he15]
    simp [hw]
  exact ⟨h1 e13, by rw [h1 e13, h1 e13']⟩

/-- Exact 2-bit carry lockstep characterization for `(((ka ^^^ (ka + w)) &&& 0xC0) = 0)`:
    bits `[7:6]` of `A17 = ka + w` match `ka` iff `w[6] = carry6` AND `w[7] = carry7`. -/
theorem w17_0xC0_coset_lock_iff (ka w : BitVec 32) :
    (((ka ^^^ (ka + w)) &&& 0x000000C0#32) = 0#32) ↔
    (w.getLsbD 6 = BitVec.carry 6 ka w false ∧ w.getLsbD 7 = BitVec.carry 7 ka w false) := by
  have hbit6 : (ka ^^^ (ka + w)).getLsbD 6 = false ↔ w.getLsbD 6 = BitVec.carry 6 ka w false := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_add (by omega)]
    cases ka.getLsbD 6 <;> cases w.getLsbD 6 <;> cases BitVec.carry 6 ka w false <;> decide
  have hbit7 : (ka ^^^ (ka + w)).getLsbD 7 = false ↔ w.getLsbD 7 = BitVec.carry 7 ka w false := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_add (by omega)]
    cases ka.getLsbD 7 <;> cases w.getLsbD 7 <;> cases BitVec.carry 7 ka w false <;> decide
  have hm6 : (0x000000C0#32 : BitVec 32).getLsbD 6 = true := by decide
  have hm7 : (0x000000C0#32 : BitVec 32).getLsbD 7 = true := by decide
  constructor
  · intro h
    have h6 := congrArg (fun z : BitVec 32 => z.getLsbD 6) h
    have h7 := congrArg (fun z : BitVec 32 => z.getLsbD 7) h
    simp only [BitVec.getLsbD_and, hm6, hm7, Bool.and_true, BitVec.getLsbD_zero] at h6 h7
    exact ⟨hbit6.mp h6, hbit7.mp h7⟩
  · rintro ⟨h6, h7⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hi6 : i = 6
    · subst hi6; rw [hm6, Bool.and_true]; exact hbit6.mpr h6
    · by_cases hi7 : i = 7
      · subst hi7; rw [hm7, Bool.and_true]; exact hbit7.mpr h7
      · have hfin : ∀ j : Fin 32, j.val ≠ 6 → j.val ≠ 7 →
            (0x000000C0#32 : BitVec 32).getLsbD j.val = false := by decide
        simp [hfin ⟨i, hi⟩ hi6 hi7]

/-- Exact `s0`/`s1` commutator identity on `b = 31`:
    `s0 (s1 0x80000000) = s1 (s0 0x80000000) = 0x14044aa8` (9 active bits `{3,5,7,9,11,14,18,26,28}`). -/
theorem commutator_0x14044aa8 :
    s0 (s1 H32) = 0x14044aa8#32 ∧ s1 (s0 H32) = 0x14044aa8#32 := by
  decide

def w16LowSum (c4 c6 c8 : Fin 3) : Int :=
  ((c4.val : Int) - 1) * 16 + ((c6.val : Int) - 1) * 64 + ((c8.val : Int) - 1) * 256

/-- Generalized `W16`-only bit-9 parity trap: for all signed coefficients `c4, c6, c8 ∈ {-1, 0, +1}`,
    the partial sum over `{4, 6, 8}` stays strictly inside `(-512, +512)`, and every partial sum over
    `{4, 6, 8}` is divisible by `16`, making `±2^9` unreachable via `W16`-only moves on `xW16 = 0x11002000`. -/
theorem w16_parity_trap_bit9 :
    ∀ c4 c6 c8 : Fin 3,
      -336 ≤ w16LowSum c4 c6 c8 ∧
      w16LowSum c4 c6 c8 ≤ 336 ∧
      w16LowSum c4 c6 c8 ≠ 512 ∧
      w16LowSum c4 c6 c8 ≠ -512 ∧
      w16LowSum c4 c6 c8 % 16 = 0 := by
  decide

end Sha256R39ModeCAndStep17Barriers

#print axioms Sha256R39ModeCAndStep17Barriers.modeC_A13_invariant_bv
#print axioms Sha256R39ModeCAndStep17Barriers.modeC_A13_invariant
#print axioms Sha256R39ModeCAndStep17Barriers.modeC_E13_invariant_bv
#print axioms Sha256R39ModeCAndStep17Barriers.modeC_E13_invariant
#print axioms Sha256R39ModeCAndStep17Barriers.step17_opposite_sign_conservation
#print axioms Sha256R39ModeCAndStep17Barriers.t2_12_same_sign_alignment_gen
#print axioms Sha256R39ModeCAndStep17Barriers.t2_12_same_sign_alignment
#print axioms Sha256R39ModeCAndStep17Barriers.msb_add_eq_guard_iff
#print axioms Sha256R39ModeCAndStep17Barriers.nw17L_msb_r19_guard_iff
#print axioms Sha256R39ModeCAndStep17Barriers.w17_b31_flip_preserves_dW17
#print axioms Sha256R39ModeCAndStep17Barriers.s1_xor_msb31
#print axioms Sha256R39ModeCAndStep17Barriers.w17_b31_flip_toggles_s1_bit21
#print axioms Sha256R39ModeCAndStep17Barriers.el15_bit2_masks_ch16_bit2
#print axioms Sha256R39ModeCAndStep17Barriers.w17_0xC0_coset_lock_iff
#print axioms Sha256R39ModeCAndStep17Barriers.commutator_0x14044aa8
#print axioms Sha256R39ModeCAndStep17Barriers.w16_parity_trap_bit9
