/-!
# Sha256TwoBitParityUF — Pure-Kernel Soundness Proofs for 2-Bit Parity Union-Find, Gate CNF, & Derived A–E Elimination

Machine-checked Lean 4 kernel proofs certifying:
1. Soundness of 2-bit Parity Union-Find deduction rules (`Maj`, `Ch`, and 3-input XOR).
2. Exactness of 6-clause CNF encodings for `Ch` and `Maj` bit gates.
3. Exact 1-step and 2-step eliminated modular signed-delta relations for SHA-256 message-schedule
   recurrences over `BitVec 32`.
4. Exactness of 6-input 2-carry column arithmetic (`z + 2·r0 + 4·r1 = sum`).
5. Generic 5-operand derived `A–E` elimination identity (`derived_ae_exact`, `derived_ae_iff`)
   over `BitVec 32`: `A_r + A_4 + (~~~E_r) + (~~~S0) + (~~~Maj) = 0xFFFFFFFD#32`.

Pure Lean 4 core — ZERO external dependencies, ZERO `sorry`, ZERO `native_decide`,
ZERO `bv_decide` (`#print axioms` audited on every headline theorem).
-/

namespace Sha256TwoBitParityUF

def chBit (x y z : Bool) : Bool := (x && y) ^^ (!x && z)
def majBit (x y z : Bool) : Bool := (x && y) ^^ (x && z) ^^ (y && z)

/-- Soundness of the `Maj` 2-bit Parity Union-Find rule:
    When `a` and `b` have no difference (`aL=aR=a`, `bL=bR=b`) and `c` has a difference (`cL != cR`):
      1. `Maj(a,b,cL) == Maj(a,b,cR)` iff `a == b` (parity 0),
      2. `Maj(a,b,cL) != Maj(a,b,cR)` iff `a != b` (parity 1), and in that case the sign matches `c`. -/
theorem maj_2bit_parity_sound :
    ∀ a b cL cR : Bool, cL != cR →
      ((majBit a b cL == majBit a b cR) = (a == b)) ∧
      ((a != b) → majBit a b cL = cL ∧ majBit a b cR = cR) := by
  decide

/-- Soundness of the `Ch` 2-bit Parity Union-Find rule:
    When `x` has a difference (`xL != xR`) and `y, z` have no difference (`yL=yR=y`, `zL=zR=z`):
    `Ch(xL, y, z) == Ch(xR, y, z)` iff `y == z` (parity 0). -/
theorem ch_2bit_parity_sound :
    ∀ xL xR y z : Bool, xL != xR →
      (chBit xL y z == chBit xR y z) = (y == z) := by
  decide

/-- Soundness of the 3-input XOR 2-bit Parity Union-Find rule:
    `a ^^ b ^^ c = out` iff `(a != b) = (out != c)`. -/
theorem xor3_2bit_parity_sound :
    ∀ a b c out : Bool,
      ((a ^^ b ^^ c) == out) = ((a != b) == (out != c)) := by
  decide

/-- Exactness of the 6-clause CNF encoding for the `Ch` bit gate. -/
theorem cnf_ch_exact :
    ∀ x y w z : Bool,
      ((!x || y || !z) && (!x || !y || z) &&
       (x || w || !z) && (x || !w || z) &&
       (y || w || !z) && (!y || !w || z)) = (z == chBit x y w) := by
  decide

/-- Exactness of the 6-clause CNF encoding for the `Maj` bit gate. -/
theorem cnf_maj_exact :
    ∀ x y w z : Bool,
      ((!x || !y || z) && (!x || !w || z) && (!y || !w || z) &&
       (x || y || !z) && (x || w || !z) && (y || w || !z)) = (z == majBit x y w) := by
  decide

/-- Helper: peeling one paired term `(a, b)` off a modular difference over `BitVec 32`
    using abelian-group axioms of `BitVec 32`. -/
theorem bv32_peel (x y a b : BitVec 32) : (x + a) - (y + b) - (a - b) = x - y := by
  have hsub : ∀ u v : BitVec 32, u - v = u + (-v) := BitVec.sub_eq_add_neg
  have hneg : ∀ u v : BitVec 32, -(u + v) = (-u) + (-v) := by
    intro u v
    rw [BitVec.neg_add, BitVec.sub_eq_add_neg]
  have hcan : ∀ u : BitVec 32, u + (-u) = 0#32 := fun u => by
    rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]
  rw [hsub (x + a) (y + b), hneg y b, hsub _ (a - b), hsub a b, hneg a (-b), BitVec.neg_neg]
  have h1 : (x + a) + ((-y) + (-b)) + ((-a) + b) = (x + (-y)) + (a + (-a)) + (b + (-b)) := by
    ac_rfl
  rw [h1, hcan a, hcan b, BitVec.add_zero, BitVec.add_zero, ← hsub]

/-- Soundness of the single-step 5-word SHA-256 message-schedule signed-delta relation:
    common modular differences cancel identically from `ΔW[i]`. -/
theorem sha256_w_step_delta_sound
    (aL aR bL bR cL cR dL dR : BitVec 32) :
    let wOutL := aL + bL + cL + dL
    let wOutR := aR + bR + cR + dR
    (wOutL - wOutR) - (dL - dR) - (cL - cR) - (bL - bR) - (aL - aR) = 0 := by
  dsimp only
  rw [bv32_peel, bv32_peel, bv32_peel]
  exact BitVec.sub_self (aL - aR)

/-- Soundness of the 2-step eliminated 8-word SHA-256 message-schedule signed-delta relation:
    eliminating an intermediate expanded word `wMid = a + b + c + d` from
    `wOut = wMid + p + q + r` across two lanes `(L, R)` yields an exact 8-word
    modular signed-delta identity over `BitVec 32`. -/
theorem sha256_w_elim_delta_sound
    (aL aR bL bR cL cR dL dR pL pR qL qR rL rR : BitVec 32) :
    let wMidL := aL + bL + cL + dL
    let wMidR := aR + bR + cR + dR
    let wOutL := wMidL + pL + qL + rL
    let wOutR := wMidR + pR + qR + rR
    (wOutL - wOutR) - (rL - rR) - (qL - qR) - (pL - pR)
      - (dL - dR) - (cL - cR) - (bL - bR) - (aL - aR) = 0 := by
  dsimp only
  rw [bv32_peel, bv32_peel, bv32_peel, bv32_peel, bv32_peel, bv32_peel]
  exact BitVec.sub_self (aL - aR)

/-- Soundness of 6-input 2-carry column arithmetic:
    every 6-bit input sum `0..6` uniquely fixes the LSB `z` in `z + 2·r0 + 4·r1 = sum`. -/
theorem adder_2carry_col_unique :
    ∀ x0 x1 x2 x3 x4 x5 z r0 r1 : Bool,
      ((x0.toNat + x1.toNat + x2.toNat + x3.toNat + x4.toNat + x5.toNat) ==
       (z.toNat + 2 * r0.toNat + 4 * r1.toNat)) →
      (z = (x0 ^^ x1 ^^ x2 ^^ x3 ^^ x4 ^^ x5)) := by
  decide

/-! ### Generic 5-Operand Derived A–E Elimination Identity (`BitVec 32`) -/

theorem bitvec_not_add_one (x : BitVec 32) : ~~~x + 1#32 = -x := by
  exact (BitVec.neg_eq_not_add x).symm

/-- If `E_r = A_4 + T1`, `T2 = S0 + Maj`, and `A_r = T1 + T2 (mod 2^32)`, then
    `A_r + A_4 + (~~~E_r) + (~~~S0) + (~~~Maj) = 0xFFFFFFFD#32` identically (eliminating `T1`, `W_r`, `K_r`). -/
theorem derived_ae_exact
    (A_r A_4 E_r S0 Maj T1 T2 : BitVec 32)
    (hE  : E_r = A_4 + T1)
    (hT2 : T2 = S0 + Maj)
    (hA  : A_r = T1 + T2) :
    A_r + A_4 + (~~~E_r) + (~~~S0) + (~~~Maj) = 0xFFFFFFFD#32 := by
  have h1 := bitvec_not_add_one E_r
  have h2 := bitvec_not_add_one S0
  have h3 := bitvec_not_add_one Maj
  grind

/-- Exact equivalence characterization of the 5-operand derived `A–E` elimination relation. -/
theorem derived_ae_iff
    (A_r A_4 E_r S0 Maj : BitVec 32) :
    (A_r = (E_r - A_4) + (S0 + Maj)) ↔
    (A_r + A_4 + (~~~E_r) + (~~~S0) + (~~~Maj) = 0xFFFFFFFD#32) := by
  have h1 := bitvec_not_add_one E_r
  have h2 := bitvec_not_add_one S0
  have h3 := bitvec_not_add_one Maj
  grind

end Sha256TwoBitParityUF

#print axioms Sha256TwoBitParityUF.maj_2bit_parity_sound
#print axioms Sha256TwoBitParityUF.ch_2bit_parity_sound
#print axioms Sha256TwoBitParityUF.xor3_2bit_parity_sound
#print axioms Sha256TwoBitParityUF.cnf_ch_exact
#print axioms Sha256TwoBitParityUF.cnf_maj_exact
#print axioms Sha256TwoBitParityUF.sha256_w_step_delta_sound
#print axioms Sha256TwoBitParityUF.sha256_w_elim_delta_sound
#print axioms Sha256TwoBitParityUF.adder_2carry_col_unique
#print axioms Sha256TwoBitParityUF.derived_ae_exact
#print axioms Sha256TwoBitParityUF.derived_ae_iff
