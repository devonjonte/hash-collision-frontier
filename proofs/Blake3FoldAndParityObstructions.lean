/-
  Pure-kernel, all-width symbolic Lean 4 obstructions for BLAKE3 / ARX quarter-round G:
    1. `blakeG_single_my_all4_nonzero`: single-word `Δmy ≠ 0` in `G` forces ALL 4 outputs
       `(a2, b2, c2, d2)` to differ (and `a2' - a2 = my' - my`), proving any 2-round
       `G4 ⊕ G6` fold-cancellation route with inactive `G7` and single-word `Δmy ≠ 0` in `G5`
       forces all 4 folded digest words `h[1], h[3], h[4], h[6]` nonzero (`hw(Δh) ≥ 4`,
       never a full 256/256 collision) for ALL widths `w`, rotations, `CV`, and `m`.
    2. `blakeG_zero_bd_forces_even_dx`: in any single-`mx` `G` (`Δa=Δb=Δc=Δd=Δy=0`),
       zeroing outputs `(b2, d2)` forces `x.getLsbD 0 = x'.getLsbD 0` (even `Δx`!),
       ruling out all odd `Δx` (e.g., `62v63B` / `63v64B`, `d = ±1`) for ALL widths `w`,
       ALL rotations `(r1, r2, r3, r4)`, and ALL states.
    3. `blakeG_zero_cd_forces_all_zero_and_cancel`: when `Δa=Δb=Δc=0`, zeroing `(c2, d2)`
       forces ALL 4 outputs equal, `(a+b+x') ^^^ (a+b+x) = d' ^^^ d`, and
       `(x' - x) + (y' - y) = 0` (ruling out single-word `G` zeroing `(c2, d2)`).
  Zero `sorry`, zero `bv_decide`, zero `native_decide`, zero `Classical.choice`.
-/

namespace HashFrontier.Blake3Obstructions

structure GOut (w : Nat) where
  a2 : BitVec w
  b2 : BitVec w
  c2 : BitVec w
  d2 : BitVec w
  deriving DecidableEq

def blakeG {w : Nat} (r1 r2 r3 r4 : Nat)
    (a b c d x y : BitVec w) : GOut w :=
  let a1 := a + b + x
  let d1 := (d ^^^ a1).rotateRight r1
  let c1 := c + d1
  let b1 := (b ^^^ c1).rotateRight r2
  let a2 := a1 + b1 + y
  let d2 := (d1 ^^^ a2).rotateRight r3
  let c2 := c1 + d2
  let b2 := (b1 ^^^ c2).rotateRight r4
  ⟨a2, b2, c2, d2⟩

private theorem ror_inj {w : Nat} (r : Nat) {u v : BitVec w}
    (h : u.rotateRight r = v.rotateRight r) : u = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hw : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hrm : r % w < w := Nat.mod_lt r hw
  by_cases hge : r % w ≤ i
  · have hjlt : i - r % w < w - r % w := by omega
    have h0 := congrArg (fun z => z.getLsbD (i - r % w)) h
    simp only [BitVec.getLsbD_rotateRight, hjlt, ↓reduceIte] at h0
    have heq : r % w + (i - r % w) = i := by omega
    rwa [heq] at h0
  · have hj : w - r % w + i < w := by omega
    have hjge : ¬ (w - r % w + i < w - r % w) := by omega
    have h0 := congrArg (fun z => z.getLsbD (w - r % w + i)) h
    simp only [BitVec.getLsbD_rotateRight, hj, decide_true, Bool.true_and, hjge, ↓reduceIte] at h0
    have heq : w - r % w + i - (w - r % w) = i := by omega
    rwa [heq] at h0

private theorem xor_cancel_left_inj {w : Nat} (k u v : BitVec w)
    (h : k ^^^ u = k ^^^ v) : u = v := by
  have h1 := congrArg (fun z => k ^^^ z) h
  simpa [BitVec.xor_assoc] using h1

private theorem add_left_inj_bv {w : Nat} (k u v : BitVec w)
    (h : k + u = k + v) : u = v := by
  have h1 := congrArg (fun z => z - k) h
  simpa [BitVec.add_comm] using h1

private theorem lsb0_add {w : Nat} (u v : BitVec w) :
    (u + v).getLsbD 0 = (u.getLsbD 0 ^^ v.getLsbD 0) := by
  cases w with
  | zero => simp
  | succ n =>
    simp only [BitVec.getLsbD, BitVec.toNat_add, Nat.testBit_zero]
    have hpow : 2 ∣ 2 ^ (n + 1) := by
      rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 (2 ^ n)
    have hmod : (u.toNat + v.toNat) % 2 ^ (n + 1) % 2 = (u.toNat + v.toNat) % 2 :=
      Nat.mod_mod_of_dvd _ hpow
    rw [hmod]
    have hu : u.toNat % 2 = 0 ∨ u.toNat % 2 = 1 := by omega
    have hv : v.toNat % 2 = 0 ∨ v.toNat % 2 = 1 := by omega
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp [Nat.add_mod, hu, hv]

private theorem bv_sub_add_cancel {w : Nat} (k y y' : BitVec w) :
    (k + y') - (k + y) = y' - y := by
  have h : (k + y') - (k + y) + (k + y) = (y' - y) + (k + y) := by
    calc (k + y') - (k + y) + (k + y)
        = k + y' := by rw [BitVec.sub_add_cancel]
      _ = k + (y' - y + y) := by rw [BitVec.sub_add_cancel]
      _ = (y' - y) + (k + y) := by ac_rfl
  exact add_left_inj_bv (k + y) _ _ (by simpa [BitVec.add_comm] using h)

/-- Theorem 1: Single-word `my` difference (`Δa=Δb=Δc=Δd=Δmx=0, my ≠ my'`) forces ALL FOUR
    outputs of `G` to differ (`a2' ≠ a2, b2' ≠ b2, c2' ≠ c2, d2' ≠ d2`) and `a2' - a2 = my' - my`. -/
theorem blakeG_single_my_all4_nonzero {w : Nat} (r1 r2 r3 r4 : Nat)
    (a b c d x y y' : BitVec w) (hy : y ≠ y') :
    let o  := blakeG r1 r2 r3 r4 a b c d x y
    let o' := blakeG r1 r2 r3 r4 a b c d x y'
    o.a2 ≠ o'.a2 ∧ o.b2 ≠ o'.b2 ∧ o.c2 ≠ o'.c2 ∧ o.d2 ≠ o'.d2 ∧
    o'.a2 - o.a2 = y' - y := by
  dsimp only [blakeG]
  let a1 := a + b + x
  let d1 := (d ^^^ a1).rotateRight r1
  let c1 := c + d1
  let b1 := (b ^^^ c1).rotateRight r2
  have ha2 : a1 + b1 + y ≠ a1 + b1 + y' := fun h => hy (add_left_inj_bv (a1 + b1) y y' h)
  have hd2 : (d1 ^^^ (a1 + b1 + y)).rotateRight r3 ≠ (d1 ^^^ (a1 + b1 + y')).rotateRight r3 :=
    fun h => ha2 (xor_cancel_left_inj d1 _ _ (ror_inj r3 h))
  have hc2 : c1 + (d1 ^^^ (a1 + b1 + y)).rotateRight r3 ≠
             c1 + (d1 ^^^ (a1 + b1 + y')).rotateRight r3 :=
    fun h => hd2 (add_left_inj_bv c1 _ _ h)
  have hb2 : (b1 ^^^ (c1 + (d1 ^^^ (a1 + b1 + y)).rotateRight r3)).rotateRight r4 ≠
             (b1 ^^^ (c1 + (d1 ^^^ (a1 + b1 + y')).rotateRight r3)).rotateRight r4 :=
    fun h => hc2 (xor_cancel_left_inj b1 _ _ (ror_inj r4 h))
  exact ⟨ha2, hb2, hc2, hd2, bv_sub_add_cancel (a1 + b1) y y'⟩

/-- Corollary 1a: In 2-round BLAKE3 `G4 ⊕ G6` fold cancellation with inactive `G7`
    (`v3=v3', v4=v4', v9=v9', v14=v14'`) and single-word `Δmy ≠ 0` in `G5`,
    ALL FOUR folded output words `(h1, h3, h4, h6)` MUST differ (`hw(Δh) ≥ 4`). -/
theorem blake3_2r_unpaired_G5_fold_all4_nonzero {w : Nat} (r1 r2 r3 r4 : Nat)
    (v1 v6 v11 v12 v3 v4 v9 v14 mx my my' : BitVec w) (hmy : my ≠ my') :
    let g5  := blakeG r1 r2 r3 r4 v1 v6 v11 v12 mx my
    let g5' := blakeG r1 r2 r3 r4 v1 v6 v11 v12 mx my'
    (g5.a2 ^^^ v9  ≠ g5'.a2 ^^^ v9)  ∧
    (v3 ^^^ g5.c2  ≠ v3 ^^^ g5'.c2)  ∧
    (v4 ^^^ g5.d2  ≠ v4 ^^^ g5'.d2)  ∧
    (g5.b2 ^^^ v14 ≠ g5'.b2 ^^^ v14) := by
  have ⟨ha, hb, hc, hd, _⟩ := blakeG_single_my_all4_nonzero r1 r2 r3 r4 v1 v6 v11 v12 mx my my' hmy
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; apply ha; exact xor_cancel_left_inj v9 _ _ (by simpa [BitVec.xor_comm] using h)
  · intro h; exact hc (xor_cancel_left_inj v3 _ _ h)
  · intro h; exact hd (xor_cancel_left_inj v4 _ _ h)
  · intro h; apply hb; exact xor_cancel_left_inj v14 _ _ (by simpa [BitVec.xor_comm] using h)

private theorem bool_parity_cancel (a b c d1 d1' b1 b1' y d2' x x' : Bool)
    (h1 : (d1 ^^ ((((a ^^ b) ^^ x) ^^ b1) ^^ y)) = (d1' ^^ ((((a ^^ b) ^^ x') ^^ b1') ^^ y)))
    (h2 : (b1 ^^ ((c ^^ d1) ^^ d2')) = (b1' ^^ ((c ^^ d1') ^^ d2'))) :
    x = x' := by
  cases a <;> cases b <;> cases c <;> cases d1 <;> cases d1' <;>
  cases b1 <;> cases b1' <;> cases y <;> cases d2' <;> cases x <;> cases x' <;>
  first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)

/-- Theorem 2: Universal all-width, rotation-independent parity obstruction for zeroing `(b2, d2)`
    in a single-`mx` quarter-round `G` (`Δa=Δb=Δc=Δd=Δy=0`).
    Zeroing both `b2` and `d2` forces `x.getLsbD 0 = x'.getLsbD 0` (even `Δx`),
    proving odd `Δx` (e.g., `62v63B` / `63v64B`, `d = ±1`) UNSAT for all `w` and all rotations! -/
theorem blakeG_zero_bd_forces_even_dx {w : Nat} (r1 r2 r3 r4 : Nat)
    (a b c d x x' y : BitVec w)
    (hb2 : (blakeG r1 r2 r3 r4 a b c d x y).b2 = (blakeG r1 r2 r3 r4 a b c d x' y).b2)
    (hd2 : (blakeG r1 r2 r3 r4 a b c d x y).d2 = (blakeG r1 r2 r3 r4 a b c d x' y).d2) :
    x.getLsbD 0 = x'.getLsbD 0 := by
  dsimp only [blakeG] at hb2 hd2
  let a1  := a + b + x
  let a1' := a + b + x'
  let d1  := (d ^^^ a1).rotateRight r1
  let d1' := (d ^^^ a1').rotateRight r1
  let c1  := c + d1
  let c1' := c + d1'
  let b1  := (b ^^^ c1).rotateRight r2
  let b1' := (b ^^^ c1').rotateRight r2
  let a2  := a1 + b1 + y
  let a2' := a1' + b1' + y
  let d2  := (d1 ^^^ a2).rotateRight r3
  let d2' := (d1' ^^^ a2').rotateRight r3
  let c2  := c1 + d2
  let c2' := c1' + d2'
  have hda : d1 ^^^ a2 = d1' ^^^ a2' := ror_inj r3 hd2
  have hbc : b1 ^^^ c2 = b1' ^^^ c2' := ror_inj r4 hb2
  have hda0 := congrArg (fun z => z.getLsbD 0) hda
  have hbc0 := congrArg (fun z => z.getLsbD 0) hbc
  have hd20 : d2.getLsbD 0 = d2'.getLsbD 0 := congrArg (fun z => z.getLsbD 0) hd2
  simp only [BitVec.getLsbD_xor, c2, c2', c1, c1', a2, a2', a1, a1', lsb0_add] at hda0 hbc0
  rw [hd20] at hbc0
  exact bool_parity_cancel
    (a.getLsbD 0) (b.getLsbD 0) (c.getLsbD 0)
    (d1.getLsbD 0) (d1'.getLsbD 0) (b1.getLsbD 0) (b1'.getLsbD 0)
    (y.getLsbD 0) (d2'.getLsbD 0) (x.getLsbD 0) (x'.getLsbD 0) hda0 hbc0

/-- Theorem 3: When `Δa=Δb=Δc=0`, zeroing `(c2, d2)` in `G` forces ALL 4 outputs equal,
    exact `d1` XOR-cancellation `(a+b+x') ^^^ (a+b+x) = d' ^^^ d`, and `(x' - x) + (y' - y) = 0`. -/
theorem blakeG_zero_cd_forces_all_zero_and_cancel {w : Nat} (r1 r2 r3 r4 : Nat)
    (a b c d d' x x' y y' : BitVec w)
    (hc2 : (blakeG r1 r2 r3 r4 a b c d x y).c2 = (blakeG r1 r2 r3 r4 a b c d' x' y').c2)
    (hd2 : (blakeG r1 r2 r3 r4 a b c d x y).d2 = (blakeG r1 r2 r3 r4 a b c d' x' y').d2) :
    let o  := blakeG r1 r2 r3 r4 a b c d x y
    let o' := blakeG r1 r2 r3 r4 a b c d' x' y'
    o = o' ∧
    ((a + b + x') ^^^ (a + b + x) = d' ^^^ d) ∧
    ((x' - x) + (y' - y) = 0#w) := by
  dsimp only [blakeG] at hc2 hd2 ⊢
  let a1  := a + b + x
  let a1' := a + b + x'
  let d1  := (d ^^^ a1).rotateRight r1
  let d1' := (d' ^^^ a1').rotateRight r1
  let c1  := c + d1
  let c1' := c + d1'
  let b1  := (b ^^^ c1).rotateRight r2
  let b1' := (b ^^^ c1').rotateRight r2
  let a2  := a1 + b1 + y
  let a2' := a1' + b1' + y'
  let d2  := (d1 ^^^ a2).rotateRight r3
  let d2' := (d1' ^^^ a2').rotateRight r3
  have hc1 : c1 = c1' := by
    have h : c1 + d2' = c1' + d2' := by rwa [hd2] at hc2
    have h2 := congrArg (fun z => z - d2') h
    simpa using h2
  have hd1 : d1 = d1' := add_left_inj_bv c d1 d1' hc1
  have hb1 : b1 = b1' := by change (b ^^^ c1).rotateRight r2 = (b ^^^ c1').rotateRight r2; rw [hc1]
  have ha2 : a2 = a2' := by
    have h : d1 ^^^ a2 = d1' ^^^ a2' := ror_inj r3 hd2
    have h' : d1' ^^^ a2 = d1' ^^^ a2' := by rwa [hd1] at h
    exact xor_cancel_left_inj d1' a2 a2' h'
  have hb2 : (b1 ^^^ (c1 + d2)).rotateRight r4 = (b1' ^^^ (c1' + d2')).rotateRight r4 := by
    rw [hb1, hc2]
  refine ⟨?_, ?_, ?_⟩
  · exact congr (congr (congr (congrArg GOut.mk ha2) hb2) hc2) hd2
  · have h1 : d ^^^ a1 = d' ^^^ a1' := ror_inj r1 hd1
    have h2 := congrArg (fun z => d' ^^^ (z ^^^ a1)) h1
    have hL : d' ^^^ ((d ^^^ a1) ^^^ a1) = d' ^^^ d := by
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    have hR : d' ^^^ ((d' ^^^ a1') ^^^ a1) = a1' ^^^ a1 := by
      rw [BitVec.xor_assoc, ← BitVec.xor_assoc d' d', BitVec.xor_self, BitVec.zero_xor]
    exact (hR.symm.trans (h2.symm.trans hL))
  · have hsum : (a + b + b1) + (x + y) = (a + b + b1) + (x' + y') := by
      have h' : a + b + x + b1 + y = a + b + x' + b1 + y' := by
        simpa [a2, a2', a1, a1', hb1] using ha2
      calc (a + b + b1) + (x + y)
          = a + b + x + b1 + y := by ac_rfl
        _ = a + b + x' + b1 + y' := h'
        _ = (a + b + b1) + (x' + y') := by ac_rfl
    have hxy : x + y = x' + y' := add_left_inj_bv (a + b + b1) (x + y) (x' + y') hsum
    have hadd : ((x' - x) + (y' - y)) + (x + y) = 0#w + (x + y) := by
      calc ((x' - x) + (y' - y)) + (x + y)
          = (x' - x + x) + (y' - y + y) := by ac_rfl
        _ = x' + y' := by rw [BitVec.sub_add_cancel, BitVec.sub_add_cancel]
        _ = x + y := hxy.symm
        _ = 0#w + (x + y) := by rw [BitVec.zero_add]
    exact add_left_inj_bv (x + y) _ _ (by simpa [BitVec.add_comm] using hadd)

/-- Corollary 3a: Single-word `mx` (`y' = y, x' ≠ x`) in `G` with `Δa=Δb=Δc=0`
    can NEVER zero both `(c2, d2)`. -/
theorem blakeG_single_mx_no_zero_cd {w : Nat} (r1 r2 r3 r4 : Nat)
    (a b c d d' x x' y : BitVec w) (hx : x ≠ x')
    (hc2 : (blakeG r1 r2 r3 r4 a b c d x y).c2 = (blakeG r1 r2 r3 r4 a b c d' x' y).c2)
    (hd2 : (blakeG r1 r2 r3 r4 a b c d x y).d2 = (blakeG r1 r2 r3 r4 a b c d' x' y).d2) :
    False := by
  have ⟨_, _, hsum⟩ := blakeG_zero_cd_forces_all_zero_and_cancel r1 r2 r3 r4 a b c d d' x x' y y hc2 hd2
  simp only [BitVec.sub_self, BitVec.add_zero] at hsum
  have h1 := congrArg (fun z => z + x) hsum
  simp only [BitVec.sub_add_cancel, BitVec.zero_add] at h1
  exact hx h1.symm

#print axioms blakeG_single_my_all4_nonzero
#print axioms blake3_2r_unpaired_G5_fold_all4_nonzero
#print axioms blakeG_zero_bd_forces_even_dx
#print axioms blakeG_zero_cd_forces_all_zero_and_cancel
#print axioms blakeG_single_mx_no_zero_cd

end HashFrontier.Blake3Obstructions
