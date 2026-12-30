module

public import KdvSolution.Proof.ContentCycle

/-!
# Transitions at two and three from the duplication formula
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

variable {x : ℚ}

lemma PU.odd (h : PU 2 x) : Near 2 1 x 1 := by
  have aux (n : ℤ) (hn : PU 2 (n:ℚ)) : Near 2 1 (n:ℚ) 1 := by
    have he : (n : ZMod 2) ≠ 0 :=
      mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((padicNorm.int_eq_one_iff n).mp hn)
    have hx : Near 2 (↑(1:ℕ)) (n:ℚ) (↑(1:ℤ):ℚ) := by
      rw [near_mod]
      simpa using ZMod.pow_card_sub_one_eq_one he
    simpa using hx
  have hd : PU 2 (↑(x.den:ℤ):ℚ) := by simpa using h.reg.den
  have he := (aux _ h.num).div_one (aux _ hd) (by decide)
  rwa [Int.cast_natCast,Rat.num_div_den] at he

lemma shift_unit {p : ℕ} [hp : Fact p.Prime] {i : ℤ} {x y : ℚ}
    (hx : PU p x) (hi : 0 < i) (hy : Reg p y) :
    PU p (x+(p:ℚ)^i*y) ∧ Near p i (x+(p:ℚ)^i*y) x := by
  have he : Val p i ((p:ℚ)^i) :=
    ⟨zpow_ne_zero _ (pos_cast p).ne',by rw [padicValRat.zpow,(Val.prime p).2,mul_one]⟩
  have h := (Near.refl _ _ x).plus (he.high.right hy)
  exact ⟨h.unit hx hi,h⟩

lemma four_shift {x y : ℚ} (hx : PU 2 x) (hy : Reg 2 y) :
    PU 2 (x+4*y) ∧ Near 2 2 (x+4*y) x := by
  simpa [show (2:ℚ)^2=4 by norm_num] using shift_unit hx (by decide : (0:ℤ)<2) hy

lemma row_four {x y c : ℚ} (hc : PU 2 c) (hx : Reg 2 x) (hy : Reg 2 y) :
    PU 2 (c+4*x) ∧ PU 2 (1+4*y) ∧ Near 2 2 ((c+4*x)/(1+4*y)) c := by
  obtain ⟨ha,h₁⟩ := four_shift hc hx
  obtain ⟨hb,h₂⟩ := four_shift (PU.one 2) hy
  exact ⟨ha,hb,by simpa using h₁.div h₂ hc.reg hb (PU.one _)⟩

variable {U : Lift}

lemma rowB2 (h : Row 3 1 0 0 U) : Moves 3 B2 U 2 (Row 3 1 0 0) := by
  apply h.moves
  intro w hw _
  have hr := hw.reg
  have h₁ : PU 3 (w + 3*(w^4-4*w^2-3*w)) := by
    simpa using (shift_unit hw (by decide : (0:ℤ)<1)
      (show Reg 3 (w^4-4*w^2-3*w) by solve_reg)).1
  have h₂ : PU 3 (1 + 3*(4*w^3+12*w^2+8*w+1)) := by
    simpa using (shift_unit (PU.one 3) (by decide : (0:ℤ)<1)
      (show Reg 3 (4*w^3+12*w^2+8*w+1) by solve_reg)).1
  refine ⟨_,_,h₁,h₂,(h₁.div h₂).reg.high.near,?_⟩
  ext <;> dsimp [Curve.D,Curve.F,B2] <;> ring

lemma rowA3 (h : Row 2 2 2 1 U) : Moves 2 A3 U 8 (Row 2 2 2 1) := by
  apply h.moves
  intro w _ hw
  obtain ⟨j,hj,he⟩ := hw.high.exists_mul
  norm_num at he
  rw [sub_eq_iff_eq_add] at he
  obtain ⟨ha,hb,hc⟩ := row_four (PU.one 2)
    (show Reg 2 (16*j^4+16*j^3-237*j^2+j+15) by solve_reg)
    (show Reg 2 (16*j^3-231*j^2+3*j) by solve_reg)
  refine ⟨_,_,ha,hb,hc,?_⟩
  rw [he]
  ext <;> dsimp [Curve.D,Curve.F,A3] <;> ring

lemma rowB33 (h : Row 2 3 0 0 U) : Moves 2 B3 U 8 (Row 2 4 0 0) := by
  apply h.moves
  intro w hw _
  obtain ⟨j,hj,he⟩ := hw.odd.high.exists_mul
  norm_num at he
  rw [sub_eq_iff_eq_add] at he
  obtain ⟨ha,hb,_⟩ := row_four (PU.one 2).neg
    (show Reg 2 (4*j^4+8*j^3-48*j^2-124*j-49) by solve_reg)
    (show Reg 2 (16*j^3+105*j^2+201*j+112) by solve_reg)
  refine ⟨_,_,ha,hb,(ha.div hb).reg.high.near,?_⟩
  rw [he]
  ext <;> dsimp [Curve.D,Curve.F,B3] <;> ring

lemma rowB34 (h : Row 2 4 0 0 U) : Moves 2 B3 U 10 (Row 2 5 2 (-1)) := by
  apply h.moves
  intro w hw _
  obtain ⟨j,hj,he⟩ := hw.odd.high.exists_mul
  norm_num at he
  rw [sub_eq_iff_eq_add] at he
  obtain ⟨ha,hb,hc⟩ := row_four (PU.one 2).neg
    (show Reg 2 (8*j^4+16*j^3-15*j^2-41*j-15) by solve_reg)
    (show Reg 2 (32*j^3+129*j^2+159*j+60) by solve_reg)
  refine ⟨_,_,ha,hb,hc,?_⟩
  rw [he]
  ext <;> dsimp [Curve.D,Curve.F,B3] <;> ring

lemma rowB35 (h : Row 2 5 2 (-1) U) : Moves 2 B3 U 14 (Row 2 3 0 0) := by
  apply h.moves
  intro w _ hw
  obtain ⟨j,hj,he⟩ := hw.high.exists_mul
  rw [sub_eq_iff_eq_add] at he
  norm_num at he
  obtain ⟨ha,hb,_⟩ := row_four (PU.one 2).neg
    (show Reg 2 (512*j^4-512*j^3+84*j^2+4*j) by solve_reg)
    (show Reg 2 (128*j^3-15*j^2-3*j) by solve_reg)
  refine ⟨_,_,ha,hb,(ha.div hb).reg.high.near,?_⟩
  rw [he]
  ext <;> dsimp [Curve.D,Curve.F,B3] <;> ring

end Kdv.Proof.Kummer
