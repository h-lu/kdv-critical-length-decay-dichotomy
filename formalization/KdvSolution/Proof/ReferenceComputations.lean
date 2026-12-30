module

public import KdvSolution.Proof.NinthMultiple

/-!
# Residues of the ninth multiples of the four reference lifts
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

lemma near_calc {p : ℕ} [Fact p.Prime] {x y : ℚ} {i : ℤ}
    (h : Reg p ((x-y)/(p:ℚ)^i)) : Near p i x y := by
  have hp := (pos_cast p).ne'
  have hh : Val p i ((p:ℚ)^i) :=
    ⟨zpow_ne_zero _ hp,by rw [padicValRat.zpow,(Val.prime p).2,mul_one]⟩
  simpa [Near,hh.1] using hh.high.left h

scoped macro "near_num" : tactic => `(tactic|
  (apply near_calc; norm_num; solve_reg))

scoped macro "ref_num" : tactic => `(tactic|
  (apply near_calc
   norm_num [Curve.N,Curve.T,Curve.J,Curve.Fx,Curve.F,A2,A3,B2,B3,ra2,rb2,ra3,rb3]
   solve_reg))

lemma refA2 : Close 3 (A2.N ra2) (14,100) := by constructor <;> ref_num
lemma refB2 : Close 3 (B2.N rb2) (14,25) := by constructor <;> ref_num
lemma refA3 : Close 3 (A3.N ra3) (21,25) := by constructor <;> ref_num
lemma refB3 : Close 3 (B3.N rb3) (104,25) := by constructor <;> ref_num
lemma refB2_J : High 5 1 (B2.J (B2.T rb2)) := by
  have h : Near 5 1 (B2.J (B2.T rb2)) 0 := by ref_num
  simpa [Near] using h
lemma refB3_J : High 5 1 (B3.J (B3.T rb3)) := by
  have h : Near 5 1 (B3.J (B3.T rb3)) 0 := by ref_num
  simpa [Near] using h

lemma nearA2 : Near 5 2 ((14:ℚ)^36) (11*(cost 0 0)^81) := by unfold cost; near_num
lemma nearB2 : Near 5 2 ((14:ℚ)^36) (6*(cost 0 6)^81) := by unfold cost; near_num
lemma nearA3 : Near 5 2 ((21:ℚ)^36) (11*(cost 24 0)^81) := by unfold cost; near_num
lemma nearB3 : Near 5 2 ((104:ℚ)^36) (6*(cost 26 0)^81) := by unfold cost; near_num
lemma odd_ref : Near 5 2 ((cost 38 0)^81) (((cost 24 0)^81*(cost 26 0)^81)*11^2) := by
  unfold cost
  near_num

end Kdv.Proof.Kummer
