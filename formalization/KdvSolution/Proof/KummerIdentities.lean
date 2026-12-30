module

public import KdvSolution.Proof.KummerMap

/-!
# Exact duplication and triplication of lifts
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

variable (E : Curve) (U V : Lift)

@[simp] lemma Curve.D_origin : E.D origin = origin := by simp [D,origin]

lemma Curve.D_scale (x : ℚ) : E.D (x • U) = (x^4) • E.D U := by
  ext <;> simp [D,F] <;> ring

lemma Curve.D_sym : sym (E.D U) origin = E.A (sym U U) := by
  funext i
  fin_cases i <;> simp [A,sym,D,F,origin] <;> ring

set_option maxHeartbeats 1200000 in
lemma Curve.T_sym : sym (E.T U) U = E.A (sym (E.D U) U) := by
  funext i
  fin_cases i <;> simp [A,sym,T,D,J,Fx,F] <;> ring

set_option maxHeartbeats 1200000 in
lemma Curve.A_twice : E.A (E.A (sym U V)) = sym (E.D U) (E.D V) := by
  funext i
  fin_cases i <;> simp [A,sym,D,F] <;> ring

end Kdv.Proof.Kummer
