module

public import KdvSolution.Proof.PrimitiveOn

/-!
# Variation of constants with an integrable right hand side
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {L : ℝ} {u v : ℝ → E}

theorem primitive_of_deriv (d : ∀ x, HasDerivAt u (v x) x) (h : Continuous v) :
    PrimitiveOn L u v := by
  refine ⟨integral_closed h.continuousOn,fun t ht => ?_⟩
  rw [as_intervalIntegral ht.1, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => d x) (h.intervalIntegrable 0 t)]
  abel

omit [CompleteSpace E] in
theorem primitive_integral (h : Integrable v (interval L)) :
    PrimitiveOn L (fun t => ∫ s, v s ∂interval t) v :=
  ⟨h,fun t _ => by rw [integral_0,zero_add]⟩

namespace Variation

variable (A : E →L[ℝ] E)

def expOp (t : ℝ) := NormedSpace.exp (t • A)

omit [CompleteSpace E] in
theorem exp_zero : expOp A 0 = 1 := by rw [expOp,zero_smul,NormedSpace.exp_zero]

theorem exp_inv (t : ℝ) (x : E) : expOp A t (expOp A (-t) x) = x := by
  let : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  change (expOp A t * expOp A (-t)) x = x
  rw [expOp, expOp,← NormedSpace.exp_add_of_commute,← add_smul,add_neg_cancel,
    zero_smul,NormedSpace.exp_zero]
  · rfl
  exact ((Commute.refl _).smul_left _).smul_right _

theorem exp_deriv (t : ℝ) : HasDerivAt (expOp A) (A * expOp A t) t :=
  hasDerivAt_exp_smul_const' A t

theorem exp_cont : Continuous (expOp A) :=
  continuous_iff_continuousAt.mpr fun t => (exp_deriv A t).continuousAt

theorem hom (x : E) (L : ℝ) :
    PrimitiveOn L (fun t => expOp A t x) (fun t => A (expOp A t x)) := by
  apply primitive_of_deriv
  · exact fun t => (ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp_hasDerivAt t (exp_deriv A t)
  · exact A.continuous.comp ((exp_cont A).clm_apply continuous_const)

/-- Zero initial condition. -/
theorem particular (h : Integrable v (interval L)) :
    ∃ y : ℝ → E, y 0 = 0 ∧ PrimitiveOn L y (fun t => A (y t) + v t) := by
  have hi : Integrable (fun s => expOp A (-s) (v s)) (interval L) :=
    product_int (ContinuousLinearMap.apply ℝ E) h
      ((exp_cont A).comp continuous_neg).continuousOn
  have he : PrimitiveOn L (expOp A) (fun t => A * expOp A t) :=
    primitive_of_deriv (exp_deriv A) (continuous_const.mul (exp_cont A))
  have hy := he.bilin (primitive_integral hi) (ContinuousLinearMap.apply ℝ E).flip
  refine ⟨_,?_,hy.congr ?_⟩
  · change expOp A 0 (∫ s, expOp A (-s) (v s) ∂interval 0) = 0
    rw [integral_0,map_zero]
  · exact .of_forall fun s => congrArg (_ + ·) (exp_inv A s (v s))

end Variation
end Kdv.Proof
