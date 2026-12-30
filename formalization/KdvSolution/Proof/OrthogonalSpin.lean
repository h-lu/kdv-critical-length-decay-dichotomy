module

public import KdvSolution.Proof.Variation

/-!
# Isometries and analytic increments of the logarithmic rotation
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.ProfileLift

open Variation
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E →L[ℝ] E} {h : E} {f : E → E} {ν r : ℝ}

def Skew (A : E →L[ℝ] E) := ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y)

theorem exp_add (A : E →L[ℝ] E) (t s : ℝ) (x : E) :
    expOp A (t+s) x = expOp A t (expOp A s x) := by
  let : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  rw [expOp, add_smul, NormedSpace.exp_add_of_commute]
  · rfl
  exact ((Commute.refl _).smul_left _).smul_right _

theorem exp_apply_deriv (A : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun s => expOp A s x) (A (expOp A t x)) t :=
  (ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp_hasDerivAt t (exp_deriv A t)

theorem Skew.norm (ha : Skew A) (s : ℝ) (x : E) : ‖expOp A s x‖ = ‖x‖ := by
  have hd (t : ℝ) : HasDerivAt (fun u => ‖expOp A u x‖ ^ 2) 0 t := by
    apply (exp_apply_deriv A x t).norm_sq.congr_deriv
    have e := ha (expOp A t x) (expOp A t x)
    rw [real_inner_comm] at e
    linarith
  have he := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) s 0
  rw [exp_zero,one_apply_eq_self] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

def spin (A : E →L[ℝ] E) (r : ℝ) := expOp A (-Real.log (1+r))
def weight (ν r : ℝ) := Real.exp (Real.log (1+r) * ν)

omit [CompleteSpace E] in
theorem spin_zero (A : E →L[ℝ] E) : spin A 0 = 1 := by simp [spin,exp_zero]
theorem weight_zero (ν : ℝ) : weight ν 0 = 1 := by simp [weight]

theorem log_deriv : HasDerivAt (fun r : ℝ => Real.log (1+r)) 1 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).const_add 1).log (by norm_num)

theorem spin_deriv (A : E →L[ℝ] E) : HasDerivAt (spin A) (-A) 0 := by
  unfold spin
  simpa [Function.comp_def, exp_zero] using!
    (exp_deriv A (-Real.log (1+0))).scomp (0:ℝ) log_deriv.neg

theorem weight_deriv (ν : ℝ) : HasDerivAt (weight ν) ν 0 := by
  unfold weight
  simpa using (log_deriv.mul_const ν).exp

theorem log_an : AnalyticAt ℝ (fun r : ℝ => Real.log (1+r)) 0 :=
  (analyticAt_const.add analyticAt_id).log (by norm_num)

theorem spin_an (A : E →L[ℝ] E) : AnalyticAt ℝ (spin A) 0 :=
  (NormedSpace.exp_analytic _).comp (log_an.neg.smul (analyticAt_const (v := A)))

theorem weight_an (ν : ℝ) : AnalyticAt ℝ (weight ν) 0 :=
  (log_an.mul (analyticAt_const (v := ν))).rexp

end Kdv.Proof.ProfileLift
