module

public import KdvSolution.Proof.DirichletEndpoint

/-!
# Differentiating the fundamental solution with an arbitrary L² perturbation
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.SturmTheory


variable {L a b s t x : ℝ} {u p v : H L ℝ} {f g r w : ℝ → ℝ}

variable (hL : 0 < L)

def tangent (u v : H L ℝ) := fderiv ℝ (solution hL 1) u v
def perturb (u v : H L ℝ) (x : ℝ) := -(v x/6) * leftSol hL u x

theorem perturb_int (u v : H L ℝ) : Integrable (perturb hL u v) (interval L) := by
  apply ((coeff_int v (left_driven hL u).first.cont).const_mul (-1/6)).congr
  exact .of_forall fun _ => by unfold perturb; ring

theorem driven_tangent (u v : H L ℝ) :
    Driven u 0 (perturb hL u v) (read (tangent hL u v).1) (read (tangent hL u v).2) := by
  have h₀ : start L 0 = 0 := by
    apply Prod.ext
    · rfl
    ext t
    rfl
  have he : source hL (perturb_int hL u v) = B hL v (solution hL 1 u) := by
    apply Prod.ext
    · rfl
    ext t
    change (∫ s, perturb hL u v s ∂interval t) =
      V hL ((-1/6:ℝ) • v) (solution hL 1 u).1 t
    rw [V_apply]
    apply integral_congr_ae
    filter_upwards [(Lp.coeFn_smul (-1/6:ℝ) v).filter_mono
      (ae_mono (small_interval t.2.2))] with s hs
    rw [hs,Pi.smul_apply,smul_eq_mul,perturb,leftSol]
    ring
  rw [driven_iff hL (perturb_int hL u v),h₀,he,zero_add]
  exact variation _ _ _ u (unit_A hL) (pencil hL) v

theorem ell_differential (n : ℕ) (u v : H L ℝ) :
    fderiv ℝ (ell hL n) u v =
      2 * (-1:ℝ)^n / L * read (tangent hL u v).1 L := by
  have hd := (observe hL n).hasFDerivAt.comp u
    (solution_analytic hL 1 u).differentiableAt.hasFDerivAt
  rw [ell,hd.fderiv,read_apply _ (right_mem_Icc.mpr hL.le)]
  rfl

theorem ell_variation (n : ℕ) (h : Driven u 0 (perturb hL u v) f g) :
    fderiv ℝ (ell hL n) u v = 2 * (-1:ℝ)^n / L * f L := by
  rw [ell_differential,(h.compare hL (driven_tangent hL u v)).1 (right_mem_Icc.mpr hL.le)]

end Kdv.Proof.SturmTheory
