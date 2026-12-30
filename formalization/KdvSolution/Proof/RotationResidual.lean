module

public import KdvSolution.Proof.TrialAmplitude
public import KdvSolution.Proof.ProfileLift

/-!
# The uniform weighted residual of a perturbed Euler step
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
variable {T M C ε : ℝ} {n : ℕ}

theorem read_linear (hf : DifferentiableAt ℝ f h) (hh : f h = A h)
    (hF : ∀ s x, f (expOp A s x) = expOp A s (f x)) (ht : 0 < T)
    (hν : ν ∈ Ioo (0:ℝ) (1/2)) (hm : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : E, ‖x‖ ≤ M →
      ‖readout A h ν T (n+1) (trial A h ν T n x + (n:ℝ)⁻¹ • f (trial A h ν T n x)) -
        (x + (n:ℝ)⁻¹ • (ν • x + (fderiv ℝ f h - A) x))‖ ≤ ε * (n:ℝ)⁻¹ := by
  filter_upwards [scaled_diff hν hm hε (inc_diff hf A ν).hasFDerivAt (inc_zero hh ν),
    eventually_ge_atTop 1] with n hn hn'
  intro x hx
  have hp := decay_pos ν hn'
  have he := hn x hx
  rw [inc_space hf] at he
  rw [← mul_le_mul_iff_right₀ hp,← Real.norm_of_nonneg hp.le,← norm_smul,smul_sub,
    read_exact hF ht hn',smul_add,add_sub_add_left_eq_sub,
    smul_comm (decay ν n) (n:ℝ)⁻¹,← smul_sub,norm_smul,
    Real.norm_of_nonneg hp.le,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans (by ring_nf; exact le_rfl)

theorem read_error (hν : ν < 1/2) (C : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (decay ν (n+1))⁻¹ * (C / (n * Real.sqrt n)) ≤ ε * (n:ℝ)⁻¹ := by
  have hwt := (weight_deriv ν).continuousAt.tendsto.comp hzero
  rw [weight_zero] at hwt
  have hz : Tendsto (fun n : ℕ => weight ν (n:ℝ)⁻¹ * C *
      ((Real.sqrt n)⁻¹ / decay ν n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using (hwt.mul_const C).mul (sqrt_decay hν)
  filter_upwards [eventually_ge_atTop 1,hz.eventually_le_const hε] with n hn he
  apply le_trans _ (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (n:ℝ)⁻¹))
  apply le_of_eq
  rw [← decay_shift ν hn]
  have hw : 0 < weight ν (n:ℝ)⁻¹ := Real.exp_pos _
  have hs := decay_pos ν (Nat.succ_pos n)
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp
  rw [one_div,mul_div_cancel_right₀ C hw.ne']

theorem read_approx (ha : Skew A) (hf : DifferentiableAt ℝ f h) (hh : f h = A h)
    (hF : ∀ s x, f (expOp A s x) = expOp A s (f x)) (ht : 0 < T)
    (hν : ν ∈ Ioo (0:ℝ) (1/2)) (hm : 0 ≤ M) (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : E, ‖x‖ ≤ M → ∀ y,
      ‖y - trial A h ν T n x - (n:ℝ)⁻¹ • f (trial A h ν T n x)‖ ≤ C / (n * Real.sqrt n) →
      ‖readout A h ν T (n+1) y - (x + (n:ℝ)⁻¹ • (ν • x + (fderiv ℝ f h - A) x))‖ ≤
        ε * (n:ℝ)⁻¹ := by
  filter_upwards [read_linear hf hh hF ht hν hm (half_pos hε),
    read_error hν.2 C (half_pos hε)] with n hl he
  intro x hx y hy
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  apply le_trans (add_le_add _ (hl x hx))
  · refine le_trans ?_ (show ε / 2 * (n:ℝ)⁻¹ + ε / 2 * (n:ℝ)⁻¹ ≤ ε * (n:ℝ)⁻¹ by
      exact le_of_eq (by ring))
    exact add_le_add_left he _
  · rw [read_diff ha (Nat.succ_pos n),← sub_sub]
    exact mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr (decay_pos ν (Nat.succ_pos n)).le)

end Kdv.Proof.ProfileLift
