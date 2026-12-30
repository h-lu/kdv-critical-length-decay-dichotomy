module

public import KdvSolution.Proof.OrthogonalSpin

/-!
# Small time increments and the physical and spectral scales
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.ProfileLift

variable {ν r M C T : ℝ} {n : ℕ}

def decay (ν : ℝ) (n : ℕ) := (n:ℝ) ^ (-ν)

theorem decay_pos (ν : ℝ) (hn : 1 ≤ n) : 0 < decay ν n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold decay
  positivity

theorem decay_zero (hν : 0 < ν) : Tendsto (decay ν) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hν).comp tendsto_natCast_atTop_atTop

theorem hstep : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
  tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop

theorem hzero : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
  hstep.mono_right nhdsWithin_le_nhds

theorem rate_zero {b : ℝ} (h : ν < b) :
    Tendsto (fun n : ℕ => ((n:ℝ)^b)⁻¹ / decay ν n) atTop (𝓝 0) := by
  apply ((tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  change (n:ℝ)^(-(b-ν)) = _
  rw [decay, Real.rpow_neg hp.le, Real.rpow_sub hp, Real.rpow_neg hp.le]
  simp [div_eq_mul_inv,mul_comm]

theorem step_decay (h : ν < 1/2) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ / decay ν n) atTop (𝓝 0) := by
  simpa using rate_zero (show ν < 1 by linarith)

theorem sqrt_decay (h : ν < 1/2) :
    Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ / decay ν n) atTop (𝓝 0) := by
  simpa only [Real.sqrt_eq_rpow] using rate_zero h

theorem decay_shift (ν : ℝ) (hn : 1 ≤ n) :
    decay ν (n+1) * weight ν (n:ℝ)⁻¹ = decay ν n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [decay,decay,weight,← Real.rpow_def_of_pos (by positivity),
    Real.rpow_neg (by positivity), Real.rpow_neg hp.le, Nat.cast_succ]
  have he : (n:ℝ)+1 = n*(1+(n:ℝ)⁻¹) := by field_simp
  rw [he, Real.mul_rpow hp.le (by positivity)]
  have : 0 < (1+(n:ℝ)⁻¹)^ν := by positivity
  field_simp

theorem weight_bound (ν : ℝ) : ∀ᶠ n : ℕ in atTop, weight ν (n:ℝ)⁻¹ ≤ 2 := by
  have ht := (weight_deriv ν).continuousAt.tendsto.comp hzero
  rw [weight_zero] at ht
  exact ht.eventually_le_const one_lt_two

end Kdv.Proof.ProfileLift
