module

public import KdvSolution.Proof.ScalarDrift
public import KdvSolution.Proof.LogPath

/-!
# Logarithmic increments of the total energy of a bounded Euler sequence
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.LogMesh.EulerData

open ScalarAsymptotic
variable {N n : ℕ} {C B H : ℝ} {v : ℕ → Z N} {f : Z N → Z N}
  (p : EulerData v f C B H)
include p

theorem rescaled_error (hn : 1 ≤ n) :
    ‖(n:ℝ) • (v (n+1)-v n) - f (v n)‖ ≤ C / Real.sqrt n := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : (n:ℝ) • (v (n+1)-v n) - f (v n) =
      (n:ℝ) • (v (n+1)-v n-(n:ℝ)⁻¹ • f (v n)) := by
    conv_rhs => rw [smul_sub,smul_inv_smul₀ h.ne']
  rw [he,norm_smul,Real.norm_of_nonneg h.le]
  apply (mul_le_mul_of_nonneg_left (p.diff n hn) h.le).trans_eq
  field_simp

theorem rescaled_jump (hn : 1 ≤ n) :
    ‖(n:ℝ) • (v (n+1)-v n)‖ ≤ C+B := by
  have h : 1 ≤ Real.sqrt n :=
    (Real.le_sqrt zero_le_one (by positivity)).mpr (by simpa using hn)
  exact (norm_le_norm_sub_add _ (f (v n))).trans
    (add_le_add ((p.rescaled_error hn).trans (div_le_self p.pos.le h)) (p.values n))

theorem jump_zero : Tendsto (fun n => ‖v (n+1)-v n‖) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_natCast_atTop_atTop.const_div_atTop (C+B))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have he := p.rescaled_jump hn
  rwa [norm_smul,Real.norm_of_nonneg h.le,mul_comm,← le_div_iff₀ h] at he

theorem energy_jump : Tendsto (fun n => ‖v (n+1)‖^2 - ‖v n‖^2) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have he := p.jump_zero.mul_const (H+H)
  rw [zero_mul] at he
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ he
  intro n
  rw [Real.norm_eq_abs,show ‖v (n+1)‖^2 - ‖v n‖^2 = (‖v (n+1)‖-‖v n‖)*(‖v (n+1)‖+‖v n‖) by ring,abs_mul,abs_of_nonneg
    (show 0 ≤ ‖v (n+1)‖+‖v n‖ by positivity)]
  exact mul_le_mul (abs_norm_sub_norm_le _ _) (add_le_add (p.nodes _) (p.nodes _))
    (by positivity) (norm_nonneg _)

theorem drift_error : Tendsto (fun n => drift (fun j => ‖v j‖^2) n -
    2*inner ℝ (v n) (f (v n))) atTop (𝓝 0) := by
  have hc := p.pos
  have hh := p.size
  have he := ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop C).const_mul
    (2 * H)
  have ht := he.add (p.jump_zero.mul_const (C+B))
  rw [mul_zero,zero_mul,add_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop 1] with n hn
  let z := v (n+1)-v n
  have hd : drift (fun j => ‖v j‖^2) n - 2*inner ℝ (v n) (f (v n)) =
      2 * inner ℝ (v n) ((n:ℝ) • z - f (v n)) + inner ℝ z ((n:ℝ) • z) := by
    have he := norm_add_sq_real (v n) z
    rw [show v n + z = v (n+1) from by unfold z; abel] at he
    rw [drift,he]
    conv_rhs => rw [inner_sub_right]
    erw [real_inner_smul_right (v n),real_inner_smul_right z,real_inner_self_eq_norm_sq]
    ring
  rw [hd,Real.norm_eq_abs]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num),mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (p.rescaled_jump hn) (norm_nonneg _)))
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (p.nodes _) (p.rescaled_error hn)
    (norm_nonneg _) hh.le)

end Kdv.Proof.LogMesh.EulerData
