module

public import KdvSolution.Proof.TrialOrbit

/-!
# Removal of the arbitrary initial index and the time-cell discrepancy
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm.Regime


variable {N : ℕ} {T s t a b ε r C : ℝ} {u v : State N} {z : Z N} {w : Stable N}
  {q : NormalForm N}
variable (g : q.Regime T)
variable {n j m : ℕ} {X M : ℝ}
variable {H B : ℝ} {x : Z N} {d : ℝ × Stable N}
open ProfileLift Variation
variable {A : Z N →L[ℝ] Z N} {h : Z N} {ν : ℝ}

theorem shift_clock (ht : 0 < T) (m : ℕ) :
    Tendsto (fun t : ℝ => Real.log ((m+⌊t/T⌋₊:ℕ)*T) - Real.log t) atTop (𝓝 0) := by
  have h1 := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_id.const_div_atTop T)
  have h2 := (tendsto_id.const_div_atTop ((m:ℝ)*T)).const_add (1:ℝ)
  rw [sub_zero] at h1
  rw [add_zero] at h2
  have h3 : Tendsto (fun t : ℝ => ((m+⌊t/T⌋₊:ℕ)*T)/t) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
    · filter_upwards [eventually_gt_atTop 0] with t hp
      have he := (time_cell ht hp.le).2
      simp only [id_eq,Nat.cast_add]
      field_simp
      linarith [mul_nonneg (Nat.cast_nonneg m) ht.le]
    · filter_upwards [eventually_gt_atTop 0] with t hp
      have he := (time_cell ht hp.le).1
      simp only [id_eq,Nat.cast_add]
      field_simp
      linarith
  have hl := h3.log one_ne_zero
  rw [Real.log_one] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0,(RecordMean.floor_top ht).eventually
    (eventually_ge_atTop 1)] with t hp hj
  have : 0 < (⌊t/T⌋₊:ℝ) := by exact_mod_cast hj
  rw [Real.log_div (by rw [Nat.cast_add]; positivity) hp.ne']

theorem restore_clock (ht : 0 < T) (ha : Skew A) (m : ℕ) {y : ℕ → Z N}
    (hy : Tendsto y atTop (𝓝 h)) :
    Tendsto (fun t : ℝ => expOp A (Real.log ((m+⌊t/T⌋₊:ℕ)*T)) (y ⌊t/T⌋₊) -
      expOp A (Real.log t) h) atTop (𝓝 0) := by
  have hc : Continuous (fun p : ℝ × Z N => expOp A p.1 p.2) :=
    ((exp_cont A).comp continuous_fst).clm_apply continuous_snd
  have hv := (hc.tendsto (0,h)).comp
    ((shift_clock ht m).prodMk_nhds (hy.comp (RecordMean.floor_top ht)))
  simp only [Function.comp_def,exp_zero,one_apply_eq_self] at hv
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (tendsto_iff_norm_sub_tendsto_zero.mp hv).congr
  intro t
  rw [← ha.norm (Real.log t), map_sub, ← ProfileLift.exp_add,add_comm (Real.log t),sub_add_cancel]

theorem scaled_trial {ι : Type} [Fintype ι] {D : Z N →L[ℝ] Z N} (p : Frame D ι)
    (ht : 0 < T) (h : Z N) (m : ℕ) {v : ℕ → ι → ℂ} (hv : v ∈ box ι) :
    Tendsto (fun j => scaleRatio T m j • (h + decay p.ν (m+j) • p.proj (v j))) atTop (𝓝 h) := by
  have hi : Tendsto (fun j => m+j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_left _ _) tendsto_id
  have hr : Tendsto (fun j => decay p.ν (m+j) • p.proj (v j)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have he := ((decay_zero p.νmem.1).comp hi).mul_const ‖p.proj‖
    rw [zero_mul] at he
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
    filter_upwards [hi.eventually (eventually_ge_atTop 1)] with j hj
    rw [norm_smul, Real.norm_of_nonneg (decay_pos p.ν hj).le]
    exact mul_le_mul_of_nonneg_left ((p.proj.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (mem_box.mp hv j))) (decay_pos p.ν hj).le
  simpa only [add_zero,one_smul] using (scaleRatio_one ht m).smul (hr.const_add h)

end Kdv.Proof.NormalForm.Regime
