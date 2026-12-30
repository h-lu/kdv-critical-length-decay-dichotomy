module

public import KdvSolution.Proof.ProfileClock

/-!
# The rotating asymptotic in the original Hilbert state space at every large time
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

def continuousPhase (u : State N) (t : ℝ) :=
  (t - ⌊t/T⌋₊*T) + g.θ u ⌊t/T⌋₊

theorem terminal_error (hu : ‖u‖ ≤ g.ε) :
    Tendsto (fun t : ℝ => Real.sqrt t • q.U u t -
      (R (g.continuousPhase u t) (g.vn u ⌊t/T⌋₊) : State N)) atTop (𝓝 0) := by
  have ht := g.hT
  have hi := RecordMean.floor_top ht
  have hr := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hi)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (hr.const_div_atTop g.terminalK)
  filter_upwards [eventually_gt_atTop 0,hi.eventually (eventually_ge_atTop 1)] with t hp hj
  have hs : t-⌊t/T⌋₊*T ∈ Icc (0:ℝ) T := by
    obtain ⟨h1,h2⟩ := time_cell ht hp.le
    exact ⟨by linarith,by linarith⟩
  have he := g.terminal hu hj hs
  rw [add_comm (⌊t/T⌋₊*T), sub_add_cancel] at he
  exact he

theorem profile_result (hu : ‖u‖ ≤ g.ε) (ha : Skew A)
    (hv : Tendsto (fun t : ℝ => g.vn u ⌊t/T⌋₊ - expOp A (Real.log t) h) atTop (𝓝 0)) :
    Rotating A h (q.U u) := by
  let θ := g.continuousPhase u
  let y (t : ℝ) := (R (θ t) (expOp A (Real.log t) h) : State N)
  have h0 : Tendsto (fun t : ℝ => (R (θ t) (g.vn u ⌊t/T⌋₊) : State N) - y t)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at hv ⊢
    apply hv.congr
    intro t
    unfold y
    rw [← Submodule.coe_sub,Submodule.norm_coe]
    change _ = ‖rotation q.crit (θ t) _ - rotation q.crit (θ t) _‖
    rw [← map_sub]
    exact (norm_rotate q.crit _ _).symm
  have he : Tendsto (fun t : ℝ => Real.sqrt t • q.U u t - y t) atTop (𝓝 0) := by
    simpa only [θ,sub_add_sub_cancel,add_zero] using (g.terminal_error hu).add h0
  refine ⟨⟨θ,he⟩,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_zero_iff_norm_tendsto_zero.mp he)
  intro t
  have h1 : ‖y t‖ = ‖h‖ := (norm_rotate q.crit _ _).trans (ha.norm _ _)
  have h2 := abs_norm_sub_norm_le (Real.sqrt t • q.U u t) (y t)
  rw [h1,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h2
  exact h2

include g in
theorem rotating (ha : Symmetry q.m A) (hn : h ≠ 0) (hh : F q.m h = A h)
    (hε : 0 < ε) :
    ∃ u : State N, 0 < ‖u‖ ∧ ‖u‖ < ε ∧ Rotating A h (q.U u) := by
  obtain ⟨ι,fin,⟨p⟩⟩ := frame_exists (fderiv ℝ (F q.m) h - A)
  obtain ⟨m,v,hv,hf⟩ := g.fit p ha hh hε
  obtain ⟨u,hu,he,heq⟩ := hf.orbit
  have hl := restore_clock g.hT (show Skew A from ha.1) m (scaled_trial p g.hT h m hv)
  have hr : Rotating A h (q.U u) := by
    apply g.profile_result hu ha.1
    apply hl.congr
    intro t
    rw [heq, trial, map_smul]
  refine ⟨u,norm_pos_iff.mpr ?_,he,hr⟩
  intro hz
  have h0 : Tendsto (fun t => Real.sqrt t * ‖q.U u t‖) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp [hz,U,flow_zero_data q.length ht]
  exact hn (norm_eq_zero.mp (tendsto_nhds_unique hr.2 h0))

end Kdv.Proof.NormalForm.Regime
