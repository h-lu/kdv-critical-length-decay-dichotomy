module

public import KdvSolution.Proof.FiniteIsometry

/-!
# Compactness and strict contraction on the stable subspace
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.MD

variable {𝕜 : Type} {E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
  {A : E → E → Prop} (H : MD 𝕜 A)
  {T t : ℝ} {f : ℝ → E}


variable {W : Submodule 𝕜 E}

theorem norm_antitone (x : E) {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖H.S t x‖ ≤ ‖H.S s x‖ := by
  simpa only [← H.S_add (sub_nonneg.mpr hst) hs,sub_add_cancel] using
    H.S_contract (t-s) (H.S s x)

theorem strict_on (hc : CompactOne (H.S 1)) (hW : IsClosed (W : Set E))
    (hi : H.Invariant W) (hK : ∀ x ∈ H.isometricPart W, x = 0) :
    ∃ t > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ x ∈ W, ‖H.S t x‖ ≤ r * ‖x‖ := by
  by_contra! hf
  let r (n : ℕ) := 1 - dt n / 2
  have hr (n : ℕ) : r n ∈ Ioo (0 : ℝ) 1 := by
    have hb : dt n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    exact ⟨by unfold r; linarith,by unfold r; linarith [dt_pos n]⟩
  have hr' : Tendsto r atTop (𝓝 1) := by
    simpa only [zero_div,sub_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub (dt_limit.div_const 2)
  have hex (n : ℕ) : ∃ x ∈ W, ‖x‖ = 1 ∧ r n < ‖H.S (n+1) x‖ := by
    obtain ⟨u,hu,hu'⟩ := hf (n+1) (by positivity) (r n) (hr n)
    have hun : u ≠ 0 := by
      rintro rfl
      simp at hu'
    have hup := norm_pos_iff.mpr hun
    refine ⟨‖u‖⁻¹ • u,(W.restrictScalars ℝ).smul_mem _ hu,?_,?_⟩
    · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hup.ne']
    rw [RCLike.real_smul_eq_coe_smul (K:=𝕜),map_smul,norm_smul,
      RCLike.norm_ofReal,abs_of_nonneg (by positivity),mul_comm,← div_eq_mul_inv]
    exact (lt_div_iff₀ hup).mpr hu'
  choose x hx hnx hfx using hex
  obtain ⟨a,m,hm,ha⟩ := hc x (fun n => (hnx n).le)
  have haW : a ∈ W := hW.mem_of_tendsto ha
    (.of_forall fun n => hi 1 zero_le_one _ (hx (m n)))
  have hal : ‖a‖ ≤ 1 := le_of_tendsto ha.norm
    (.of_forall fun n => (H.S_contract 1 _).trans_eq (hnx (m n)))
  have hl (t : ℝ) (ht : 0 ≤ t) : 1 ≤ ‖H.S t a‖ := by
    apply le_of_tendsto_of_tendsto (hr'.comp hm.tendsto_atTop)
      (((H.S t).continuous.tendsto a).comp ha).norm
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop).eventually
      (eventually_ge_atTop t)] with n hn
    change t ≤ (m n : ℝ) at hn
    change r (m n) ≤ ‖H.S t (H.S 1 (x (m n)))‖
    rw [← H.S_add ht zero_le_one]
    exact (hfx _).le.trans (H.norm_antitone _ (by positivity) (by gcongr))
  have he := hK a ⟨haW,fun t ht => (H.S_contract t a).antisymm (hal.trans (hl t ht))⟩
  have hh := hl 0 le_rfl
  norm_num [he] at hh

end Kdv.Proof.MD
