module

public import KdvSolution.Proof.LinearPath

/-!
# The real data-to-window operator
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


abbrev Force (L T : ℝ) := Lp (H L ℝ) 1 (interval T)
abbrev Data (L T : ℝ) := H L ℝ × Force L T

variable {L T B : ℝ} (hL : 0 < L) (hT : 0 < T)

def evolved (p : Data L T) := (maximal hL ℝ).mild p.1 p.2

theorem evolved_cont (p : Data L T) : ContinuousOn (evolved hL p) (Icc 0 T) :=
  (maximal hL ℝ).mild_cont p.1 (L1.integrable_coeFn p.2)

theorem data_norm (p : Data L T) : MD.cost p.1 p.2 T ≤ 2 * ‖p‖ := by
  rw [MD.cost,← L1.norm_eq_integral_norm,two_mul]
  exact add_le_add (norm_fst_le p) (norm_snd_le p)

theorem evolved_bound (p : Data L T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖evolved hL p t‖ ≤ 2 * ‖p‖ :=
  ((maximal hL ℝ).mild_bound p.1 (L1.integrable_coeFn p.2) ht.2).trans (data_norm p)

include hT in
theorem choose_output (p : Data L T) :
    ∃ z : Lp (H L ℝ) 2 (interval T) × Lp ℝ 2 (interval T),
      LinearOn hL T p.1 (evolved hL p) z.1 p.2 z.2 ∧
      ‖z.1‖ ≤ √(4*L+T) * (2*‖p‖) ∧ ‖z.2‖ ≤ √3 * (2*‖p‖) := by
  have hi := L1.integrable_coeFn p.2
  obtain ⟨v,g,hv,hg,_,h1,h2⟩ := lin_exists hL (show T ∈ Ioc 0 T from ⟨hT,le_rfl⟩) p.1 hi
  exact ⟨(v,g),⟨mild_duhamel hL _ hi,hv,hg⟩,
    h1.trans (mul_le_mul_of_nonneg_left (data_norm p) (Real.sqrt_nonneg _)),
    h2.trans (mul_le_mul_of_nonneg_left (data_norm p) (Real.sqrt_nonneg _))⟩

def outputs (p : Data L T) : Window L T :=
  (⟨_,(evolved_cont hL p).domRestrict⟩,(choose_output hL hT p).choose)

theorem output_spec (p : Data L T) :
    LinearOn hL T p.1 (evolved hL p) (outputs hL hT p).2.1 p.2 (outputs hL hT p).2.2 :=
  (choose_output hL hT p).choose_spec.1

def packLinear : Data L T →ₗ[ℝ] Window L T where
  toFun := outputs hL hT
  map_add' := by
    intro p q
    have h := (output_spec hL hT (p+q)).unique hT
      ((output_spec hL hT p).add (output_spec hL hT q)) (Lp.coeFn_add p.2 q.2)
    refine Prod.ext (ContinuousMap.ext fun t => h.1 t.2) (Prod.ext (Lp.ext ?_) (Lp.ext ?_))
    · exact h.2.1.trans (Lp.coeFn_add _ _).symm
    · exact h.2.2.trans (Lp.coeFn_add _ _).symm
  map_smul' := by
    intro c p
    have h := (output_spec hL hT (c•p)).unique hT ((output_spec hL hT p).smul c)
      (Lp.coeFn_smul c p.2)
    refine Prod.ext (ContinuousMap.ext fun t => h.1 t.2) (Prod.ext (Lp.ext ?_) (Lp.ext ?_))
    · exact h.2.1.trans (Lp.coeFn_smul c _).symm
    · exact h.2.2.trans (Lp.coeFn_smul c _).symm

def run : Data L T →L[ℝ] Window L T := by
  refine (packLinear hL hT).mkContinuous (2 * (1 + √(4*L+T) + √3)) fun p => ?_
  have h := (choose_output hL hT p).choose_spec.2
  have h1 : ‖(outputs hL hT p).1‖ ≤ 2 * ‖p‖ :=
    (ContinuousMap.norm_le _ (by positivity)).mpr fun t => evolved_bound hL p t t.2
  have h2 : ‖(outputs hL hT p).2.1‖ ≤ √(4*L+T) * (2*‖p‖) := h.1
  have h3 : ‖(outputs hL hT p).2.2‖ ≤ √3 * (2*‖p‖) := h.2
  change ‖outputs hL hT p‖ ≤ _
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  have ha : 0 ≤ √(4*L+T) * ‖p‖ := by positivity
  have hb : 0 ≤ √3 * ‖p‖ := by positivity
  exact ⟨by linarith,by linarith [norm_nonneg p],by linarith [norm_nonneg p]⟩

theorem run_state (p : Data L T) (t : Icc 0 T) : (run hL hT p).1 t = evolved hL p t := rfl

theorem run_spec (p : Data L T) :
    LinearOn hL T p.1 (evolved hL p) (run hL hT p).2.1 p.2 (run hL hT p).2.2 :=
  output_spec hL hT p

theorem run_dx (p : Data L T) (ht : T ≤ B) :
    ‖(run hL hT p).2.1‖ ≤ (2*√(4*L+B)) * ‖p‖ := by
  have hs := Real.sqrt_le_sqrt (add_le_add_right ht (4*L))
  apply (choose_output hL hT p).choose_spec.2.1.trans
  linarith [mul_le_mul_of_nonneg_right hs (norm_nonneg p)]

end Kdv.Proof
