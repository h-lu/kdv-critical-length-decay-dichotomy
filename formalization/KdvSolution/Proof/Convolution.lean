module

public import KdvSolution.Proof.Generation
public import KdvSolution.Proof.PrimitiveOn

/-!
# Strong continuity of the retarded convolution for L¹ forcing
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


theorem S_joint : Continuous (fun p : ℝ × E => H.S p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h1 := continuous_snd.tendsto p
  have h2 := ((H.S_cont p.2).comp continuous_fst).tendsto p
  have h3 := (tendsto_iff_dist_tendsto_zero.mp h1).add (tendsto_iff_dist_tendsto_zero.mp h2)
  rw [zero_add] at h3
  refine squeeze_zero (fun _ => dist_nonneg) ?_ h3
  intro q
  apply (dist_triangle _ (H.S q.1 p.2) _).trans
  apply add_le_add_left
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact H.S_contract _ _

theorem S_int {α : Type} [MeasurableSpace α] {μ : Measure α} {τ : α → ℝ} {u : α → E}
    (ht : AEStronglyMeasurable τ μ) (hu : Integrable u μ) :
    Integrable (fun s => H.S (τ s) (u s)) μ := by
  apply hu.norm.mono' (H.S_joint.comp_aestronglyMeasurable (ht.prodMk hu.aestronglyMeasurable))
  exact .of_forall fun s => H.S_contract _ _

def conv (f : ℝ → E) (t : ℝ) : E := ∫ s, H.S (t-s) (f s) ∂interval t

theorem conv_int (hf : Integrable f (interval T)) (ht : t ≤ T) :
    Integrable (fun s => H.S (t-s) (f s)) (interval t) :=
  H.S_int (continuous_const.sub continuous_id).aestronglyMeasurable
    (hf.mono_measure (small_interval ht))

theorem conv_cont (hf : Integrable f (interval T)) :
    ContinuousOn (H.conv f) (Icc 0 T) := by
  let K (t s : ℝ) := (Iio t).indicator (fun r => H.S (t-r) (f r)) s
  have hi (t : ℝ) : Integrable (K t) (interval T) :=
    (H.S_int (continuous_const.sub continuous_id).aestronglyMeasurable hf).indicator
      measurableSet_Iio
  have hK : Continuous (fun t => ∫ s, K t s ∂interval T) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply tendsto_integral_filter_of_dominated_convergence (fun s => ‖f s‖)
    · exact .of_forall fun r => (hi r).aestronglyMeasurable
    · refine .of_forall fun r => .of_forall fun s => ?_
      by_cases hsr : s ∈ Iio r
      · simpa only [K,indicator_of_mem hsr] using H.S_contract (r-s) (f s)
      · simp [K,indicator_of_notMem hsr]
    · exact hf.norm
    · have he : ∀ᵐ s ∂interval T, s ≠ t := ae_restrict_of_ae (by simp [ae_iff])
      filter_upwards [he] with s hs
      rcases lt_or_gt_of_ne hs with hs|hs
      · have hc := ((H.S_cont (f s)).comp (continuous_id.sub (continuous_const (y:=s)))).tendsto t
        rw [show K t s = H.S (t-s) (f s) from indicator_of_mem (show s ∈ Iio t from hs) _]
        apply hc.congr'
        filter_upwards [lt_mem_nhds hs] with r hr
        exact (indicator_of_mem (show s ∈ Iio r from hr) (fun u => H.S (r-u) (f u))).symm
      · rw [show K t s = 0 from indicator_of_notMem (show s ∉ Iio t from not_lt.mpr hs.le) _]
        apply tendsto_const_nhds.congr'
        filter_upwards [gt_mem_nhds hs] with r hr
        exact (indicator_of_notMem (show s ∉ Iio r from not_lt.mpr hr.le) _).symm
  apply hK.continuousOn.congr
  intro t ht
  change H.conv f t = ∫ s, (Iio t).indicator (fun r => H.S (t-r) (f r)) s ∂interval T
  rw [integral_indicator measurableSet_Iio,interval,Measure.restrict_restrict measurableSet_Iio]
  have he : Iio t ∩ Ioo 0 T = Ioo 0 t := by ext; simp; grind
  rw [he]
  rfl

def mild (x : E) (f : ℝ → E) (t : ℝ) : E := H.S t x + H.conv f t

theorem mild_cont (x : E) (hf : Integrable f (interval T)) :
    ContinuousOn (H.mild x f) (Icc 0 T) :=
  (H.S_cont x).continuousOn.add (H.conv_cont hf)

theorem mild_zero (x : E) (f : ℝ → E) : H.mild x f 0 = x := by
  rw [mild,H.S_zero,conv,integral_0,add_zero]

theorem mild_bound (x : E) (hf : Integrable f (interval T)) (ht : t ≤ T) :
    ‖H.mild x f t‖ ≤ ‖x‖ + ∫ s, ‖f s‖ ∂interval T := by
  refine (norm_add_le _ _).trans (add_le_add (H.S_contract _ _) ?_)
  refine (norm_integral_le_integral_norm _).trans ?_
  exact (integral_mono (H.conv_int hf ht).norm (hf.norm.mono_measure (small_interval ht))
    (fun s => H.S_contract _ _)).trans
      (integral_mono_measure (small_interval ht) (.of_forall fun s => norm_nonneg (f s)) hf.norm)

end Kdv.Proof.MD
