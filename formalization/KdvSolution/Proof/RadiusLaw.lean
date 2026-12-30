module

public import KdvSolution.Proof.AngularIntegral

/-!
# Continuity and exact image of the angular clock
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm

variable {N : ℕ} (q : NormalForm N)

variable {t s T lo hi : ℝ} {z a : Z N}
variable {x y : Z N}

theorem weight_cont_sphere (he : Extrema q.m lo hi) (v : ℝ) :
    ContinuousOn (fun x => radialWeight q.m q.Ψ x v) (sphereM N) := by
  have hc : ContinuousOn (fun x => ∫ s in Icc v 0, D q.m (q.Ψ s x)) (sphereM N) := by
    refine continuousOn_of_dominated (F:=fun x s => D q.m (q.Ψ s x)) (bound:=fun _ => hi)
      (fun x _ => (q.d_along x).aestronglyMeasurable) ?_ (integrable_const _)
      (Eventually.of_forall fun t => q.D_hom.cont.comp_continuousOn (q.Ψ_cont_sphere t))
    intro x hx
    filter_upwards with t
    rw [Real.norm_of_nonneg (q.D_nonneg _)]
    exact (q.d_sphere he ((q.angular x hx).2 t).1).2
  exact hc.neg.rexp

theorem J_continuous (he : Extrema q.m lo hi) :
    ContinuousOn (J q.m q.Ψ) (sphereM N) := by
  refine continuousOn_of_dominated (F:=radialWeight q.m q.Ψ)
    (fun x hx => ((q.growth_int he hx).congr (q.growth_ae x)).aestronglyMeasurable)
    ?_ (integrableOn_exp_mul_Iic he.1 0) (Eventually.of_forall (q.weight_cont_sphere he))
  intro x hx
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  rw [← q.growth_weight x ht,Real.norm_of_nonneg (q.growth_pos _ _).le]
  exact (q.growth_compare he hx ht).2

theorem radius_law (he : Extrema q.m lo hi) : RadiusLaw q.m q.Ψ lo hi :=
  ⟨q.J_continuous he,fun x hx => ⟨(q.growth_int he hx).congr (q.growth_ae x),
    q.J_bounds he hx,fun _ ha => q.J_cutoff he hx ha,fun t => ⟨q.J_rotate x t,q.J_deriv he hx t⟩⟩⟩

theorem clock_forward (he : Extrema q.m lo hi) (hx : x ∈ sphereM N) {r : ℝ} (hr : 0 ≤ r) :
    ∃ t ≥ 0, q.clock x t = r := by
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc hr (q.clock_cont x).continuousOn
    (show r ∈ Icc (q.clock x 0) (q.clock x r) from
      ⟨by rwa [q.clock_zero],q.clock_ge he hx hr⟩)
  exact ⟨t,ht.1,heq⟩

theorem clock_backward (he : Extrema q.m lo hi) (hx : x ∈ sphereM N) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r < J q.m q.Ψ x) : ∃ t ≤ 0, q.clock x t = -r := by
  have ht : Tendsto (fun A => Real.exp (-lo*A)/lo) atTop (𝓝 0) := by
    have hu : Tendsto (fun A : ℝ => -lo*A) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos he.1)
    simpa only [Function.comp_def,zero_div] using (Real.tendsto_exp_atBot.comp hu).div_const lo
  obtain ⟨A,ha,hb⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (ht.eventually (gt_mem_nhds (sub_pos.mpr hr')))).exists
  have hm := q.J_remainder he hx ha
  change Real.exp (-lo*A)/lo < J q.m q.Ψ x - r at hb
  obtain ⟨t,hh,heq⟩ := intermediate_value_Icc (neg_nonpos.mpr ha) (q.clock_cont x).continuousOn
    (show -r ∈ Icc (q.clock x (-A)) (q.clock x 0) from
      ⟨by linarith,by rw [q.clock_zero]; exact neg_nonpos.mpr hr⟩)
  exact ⟨t,hh.2,heq⟩

end Kdv.Proof.NormalForm
