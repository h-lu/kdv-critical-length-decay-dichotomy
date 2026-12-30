module

public import KdvSolution.Proof.Reconstruct

/-!
# Corrected local coordinates and a uniform inverse estimate
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm

variable {N : ℕ} (q : NormalForm N)

theorem open_pw {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ p : Z N, ‖p‖ ≤ δ → ∃ z : Z N, ‖z‖ ≤ r ∧ P N (Kdv.W q.m z) = p := by
  let F := fun z => P N (Kdv.W q.m z)
  have ha : AnalyticAt ℝ F 0 := ((P N).analyticAt _).comp (q.W_analytic 0)
  have hs := ha.hasStrictFDerivAt
  have hd : HasFDerivAt F (ContinuousLinearMap.id ℝ (Z N)) 0 := q.PW_deriv
  rw [hd.fderiv] at hs
  have he : Filter.map F (𝓝 0) = 𝓝 0 := by
    rw [hs.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr Function.surjective_id)]
    simp [F,q.W_zero]
  have hm := Filter.image_mem_map (m:=F) (Metric.closedBall_mem_nhds (0:Z N) hr)
  rw [he] at hm
  obtain ⟨δ,hδ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hm
  refine ⟨δ,hδ,fun p hp => ?_⟩
  obtain ⟨z,hz,he'⟩ := hb (show p ∈ Metric.closedBall 0 δ by rwa [Metric.mem_closedBall,dist_zero_right])
  exact ⟨z,by rwa [Metric.mem_closedBall,dist_zero_right] at hz,he'⟩

theorem local_coordinates :
    ∃ ε > 0, ∃ r > 0, Chart q.m ε r ∧
      (∀ z y : Z N, ‖z‖ ≤ r → ‖y‖ ≤ r → ∀ w v : Stable N,
        ‖z-y‖ + ‖w-v‖ ≤ 4 * ‖q.reassemble z w - q.reassemble y v‖) := by
  obtain ⟨r,hr,hR⟩ := q.metric_control
  obtain ⟨δ,hδ,hp⟩ := q.open_pw hr
  refine ⟨min δ (r/8),by positivity,r,hr,?_,hR⟩
  intro u hu
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hu
  obtain ⟨z,hz,he⟩ := hp (P N u) ((P_norm _).trans h₁)
  have hw : u - Kdv.W q.m z ∈ (M N)ᗮ := by
    apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mp
    change P N _ = _
    rw [map_sub,he,sub_self]
  let w : Stable N := ⟨_,hw⟩
  have heq : u = q.reassemble z w := (add_sub_cancel _ _).symm
  have hb := hR z 0 hz (by simpa using hr.le) w 0
  rw [sub_zero,sub_zero,← heq,show q.reassemble 0 0 = 0 by simp [reassemble,q.W_zero],
    sub_zero] at hb
  refine ⟨z,w,by linarith,heq,?_⟩
  intro y v hy he'
  have hh := hR y z (by linarith [norm_nonneg v]) hz v w
  change u = q.reassemble y v at he'
  rw [← he',← heq,sub_self,norm_zero,mul_zero] at hh
  exact ⟨sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_nonneg (v-w)])),
    sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_nonneg (y-z)]))⟩

theorem polynomial : PolynomialModel q.m := by
  obtain ⟨ε,hε,r,hr,hc,_⟩ := q.local_coordinates
  exact ⟨q.h₂,q.k₂,q.t₂,q.h₃,q.k₃,q.t₃,q.D_hom,fun t z =>
    ⟨q.k₂_rotate t z,q.k₃_rotate t z,q.D_rotate t z⟩,q.D_multiple,
    q.PW_deriv,ε,hε,r,hr,hc⟩

end Kdv.Proof.NormalForm
