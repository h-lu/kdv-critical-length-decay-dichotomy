module

public import KdvSolution.Proof.ClosedRays

/-!
# Boundary maximum, nonattainment and compact cut-off for inputs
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

theorem endpoint_le (he : Extrema q.m lo hi) (hx : x ∈ sphereM N) : q.rayEnd x ≤ q.radius := by
  have hp := (q.rayEnd_pos he hx).le
  have hh := q.norm_K he ((q.K_ray he hx hp).mpr le_rfl)
  rwa [ray_norm hx hp] at hh

theorem strict_radius (he : Extrema q.m lo hi) (a : Z N) : ‖q.Φ 1 a‖ < q.radius := by
  obtain ⟨x,hx,r,hr,hh⟩ := q.output_ray he (mem_range_self a)
  rw [hh,ray_norm hx hr.1]
  exact hr.2.trans_le (q.endpoint_le he hx)

theorem max_direction (he : Extrema q.m lo hi) :
    ∃ x ∈ sphereM N, q.rayEnd x = q.radius := by
  obtain ⟨x,hx,hm⟩ := (isCompact_sphere (0:Z N) 1).exists_isMaxOn (sphere_exists q.crit)
    (q.rayEnd_cont he)
  refine ⟨x,hx,le_antisymm (q.endpoint_le he hx) ((q.unit_sup he).2 ?_)⟩
  rintro _ ⟨a,rfl⟩
  obtain ⟨y,hy,r,hr,hh⟩ := q.output_ray he (mem_range_self a)
  change ‖q.Φ 1 a‖ ≤ _
  rw [hh,ray_norm hy hr.1]
  exact hr.2.le.trans (hm hy)

theorem max_frontier (he : Extrema q.m lo hi) :
    IsGreatest (norm '' frontier (K q.Φ)) q.radius := by
  obtain ⟨x,hx,heq⟩ := q.max_direction he
  refine ⟨⟨_,q.ray_frontier he hx,(ray_norm hx (q.rayEnd_pos he hx).le).trans heq⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact q.norm_K he ((q.K_compact he).isClosed.frontier_subset hy)

theorem J_max (he : Extrema q.m lo hi) :
    IsGreatest (J q.m q.Ψ '' sphereM N) (q.radius^2) := by
  obtain ⟨x,hx,heq⟩ := q.max_direction he
  refine ⟨⟨x,hx,by rw [← q.rayEnd_sq he hx,heq]⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  rw [← q.rayEnd_sq he hy]
  exact pow_le_pow_left₀ (q.rayEnd_pos he hy).le (q.endpoint_le he hy) _

theorem input_cutoff (he : Extrema q.m lo hi) {τ : ℝ} (ht : τ ∈ Ioo (0:ℝ) 1) :
    let inputs := Metric.closedBall (0:Z N) (Real.sqrt ((1-τ)/(lo*τ)))
    (fun x => Real.sqrt (1-τ) • x) '' K q.Φ ⊆ q.Φ 1 '' inputs ∧
      q.Φ 1 '' inputs ⊆ K q.Φ := by
  let inputs := Metric.closedBall (0:Z N) (Real.sqrt ((1-τ)/(lo*τ)))
  let f := fun x : Z N => Real.sqrt (1-τ) • x
  have hc : IsCompact (q.Φ 1 '' inputs) :=
    (isCompact_closedBall _ _).image (q.Φ_cont zero_le_one)
  have hf : Continuous f := by unfold f; fun_prop
  have hp := sub_pos.mpr ht.2
  have hm : K q.Φ ⊆ f ⁻¹' (q.Φ 1 '' inputs) := by
    refine closure_minimal ?_ (hc.isClosed.preimage hf)
    rintro _ ⟨a,rfl⟩
    refine ⟨Real.sqrt (1-τ) • q.Φ τ a,?_,?_⟩
    · rw [show inputs = Metric.closedBall (0:Z N) (Real.sqrt ((1-τ)/(lo*τ))) from rfl,
        Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sqrt_div hp.le,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (q.Φ_upper he ht.1 a) (Real.sqrt_nonneg _)
    · rw [q.Φ_scale zero_le_one,Real.sq_sqrt hp.le,mul_one,
        ← q.Φ_add hp.le ht.1.le,sub_add_cancel]
  exact ⟨image_subset_iff.mpr hm,(image_subset_range _ _).trans subset_closure⟩

theorem image_law (he : Extrema q.m lo hi) : ImageLaw q.m q.Φ q.Ψ q.radius lo :=
  ⟨q.K_compact he,q.K_interior he,q.K_eq he,fun _ hx _ hr => q.ray_iff he hx hr,
    q.strict_radius he,q.max_frontier he,q.J_max he,fun _ ht => q.input_cutoff he ht⟩

end Kdv.Proof.NormalForm
