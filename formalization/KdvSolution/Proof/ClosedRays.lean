module

public import KdvSolution.Proof.RadialGauge

/-!
# Closure, interior and endpoint description of the time-one image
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

theorem in_K (he : Extrema q.m lo hi) (y : Z N) :
    y ∈ K q.Φ ↔ q.gauge y ≤ 1 := by
  constructor
  · have hc : K q.Φ ⊆ {z | q.gauge z ≤ 1} :=
      closure_minimal (fun z hz => ((q.image_lt he z).mp hz).le)
        (isClosed_le (q.gauge_cont he) continuous_const)
    exact fun h => hc h
  intro h
  have ht : Tendsto (fun r : ℝ => r • y) (𝓝[<] 1) (𝓝 y) := by
    have hh : Continuous (fun r : ℝ => r • y) := by fun_prop
    have he := (hh.tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Iio 1))
    simpa only [one_smul] using he
  apply mem_closure_of_tendsto ht
  filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds zero_lt_one)] with r hr hr'
  apply (q.image_lt he _).mpr
  rw [q.gauge_scale _ (le_of_lt hr')]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (le_of_lt hr') h) hr

theorem K_ray (he : Extrema q.m lo hi) (hx : x ∈ sphereM N) {r : ℝ} (hr : 0 ≤ r) :
    r • x ∈ K q.Φ ↔ r ≤ q.rayEnd x := by
  rw [q.in_K he,q.gauge_ray hx hr,div_le_iff₀ (q.rayEnd_pos he hx),one_mul]

theorem K_eq (he : Extrema q.m lo hi) :
    K q.Φ = {y | ∃ x ∈ sphereM N, ∃ r ∈ Icc (0:ℝ) (q.rayEnd x), y = r • x} := by
  ext y
  constructor
  · intro hy
    by_cases h : y = 0
    · obtain ⟨x,hx⟩ := sphere_exists q.crit
      exact ⟨x,hx,0,⟨le_rfl,(q.rayEnd_pos he hx).le⟩,by rw [h,zero_smul]⟩
    exact ⟨_,unitDir_mem h,_,⟨norm_nonneg y,(q.K_ray he (unitDir_mem h) (norm_nonneg y)).mp
      (by rwa [unitDir_mul])⟩,(unitDir_mul _).symm⟩
  rintro ⟨x,hx,r,hr,rfl⟩
  exact (q.K_ray he hx hr.1).mpr hr.2

theorem K_interior (he : Extrema q.m lo hi) : range (q.Φ 1) = interior (K q.Φ) := by
  apply Subset.antisymm (interior_maximal subset_closure (q.image_open he))
  intro y hy
  have ht : Tendsto (fun r : ℝ => r • y) (𝓝[>] 1) (𝓝 y) := by
    have hh : Continuous (fun r : ℝ => r • y) := by fun_prop
    have he := (hh.tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Ioi 1))
    simpa only [one_smul] using he
  obtain ⟨r,hr,hm⟩ :=
    (eventually_mem_nhdsWithin.and (ht.eventually (mem_interior_iff_mem_nhds.mp hy))).exists
  have hp : 1 < r := hr
  have hh := (q.in_K he _).mp hm
  rw [q.gauge_scale _ (zero_le_one.trans hp.le)] at hh
  apply (q.image_lt he _).mpr
  by_contra! hn
  exact (not_lt_of_ge hh) (lt_of_lt_of_le hp (le_mul_of_one_le_right (by linarith) hn))

theorem ray_frontier (he : Extrema q.m lo hi) (hx : x ∈ sphereM N) :
    q.rayEnd x • x ∈ frontier (K q.Φ) := by
  have hp := (q.rayEnd_pos he hx).le
  rw [frontier,← q.K_interior he,Set.mem_sdiff,q.ray_iff he hx hp]
  exact ⟨subset_closure ((q.K_ray he hx hp).mpr le_rfl),lt_irrefl _⟩

theorem norm_K (he : Extrema q.m lo hi) (hy : y ∈ K q.Φ) : ‖y‖ ≤ q.radius := by
  have hc : K q.Φ ⊆ {z | ‖z‖ ≤ q.radius} := by
    apply closure_minimal _ (isClosed_le continuous_norm continuous_const)
    rintro _ ⟨a,rfl⟩
    exact (q.unit_sup he).1 (mem_range_self a)
  exact hc hy

theorem K_compact (he : Extrema q.m lo hi) : IsCompact (K q.Φ) := by
  apply (isCompact_closedBall (0:Z N) q.radius).closure_of_subset
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  exact q.norm_K he (subset_closure hz)

end Kdv.Proof.NormalForm
