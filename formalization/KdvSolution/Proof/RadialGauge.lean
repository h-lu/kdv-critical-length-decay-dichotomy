module

public import KdvSolution.Proof.OpenRays

/-!
# Continuous normalized radius on the whole center space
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

variable {r : ℝ}

def gauge (y : Z N) := ‖y‖ / q.rayEnd (unitDir y)

theorem gauge_zero : q.gauge 0 = 0 := by simp [gauge]
theorem gauge_nn (y : Z N) : 0 ≤ q.gauge y :=
  div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

theorem gauge_ray (hx : x ∈ sphereM N) (hr : 0 ≤ r) :
    q.gauge (r • x) = r / q.rayEnd x := by
  rcases hr.eq_or_lt with h|h
  · rw [← h,zero_smul,q.gauge_zero,zero_div]
  rw [gauge,ray_norm hx hr,unitDir_ray hx h]

theorem gauge_scale (y : Z N) (hr : 0 ≤ r) : q.gauge (r • y) = r * q.gauge y := by
  by_cases h : y = 0
  · rw [h,smul_zero,q.gauge_zero,mul_zero]
  have he := q.gauge_ray (unitDir_mem h) (mul_nonneg hr (norm_nonneg y))
  rw [← smul_smul,unitDir_mul,mul_div_assoc] at he
  exact he

theorem gauge_upper (he : Extrema q.m lo hi) (y : Z N) : q.gauge y ≤ ‖y‖ / Real.sqrt hi⁻¹ := by
  by_cases h : y = 0
  · simp [h,q.gauge_zero]
  have hh := he.1.trans_le he.2.1
  exact div_le_div_of_nonneg_left (norm_nonneg y) (by positivity)
    (Real.sqrt_le_sqrt (q.J_bounds he (unitDir_mem h)).1)

theorem gauge_cont (he : Extrema q.m lo hi) : Continuous q.gauge := by
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hy : y = 0
  · subst y
    rw [ContinuousAt,q.gauge_zero]
    refine squeeze_zero q.gauge_nn (q.gauge_upper he) ?_
    simpa only [norm_zero,zero_div] using
      ((continuous_norm.div_const (Real.sqrt hi⁻¹)).tendsto (0 : Z N))
  have ht : Tendsto unitDir (𝓝 y) (𝓝[sphereM N] unitDir y) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨unitDir_cont hy,(eventually_ne_nhds hy).mono fun _ hn => unitDir_mem hn⟩
  have hu : ContinuousAt (fun u => q.rayEnd (unitDir u)) y :=
    ((q.rayEnd_cont he _ (unitDir_mem hy)).tendsto).comp ht
  exact continuousAt_id.norm.div hu (q.rayEnd_pos he (unitDir_mem hy)).ne'

theorem image_lt (he : Extrema q.m lo hi) (y : Z N) :
    y ∈ range (q.Φ 1) ↔ q.gauge y < 1 := by
  by_cases hy : y = 0
  · rw [hy,q.gauge_zero]
    exact iff_of_true ⟨0,q.Φ_origin zero_le_one⟩ zero_lt_one
  have h := q.ray_iff he (unitDir_mem hy) (norm_nonneg y)
  rw [unitDir_mul] at h
  rw [h,gauge,div_lt_iff₀ (q.rayEnd_pos he (unitDir_mem hy)),one_mul]

theorem image_open (he : Extrema q.m lo hi) : IsOpen (range (q.Φ 1)) := by
  rw [show range (q.Φ 1) = {x | q.gauge x < 1} from Set.ext (q.image_lt he)]
  exact isOpen_lt (q.gauge_cont he) continuous_const

end Kdv.Proof.NormalForm
