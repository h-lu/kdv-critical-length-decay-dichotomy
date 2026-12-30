module

public import KdvSolution.Proof.PolarCurve

/-!
# Each ray cuts the time-one image at the strict angular radius
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {x y : Z N} {r : ℝ}

def unitDir (x : Z N) := ‖x‖⁻¹ • x

theorem unitDir_mem (hx : x ≠ 0) : unitDir x ∈ sphereM N := by
  rw [sphere_norm,unitDir,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem unitDir_mul (x : Z N) : ‖x‖ • unitDir x = x := by
  by_cases hx : x = 0
  · simp [hx]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _

theorem ray_norm (hx : x ∈ sphereM N) (hr : 0 ≤ r) : ‖r • x‖ = r := by
  rw [norm_smul,sphere_norm.mp hx,mul_one,Real.norm_of_nonneg hr]

theorem unitDir_ray (hx : x ∈ sphereM N) (hr : 0 < r) : unitDir (r • x) = x := by
  rw [unitDir,ray_norm hx hr.le,inv_smul_smul₀ hr.ne']

theorem unitDir_cont (hx : x ≠ 0) : ContinuousAt unitDir x :=
  (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id

namespace NormalForm

variable (q : NormalForm N) {lo hi : ℝ}

def rayEnd (x : Z N) := Real.sqrt (J q.m q.Ψ x)

theorem rayEnd_pos (he : Extrema q.m lo hi) (hx : x ∈ sphereM N) : 0 < q.rayEnd x :=
  Real.sqrt_pos.mpr (q.J_pos he hx)

theorem rayEnd_sq (he : Extrema q.m lo hi) (hx : x ∈ sphereM N) :
    (q.rayEnd x)^2 = J q.m q.Ψ x := Real.sq_sqrt (q.J_pos he hx).le

theorem rayEnd_cont (he : Extrema q.m lo hi) : ContinuousOn q.rayEnd (sphereM N) :=
  (q.J_continuous he).sqrt

theorem inner_ray (he : Extrema q.m lo hi) (hx : x ∈ sphereM N)
    (hr : 0 ≤ r) (hu : r < q.rayEnd x) : r • x ∈ range (q.Φ 1) := by
  rcases hr.eq_or_lt with hr|hr
  · rw [← hr,zero_smul]
    exact ⟨0,q.Φ_origin zero_le_one⟩
  obtain ⟨t,ht,h⟩ := q.clock_backward he hx (sq_nonneg _) ((Real.lt_sqrt hr.le).mp hu)
  have e : q.elapsed x r t 0 = 1 := by
    rw [elapsed,q.clock_zero,h,zero_sub,neg_neg,div_self (pow_ne_zero _ hr.ne')]
  exact ⟨q.polar x r t,by rw [← e,q.polar_value hx hr ht,q.polar_zero]⟩

theorem output_ray (he : Extrema q.m lo hi) (ha : y ∈ range (q.Φ 1)) :
    ∃ x ∈ sphereM N, ∃ r ∈ Ico (0:ℝ) (q.rayEnd x), y = r • x := by
  obtain ⟨a,rfl⟩ := ha
  by_cases hz : a = 0
  · obtain ⟨x,hx⟩ := sphere_exists q.crit
    exact ⟨x,hx,0,⟨le_rfl,q.rayEnd_pos he hx⟩,by rw [hz,q.Φ_origin zero_le_one,zero_smul]⟩
  have hp := norm_pos_iff.mpr hz
  let x := unitDir a
  have hx : x ∈ sphereM N := unitDir_mem hz
  obtain ⟨t,ht,h⟩ := q.clock_forward he hx (sq_nonneg ‖a‖)
  have e : q.elapsed x ‖a‖ 0 t = 1 := by
    rw [elapsed,q.clock_zero,h,sub_zero,div_self (pow_ne_zero _ hp.ne')]
  have hm : 0 < q.magnitude x ‖a‖ t :=
    div_pos hp (Real.sqrt_pos.mpr (q.growth_pos _ _))
  refine ⟨q.Ψ t x,((q.angular x hx).2 t).1,q.magnitude x ‖a‖ t,⟨hm.le,?_⟩,?_⟩
  · rw [rayEnd,Real.lt_sqrt hm.le,q.magnitude_sq,q.J_along he hx,h]
    exact div_lt_div_of_pos_right (lt_add_of_pos_left _ (q.J_pos he hx)) (q.growth_pos _ _)
  have hv := q.polar_value hx hp ht
  rw [q.polar_zero,e,show ‖a‖ • x = a from unitDir_mul _] at hv
  exact hv

theorem ray_iff (he : Extrema q.m lo hi) (hx : x ∈ sphereM N) (hr : 0 ≤ r) :
    r • x ∈ range (q.Φ 1) ↔ r < q.rayEnd x := by
  refine ⟨fun h => ?_,q.inner_ray he hx hr⟩
  rcases hr.eq_or_lt with h₀|h₀
  · exact h₀ ▸ q.rayEnd_pos he hx
  obtain ⟨y,hy,s,hs,he⟩ := q.output_ray he h
  have h₁ := congrArg norm he
  rw [ray_norm hx hr,ray_norm hy hs.1] at h₁
  subst s
  rw [smul_right_inj h₀.ne'] at he
  exact he.symm ▸ hs.2

end NormalForm

end Kdv.Proof
