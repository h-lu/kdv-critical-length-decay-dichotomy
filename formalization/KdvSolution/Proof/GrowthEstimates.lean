module

public import KdvSolution.Proof.AngularClock

/-!
# Exponential comparison and integrability on the backward half-line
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

theorem d_sphere (he : Extrema q.m lo hi) (hx : x ∈ sphereM N) :
    D q.m x ∈ Icc lo hi :=
  ⟨he.2.2.1.2 ⟨x,hx,rfl⟩,he.2.2.2.2 ⟨x,hx,rfl⟩⟩

theorem exponent_lower (he : Extrema q.m lo hi) (hx : x ∈ sphereM N) :
    Monotone (fun t => q.exponent x t - lo*t) := by
  have hd (t : ℝ) : HasDerivAt (fun s => q.exponent x s - lo*s)
      (D q.m (q.Ψ t x) - lo) t := by
    simpa only [mul_one] using (q.exponent_deriv x t).fun_sub ((hasDerivAt_id' t).const_mul lo)
  intro s t h
  exact deriv_increasing convex_univ (fun u _ => (hd u).hasDerivWithinAt)
    (fun u _ => sub_nonneg.mpr (q.d_sphere he ((q.angular x hx).2 u).1).1)
    (mem_univ s) (mem_univ t) h

theorem exponent_upper (he : Extrema q.m lo hi) (hx : x ∈ sphereM N) :
    Antitone (fun t => q.exponent x t - hi*t) := by
  have hd (t : ℝ) : HasDerivAt (fun s => q.exponent x s - hi*s)
      (D q.m (q.Ψ t x) - hi) t := by
    simpa only [mul_one] using (q.exponent_deriv x t).fun_sub ((hasDerivAt_id' t).const_mul hi)
  intro s t h
  exact deriv_decreasing convex_univ (fun u _ => (hd u).hasDerivWithinAt)
    (fun u _ => sub_nonpos.mpr (q.d_sphere he ((q.angular x hx).2 u).1).2)
    (mem_univ s) (mem_univ t) h

theorem growth_compare (he : Extrema q.m lo hi) (hx : x ∈ sphereM N) (ht : t ≤ 0) :
    q.growth x t ∈ Icc (Real.exp (hi*t)) (Real.exp (lo*t)) := by
  have hl := q.exponent_lower he hx ht
  have hh := q.exponent_upper he hx ht
  simp only [q.exponent_zero,mul_zero,sub_zero] at hl hh
  exact ⟨Real.exp_le_exp.mpr (sub_nonneg.mp hh),Real.exp_le_exp.mpr (sub_nonpos.mp hl)⟩

theorem clock_ge (he : Extrema q.m lo hi) (hx : x ∈ sphereM N) (ht : 0 ≤ t) :
    t ≤ q.clock x t := by
  have hd (u : ℝ) : HasDerivAt (fun s => q.clock x s - s) (q.growth x u - 1) u :=
    (q.clock_deriv _ _).fun_sub (hasDerivAt_id' _)
  have hm (u : ℝ) (hu : 0 ≤ u) : 0 ≤ q.growth x u - 1 := by
    have hl := q.exponent_lower he hx hu
    simp only [q.exponent_zero,mul_zero,sub_zero] at hl
    exact sub_nonneg.mpr (Real.one_le_exp (by linarith [mul_nonneg he.1.le hu]))
  have hh := deriv_increasing (convex_Ici 0) (fun u _ => (hd u).hasDerivWithinAt) hm
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simpa only [q.clock_zero,sub_zero,sub_nonneg] using hh

theorem growth_int (he : Extrema q.m lo hi) (hx : x ∈ sphereM N) :
    IntegrableOn (q.growth x) (Iic 0) := by
  refine (integrableOn_exp_mul_Iic he.1 0).mono' (q.growth_cont x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  rw [Real.norm_of_nonneg (q.growth_pos _ _).le]
  exact (q.growth_compare he hx ht).2

theorem growth_ae (x : Z N) : q.growth x =ᵐ[volume.restrict (Iic 0)] radialWeight q.m q.Ψ x :=
  (ae_restrict_mem measurableSet_Iic).mono fun _ ht => q.growth_weight x ht

theorem J_eq (x : Z N) : J q.m q.Ψ x = ∫ t in Iic (0:ℝ), q.growth x t :=
  integral_congr_ae (q.growth_ae x).symm

theorem J_bounds (he : Extrema q.m lo hi) (hx : x ∈ sphereM N) :
    J q.m q.Ψ x ∈ Icc hi⁻¹ lo⁻¹ := by
  have hh := he.1.trans_le he.2.1
  have hl := integral_mono_ae (integrableOn_exp_mul_Iic hh 0) (q.growth_int he hx)
    ((ae_restrict_mem measurableSet_Iic).mono fun t ht => (q.growth_compare he hx ht).1)
  have hu := integral_mono_ae (q.growth_int he hx) (integrableOn_exp_mul_Iic he.1 0)
    ((ae_restrict_mem measurableSet_Iic).mono fun t ht => (q.growth_compare he hx ht).2)
  rw [q.J_eq]
  simpa only [mem_Icc,integral_exp_mul_Iic he.1,integral_exp_mul_Iic hh,mul_zero,
    Real.exp_zero,one_div] using And.intro hl hu

end Kdv.Proof.NormalForm
