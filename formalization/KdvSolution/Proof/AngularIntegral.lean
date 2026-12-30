module

public import KdvSolution.Proof.GrowthEstimates

/-!
# Translation of the backward integral and differentiation of the radius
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

theorem growth_upto (he : Extrema q.m lo hi) (hx : x ∈ sphereM N) (t : ℝ) :
    IntegrableOn (q.growth x) (Iic t) := by
  refine ((q.growth_int he hx).union
    ((q.growth_cont x).continuousOn.integrableOn_compact (isCompact_Icc (a:=0) (b:=t)))).mono_set ?_
  intro s hs
  rcases le_total s 0 with h|h
  · exact Or.inl h
  exact Or.inr ⟨h,hs⟩

theorem J_clock (he : Extrema q.m lo hi) (hx : x ∈ sphereM N) (t : ℝ) :
    (∫ s in Iic t, q.growth x s) = J q.m q.Ψ x + q.clock x t := by
  rw [q.J_eq,clock]
  exact (sub_eq_iff_eq_add'.mp
    (intervalIntegral.integral_Iic_sub_Iic (q.growth_int he hx) (q.growth_upto he hx t)))

omit q in
theorem translate_Iic (f : ℝ → ℝ) (t : ℝ) :
    (∫ s in Iic (0:ℝ), f (s+t)) = ∫ s in Iic t, f s := by
  rw [← integral_indicator measurableSet_Iic,← integral_indicator measurableSet_Iic,
    ← integral_add_right_eq_self ((Iic t).indicator f) t]
  apply integral_congr_ae
  filter_upwards with s
  simp only [indicator,mem_Iic,add_le_iff_nonpos_left]

theorem J_along (he : Extrema q.m lo hi) (hx : x ∈ sphereM N) (t : ℝ) :
    J q.m q.Ψ (q.Ψ t x) = (J q.m q.Ψ x + q.clock x t) / q.growth x t := by
  rw [q.J_eq]
  simp_rw [q.growth_add]
  rw [integral_div,translate_Iic,q.J_clock he hx]

theorem J_deriv (he : Extrema q.m lo hi) (hx : x ∈ sphereM N) (t : ℝ) :
    HasDerivAt (fun s => J q.m q.Ψ (q.Ψ s x))
      (1 - D q.m (q.Ψ t x) * J q.m q.Ψ (q.Ψ t x)) t := by
  simp_rw [q.J_along he hx]
  have hp := q.growth_pos x t
  refine (((q.clock_deriv x t).const_add (J q.m q.Ψ x)).div
    (q.growth_deriv x t) hp.ne').congr_deriv ?_
  field_simp

theorem J_rotate (x : Z N) (t : ℝ) : J q.m q.Ψ (R t x) = J q.m q.Ψ x := by
  rw [q.J_eq,q.J_eq,q.growth_rotate]

theorem J_pos (he : Extrema q.m lo hi) (hx : x ∈ sphereM N) : 0 < J q.m q.Ψ x :=
  (inv_pos.mpr (he.1.trans_le he.2.1)).trans_le (q.J_bounds he hx).1

theorem J_clock_pos (he : Extrema q.m lo hi) (hx : x ∈ sphereM N) (t : ℝ) :
    0 < J q.m q.Ψ x + q.clock x t := by
  have hh := q.J_pos he ((q.angular x hx).2 t).1
  rwa [q.J_along he hx,lt_div_iff₀ (q.growth_pos _ _),zero_mul] at hh

theorem J_remainder (he : Extrema q.m lo hi) (hx : x ∈ sphereM N) {A : ℝ} (ha : 0 ≤ A) :
    J q.m q.Ψ x + q.clock x (-A) ≤ Real.exp (-lo*A)/lo := by
  have hh := integral_mono_ae (q.growth_upto he hx (-A)) (integrableOn_exp_mul_Iic he.1 (-A))
    ((ae_restrict_mem measurableSet_Iic).mono fun t ht =>
      (q.growth_compare he hx (le_trans ht (neg_nonpos.mpr ha))).2)
  rwa [q.J_clock he hx,integral_exp_mul_Iic he.1,mul_neg,← neg_mul] at hh

theorem J_cutoff (he : Extrema q.m lo hi) (hx : x ∈ sphereM N) {A : ℝ} (ha : 0 ≤ A) :
    |J q.m q.Ψ x - ∫ v in Icc (-A) 0, radialWeight q.m q.Ψ x v| ≤ Real.exp (-lo*A)/lo := by
  have hw : (∫ v in Icc (-A) 0, radialWeight q.m q.Ψ x v) = -q.clock x (-A) := by
    rw [clock,intervalIntegral.integral_symm,neg_neg,intervalIntegral.integral_of_le
      (neg_nonpos.mpr ha),integral_Icc_eq_integral_Ioc]
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun v hv =>
      (q.growth_weight _ hv.2).symm)
  rw [hw,sub_neg_eq_add,abs_of_pos (q.J_clock_pos he hx _)]
  exact q.J_remainder he hx ha

end Kdv.Proof.NormalForm
