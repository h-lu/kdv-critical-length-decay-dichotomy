module

public import KdvSolution.Proof.CubicEndpoint

/-!
# One-period mean-value identity for the stationary coefficient
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm


open SturmTheory
variable {N n : ℕ} (q : NormalForm N) {r s t : ℝ}

/-- The degree-three balance with a radial secant evaluated at s. -/
def gap (n : ℕ) (z : Z N) (r s : ℝ) (y : Z N) :=
  fderiv ℝ (q.pull n) (r • y) (q.m.K₃ y) -
    fderiv ℝ (ell q.length n) (Kdv.W q.m (r • y)) (q.scaledDefect r y) -
    (q.m.τ₂ y + r * q.m.τ₃ y) / 6 * fderiv ℝ (q.pull n) (s • y) y +
    c z / 6 * q.m.τ₂ y

theorem gap_eq (z y : Z N)
    (h : q.pull n (r • y) = r * fderiv ℝ (q.pull n) (s • y) y) :
    (1+3/2*c (r • y)) * fderiv ℝ (q.pull n) (r • y) (AM (r • y)) -
      r^3 * (c z / 6) * q.m.τ₂ y = -(r^3) * q.gap n z r s y := by
  have hh := q.pull_lax n (r • y)
  rw [q.defect_scale,traceW,q.t₂.scale,q.t₃.scale,smul_eq_mul,smul_eq_mul,
    q.k₃.scale,map_smul,map_smul,smul_eq_mul,smul_eq_mul,h] at hh
  rw [eq_sub_of_add_eq hh,gap]
  ring

theorem pull_mean (n : ℕ) (z : Z N) (r : ℝ) :
    ∃ t ∈ Ioo (0:ℝ) (period N),
    (1+3/2*c (r • z)) * fderiv ℝ (q.pull n) (R t (r • z)) (AM (R t (r • z))) -
      r^3 * (c z / 6) * G q.m z t =
      -(r^3) * (-(len N/12) * c z^3) := by
  let F := fun t => (1+3/2*c (r • z)) * q.pull n (R t (r • z)) -
    r^3 * (c z / 6) * (∫ s in (0:ℝ)..t, G q.m z s)
  let H := fun t =>
    (1+3/2*c (r • z)) * fderiv ℝ (q.pull n) (R t (r • z)) (AM (R t (r • z))) -
      r^3 * (c z / 6) * G q.m z t
  have hd (t : ℝ) : HasDerivAt F (H t) t := by
    have h := q.G_cont z
    have hi := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable (0:ℝ) t)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
    have hp := (q.pull_analytic n _).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (R_deriv q.crit (r • z) t)
    exact (hp.const_mul _).sub (hi.const_mul _)
  have ht := period_pos q.crit
  obtain ⟨t,hm,hh⟩ := exists_hasDerivAt_eq_slope F H ht
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
    (fun t _ => hd t)
  refine ⟨t,hm,hh.trans ?_⟩
  have he := q.average z
  rw [as_intervalIntegral ht.le,div_eq_iff ht.ne'] at he
  have hr := rotate_period q.crit 0 (r • z)
  rw [zero_add] at hr
  unfold F
  rw [hr,he,intervalIntegral.integral_same,sub_zero]
  field_simp
  ring

theorem gap_point (he : len N = 2*π*n) (z : Z N) (hr : 0 < r) :
    ∃ t ∈ Icc (0:ℝ) (period N), ∃ s ∈ Ioo (0:ℝ) r,
      q.gap n z r s (R t z) = -(len N/12) * c z^3 := by
  obtain ⟨t,ht,hm⟩ := q.pull_mean n z r
  obtain ⟨s,hs,hf⟩ := q.pull_secant he hr (R t z)
  refine ⟨t,Ioo_subset_Icc_self ht,s,hs,?_⟩
  apply mul_left_cancel₀ (show -(r^3) ≠ 0 from neg_ne_zero.mpr (pow_ne_zero _ hr.ne'))
  rw [← q.gap_eq z _ hf,← R_smul q.crit,c_rotate q.crit]
  exact hm

end Kdv.Proof.NormalForm
