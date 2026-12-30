module

public import KdvSolution.Proof.SpatialProduct

/-!
# Sobolev interpolation and the real cubic cancellation at zero boundary values
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {L : ℝ} {𝕜 : Type} [RCLike 𝕜] {u v : H L 𝕜}

theorem zero_bound (h : ZeroEnds u v) {s : ℝ} (hs : s ∈ Icc 0 L) :
    ‖∫ z, v z ∂interval s‖ ^ 2 ≤ 2 * ‖u‖ * ‖v‖ := by
  have hu := (Lp.memLp u).mono_measure (small_interval hs.2)
  have hv := (Lp.memLp v).mono_measure (small_interval hs.2)
  have h1 : ‖hu.toLp _‖ ≤ ‖u‖ := by simpa using restrict_bound (Lp.memLp u) hs.2
  have h2 : ‖hv.toLp _‖ ≤ ‖v‖ := by simpa using restrict_bound (Lp.memLp v) hs.2
  have he := norm_balance (primitive_integral (int2 v |>.mono_measure (small_interval hs.2))) hs.1
  rw [integral_0,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at he
  have hi : (∫ t, inner ℝ (∫ z, v z ∂interval t) (v t) ∂interval s) =
      inner ℝ (hu.toLp _) (hv.toLp _) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp,
      h.1.filter_mono (ae_mono (small_interval hs.2))] with t he1 he2 he3
    rw [he1,he2,he3,zero_add]
    rfl
  rw [← he,hi,mul_assoc]
  exact mul_le_mul_of_nonneg_left (((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
    (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _))) (by norm_num)

theorem zero_interpolate (h : ZeroEnds u v) {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ s ∂interval L, ‖u s‖ ≤ ε * ‖v‖ + ε⁻¹ * ‖u‖ := by
  filter_upwards [h.1,ae_closed L] with s hs ha
  have hs' : ‖u s‖ ^ 2 ≤ 2 * ‖u‖ * ‖v‖ := by
    rw [hs,zero_add]
    exact zero_bound h ha
  have ht : ε * ‖v‖ * (ε⁻¹ * ‖u‖) = ‖u‖ * ‖v‖ := by
    field_simp
  have hh : 0 ≤ ε * ‖v‖ + ε⁻¹ * ‖u‖ := by positivity
  nlinarith [sq_nonneg (ε * ‖v‖),sq_nonneg (ε⁻¹ * ‖u‖)]

theorem flux_interpolate (hL : 0 < L) {u v : H L ℝ} (h : ZeroEnds u v)
    {ε : ℝ} (he : 0 < ε) (w : H L ℝ) :
    ‖flux hL v w‖ ≤ (ε * ‖v‖ + ε⁻¹ * ‖u‖) * ‖w‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [flux_ae hL h w,zero_interpolate h he] with t ht hm
  rw [ht,norm_neg,norm_mul]
  exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)

theorem cubic_zero (hL : 0 < L) {u v f : H L ℝ} (h : ZeroEnds u v)
    (hf : ∀ᵐ s ∂interval L, f s = -(u s * v s)) : inner ℝ u f = 0 := by
  obtain ⟨r,hr,he,h0,h1⟩ := (zero_iff_edge hL.le).mp h
  let B := ContinuousLinearMap.mul ℝ ℝ
  have h2 := hr.bilin hr B
  have hi := h2.by_parts hr B hL.le
  have hh : Integrable (fun t => B (B (r t) (r t)) (v t)) (interval L) :=
    product_int B.flip hr.int h2.cont
  rw [← integral_add (product_int B h2.int hr.cont) hh] at hi
  have hi' : (∫ t, ((v t * r t + r t * v t) * r t + (r t * r t) * v t) ∂interval L) =
      (r L * r L) * r L - (r 0 * r 0) * r 0 := hi
  rw [h0,h1] at hi'
  have hc : -3 * inner ℝ u f = (∫ t, ((v t * r t + r t * v t) * r t +
      (r t * r t) * v t) ∂interval L) := by
    rw [L2.inner_def,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he,hf] with t hte htf
    rw [htf,hte,Real.inner_apply]
    ring
  linarith

end Kdv.Proof
