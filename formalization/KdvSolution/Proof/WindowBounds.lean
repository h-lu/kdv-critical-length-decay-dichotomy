module

public import KdvSolution.Proof.RegularPaths

/-!
# Time-uniform bounds from the two multiplier identities
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {L T t B : ℝ} {𝕜 : Type} [RCLike 𝕜] 
  {u a f v u' a' f' v' : ℝ → H L 𝕜} {g g' : ℝ → 𝕜} {x : H L 𝕜}


section
variable {E : Type} [NormedAddCommGroup E] {p q : ℝ → E}

theorem sq_int (h : MemLp p 2 (interval T)) : Integrable (fun t => ‖p t‖ ^ 2) (interval T) :=
  (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

theorem sup_bound (hT : 0 ≤ T) {M : ℝ}
    (hc : ContinuousOn p (Icc 0 T)) (hm : ∀ t ∈ Icc 0 T, ‖p t‖ ≤ M) :
    (∫ t, ‖p t‖ ^ 2 ∂interval T) ≤ T * M ^ 2 := by
  have h : (∫ t, ‖p t‖ ^ 2 ∂interval T) ≤ ∫ _ : ℝ, M ^ 2 ∂interval T := by
    apply integral_mono_ae (sq_int (mem2_closed hc)) (integrable_const _)
    filter_upwards [ae_closed T] with t ht
    exact pow_le_pow_left₀ (norm_nonneg _) (hm _ ht) _
  rw [as_intervalIntegral hT (fun _ => M^2),intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  exact h

variable [InnerProductSpace ℝ E]

theorem norm2_sq (p : Lp E 2 (interval T)) : ‖p‖ ^ 2 = ∫ t, ‖p t‖ ^ 2 ∂interval T := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem pack_sq (h : MemLp p 2 (interval T)) :
    ‖h.toLp p‖ ^ 2 = ∫ t, ‖p t‖ ^ 2 ∂interval T := by
  rw [norm2_sq]
  exact integral_congr_ae (h.coeFn_toLp.mono fun t ht => by simp only [ht])

theorem pair_bound {M : ℝ} (hc : ContinuousOn p (Icc 0 T)) (hf : Integrable q (interval T))
    (hm : ∀ t ∈ Icc 0 T, ‖p t‖ ≤ M) :
    (∫ t, inner ℝ (p t) (q t) ∂interval T) ≤ M * ∫ t, ‖q t‖ ∂interval T := by
  rw [← integral_const_mul]
  apply integral_mono_ae (pair_int hc hf) (hf.norm.const_mul _)
  filter_upwards [ae_closed T] with t ht
  exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_right (hm _ ht) (norm_nonneg _))

theorem pack_bound (h : MemLp p 2 (interval T)) {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (he : (∫ t, ‖p t‖ ^ 2 ∂interval T) ≤ C * M ^ 2) : ‖h.toLp p‖ ≤ √C * M := by
  rw [← Real.sqrt_sq (norm_nonneg _),pack_sq]
  exact (Real.sqrt_le_sqrt he).trans_eq (by rw [Real.sqrt_mul hC,Real.sqrt_sq hM])

end

theorem W_abs (u : H L 𝕜) : |inner ℝ (W L 𝕜 u) u| ≤ L * ‖u‖ ^ 2 := by
  rw [sq,← mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (W_bound u) (norm_nonneg _))

theorem DomainPath.estimate (hL : 0 ≤ L) (ht : T ∈ Icc 0 B) (h : DomainPath T u a f v g)
    {M : ℝ} (hm : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M) (hf : (∫ t, ‖f t‖ ∂interval T) ≤ M) :
    ‖(mem2_closed h.deriv).toLp v‖ ≤ √(4*L+B) * M ∧
    ‖(mem2_closed h.trace).toLp g‖ ≤ √3 * M := by
  have h0 := hm 0 (left_mem_Icc.mpr ht.1)
  have hM := (norm_nonneg _).trans h0
  have hB := ht.1.trans ht.2
  have he := pow_le_pow_left₀ (norm_nonneg _) h0 2
  constructor
  · apply pack_bound _ hM (by positivity)
    have h1 := (abs_le.mp ((W_abs (u 0)).trans (mul_le_mul_of_nonneg_left he hL))).2
    have h2 := (abs_le.mp ((W_abs (u T)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hm _ (right_mem_Icc.mpr ht.1)) _) hL))).1
    have h3 := (sup_bound ht.1 h.primitive.cont hm).trans
      (mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _))
    have hw : ∀ t ∈ Icc 0 T, ‖W L 𝕜 (u t)‖ ≤ L*M :=
      fun t hw => (W_bound _).trans (mul_le_mul_of_nonneg_left (hm _ hw) hL)
    have h4 := (pair_bound (h.primitive.map (W L 𝕜)).cont h.forcing hw).trans
      (mul_le_mul_of_nonneg_left hf (mul_nonneg hL hM))
    linarith [h.weighted hL ht.1,show 0 ≤ (4*L+B)*M^2 by positivity]
  · apply pack_bound _ hM (by norm_num)
    have h1 := (pair_bound h.primitive.cont h.forcing hm).trans
      (mul_le_mul_of_nonneg_left hf hM)
    linarith [h.energy hL ht.1,sq_nonneg ‖u T‖]

end Kdv.Proof
