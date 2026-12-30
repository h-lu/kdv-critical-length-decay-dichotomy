module

public import KdvSolution.Proof.UniquePrimitive
public import KdvSolution.Proof.VolterraMass

/-!
# Absolute continuity and the real chain rule for Banach primitives
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {T : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {u v : ℝ → E} {f g : ℝ → ℝ}

omit [CompleteSpace E] in
theorem PrimitiveOn.ac (h : PrimitiveOn T u v) (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval u 0 T := by
  have hi := (intervalIntegrable_iff hT _).mp h.int
  have hm := hi.norm.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc)
  rw [absolutelyContinuousOnInterval_iff] at hm ⊢
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := hm ε he
  refine ⟨δ,hd,fun I hI hl => lt_of_le_of_lt ?_ (hδ I hI hl)⟩
  apply Finset.sum_le_sum
  intro i hi'
  obtain ⟨ha,hb⟩ := hI.1 i hi'
  rw [uIcc_of_le hT] at ha hb
  have h1 := (intervalIntegrable_iff ha.1 _).mp (h.mono ha.2).int
  have h2 := (intervalIntegrable_iff hb.1 _).mp (h.mono hb.2).int
  rw [dist_eq_norm,h.val _ ha,h.val _ hb,add_sub_add_left_eq_sub,
    as_intervalIntegral ha.1,as_intervalIntegral hb.1,Real.dist_eq,
    intervalIntegral.integral_interval_sub_left h1 h2,
    intervalIntegral.integral_interval_sub_left h1.norm h2.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

theorem primitive_of_ac (hT : 0 ≤ T) (h : AbsolutelyContinuousOnInterval f 0 T)
    (hd : ∀ᵐ t ∂interval T, HasDerivAt f (g t) t) : PrimitiveOn T f g := by
  have h' : PrimitiveOn T f (deriv f) := by
    refine ⟨(intervalIntegrable_iff hT _).mpr h.intervalIntegrable_deriv,fun t ht => ?_⟩
    have ht' : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1,uIcc_of_le hT]
      exact Icc_subset_Icc_right ht.2
    rw [as_intervalIntegral ht.1,(h.mono ht').integral_deriv_eq_sub]
    ring
  exact h'.congr (hd.mono fun _ ht => ht.deriv)

omit [CompleteSpace E] in
theorem PrimitiveOn.ac_comp (h : PrimitiveOn T u v) (hT : 0 ≤ T) {F : E → ℝ}
    (hf : ContDiff ℝ 1 F) : AbsolutelyContinuousOnInterval (F ∘ u) 0 T := by
  have hu := h.ac hT
  obtain ⟨_,hk⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hu.continuousOn) hf.locallyLipschitz.locallyLipschitzOn
  exact hk.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hu

theorem PrimitiveOn.chain (h : PrimitiveOn T u v) (hT : 0 ≤ T) {F : E → ℝ}
    (hf : ContDiff ℝ 1 F) :
    PrimitiveOn T (F ∘ u) (fun t => fderiv ℝ F (u t) (v t)) := by
  apply primitive_of_ac hT (h.ac_comp hT hf)
  filter_upwards [h.ae_deriv hT] with t ht
  exact ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t ht)

theorem PrimitiveOn.exp (h : PrimitiveOn T f g) (hT : 0 ≤ T) :
    PrimitiveOn T (fun t => Real.exp (f t)) (fun t => Real.exp (f t) * g t) :=
  primitive_of_ac hT (h.ac_comp hT Real.contDiff_exp)
    ((h.ae_deriv hT).mono fun _ ht => ht.exp)

theorem primitive_exponential (hT : 0 ≤ T) (hg : Integrable g (interval T))
    (h : PrimitiveOn T f (fun t => g t * f t / 6)) :
    f T = f 0 * Real.exp ((∫ t, g t ∂interval T) / 6) := by
  have h0 : PrimitiveOn T (fun t => ∫ s, g s ∂interval t) g :=
    ⟨hg,fun t _ => by rw [integral_0,zero_add]⟩
  have hx : PrimitiveOn T (fun t => f t * Real.exp ((-1/6) * ∫ s, g s ∂interval t))
      (fun _ => 0) := by
    apply (h.mul ((h0.const_mul (-1/6)).exp hT)).congr
    exact .of_forall fun _ => by ring
  have he := hx.val _ (right_mem_Icc.mpr hT)
  rw [integral_0,mul_zero,Real.exp_zero,mul_one,integral_zero,add_zero,
    show (-1:ℝ)/6 * (∫ s, g s ∂interval T) = -((∫ s, g s ∂interval T) / 6) by ring,
    Real.exp_neg,← div_eq_mul_inv] at he
  exact (div_eq_iff (Real.exp_pos _).ne').mp he

end Kdv.Proof
