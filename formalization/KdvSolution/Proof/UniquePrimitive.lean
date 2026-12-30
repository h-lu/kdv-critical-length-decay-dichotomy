module

public import KdvSolution.Proof.PrimitiveOn

/-!
# Recovering a weak derivative and both endpoint values from the L² class
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {L : ℝ} {E : Type} [NormedAddCommGroup E] {u v p q : ℝ → E}

theorem mem2_closed (h : ContinuousOn u (Icc 0 L)) : MemLp u 2 (interval L) :=
  (memLp_two_iff_integrable_sq_norm (integral_closed h).aestronglyMeasurable).mpr
    (integral_closed (h.norm.pow 2))

theorem int2 (x : Lp E 2 (interval L)) : Integrable x (interval L) :=
  (Lp.memLp x).integrable (by norm_num)

theorem ae_extend (hL : 0 < L) (hu : ContinuousOn u (Icc 0 L))
    (hp : ContinuousOn p (Icc 0 L)) (he : u =ᵐ[interval L] p) : EqOn u p (Icc 0 L) := by
  rw [interval_icc] at he
  apply Measure.eqOn_of_ae_eq he hu hp
  rw [interior_Icc,closure_Ioo hL.ne]

section
variable [NormedSpace ℝ E] [CompleteSpace E]

theorem PrimitiveOn.ae_deriv (hL : 0 ≤ L) (h : PrimitiveOn L u v) :
    ∀ᵐ t ∂interval L, HasDerivAt u (v t) t := by
  have he := ((intervalIntegrable_iff hL _).mp h.int).ae_hasDerivAt_integral
  rw [uIcc_of_le hL] at he
  filter_upwards [ae_open L, ae_restrict_of_ae he] with t ht hd
  apply ((hd (Ioo_subset_Icc_self ht) 0 (left_mem_Icc.mpr hL)).const_add (u 0)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  rw [h.val s (Ioo_subset_Icc_self hs),as_intervalIntegral hs.1.le]

theorem PrimitiveOn.unique (hL : 0 < L) (h : PrimitiveOn L u v) (g : PrimitiveOn L p q)
    (he : u =ᵐ[interval L] p) : EqOn u p (Icc 0 L) ∧ v =ᵐ[interval L] q := by
  have eq := ae_extend hL h.cont g.cont he
  refine ⟨eq,?_⟩
  filter_upwards [ae_open L,h.ae_deriv hL.le,g.ae_deriv hL.le] with t ht h1 h2
  apply h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact eq (Ioo_subset_Icc_self hs)

theorem int_unique (hL : 0 < L) (hu : Integrable u (interval L)) (hp : Integrable p (interval L))
    (he : ∀ t ∈ Icc 0 L, (∫ s, u s ∂interval t) = ∫ s, p s ∂interval t) :
    u =ᵐ[interval L] p := by
  have a : PrimitiveOn L (fun t => ∫ s, u s ∂interval t) u :=
    ⟨hu,fun t _ => by rw [integral_0,zero_add]⟩
  have b : PrimitiveOn L (fun t => ∫ s, p s ∂interval t) p :=
    ⟨hp,fun t _ => by rw [integral_0,zero_add]⟩
  exact (a.unique hL b ((ae_closed L).mono he)).2

end

theorem norm_balance [CompleteSpace E] [InnerProductSpace ℝ E] (h : PrimitiveOn L u v) (hL : 0 ≤ L) :
    2 * (∫ t, inner ℝ (u t) (v t) ∂interval L) = ‖u L‖ ^ 2 - ‖u 0‖ ^ 2 := by
  have h1 := h.by_parts h (innerSL ℝ (E := E)) hL
  change (∫ t, inner ℝ (v t) (u t) ∂interval L) + (∫ t, inner ℝ (u t) (v t) ∂interval L) =
    inner ℝ (u L) (u L) - inner ℝ (u 0) (u 0) at h1
  simp_rw [fun t => real_inner_comm (u t) (v t),real_inner_self_eq_norm_sq,← two_mul] at h1
  exact h1

end Kdv.Proof
