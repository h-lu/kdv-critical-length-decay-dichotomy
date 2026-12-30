module

public import KdvSolution.Proof.Intervals

/-!
# Indefinite integrals and bounded bilinear products of Banach-valued paths
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {L : ℝ}
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Integral formulation on the closed interval. Only the derivative is used up to a.e. equality. -/
structure PrimitiveOn (L : ℝ) (u v : ℝ → E) : Prop where
  int : Integrable v (interval L)
  val : ∀ t ∈ Icc 0 L, u t = u 0 + ∫ s, v s ∂interval t

variable {u v : ℝ → E} {r w : ℝ → F}

theorem PrimitiveOn.cont (h : PrimitiveOn L u v) : ContinuousOn u (Icc 0 L) := by
  rcases le_or_gt 0 L with hL|hL
  · exact (continuousOn_const.add (primitive_cont h.int hL)).congr h.val
  rw [Icc_eq_empty_of_lt hL]
  exact continuousOn_empty _

theorem PrimitiveOn.mono (h : PrimitiveOn L u v) {T : ℝ} (ht : T ≤ L) :
    PrimitiveOn T u v :=
  ⟨h.int.mono_measure (small_interval ht),fun t hm => h.val t ⟨hm.1,hm.2.trans ht⟩⟩

theorem PrimitiveOn.congr (h : PrimitiveOn L u v) {v' : ℝ → E} (he : v =ᵐ[interval L] v') :
    PrimitiveOn L u v' := by
  refine ⟨h.int.congr he,fun t ht => ?_⟩
  rw [h.val t ht, integral_congr_ae (he.filter_mono (ae_mono (small_interval ht.2)))]

theorem PrimitiveOn.sub {p q : ℝ → E} (h : PrimitiveOn L u v) (g : PrimitiveOn L p q) :
    PrimitiveOn L (fun t => u t - p t) (fun t => v t - q t) := by
  refine ⟨h.int.sub g.int,fun t ht => ?_⟩
  rw [h.val t ht,g.val t ht,integral_sub (h.mono ht.2).int (g.mono ht.2).int]
  abel

theorem PrimitiveOn.add {p q : ℝ → E} (h : PrimitiveOn L u v) (g : PrimitiveOn L p q) :
    PrimitiveOn L (fun t => u t + p t) (fun t => v t + q t) := by
  refine ⟨h.int.add g.int,fun t ht => ?_⟩
  rw [h.val t ht,g.val t ht,integral_add (h.mono ht.2).int (g.mono ht.2).int]
  abel

theorem PrimitiveOn.integral (h : PrimitiveOn L u v) {t : ℝ} (ht : t ∈ Icc 0 L) :
    (∫ s, v s ∂interval t) = u t - u 0 := by rw [h.val t ht]; abel

theorem PrimitiveOn.right (h : PrimitiveOn L u v) {t : ℝ} (ht : t ∈ Icc 0 L) :
    (∫ s in Ioo t L, v s) = u L - u t := by
  have he := interval_split h.int ht
  rw [h.integral ht,h.integral (right_mem_Icc.mpr (ht.1.trans ht.2))] at he
  rw [eq_sub_of_add_eq' he]
  abel

theorem PrimitiveOn.map [CompleteSpace E] [CompleteSpace F] (h : PrimitiveOn L u v)
    (B : E →L[ℝ] F) : PrimitiveOn L (fun t => B (u t)) (fun t => B (v t)) := by
  refine ⟨B.integrable_comp h.int,fun t ht => ?_⟩
  rw [h.val t ht,map_add,B.integral_comp_comm (h.mono ht.2).int]

theorem product_meas {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → E} {g : α → F}
    (B : E →L[ℝ] F →L[ℝ] G) (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun s => B (f s) (g s)) μ :=
  (show Continuous (fun p : E × F => B p.1 p.2) by fun_prop).comp_aestronglyMeasurable
    (hf.prodMk hg)

theorem product_int (B : E →L[ℝ] F →L[ℝ] G) (hf : Integrable v (interval L))
    (hg : ContinuousOn r (Icc 0 L)) : Integrable (fun t => B (v t) (r t)) (interval L) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  apply ((hf.norm.const_mul ‖B‖).mul_const C).mono'
    (product_meas B hf.aestronglyMeasurable (integral_closed hg).aestronglyMeasurable)
  filter_upwards [ae_closed L] with t ht
  exact (B.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left (hC t ht) (by positivity))

theorem tensor_int (B : E →L[ℝ] F →L[ℝ] G) (hf : Integrable v (interval L))
    (hg : Integrable w (interval L)) :
    Integrable (fun p : ℝ × ℝ => B (v p.1) (w p.2)) ((interval L).prod (interval L)) := by
  apply ((hf.norm.const_mul ‖B‖).mul_prod hg.norm).mono'
    (product_meas B (hf.comp_fst _).aestronglyMeasurable (hg.comp_snd _).aestronglyMeasurable)
  exact .of_forall fun p => B.le_opNorm₂ _ _


variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

/-- The bilinear fundamental theorem of calculus follows by splitting the square
of integration into two triangles. No pointwise time differentiability is assumed. -/
theorem PrimitiveOn.by_parts (h : PrimitiveOn L u v) (g : PrimitiveOn L r w)
    (B : E →L[ℝ] F →L[ℝ] G) (hL : 0 ≤ L) :
    (∫ t, B (v t) (r t) ∂interval L) + (∫ t, B (u t) (w t) ∂interval L) =
      B (u L) (r L) - B (u 0) (r 0) := by
  have he : (∫ t, B (v t) (r t) - B.flip (r 0) (v t) ∂interval L) =
      ∫ t, B (u L) (w t) - B (u t) (w t) ∂interval L := by
    refine Eq.trans ?_ ((triangle (f:=fun x y => B (v x) (w y))
      (tensor_int B h.int g.int)).trans ?_)
    · apply integral_congr_ae
      filter_upwards [ae_closed L] with x hx
      rw [(B (v x)).integral_comp_comm (g.mono hx.2).int,g.integral hx,
        map_sub,ContinuousLinearMap.flip_apply]
    · apply integral_congr_ae
      filter_upwards [ae_closed L] with y hy
      have hi : IntegrableOn v (Ioo y L) := IntegrableOn.mono_set h.int (Ioo_subset_Ioo_left hy.1)
      change (∫ x in Ioo y L, B.flip (w y) (v x)) = _
      rw [(B.flip (w y)).integral_comp_comm hi,h.right hy,map_sub]
      rfl
  have hu : Integrable (fun t => B (u t) (w t)) (interval L) :=
    product_int B.flip g.int h.cont
  rw [integral_sub (product_int B h.int g.cont) ((B.flip (r 0)).integrable_comp h.int),
    integral_sub ((B (u L)).integrable_comp g.int) hu,
    (B.flip (r 0)).integral_comp_comm h.int,(B (u L)).integral_comp_comm g.int,
    h.integral (right_mem_Icc.mpr hL),g.integral (right_mem_Icc.mpr hL),map_sub,map_sub,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.flip_apply] at he
  rw [← sub_eq_zero]
  calc
    _ = ((∫ t, B (v t) (r t) ∂interval L) - (B (u L) (r 0) - B (u 0) (r 0))) -
        ((B (u L) (r L) - B (u L) (r 0)) - (∫ t, B (u t) (w t) ∂interval L)) := by abel
    _ = 0 := sub_eq_zero.mpr he

theorem PrimitiveOn.bilin (h : PrimitiveOn L u v) (g : PrimitiveOn L r w)
    (B : E →L[ℝ] F →L[ℝ] G) :
    PrimitiveOn L (fun t => B (u t) (r t))
      (fun t => B (v t) (r t) + B (u t) (w t)) := by
  have h1 := product_int B h.int g.cont
  have h2 : Integrable (fun t => B (u t) (w t)) (interval L) :=
    product_int B.flip g.int h.cont
  refine ⟨h1.add h2,fun t ht => ?_⟩
  rw [integral_add (h1.mono_measure (small_interval ht.2))
      (h2.mono_measure (small_interval ht.2)),
    (h.mono ht.2).by_parts (g.mono ht.2) B ht.1]
  abel

end Kdv.Proof
