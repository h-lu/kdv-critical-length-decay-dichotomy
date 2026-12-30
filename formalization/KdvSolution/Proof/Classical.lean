module

public import KdvSolution.Proof.BoundaryODE
public import KdvSolution.Proof.LinearPath

/-!
# Classical representatives of graph equations with continuous right hand sides
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {L : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {u v : ℝ → E}

theorem PrimitiveOn.deriv (h : PrimitiveOn L u v) (hv : ContinuousOn v (Icc 0 L))
    {x : ℝ} (hx : x ∈ Icc 0 L) : HasDerivWithinAt u (v x) (Icc 0 L) x := by
  let r := fun t : ℝ => v (max 0 (min t L))
  have hc : Continuous r :=
    hv.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      (fun s => ⟨le_max_left _ _,max_le (hx.1.trans hx.2) (min_le_right _ _)⟩)
  have he : EqOn v r (Icc 0 L) :=
    fun s hs => by simp only [r,min_eq_left hs.2,max_eq_right hs.1]
  have h1 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h2 (s : ℝ) (hs : s ∈ Icc 0 L) : u s = u 0 + ∫ t in (0:ℝ)..s, r t := by
    rw [h.val s hs,as_intervalIntegral hs.1]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    exact he.mono (Icc_subset_Icc_right hs.2)
  rw [he hx]
  exact (h1.const_add (u 0)).hasDerivWithinAt.congr h2 (h2 x hx)

theorem primitive_of_within (hd : ∀ x ∈ Icc 0 L, HasDerivWithinAt u (v x) (Icc 0 L) x)
    (hc : ContinuousOn v (Icc 0 L)) : PrimitiveOn L u v := by
  have hi := integral_closed hc
  refine ⟨hi,fun t ht => ?_⟩
  have hm : Icc 0 t ⊆ Icc 0 L := Icc_subset_Icc_right ht.2
  have h1 : ContinuousOn u (Icc 0 L) := fun s hs => (hd s hs).continuousWithinAt
  have h2 (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt u (v s) s :=
    (hd s (hm (Ioo_subset_Icc_self hs))).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
  rw [as_intervalIntegral ht.1,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (h1.mono hm) h2 ((intervalIntegrable_iff ht.1 _).mp (hi.mono_measure (small_interval ht.2)))]
  abel

variable {p : ℝ} {f : H L ℂ} {r s w : ℝ → ℂ}

theorem System.graph (h : System L p r s w) (hr : ⇑f =ᵐ[interval L] r)
    (h0 : r 0 = 0) (h1 : r L = 0) (h2 : s L = 0) (hL : 0 < L) :
    Graph f ((-Complex.I * p) • f) (s 0) := by
  have cr : ContinuousOn r (Icc 0 L) := fun t ht => (h t ht).1.continuousWithinAt
  have cs : ContinuousOn s (Icc 0 L) := fun t ht => (h t ht).2.1.continuousWithinAt
  have cw : ContinuousOn w (Icc 0 L) := fun t ht => (h t ht).2.2.continuousWithinAt
  let v := (mem2_closed cs).toLp s
  let z := (mem2_closed cw).toLp w
  have hv : ⇑v =ᵐ[interval L] s := (mem2_closed cs).coeFn_toLp
  have hz : ⇑z =ᵐ[interval L] w := (mem2_closed cw).coeFn_toLp
  have p1 := primitive_of_within (fun t ht => (h t ht).1) cs
  have p2 := primitive_of_within (fun t ht => (h t ht).2.1) cw
  have p3 := primitive_of_within (fun t ht => (h t ht).2.2) ((continuousOn_const.mul cr).sub cs)
  refine (graph_jet hL.le).mpr ⟨v,⟨r,p1.congr hv.symm,hr,h0,h1⟩,z,w 0,w L,
    ⟨s,p2.congr hz.symm,hv,rfl,h2⟩,w,p3.congr ?_,hz,rfl,rfl⟩
  filter_upwards [Lp.coeFn_sub (-((-Complex.I * (p:ℂ)) • f)) v,
    Lp.coeFn_neg ((-Complex.I * (p:ℂ)) • f),Lp.coeFn_smul (-Complex.I * (p:ℂ)) f,
    hr,hv] with t ha hb hc he he'
  rw [ha,Pi.sub_apply,hb,Pi.neg_apply,hc,Pi.smul_apply,smul_eq_mul,he,he']
  ring

end Kdv.Proof
