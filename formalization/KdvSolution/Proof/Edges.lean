module

public import KdvSolution.Proof.UniquePrimitive

/-!
# One spatial step of the weak differential graph
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {L : ℝ} {𝕜 : Type} [RCLike 𝕜]
  {u v w z g p q : H L 𝕜} {a b c d τ σ : 𝕜}


/-- A representative together with the boundary values at both ends. -/
def Edge (u v : H L 𝕜) (a b : 𝕜) : Prop :=
  ∃ r : ℝ → 𝕜, PrimitiveOn L r v ∧ u =ᵐ[interval L] r ∧ r 0 = a ∧ r L = b

theorem edge_iff (hL : 0 ≤ L) :
    Edge u v a b ↔ Primitive u a v ∧ a + (∫ x, v x ∂interval L) = b := by
  constructor
  · rintro ⟨r,h,e,rfl,rfl⟩
    exact ⟨(e.and (ae_closed L)).mono fun t ht => ht.1.trans (h.val t ht.2),
      (h.val _ (right_mem_Icc.mpr hL)).symm⟩
  rintro ⟨hp,hb⟩
  refine ⟨fun x => a + ∫ y, v y ∂interval x,⟨int2 v,fun _ _ => ?_⟩,hp,?_,hb⟩ <;>
    simp only [integral_0,add_zero]

theorem zero_iff_edge (hL : 0 ≤ L) : ZeroEnds u v ↔ Edge u v 0 0 := by
  rw [edge_iff hL,zero_add]
  rfl

theorem Edge.unique (hL : 0 < L) (h : Edge u v a b) (k : Edge u w c d) :
    v = w ∧ a = c ∧ b = d := by
  obtain ⟨r,h,e,rfl,rfl⟩ := h
  obtain ⟨s,k,f,rfl,rfl⟩ := k
  have ⟨eq,he⟩ := h.unique hL k (e.symm.trans f)
  exact ⟨Lp.ext he,eq (left_mem_Icc.mpr hL.le),eq (right_mem_Icc.mpr hL.le)⟩

theorem edge_zero (L : ℝ) (𝕜 : Type) [RCLike 𝕜] : Edge (0 : H L 𝕜) 0 0 0 := by
  have h : PrimitiveOn L (fun _ => (0:𝕜)) (fun _ => 0) :=
    ⟨integrable_zero _ _ _,fun _ _ => by simp⟩
  exact ⟨_,h.congr (Lp.coeFn_zero 𝕜 2 (interval L)).symm,Lp.coeFn_zero 𝕜 2 (interval L),rfl,rfl⟩

theorem Edge.add (h : Edge u v a b) (k : Edge w z c d) :
    Edge (u+w) (v+z) (a+c) (b+d) := by
  obtain ⟨r,h,e,rfl,rfl⟩ := h
  obtain ⟨s,k,f,rfl,rfl⟩ := k
  exact ⟨_,(h.add k).congr (Lp.coeFn_add v z).symm,
    (Lp.coeFn_add u w).trans (e.add f),rfl,rfl⟩

theorem Edge.sub (h : Edge u v a b) (k : Edge w z c d) :
    Edge (u-w) (v-z) (a-c) (b-d) := by
  obtain ⟨r,h,e,rfl,rfl⟩ := h
  obtain ⟨s,k,f,rfl,rfl⟩ := k
  exact ⟨_,(h.sub k).congr (Lp.coeFn_sub v z).symm,
    (Lp.coeFn_sub u w).trans (e.sub f),rfl,rfl⟩

theorem Edge.smul (h : Edge u v a b) (c₀ : 𝕜) :
    Edge (c₀ • u) (c₀ • v) (c₀ • a) (c₀ • b) := by
  obtain ⟨r,h,e,rfl,rfl⟩ := h
  have t := h.map (ContinuousLinearMap.lsmul ℝ (E := 𝕜) 𝕜 c₀)
  refine ⟨_,t.congr (Lp.coeFn_smul c₀ v).symm,(Lp.coeFn_smul c₀ u).trans ?_,rfl,rfl⟩
  exact e.mono fun _ hx => congrArg (c₀ • ·) hx

theorem Edge.parts (hL : 0 ≤ L) (h : Edge u v a b) (k : Edge w z c d) :
    inner ℝ v w + inner ℝ u z = inner ℝ b d - inner ℝ a c := by
  obtain ⟨r,h,e,rfl,rfl⟩ := h
  obtain ⟨s,k,f,rfl,rfl⟩ := k
  rw [L2.inner_def,L2.inner_def]
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) (h.by_parts k (innerSL ℝ) hL)
  · exact integral_congr_ae (f.mono fun x hx => congrArg (inner ℝ (v x)) hx)
  · exact integral_congr_ae (e.mono fun x hx => congrArg (inner ℝ · (z x)) hx)

theorem Edge.energy (hL : 0 ≤ L) (h : Edge u v a b) :
    2 * inner ℝ u v = ‖b‖ ^ 2 - ‖a‖ ^ 2 := by
  simpa only [real_inner_comm u v,real_inner_self_eq_norm_sq,← two_mul] using h.parts hL h

theorem hilbert_re (u v : H L 𝕜) : inner ℝ u v = RCLike.re (inner 𝕜 u v) := by
  rw [L2.inner_def,L2.inner_def,← integral_re (L2.integrable_inner (𝕜 := 𝕜) u v)]
  rfl

end Kdv.Proof
