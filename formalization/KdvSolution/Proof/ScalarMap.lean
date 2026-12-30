module

public import KdvSolution.Proof.LinearPath

/-!
# Real parts, complexification and the semigroup on the two scalar fields
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {L : ℝ} {𝕜 𝕜' : Type} [RCLike 𝕜] [RCLike 𝕜']
  {u v : H L 𝕜} {a b : 𝕜}

theorem Edge.post (h : Edge u v a b) (F : 𝕜 →L[ℝ] 𝕜') :
    Edge (F.compLpL 2 (interval L) u) (F.compLpL 2 (interval L) v) (F a) (F b) := by
  obtain ⟨r,hr,he,rfl,rfl⟩ := h
  refine ⟨_,(hr.map F).congr (F.coeFn_compLpL v).symm,?_,rfl,rfl⟩
  exact (F.coeFn_compLpL u).trans (he.mono fun t ht => congrArg F ht)

theorem graph_post (hL : 0 < L) (F : 𝕜 →L[ℝ] 𝕜') (h : Graph u v a) :
    Graph (F.compLpL 2 (interval L) u) (F.compLpL 2 (interval L) v) (F a) := by
  obtain ⟨d,h1,w,p,q,h2,h3⟩ := (graph_jet hL.le).mp h
  refine (graph_jet hL.le).mpr ⟨F.compLpL 2 _ d,by simpa using h1.post F,
    F.compLpL 2 _ w,F p,F q,by simpa using h2.post F,?_⟩
  simpa only [map_sub,map_neg] using h3.post F

theorem forward_post (hL : 0 < L) (F : 𝕜 →L[ℝ] 𝕜') (h : Forward u v) :
    Forward (F.compLpL 2 (interval L) u) (F.compLpL 2 (interval L) v) := by
  obtain ⟨_,h⟩ := h
  exact ⟨_,graph_post hL F h⟩

theorem S_post (hL : 0 < L) (F : 𝕜 →L[ℝ] 𝕜') {t : ℝ} (ht : 0 ≤ t) (x : H L 𝕜) :
    (maximal hL 𝕜').S t (F.compLpL 2 (interval L) x) =
      F.compLpL 2 (interval L) ((maximal hL 𝕜).S t x) := by
  let A := maximal hL 𝕜
  let B := maximal hL 𝕜'
  let D := F.compLpL 2 (interval L)
  have h1 {p q} (h : Forward (L:=L) (𝕜:=𝕜) p q) : D (A.S t p) = B.S t (D p) := by
    apply B.unique_solution (f:=fun s => D (A.S s p)) (g:=fun s => D (A.S s q))
      (forward_post hL F h) (by rw [A.S_zero]) ht (D.continuous.comp (A.S_cont p)).continuousOn
    · exact fun s hs => D.hasFDerivAt.comp_hasDerivWithinAt s (A.generation.deriv h hs.1)
    · exact fun s hs => forward_post hL F (A.S_invariant h hs.1)
  have hl := (A.J_lim x)
  apply tendsto_nhds_unique (((B.S t).continuous.comp D.continuous).continuousAt.tendsto.comp hl)
  exact ((D.continuous.comp (A.S t).continuous).continuousAt.tendsto.comp hl).congr
    (fun i => h1 (A.J_graph i x))

def complexify (L : ℝ) := Complex.ofRealCLM.compLpL 2 (interval L)
def realPart (L : ℝ) := Complex.reCLM.compLpL 2 (interval L)
def imagPart (L : ℝ) := Complex.imCLM.compLpL 2 (interval L)

theorem complexify_ae (x : H L ℝ) :
    ⇑(complexify L x) =ᵐ[interval L] fun t => (x t : ℂ) := Complex.ofRealCLM.coeFn_compLpL _

theorem realPart_ae (x : H L ℂ) :
    ⇑(realPart L x) =ᵐ[interval L] fun t => (x t).re := Complex.reCLM.coeFn_compLpL _

theorem imagPart_ae (x : H L ℂ) :
    ⇑(imagPart L x) =ᵐ[interval L] fun t => (x t).im := Complex.imCLM.coeFn_compLpL _

theorem norm_complexify (x : H L ℝ) : ‖complexify L x‖ = ‖x‖ := by
  have he : ‖complexify L x‖^2 = ‖x‖^2 := by
    rw [norm2_sq,norm2_sq]
    apply integral_congr_ae
    filter_upwards [complexify_ae x] with t ht
    rw [ht,Complex.norm_real]
  nlinarith [norm_nonneg (complexify L x),norm_nonneg x]

theorem mixed_inner (x : H L ℝ) (v : H L ℂ) :
    inner ℂ (complexify L x) v =
    (inner ℝ x (realPart L v) : ℂ) + (inner ℝ x (imagPart L v) : ℂ) * Complex.I := by
  rw [L2.inner_def,L2.inner_def,L2.inner_def]
  have h1 := L2.integrable_inner (𝕜:=ℝ) x (realPart L v)
  have h2 := L2.integrable_inner (𝕜:=ℝ) x (imagPart L v)
  rw [← integral_complex_ofReal,← integral_complex_ofReal,← integral_mul_const,
    ← integral_add]
  · apply integral_congr_ae
    filter_upwards [complexify_ae x,realPart_ae v,imagPart_ae v] with t ht hr hi
    rw [ht,hr,hi,RCLike.inner_apply,Real.inner_apply,Real.inner_apply,Complex.conj_ofReal]
    push_cast
    linear_combination (x t : ℂ) * (Complex.re_add_im (v t)).symm
  · exact h1.ofReal
  · exact h2.ofReal.mul_const _

end Kdv.Proof
