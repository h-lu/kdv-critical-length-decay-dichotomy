module

public import KdvSpec

/-!
# Analytic inversion of the data equation in a Banach space
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem inverse_at_zero {f : E → E} (h0 : f 0 = 0) (ha : AnalyticAt ℝ f 0)
    (hd : HasFDerivAt f (ContinuousLinearMap.id ℝ E) 0) :
    ∃ g : E → E, AnalyticAt ℝ g 0 ∧ HasFDerivAt g (ContinuousLinearMap.id ℝ E) 0 ∧
      ∀ᶠ y in 𝓝 0, f (g y) = y := by
  let i := ContinuousLinearEquiv.refl ℝ E
  have hf : HasStrictFDerivAt f i.toContinuousLinearMap 0 := by
    have hh := ha.hasStrictFDerivAt
    rw [hd.fderiv] at hh
    exact hh
  let R : OpenPartialHomeomorph E E := hf.toOpenPartialHomeomorph f
  have hx : (0:E) ∈ R.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source hf
  have hg : AnalyticAt ℝ (hf.localInverse _ _ _) (f 0) := R.analyticAt_symm' (i:=i) hx ha hd.fderiv
  have h1 := hf.to_localInverse.hasFDerivAt
  have h2 := hf.eventually_right_inverse
  rw [h0] at hg h1 h2
  exact ⟨_,hg,h1,h2⟩

theorem quadratic_analytic (A : E × F →L[ℝ] E × F →L[ℝ] F) (z : E → E × F)
    (idn : ∀ p : E × F, p.2 = A p p → p = z p.1) :
    AnalyticAt ℝ z 0 ∧ HasFDerivAt z (ContinuousLinearMap.inl ℝ E F) 0 := by
  let j := ContinuousLinearMap.inr ℝ E F
  let i := ContinuousLinearMap.inl ℝ E F
  let f := fun p : E × F => p - j (A p p)
  have h0 : f 0 = 0 := by simp [f]
  have hp : AnalyticAt ℝ (fun p : E × F => A p p) 0 :=
    (A.analyticAt_bilinear (0,0)).comp (f:=fun p : E × F => (p,p)) (analyticAt_id.prod analyticAt_id)
  have ha : AnalyticAt ℝ f 0 := analyticAt_id.sub ((j.analyticAt _).comp hp)
  have hq : HasFDerivAt (𝕜:=ℝ) (fun p : E × F => A p p) 0 0 := by
    have h := (A.hasFDerivAt (x:=0)).clm_apply (hasFDerivAt_id (𝕜:=ℝ) (0 : E × F))
    simpa only [map_zero,ContinuousLinearMap.zero_comp,add_zero,id] using h
  have hd : HasFDerivAt f (ContinuousLinearMap.id ℝ _) 0 := by
    have h := (hasFDerivAt_id (𝕜:=ℝ) (0:E × F)).sub (j.hasFDerivAt.comp 0 hq)
    rw [ContinuousLinearMap.comp_zero,sub_zero] at h
    exact h
  obtain ⟨g,hg,hg',he⟩ := inverse_at_zero h0 ha hd
  have hi : Tendsto i (𝓝 0) (𝓝 0) := (map_zero i) ▸ i.continuous.tendsto (0:E)
  have heq : g ∘ i =ᶠ[𝓝 0] z := by
    filter_upwards [hi.eventually he] with x hx
    have hp' : (g (i x)).1 - 0 = x := congrArg Prod.fst hx
    have hq' : (g (i x)).2 - A (g (i x)) (g (i x)) = 0 := congrArg Prod.snd hx
    rw [sub_zero] at hp'
    exact (idn _ (sub_eq_zero.mp hq')).trans (congrArg z hp')
  have h1 : AnalyticAt ℝ (g ∘ i) 0 :=
    (show AnalyticAt ℝ g (i 0) by rwa [map_zero]).comp (i.analyticAt _)
  have h2 : HasFDerivAt (g ∘ i) i 0 :=
    (show HasFDerivAt g (ContinuousLinearMap.id ℝ _) (i 0) by rwa [map_zero]).comp 0 i.hasFDerivAt
  exact ⟨h1.congr heq,h2.congr_of_eventuallyEq heq.symm⟩

end Kdv.Proof
