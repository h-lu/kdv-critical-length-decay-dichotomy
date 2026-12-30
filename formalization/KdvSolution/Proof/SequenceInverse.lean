module

public import KdvSolution.Proof.SequenceSpace
public import KdvSolution.Proof.Implicit

/-!
# Analytic solution of a bounded recurrence with quadratic forcing
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [CompleteSpace E]

theorem recurrence_solution (d : E →L[ℝ] E) (hd : ‖d‖ < 1) (i : V →L[ℝ] E)
    (L : F →L[ℝ] E) (A : E →L[ℝ] E →L[ℝ] F) :
    ∃ (p : V → E) (l : V →L[ℝ] E), p 0 = 0 ∧ AnalyticAt ℝ p 0 ∧
      HasFDerivAt p l 0 ∧ (∀ v, l v - d (l v) = i v) ∧
      ∀ᶠ v in 𝓝 0, p v - d (p v) = i v + L (A (p v) (p v)) := by
  have hu := isUnit_one_sub_of_norm_lt_one (x:=d) hd
  let R := Ring.inverse (1-d)
  let e : E ≃L[ℝ] E :=
    { (1-d : E →L[ℝ] E) with
      continuous_toFun := (1-d : E →L[ℝ] E).continuous
      invFun := R
      left_inv := fun x => by
        change (R * (1-d)) x = x
        rw [show R * (1-d) = 1 from Ring.inverse_mul_cancel _ hu]
        rfl
      right_inv := fun x => by
        change ((1-d) * R) x = x
        rw [show (1-d) * R = 1 from Ring.mul_inverse_cancel _ hu]
        rfl
      continuous_invFun := R.continuous }
  let f := fun x => e x - L (A x x)
  have h0 : f 0 = 0 := by simp [f]
  have ha : AnalyticAt ℝ (fun x => A x x) 0 :=
    (A.analyticAt_bilinear (0,0)).comp (f:=fun x : E => (x,x)) (analyticAt_id.prod analyticAt_id)
  have hf : AnalyticAt ℝ f 0 :=
    (e.toContinuousLinearMap.analyticAt _).sub ((L.analyticAt _).comp ha)
  have hq : HasFDerivAt (𝕜:=ℝ) (fun x => A x x) 0 0 := by
    have h := (A.hasFDerivAt (x:=0)).clm_apply (hasFDerivAt_id (𝕜:=ℝ) (0:E))
    simpa only [map_zero,ContinuousLinearMap.zero_comp,add_zero,id] using h
  have hdf : HasFDerivAt f e.toContinuousLinearMap 0 := by
    have h := e.toContinuousLinearMap.hasFDerivAt.sub (L.hasFDerivAt.comp 0 hq)
    rw [ContinuousLinearMap.comp_zero,sub_zero] at h
    exact h
  have hs : HasStrictFDerivAt f e.toContinuousLinearMap 0 := by
    have h := hf.hasStrictFDerivAt
    rw [hdf.fderiv] at h
    exact h
  let U := hs.toOpenPartialHomeomorph f
  let g := hs.localInverse f e 0
  have hx : (0:E) ∈ U.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source hs
  have hg : AnalyticAt ℝ g (f 0) := U.analyticAt_symm' (i:=e) hx hf hdf.fderiv
  have h1 : HasFDerivAt g e.symm.toContinuousLinearMap (f 0) := hs.to_localInverse.hasFDerivAt
  have h2 : ∀ᶠ y in 𝓝 (f 0), f (g y) = y := hs.eventually_right_inverse
  have h3 : g (f 0) = 0 := hs.localInverse_apply_image
  rw [h0] at h2 h3
  rw [h0,← map_zero i] at hg h1
  refine ⟨g ∘ i,e.symm.toContinuousLinearMap.comp i,by rw [Function.comp_apply,map_zero,h3],
    hg.comp (i.analyticAt _),h1.comp _ i.hasFDerivAt,fun v => e.apply_symm_apply _,?_⟩
  have ht : Tendsto i (𝓝 0) (𝓝 0) := by simpa using i.continuous.tendsto (0:V)
  filter_upwards [ht.eventually h2] with v hv
  exact sub_eq_iff_eq_add.mp hv

omit [CompleteSpace E] in
theorem analytic_bound {f : V → E} (h0 : f 0 = 0) (ha : AnalyticAt ℝ f 0) :
    ∃ C > 0, ∀ᶠ v in 𝓝 0, ‖f v‖ ≤ C*‖v‖ := by
  obtain ⟨K,s,hs,hl⟩ := ha.hasStrictFDerivAt.exists_lipschitzOnWith
  refine ⟨(K:ℝ)+1,by positivity,?_⟩
  filter_upwards [hs] with v hv
  have he := hl.dist_le_mul v hv 0 (mem_of_mem_nhds hs)
  rw [h0,dist_zero_right,dist_zero_right] at he
  linarith [norm_nonneg v]

end Kdv.Proof
