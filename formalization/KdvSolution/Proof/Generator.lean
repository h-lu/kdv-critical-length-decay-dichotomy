module

public import KdvSolution.Proof.StrongLimit

/-!
# Identification of the generator, including the converse from one-sided differentiation
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.MD


variable {𝕜 : Type} {E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
  {A : E → E → Prop} (H : MD 𝕜 A)


theorem Y_cont (n : ℕ) (x : E) : Continuous (fun t => H.Y n t x) :=
  continuous_iff_continuousAt.mpr fun t => (H.Y_apply_deriv n x t).continuousAt

theorem S_primitive {x y : E} (h : A x y) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, H.S s y) = H.S t x - x := by
  have hlim : Tendsto (fun n => ∫ s in (0:ℝ)..t, H.Y n s (H.B n x)) atTop
      (𝓝 (∫ s in (0:ℝ)..t, H.S s y)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ‖y‖)
    · exact .of_forall fun _ => (H.Y_cont _ _).aestronglyMeasurable
    · refine .of_forall fun n => .of_forall fun s hs => ?_
      rw [uIoc_of_le ht] at hs
      rw [H.B_of n h]
      exact (H.Y_contract _ hs.1.le _).trans (H.J_norm _ _)
    · exact intervalIntegrable_const
    · refine .of_forall fun s hs => ?_
      rw [uIoc_of_le ht] at hs
      exact H.Y_lim_vary hs.1.le (H.B_lim h)
  apply tendsto_nhds_unique hlim
  have hi (n : ℕ) : (∫ s in (0:ℝ)..t, H.Y n s (H.B n x)) = H.Y n t x - x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => H.Y_apply_deriv n x s)
      ((H.Y_cont n (H.B n x)).intervalIntegrable _ _),Y_zero,one_apply_eq_self]
  simp_rw [hi]
  exact (H.Y_lim ht x).sub_const x

theorem S_deriv {x y : E} (h : A x y) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => H.S s x) (H.S t y) (Ici 0) t := by
  have hd := intervalIntegral.integral_hasDerivAt_right
    ((H.S_cont y).intervalIntegrable 0 t) (H.S_cont y).stronglyMeasurable.stronglyMeasurableAtFilter
    (H.S_cont y).continuousAt
  apply (hd.add_const x).hasDerivWithinAt.congr
  · intro u hu
    rw [H.S_primitive h hu,sub_add_cancel]
  · rw [H.S_primitive h ht,sub_add_cancel]

theorem generator_of {x y : E} (h : A x y) :
    HasDerivWithinAt (fun s => H.S s x) y (Ici 0) 0 := by
  simpa only [H.S_zero] using H.S_deriv h (t:=0) le_rfl

omit [CompleteSpace E] in
theorem graph_of_J {x y : E} (n : ℕ) (h : H.B n x = H.J n y) : A x y := by
  have he := H.J_eq n x
  rw [h,← ContinuousLinearMap.map_smul_of_tower,← map_sub] at he
  have hv := H.J_eq n (x - dt n • y)
  rw [he] at hv
  have hz := smul_right_injective E (dt_pos n).ne' (sub_right_inj.mp hv)
  have hu := H.J_graph n (x - dt n • y)
  rwa [he,hz] at hu

theorem generator (x y : E) :
    HasDerivWithinAt (fun s => H.S s x) y (Ici 0) 0 ↔ A x y := by
  refine ⟨?_,H.generator_of⟩
  intro hd
  have h1 := H.generator_of (H.J_graph 0 x)
  have h2 : HasDerivWithinAt (fun s => H.S s (H.J 0 x)) (H.J 0 y) (Ici 0) 0 := by
    have he := ((H.J 0).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 hd
    exact he.congr (fun _ hs => H.S_J 0 hs x) (H.S_J 0 le_rfl x)
  apply H.graph_of_J 0
  exact (h1.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    (h2.derivWithin (uniqueDiffWithinAt_Ici _))

theorem S_invariant {x y : E} (h : A x y) {t : ℝ} (ht : 0 ≤ t) :
    A (H.S t x) (H.S t y) := by
  apply H.graph_of_J 0
  rw [B_apply,← H.S_J 0 ht,← map_sub,← ContinuousLinearMap.map_smul_of_tower,
    ← H.B_apply,H.B_of _ h,H.S_J _ ht]

end Kdv.Proof.MD
