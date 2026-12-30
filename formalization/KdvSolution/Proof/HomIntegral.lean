module

public import KdvSolution.Proof.Homogeneous

/-!
# Integral of a continuously parametrized system of homogeneous polynomials
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Homogeneous

variable {N k j : ℕ} {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : Z N → E} {g : Z N → F}

theorem integral (a b : ℝ) (A : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin k => Z N) E)
    (ha : Continuous (fun p : (Fin k → Z N) × ℝ => A p.2 p.1)) :
    Homogeneous k (fun x => ∫ t in a..b, A t (fun _ => x)) := by
  have hi (v : Fin k → Z N) : IntervalIntegrable (fun t => A t v) volume a b :=
    (ha.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  let B : (Fin k → Z N) →ₘₗ[ℝ] E :=
    { toFun := fun v => ∫ t in a..b, A t v
      map_update_add' := by
        intro d v i x y
        simp only [ContinuousMultilinearMap.map_update_add]
        exact intervalIntegral.integral_add (hi _) (hi _)
      map_update_smul' := by
        intro d v i c x
        simp only [ContinuousMultilinearMap.map_update_smul,RingHom.id_apply]
        exact intervalIntegral.integral_smul _ _ }
  have hc : Continuous B.toFun :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun v t => A t v) ha a b
  exact ⟨⟨B,hc⟩,fun _ => rfl⟩

theorem integrated (h : Homogeneous k f) (a b : ℝ)
    (R : ℝ → Z N →L[ℝ] Z N) (L : ℝ → E →L[ℝ] F)
    (hr : Continuous (fun p : ℝ × Z N => R p.1 p.2))
    (hl : Continuous (fun p : ℝ × E => L p.1 p.2)) :
    Homogeneous k (fun x => ∫ t in a..b, L t (f (R t x))) := by
  obtain ⟨A,hA⟩ := h
  simp only [hA]
  let B := fun t => (L t).compContinuousMultilinearMap
    (A.compContinuousLinearMap (fun _ => R t))
  apply integral a b B
  change Continuous (fun p : (Fin k → Z N) × ℝ => L p.2 (A (fun i => R p.2 (p.1 i))))
  have hi : Continuous (fun p : (Fin k → Z N) × ℝ => fun i => R p.2 (p.1 i)) :=
    continuous_pi fun i => hr.comp (continuous_snd.prodMk ((continuous_apply i).comp continuous_fst))
  exact hl.comp (continuous_snd.prodMk (A.cont.comp hi))

end Kdv.Homogeneous
