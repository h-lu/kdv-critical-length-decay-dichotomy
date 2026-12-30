module

public import KdvSolution.Proof.MeanProjection

/-!
# Differentiating translated integrals and semigroup orbits
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {t s T : ℝ}
variable {F G : Z N → State N} {k : ℕ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {u : ℝ → E}

theorem slide (hu : Continuous u) (T : ℝ) :
    HasDerivAt (fun s => ∫ t in (0:ℝ)..T, u (t+s)) (u T - u 0) 0 := by
  have ha (a : ℝ) : HasDerivAt (fun s => ∫ t in (0:ℝ)..s, u t) (u a) a :=
    intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable _ _)
      hu.stronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt
  have hh := ((ha (0+T)).comp_add_const (0:ℝ) T).sub (ha 0)
  rw [zero_add] at hh
  have he : (fun s => ∫ t in (0:ℝ)..T, u (t+s)) =
      (fun s => ∫ t in (0:ℝ)..s+T, u t) - (fun s => ∫ t in (0:ℝ)..s, u t) := by
    funext s
    rw [intervalIntegral.integral_comp_add_right u s,Pi.sub_apply,zero_add,add_comm T]
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hu.intervalIntegrable _ _) (hu.intervalIntegrable _ _))
  rw [he]
  exact hh

theorem slide_weight (hT : 0 < T) (hu : Continuous u) (hp : Function.Periodic u T) :
    HasDerivAt (fun s => -(T⁻¹) • ∫ t in (0:ℝ)..T, t • u (t+s))
      (-u 0 + T⁻¹ • ∫ t in (0:ℝ)..T, u t) 0 := by
  have hv : Continuous (fun t => t • u t) := continuous_id'.smul hu
  have hh := ((slide hv T).sub ((hasDerivAt_id' (0:ℝ)).smul_const
    (∫ t in (0:ℝ)..T, u t))).const_smul (-(T⁻¹))
  have he : u T = u 0 := by simpa using hp 0
  simp only [zero_smul,sub_zero,he,one_smul,smul_sub,neg_smul,inv_smul_smul₀ hT.ne',
    sub_neg_eq_add] at hh
  have heq : (fun s => -(T⁻¹) • ∫ t in (0:ℝ)..T, t • u (t+s)) =
      -(T⁻¹) • ((fun s => ∫ t in (0:ℝ)..T, (t+s) • u (t+s)) -
        (fun s : ℝ => s • ∫ t in (0:ℝ)..T, u t)) := by
    funext s
    simp only [Pi.smul_apply,Pi.sub_apply]
    congr 1
    have hc : Continuous (fun t : ℝ => u (t+s)) := hu.comp (continuous_id'.add continuous_const)
    have h₁ : Continuous (fun t : ℝ => (t+s) • u (t+s)) := (continuous_id'.add continuous_const).smul hc
    have h₂ : Continuous (fun t : ℝ => s • u (t+s)) := continuous_const.smul hc
    rw [← circle_shift hp s,← intervalIntegral.integral_smul,← intervalIntegral.integral_sub
      (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
    simp only [add_smul,add_sub_cancel_right]
  rw [heq]
  simpa only [smul_sub,neg_smul,sub_neg_eq_add] using hh
end

theorem transport_deriv (h : Critical N) (hG : Differentiable ℝ G) (z : Z N)
    {y : State N}
    (hd : HasDerivWithinAt (fun s => semi h s (G (R (-s) z))) y (Ici 0) 0) :
    Forward (G z) (fderiv ℝ G z (AM z) + y) := by
  let A := maximal (len_pos h) ℝ
  let v := fun s => G z - G (R (-s) z)
  let D := fderiv ℝ G z (AM z)
  have hv : HasDerivAt v D 0 := by
    have he := ((hG (R (-0) z)).hasFDerivAt.comp_hasDerivAt _ (R_neg_deriv h z)).const_sub (G z)
    simpa only [Function.comp_def,neg_zero,rotate_zero h,map_neg,neg_neg] using he
  have hz : v 0 = 0 := by simp [v,rotate_zero h]
  have hdv : HasDerivWithinAt (fun t => A.S t (v t)) D (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hl := hasDerivWithinAt_iff_tendsto_slope.mp (hv.hasDerivWithinAt (s:=Ici 0))
    have ht : Tendsto (fun t : ℝ => t) (𝓝[Ici 0 \ {0}] 0) (𝓝 0) := nhdsWithin_le_nhds
    have he := (A.S_joint.tendsto (0,D)).comp (ht.prodMk_nhds hl)
    simp only [Function.comp_def,A.S_zero] at he
    refine he.congr fun t => ?_
    rw [slope_def_module,slope_def_module,hz,map_zero,sub_zero,sub_zero,sub_zero,map_smul]
  apply (A.generator _ _).mp
  apply (hdv.add hd).congr
  · intro t _
    simp only [Pi.add_apply,v,← map_add,sub_add_cancel]
  simp [v,rotate_zero h]

end Kdv.Proof
