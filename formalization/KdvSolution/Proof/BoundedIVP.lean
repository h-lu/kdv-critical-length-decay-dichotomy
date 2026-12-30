module

public import KdvSpec

/-!
# Picard–Lindelöf with the displacement estimate retained from the fixed point
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


open ODE
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a L T : ℝ} {K : ℝ≥0} {f : E → E}

/-- The quantitative displacement bound follows from the Lipschitz constant in
Mathlib's ODE fixed point space. It holds also for a zero initial value. -/
theorem bounded_ivp (hT : 0 ≤ T) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hl : LipschitzOnWith K f (Metric.closedBall 0 a))
    (hb : ∀ x : E, ‖x‖ ≤ a → ‖f x‖ ≤ L)
    {z : E} (hz : L * T ≤ a - ‖z‖) :
    ∃ x : ℝ → E, x 0 = z ∧ ∀ s ∈ Icc (0:ℝ) T,
      HasDerivWithinAt x (f (x s)) (Icc 0 T) s ∧ ‖x s‖ ≤ a ∧ ‖x s - z‖ ≤ L*s := by
  let t₀ : Icc (0:ℝ) T := ⟨0,le_rfl,hT⟩
  let b : ℝ≥0 := ⟨a,ha⟩
  let r : ℝ≥0 := ⟨‖z‖,norm_nonneg _⟩
  let m : ℝ≥0 := ⟨L,hL⟩
  have h : IsPicardLindelof (fun _ => f) t₀ 0 b r m K := by
    refine ⟨fun _ _ => hl,fun _ _ => continuousOn_const,?_,?_⟩
    · intro s _ x hx
      exact hb x (by rwa [Metric.mem_closedBall,dist_zero_right] at hx)
    change L * max (T-0) (0-0) ≤ a - ‖z‖
    rwa [sub_zero,sub_zero,max_eq_left hT]
  have hx : z ∈ Metric.closedBall (0:E) (r:ℝ) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_rfl
  obtain ⟨y,hy⟩ := FunSpace.exists_isFixedPt_next h hx
  have eqn (t : ℝ) (ht : t ∈ Icc 0 T) :
      y.compProj t = ODE.picard (fun _ => f) 0 z y.compProj t := by
    rw [FunSpace.compProj_of_mem ht]
    exact (congrArg (fun u : FunSpace t₀ (0:E) r m => u ⟨t,ht⟩) hy.symm).trans
      (FunSpace.next_apply h hx y)
  have h0 : y.compProj 0 = z := by rw [eqn 0 t₀.2]; simp [ODE.picard]
  refine ⟨y.compProj,h0,?_⟩
  intro s hs
  have hc (t : ℝ) := y.compProj_mem_closedBall (t:=t) h.mul_max_le
  have hm := hc s
  rw [Metric.mem_closedBall,dist_zero_right] at hm
  refine ⟨?_,hm,?_⟩
  · exact (hasDerivWithinAt_picard_Icc t₀.2 h.continuousOn_uncurry
      y.continuous_compProj.continuousOn (fun t _ => hc t) z hs).congr_of_mem eqn hs
  have hh := y.lipschitzWith.dist_le_mul (⟨s,hs⟩) t₀
  rw [← FunSpace.compProj_val,← FunSpace.compProj_val,Subtype.dist_eq] at hh
  change dist (y.compProj s) (y.compProj 0) ≤ L * dist s 0 at hh
  rwa [h0,dist_zero_right,Real.norm_of_nonneg hs.1,dist_eq_norm] at hh

end Kdv.Proof
