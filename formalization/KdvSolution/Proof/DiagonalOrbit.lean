module

public import KdvSolution.Proof.DiagonalStep

/-!
# Solving all forward and backward equations in a compact product
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.ProfileLift

variable {ι : Type} [Fintype ι]


theorem diagonal {μ : ι → ℂ} {α : ℝ} {r : ℕ → ℝ}
    (ha : 0 < α) (hr : ∀ j, 0 < r j) (hs : ∀ j i, Split (μ i) α (r j))
    (e : ℕ → (ℕ → ι → ℂ) → ι → ℂ) (hc : ∀ j, ContinuousOn (e j) (box ι))
    (he : ∀ j, ∀ v ∈ box ι, ‖e j v‖ ≤ 2 * α * r j) :
    ∃ v ∈ box ι, ∀ j, v (j+1) = (fun i => gain (μ i) (r j) * v j i) + e j v := by
  let f (v : ℕ → ι → ℂ) (j : ℕ) (i : ι) :=
    if (μ i).re < 0 then
      match j with
      | 0 => 0
      | k+1 => gain (μ i) (r k) * v k i + e k v i
    else (v (j+1) i - e j v i) / gain (μ i) (r j)
  have cf : ContinuousOn f (box ι) := by
    refine continuousOn_pi.mpr fun j => continuousOn_pi.mpr fun i => ?_
    have cv (k : ℕ) : ContinuousOn (fun v : ℕ → ι → ℂ => v k i) (box ι) :=
      ((continuous_apply i).comp (continuous_apply k)).continuousOn
    have ce (k : ℕ) := continuousOn_pi.mp (hc k) i
    by_cases hi : (μ i).re < 0
    · cases j with
      | zero => simp only [f, ite_eq_left hi]; exact continuousOn_const
      | succ k =>
        simp only [f, ite_eq_left hi]
        exact (continuousOn_const.mul (cv k)).add (ce k)
    · simp only [f, ite_eq_right hi]
      exact ((cv (j+1)).sub (ce j)).div_const _
  have mf : MapsTo f (box ι) (box ι) := by
    intro v hv
    refine mem_box.mpr fun j => (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    have hx (j : ℕ) := (norm_le_pi_norm (v j) i).trans (mem_box.mp hv j)
    have hy (j : ℕ) := (norm_le_pi_norm (e j v) i).trans (he j v hv)
    by_cases hi : (μ i).re < 0
    · cases j with
      | zero => simp [f,hi]
      | succ k =>
        simp only [f, ite_eq_left hi]
        exact forward_bound (hs k i) hi (hx k) (hy k)
    · simp only [f, ite_eq_right hi]
      exact backward_bound ha (hr j) (hs j i) (le_of_not_gt hi) (hx _) (hy _)
  obtain ⟨v,hv,eq⟩ := box_fixed cf mf
  refine ⟨v,hv,fun j => ?_⟩
  funext i
  change v (j+1) i = gain (μ i) (r j) * v j i + e j v i
  have e1 (k : ℕ) : f v k i = v k i := congrFun (congrFun eq k) i
  by_cases hi : (μ i).re < 0
  · simpa only [f,ite_eq_left hi] using (e1 (j+1)).symm
  · have e2 := e1 j
    simp only [f, ite_eq_right hi] at e2
    have hne := norm_pos_iff.mp (gain_pos ha (hr j) (hs j i) (le_of_not_gt hi))
    rw [div_eq_iff hne, sub_eq_iff_eq_add, mul_comm] at e2
    exact e2

end Kdv.Proof.ProfileLift
