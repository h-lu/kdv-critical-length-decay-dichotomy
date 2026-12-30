module

public import KdvSolution.Proof.Trajectories

/-!
# Uniqueness for a continuous scalar change of time
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → E} {x y : ℝ → E} {a b t : ℝ} {s u : Set ℝ}

theorem variable_speed_unique {g : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContinuousOn g (Icc a b))
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (g t • f (x t)) (Icc a b) t)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (g t • f (y t)) (Icc a b) t)
    (he : x a = y a) : EqOn x y (Icc a b) := by
  have cx : ContinuousOn x (Icc a b) := fun t ht => (hx t ht).continuousWithinAt
  have cy : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  obtain ⟨r,hr⟩ := isCompact_Icc.exists_bound_of_continuousOn cx
  obtain ⟨s,hs⟩ := isCompact_Icc.exists_bound_of_continuousOn cy
  obtain ⟨K,hK⟩ := ball_lipschitz hf (max r s)
  let L : NNReal := ⟨max B 0,le_max_right _ _⟩
  have hl (t : ℝ) (ht : t ∈ Ico a b) :
      LipschitzOnWith (L*K) (fun u => g t • f u) (Metric.closedBall 0 (max r s)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [dist_eq_norm,← smul_sub,norm_smul,← dist_eq_norm,NNReal.coe_mul,mul_assoc]
    exact mul_le_mul ((hB t (Ico_subset_Icc_self ht)).trans (le_max_left _ _))
      (hK.dist_le_mul u hu v hv) dist_nonneg L.coe_nonneg
  refine ODE_solution_unique_of_mem_Icc_right (s:=fun _ => Metric.closedBall 0 (max r s))
    (v:=fun t u => g t • f u) hl cx
    (fun t ht => (hx t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) ?_ cy
    (fun t ht => (hy t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) ?_ he
  · intro t ht
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hr t (Ico_subset_Icc_self ht)).trans (le_max_left _ _)
  intro t ht
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (hs t (Ico_subset_Icc_self ht)).trans (le_max_right _ _)

end Kdv.Proof
