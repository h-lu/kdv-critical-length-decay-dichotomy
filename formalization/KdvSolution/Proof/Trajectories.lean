module

public import KdvSolution.Proof.BoundedIVP

/-!
# Uniqueness and stability of autonomous trajectories on arbitrary compact intervals
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → E} {x y : ℝ → E} {a b t : ℝ} {s u : Set ℝ}

def Tracks (f : E → E) (x : ℝ → E) (s : Set ℝ) :=
  ∀ t ∈ s, HasDerivWithinAt x (f (x t)) s t

theorem ball_lipschitz (hf : ContDiff ℝ 1 f) (r : ℝ) :
    ∃ K, LipschitzOnWith K f (Metric.closedBall 0 r) :=
  hf.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)

namespace Tracks

section
omit [FiniteDimensional ℝ E]

theorem cont (hx : Tracks f x s) : ContinuousOn x s := fun t ht => (hx t ht).continuousWithinAt

theorem mono (hx : Tracks f x s) (hu : u ⊆ s) : Tracks f x u :=
  fun t ht => (hx t (hu ht)).mono hu

theorem right (hx : Tracks f x (Icc a b)) (ht : t ∈ Ico a b) :
    HasDerivWithinAt x (f (x t)) (Ici t) t :=
  (hx t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

theorem left (hx : Tracks f x (Icc a b)) (ht : t ∈ Ioc a b) :
    HasDerivWithinAt x (f (x t)) (Iic t) t :=
  (hx t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ht)

theorem common_ball (hx : Tracks f x (Icc a b)) (hy : Tracks f y (Icc a b)) :
    ∃ r : ℝ, MapsTo x (Icc a b) (Metric.closedBall 0 r) ∧
      MapsTo y (Icc a b) (Metric.closedBall 0 r) := by
  obtain ⟨r,hr⟩ := isCompact_Icc.exists_bound_of_continuousOn hx.cont
  obtain ⟨s,hs⟩ := isCompact_Icc.exists_bound_of_continuousOn hy.cont
  refine ⟨max r s,?_,?_⟩
  · intro t ht
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hr t ht).trans (le_max_left _ _)
  intro t ht
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (hs t ht).trans (le_max_right _ _)

end

theorem unique (hx : Tracks f x (Icc a b)) (hy : Tracks f y (Icc a b))
    (hf : ContDiff ℝ 1 f) (he : x a = y a) : EqOn x y (Icc a b) := by
  obtain ⟨r,hr,hs⟩ := hx.common_ball hy
  obtain ⟨K,hK⟩ := ball_lipschitz hf r
  exact ODE_solution_unique_of_mem_Icc_right (s:=fun _ => Metric.closedBall 0 r) (v:=fun _ => f)
    (fun _ _ => hK) hx.cont (fun _ ht => hx.right ht) (fun _ ht => hr (Ico_subset_Icc_self ht))
    hy.cont (fun _ ht => hy.right ht) (fun _ ht => hs (Ico_subset_Icc_self ht)) he

theorem backward (hx : Tracks f x (Icc a b)) (hy : Tracks f y (Icc a b))
    (hf : ContDiff ℝ 1 f) (he : x b = y b) : EqOn x y (Icc a b) := by
  obtain ⟨r,hr,hs⟩ := hx.common_ball hy
  obtain ⟨K,hK⟩ := ball_lipschitz hf r
  exact ODE_solution_unique_of_mem_Icc_left (s:=fun _ => Metric.closedBall 0 r) (v:=fun _ => f)
    (fun _ _ => hK) hx.cont (fun _ ht => hx.left ht) (fun _ ht => hr (Ioc_subset_Icc_self ht))
    hy.cont (fun _ ht => hy.left ht) (fun _ ht => hs (Ioc_subset_Icc_self ht)) he

theorem forward (hx : Tracks f x (Ici a)) (hy : Tracks f y (Ici a))
    (hf : ContDiff ℝ 1 f) (he : x a = y a) : EqOn x y (Ici a) := by
  intro t ht
  exact (hx.mono Icc_subset_Ici_self).unique (hy.mono Icc_subset_Ici_self) hf he
    (right_mem_Icc.mpr ht)

omit [FiniteDimensional ℝ E] in
theorem bound (hx : Tracks f x (Icc a b)) {K : NNReal} {B : Set E}
    (hy : Tracks f y (Icc a b)) (hl : LipschitzOnWith K f B)
    (hr : MapsTo x (Icc a b) B) (hs : MapsTo y (Icc a b) B) (ht : t ∈ Icc a b) :
    dist (x t) (y t) ≤ dist (x a) (y a) * Real.exp (K * (t - a)) :=
  dist_le_of_trajectories_ODE_of_mem (s:=fun _ => B) (v:=fun _ => f)
    (fun _ _ => hl) hx.cont (fun _ ht => hx.right ht) (fun _ ht => hr (Ico_subset_Icc_self ht))
    hy.cont (fun _ ht => hy.right ht) (fun _ ht => hs (Ico_subset_Icc_self ht)) le_rfl t ht
end Tracks

end Kdv.Proof
