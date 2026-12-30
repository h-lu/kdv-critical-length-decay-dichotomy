module

public import KdvSolution.Proof.EnvelopeLower

/-!
# Bounded reached sets, their exact suprema and two-sided approximations
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm


variable {N : ℕ} {T s t a b ε r C : ℝ} {u v : State N} {z : Z N} {w : Stable N}
  {q : NormalForm N}
variable {lo hi : ℝ}

theorem reached_bound (q : NormalForm N) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (reached q.U r t).Nonempty ∧ Bornology.IsBounded (reached q.U r t) ∧
    (rescaled q.U r t).Nonempty ∧ Bornology.IsBounded (rescaled q.U r t) ∧
    IsLUB (norm '' reached q.U r t) (worst q.U r t) := by
  have hn : (reached q.U r t).Nonempty :=
    (Metric.nonempty_closedBall.mpr hr).image _
  have hs : reached q.U r t ⊆ Metric.closedBall (0:State N) r := by
    rintro y ⟨x,hx,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right] at hx ⊢
    exact (flow_noninc q.length _ ht).trans hx
  have hm : rescaled q.U r t ⊆ Metric.closedBall (0:State N) (Real.sqrt t*r) := by
    rintro y ⟨x,hx,rfl⟩
    have hh := hs hx
    rw [Metric.mem_closedBall,dist_zero_right] at hh ⊢
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg t)
  refine ⟨hn,Metric.isBounded_closedBall.subset hs,hn.image _,
    Metric.isBounded_closedBall.subset hm,isLUB_csSup (hn.image _) ⟨r,?_⟩⟩
  rintro _ ⟨x,hx,rfl⟩
  simpa only [Metric.mem_closedBall,dist_zero_right] using hs hx

theorem scaled_lub (q : NormalForm N) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    IsLUB (norm '' rescaled q.U r t) (Real.sqrt t * worst q.U r t) := by
  have he : norm '' rescaled q.U r t =
      (Real.sqrt t * ·) '' (norm '' reached q.U r t) := by
    rw [rescaled,image_image,image_image]
    simp only [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [he]
  exact IsLUB.mul_left (Real.sqrt_nonneg t) (q.reached_bound hr ht).2.2.2.2

theorem limit_compact (he : Extrema q.m lo hi) : IsCompact (limitSet q.Φ) :=
  (q.K_compact he).image (M N).subtypeL.continuous

theorem limit_max (he : Extrema q.m lo hi) :
    IsGreatest (norm '' limitSet q.Φ) q.radius := by
  obtain ⟨z,hz,h⟩ := (q.max_frontier he).1
  refine ⟨⟨_,⟨_,(q.K_compact he).isClosed.frontier_subset hz,rfl⟩,h⟩,?_⟩
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  exact q.norm_K he hz

theorem match_sets (he : Extrema q.m lo hi) (hr : 0 ≤ r) (ht : 0 ≤ t) (hc : 0 ≤ C)
    (hu : ∀ x ∈ rescaled q.U r t, ∃ y ∈ limitSet q.Φ, dist x y ≤ C)
    (hl : ∀ y ∈ limitSet q.Φ, ∃ x ∈ rescaled q.U r t, dist y x ≤ C) :
    Metric.hausdorffDist (rescaled q.U r t) (limitSet q.Φ) ≤ C ∧
      |Real.sqrt t * worst q.U r t - q.radius| ≤ C := by
  have hm := limit_max he
  have hw := q.scaled_lub hr ht
  refine ⟨Metric.hausdorffDist_le_of_mem_dist hc hu hl,abs_le.mpr ⟨?_,?_⟩⟩
  · obtain ⟨y,hy,heq⟩ := hm.1
    obtain ⟨x,hx,hd⟩ := hl y hy
    have hh : ‖x‖ ≤ _ := hw.1 (mem_image_of_mem _ hx)
    rw [dist_eq_norm] at hd
    linarith [norm_le_norm_sub_add y x]
  rw [sub_le_iff_le_add]
  apply hw.2
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,hd⟩ := hu x hx
  have hh : ‖y‖ ≤ _ := hm.2 (mem_image_of_mem _ hy)
  rw [dist_eq_norm] at hd
  linarith [norm_le_norm_sub_add x y]

end Kdv.Proof.NormalForm
