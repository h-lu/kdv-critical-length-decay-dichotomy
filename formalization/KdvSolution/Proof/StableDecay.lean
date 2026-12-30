module

public import KdvSolution.Proof.StrictDecay
public import KdvSolution.Proof.NoIsometry
public import KdvSolution.Proof.Exponential
public import KdvSolution.Proof.Dimension

/-!
# Uniform exponential stability on the full complementary subspace
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {L : ℝ} {N : ℕ}

theorem decay_complement (hL : 0 < L) :
    ∃ C > 0, ∃ ω > 0, ∀ t ≥ 0, ∀ x : H L ℝ, complexify L x ∈ complement L →
      ‖(maximal hL ℝ).S t x‖ ≤ C * Real.exp (-ω * t) * ‖x‖ := by
  let A := maximal hL ℂ
  have hi := complement_invariant hL
  obtain ⟨T,hT,r,hr,hs⟩ :=
    A.strict_on (time_one_compact hL) (complement_closed L) hi (no_isometry hL)
  obtain ⟨C,hC,ω,hω,h⟩ := exp_decay (fun x t => A.S t x) (complement L : Set (H L ℂ))
    A.S_zero (fun x t _ => A.S_contract t x)
    (fun x s hs t ht => by rw [add_comm,A.S_add ht hs])
    (fun x hx t ht => hi t ht x hx) hT hr hs
  refine ⟨C,hC,ω,hω,fun t ht x hx => ?_⟩
  have he : A.S t (complexify L x) = complexify L ((maximal hL ℝ).S t x) :=
    S_post hL Complex.ofRealCLM ht x
  have hh := h t ht _ hx
  rwa [he,norm_complexify,norm_complexify] at hh

theorem stable_decay (hN : Critical N) :
    ∃ C > 0, ∃ ω > 0, ∀ t ≥ 0, ∀ w : Stable N,
      ‖semi hN t (w:State N)‖ ≤ C * Real.exp (-ω * t) * ‖w‖ := by
  obtain ⟨C,hC,ω,hω,h⟩ := decay_complement (len_pos hN)
  exact ⟨C,hC,ω,hω,fun t ht w => h t ht w (complementary_stable hN w)⟩

theorem split (hN : Critical N) : LinearSplit N (semi hN) :=
  ⟨fun t z => ⟨norm_rotate hN t z,rotate_period hN t z⟩,
    fun _ ht => S_mode hN ht,fun _ ht => S_stable hN ht,stable_decay hN⟩

theorem good (hN : Critical N) : ∃ T, GoodPeriod N T := by
  obtain ⟨C,hC,ω,hω,h⟩ := stable_decay hN
  have hP := period_pos hN
  have ht : Tendsto (fun n : ℕ => (n:ℝ) * period N) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hP
  obtain ⟨n,hn,hb⟩ := ((eventually_gt_atTop (0:ℕ)).and (((exp_tends (C:=C) hω).comp ht).eventually
    (gt_mem_nhds (show 0 < 1 / ((4:ℕ) : ℝ) by positivity)))).exists
  exact ⟨_,⟨n,hn,rfl⟩,semi hN,generation (len_pos hN) ℝ,C * Real.exp (-ω*(n*period N)),
    ⟨by positivity,hb⟩,h _ (by positivity)⟩

end Kdv.Proof
