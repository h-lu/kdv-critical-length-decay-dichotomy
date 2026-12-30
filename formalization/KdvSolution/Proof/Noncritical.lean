module

public import KdvSolution.Proof.StableDecay
public import KdvSolution.Proof.Dependence

/-!
# Small-data stability away from the critical lengths
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {L : ℝ}

theorem stable_time (hL : 0 < L) (hout : ∀ N, Critical N → L ≠ len N) :
    ∃ T > 0, ‖(maximal hL ℝ).S T‖ < 1 := by
  obtain ⟨C,hC,ω,hω,h⟩ := decay_complement hL
  obtain ⟨T,hT,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((exp_tends (C:=C) hω).eventually (gt_mem_nhds zero_lt_one))).exists
  exact ⟨T,hT,lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _
    (show 0 ≤ C * Real.exp (-ω * T) by positivity) fun x => h T hT.le x
      (complementary_noncritical hL hout _)) hb⟩

theorem stable_ball (hL : 0 < L) {T : ℝ} (hT : 0 < T) (hl : ‖(maximal hL ℝ).S T‖ < 1) :
    ∃ ε > 0, ∃ C > 0, ∃ ω > 0, ∀ x, ‖x‖ ≤ ε → ∀ t ≥ 0,
      ‖flow hL x t‖ ≤ C * Real.exp (-ω * t) * ‖x‖ := by
  let A := (maximal hL ℝ).S T
  let r := (1+‖A‖)/2
  have hr : r ∈ Ioo (0:ℝ) 1 := ⟨by unfold r; positivity,by unfold r A; linarith⟩
  have hb := (flow_deriv hL hT.le).isLittleO.bound
    (show 0 < r - ‖A‖ by unfold r A; linarith)
  simp only [flow_zero_data hL hT.le,sub_zero] at hb
  obtain ⟨ε,hε,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hb
  have hs : ∀ x ∈ {x : H L ℝ | ‖x‖ ≤ ε}, ‖flow hL x T‖ ≤ r * ‖x‖ := by
    intro x hx
    have hh : ‖flow hL x T - A x‖ ≤ (r - ‖A‖) * ‖x‖ :=
      he (show x ∈ Metric.closedBall 0 ε by rwa [Metric.mem_closedBall,dist_zero_right])
    linarith [A.le_opNorm x,norm_le_norm_sub_add (flow hL x T) (A x)]
  obtain ⟨C,hC,ω,hω,h⟩ := exp_decay (flow hL) {x : H L ℝ | ‖x‖ ≤ ε}
    (flow_zero hL) (fun x _ ht => flow_noninc hL x ht)
    (fun x _ hs _ ht => flow_add hL x hs ht)
    (fun x hx _ ht => (flow_noninc hL x ht).trans hx) hT hr hs
  exact ⟨ε,hε,C,hC,ω,hω,fun x hx t ht => h t ht x hx⟩

end Kdv.Proof
