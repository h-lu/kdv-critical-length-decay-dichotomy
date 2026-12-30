module

public import KdvSolution.Proof.LiftedPath

/-!
# Size of exact and approximate inputs to the linear solution operator
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {T L : ℝ}

theorem l1_bounded {E : Type} [NormedAddCommGroup E] {p : Lp E 1 (interval T)}
    {C : ℝ} (hT : 0 ≤ T) (hb : ∀ᵐ s ∂interval T, ‖p s‖ ≤ C) : ‖p‖ ≤ T * C := by
  rw [L1.norm_eq_integral_norm]
  apply (integral_mono_ae (L1.integrable_coeFn p).norm (integrable_const C) hb).trans_eq
  rw [as_intervalIntegral hT,intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem input_size (hL : 0 < L) (hT : 0 < T) :
    ∃ K > 0, ∀ x, ‖x‖ ≤ 1 → ‖input hL hT x‖ ≤ K * ‖x‖ := by
  obtain ⟨k,hk⟩ := input_bound hL hT zero_lt_one
  have hz : input hL hT 0 = 0 :=
    (input_of_fixed (z:=0) hL hT (by simp)).symm
  refine ⟨(k:ℝ)+1,by positivity,fun x hx => ?_⟩
  have hb' := hk.dist_le_mul x (show x ∈ Metric.closedBall 0 1 by
    rwa [Metric.mem_closedBall,dist_zero_right]) 0 (Metric.mem_closedBall_self zero_le_one)
  rw [hz,dist_zero_right,dist_zero_right] at hb'
  linarith [norm_nonneg x]

theorem input_fixed (hL : 0 < L) (hT : 0 < T) (x : H L ℝ) :
    (input hL hT x).2 = nonlinear hL hT (input hL hT x) (input hL hT x) := by
  have h := (on_window hL hT x).fixed hT
  rwa [input_unique _ hT] at h

namespace NormalForm
variable {N : ℕ} (q : NormalForm N)

theorem reassemble_size :
    ∃ C > 0, ∀ z : Z N, ‖z‖ ≤ 1 → ∀ w, ‖q.reassemble z w‖ ≤ C*(‖z‖+‖w‖) := by
  obtain ⟨C,hC,hb⟩ := q.W_bound
  refine ⟨C+1,by positivity,fun z hz w => ?_⟩
  refine (norm_add_le _ _).trans ?_
  have h := hb z hz
  rw [pow_one] at h
  change ‖Kdv.W q.m z‖ + ‖w‖ ≤ _
  linarith [norm_nonneg z,mul_nonneg hC.le (norm_nonneg w)]

theorem exact_size (hT : 0 < T) :
    ∃ r > 0, ∃ C > 0, ∀ z : Z N, ∀ w : Stable N, ‖z‖ + ‖w‖ ≤ r →
      ‖input q.length hT (q.reassemble z w)‖ ≤ C*(‖z‖+‖w‖) := by
  obtain ⟨K,hK,hb⟩ := input_size q.length hT
  obtain ⟨C,hC,hc⟩ := q.reassemble_size
  refine ⟨min 1 (1/C),by positivity,K*C,by positivity,fun z w hw => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hw
  have he := hc z (by linarith [norm_nonneg w]) w
  rw [mul_assoc]
  exact (hb _ (he.trans (by simpa [mul_comm] using (le_div_iff₀ hC).mp h₂))).trans
    (mul_le_mul_of_nonneg_left he hK.le)

theorem lifted_size (hT : 0 < T) :
    ∃ C > 0, ∀ {z : Z N} {A : ℝ} {y}, ∀ h : q.CenterPath T A z y, ‖z‖ ≤ 1/2 →
      ‖h.data‖ ≤ C*‖z‖ := by
  obtain ⟨C,hC,hc⟩ := q.W_bound
  obtain ⟨B,hB,hb⟩ := q.force_defect_bound.mono (show 1 ≤ 2 by decide)
  refine ⟨C+2*T*B,by positivity,?_⟩
  intro z A y h hz
  rw [Prod.norm_def]
  apply max_le
  · have hh := hc z (by linarith)
    rw [pow_one] at hh
    change ‖Kdv.W q.m z‖ ≤ _
    linarith [show 0 ≤ 2*T*B*‖z‖ by positivity]
  apply le_trans (b:=T * (B * (2*‖z‖)))
  · apply l1_bounded hT.le
    filter_upwards [h.lift.forcing.coeFn_toL1,ae_closed T] with s hs ht
    change ‖(h.lift.forcing.toL1 _) s‖ ≤ _
    rw [hs]
    have hv := h.bounded s ht
    have hh := hb (y s) (by linarith)
    rw [pow_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hv hB.le)
  linarith [mul_nonneg hC.le (norm_nonneg z)]

theorem discrepancy_size (hT : 0 < T) :
    ∃ B > 0, ∀ {z : Z N} {A : ℝ} {y}, ∀ h : q.CenterPath T A z y, ‖z‖ ≤ 1/2 →
      ‖h.data.2 - nonlinear q.length hT h.data h.data‖ ≤ B * ‖z‖^4 := by
  obtain ⟨C,hC,hc⟩ := q.defect_bound
  refine ⟨T*C*16,by positivity,?_⟩
  intro z A y h hz
  rw [show T*C*16*‖z‖^4 = T*(C*(2*‖z‖)^4) by ring]
  apply l1_bounded hT.le
  filter_upwards [h.discrepancy hT,ae_closed T] with s hs ht
  rw [hs]
  have hv := h.bounded s ht
  apply (hc (y s) (by linarith)).trans
  gcongr

end NormalForm

end Kdv.Proof
