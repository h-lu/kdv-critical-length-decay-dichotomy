module

public import KdvSolution.Proof.LogMesh

/-!
# Quantitative amplification of errors in the cubic comparison flow
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm


variable {N : ℕ} {T s t a b ε r C : ℝ} {u v : State N} {z : Z N} {w : Stable N}
  {q : NormalForm N}
variable (q : NormalForm N)

theorem Φ_lipschitz :
    ∃ B > 0, ∀ r : ℝ, ∀ x y : Z N, ‖x‖ ≤ r → ‖y‖ ≤ r → ∀ s ≥ 0,
      ‖q.Φ s x - q.Φ s y‖ ≤ ‖x-y‖ * Real.exp (B*r^2*s) := by
  obtain ⟨B,hB,h⟩ := q.k₃_lip
  refine ⟨B,hB,fun r x y hx hy s hs => ?_⟩
  let K : NNReal := ⟨B*r^2,by positivity⟩
  let W := Metric.closedBall (0:Z N) r
  have hl : LipschitzOnWith K q.m.K₃ W := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz v hv
    rw [dist_eq_norm,dist_eq_norm]
    exact h r z v (by simpa [W] using hz) (by simpa [W] using hv)
  have hm (z : Z N) (hz : ‖z‖ ≤ r) : MapsTo (fun t => q.Φ t z) (Icc 0 s) W := by
    intro t ht
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (q.Φ_norm ht.1 _).trans hz)
  have ha := ((q.Φ_path x).mono Icc_subset_Ici_self).bound
    ((q.Φ_path y).mono Icc_subset_Ici_self) hl (hm x hx) (hm y hy) (right_mem_Icc.mpr hs)
  rwa [dist_eq_norm,dist_eq_norm,q.Φ_zero,q.Φ_zero,sub_zero] at ha

theorem Φ_weight (test : DoubleTest N) (ht : 0 < T) (hs : 0 ≤ s) (x : Z N) :
    s * ‖q.Φ (s*T) x‖^2 ≤ q.radius^2/T := by
  rw [le_div_iff₀ ht]
  rcases hs.eq_or_lt with hs|hs
  · rw [← hs,zero_mul,zero_mul]; positivity
  have hp : 0 < s*T := by positivity
  have h := pow_le_pow_left₀ (norm_nonneg _) ((q.Φ_sup test hp).1 (mem_range_self x)) 2
  rw [div_pow,Real.sq_sqrt hp.le,le_div_iff₀ hp] at h
  linarith

theorem exp_power {x : ℝ} {P : ℕ} {b : ℝ}
    (hx : 1 ≤ x) (hb : 0 ≤ b) (hP : 2*b ≤ P) :
    Real.exp (b/x) ≤ ((x+1)/x)^P := by
  have hp : 0 < x := by linarith
  have ht := LogMesh.step_pos hp
  have hl := (inv_le_comm₀ ht (by positivity)).mp (LogMesh.inverse_step hp).2
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,Real.log_pow,
    Real.log_div (by positivity) hp.ne']
  change _ ≤ (P:ℝ)*LogMesh.step x
  apply le_trans (b:=2*b*(x+1)⁻¹)
  · rw [← div_eq_mul_inv,div_le_div_iff₀ hp (by positivity)]
    nlinarith
  exact mul_le_mul hP hl (by positivity) (by positivity)

theorem Φ_factor {T M : ℝ} (ht : 0 < T) (hM : 0 < M) :
    ∃ P : ℕ, ∀ s : ℝ, 1 ≤ s → ∀ x y : Z N, s*‖x‖^2 ≤ M → s*‖y‖^2 ≤ M →
      ‖q.Φ T x - q.Φ T y‖ ≤ ‖x-y‖ * ((s+1)/s)^P := by
  obtain ⟨B,hB,h⟩ := q.Φ_lipschitz
  obtain ⟨P,hP⟩ := exists_nat_gt (2*(B*M*T))
  refine ⟨P,fun s hs x y hx hy => ?_⟩
  have hp : 0 < s := by linarith
  have hm (z : Z N) (hz : s*‖z‖^2 ≤ M) : ‖z‖ ≤ Real.sqrt (M/s) :=
    (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr ((le_div_iff₀ hp).mpr (by linarith))
  apply (h _ x y (hm _ hx) (hm _ hy) T ht.le).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.sq_sqrt (by positivity),show B*(M/s)*T=B*M*T/s by ring]
  exact exp_power hs (by positivity) hP.le

end Kdv.Proof.NormalForm
