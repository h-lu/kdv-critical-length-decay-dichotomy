module

public import KdvSolution.Proof.BoundedIVP
public import KdvSolution.Proof.RotateCurve

/-!
# The unrotated center ODE on the prescribed time interval
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm

variable {N : ℕ} (q : NormalForm N)
variable {T r C A : ℝ} {z : Z N} {w : Stable N} {y : ℝ → Z N}

structure CenterPath (T A : ℝ) (z : Z N) (y : ℝ → Z N) : Prop where
  solves : Approximation q.m T z y
  bounded : ∀ s ∈ Icc (0:ℝ) T, ‖y s‖ ≤ 2 * ‖z‖
  near : ∀ s ∈ Icc (0:ℝ) T, ‖y s - R s z‖ ≤ A * ‖z‖ ^ 2

theorem center_exists (hT : 0 < T) :
    ∃ r > 0, ∃ A > 0, ∀ z : Z N, ‖z‖ ≤ r → ∃ y, q.CenterPath T A z y := by
  obtain ⟨C,hC,hb⟩ := q.slow_bound
  have ha : AnalyticAt ℝ q.slowField 0 := (q.k₂.analytic 0).add (q.k₃.analytic 0)
  obtain ⟨K,s,hs,hl⟩ := ha.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨b,hb',hs'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  refine ⟨min (min (1/2) (b/2)) (1/(4*C*T)),by positivity,4*C*T,by positivity,?_⟩
  intro z hz
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hz
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₁
  have hK := hl.mono ((Metric.closedBall_subset_closedBall (show 2 * ‖z‖ ≤ b by linarith)).trans hs')
  have hL (x : Z N) (hx : ‖x‖ ≤ 2 * ‖z‖) : ‖q.slowField x‖ ≤ C*(2*‖z‖)^2 := by
    refine (hb x (by linarith)).trans ?_
    gcongr
  have hm : C * (2 * ‖z‖)^2 * T ≤ 2 * ‖z‖ - ‖z‖ := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*C*T)).mp h₂
    linarith [mul_le_mul_of_nonneg_right h (norm_nonneg z)]
  obtain ⟨x,hx,h⟩ := bounded_ivp hT.le (by positivity) (by positivity) hK hL hm
  refine ⟨fun s => R s (x s),⟨by simp [hx,rotate_zero q.crit],?_⟩,?_,?_⟩
  · exact fun s hs => q.rotate_path (h s hs).1
  · intro s hs
    rw [norm_rotate q.crit]
    exact (h s hs).2.1
  · intro s hs
    have he : R s (x s) - R s z = R s (x s - z) := (map_sub (rotation q.crit s) _ _).symm
    rw [he,norm_rotate q.crit]
    refine (h s hs).2.2.trans ?_
    linarith [mul_le_mul_of_nonneg_left hs.2 (show 0 ≤ C*(2*‖z‖)^2 by positivity)]

variable {q}

theorem CenterPath.cont (h : q.CenterPath T A z y) : ContinuousOn y (Icc 0 T) :=
  fun s hs => (h.solves.2 s hs).continuousWithinAt

theorem CenterPath.dv (h : q.CenterPath T A z y) {s : ℝ} (hs : s ∈ Icc (0:ℝ) T) :
    HasDerivWithinAt y (q.field (y s)) (Icc 0 T) s := h.solves.2 s hs

end Kdv.Proof.NormalForm
