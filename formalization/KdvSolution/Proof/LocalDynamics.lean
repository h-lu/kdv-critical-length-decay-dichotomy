module

public import KdvSolution.Proof.Regime

/-!
# Canonical small coordinates, their continuity, and exact one-period evolution
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm.Regime


variable {N : ℕ} {T s t a b ε r C : ℝ} {u v : State N} {z : Z N} {w : Stable N}
  {q : NormalForm N}
variable (g : q.Regime T)

theorem pos : 0 < g.ε := g.chart.pos
include g in
theorem hT : 0 < T := good_pos q.crit g.good

theorem in_ball (hu : ‖u‖ ≤ g.ε) (ht : 0 ≤ t) : ‖q.U u t‖ ≤ g.ε :=
  (flow_noninc q.length _ ht).trans hu

def zc (u : State N) := if h : ‖u‖ ≤ g.ε then (g.chart.chart u h).choose else 0
def wc (u : State N) :=
  if h : ‖u‖ ≤ g.ε then (g.chart.chart u h).choose_spec.choose else 0

theorem decomp (hu : ‖u‖ ≤ g.ε) : Decomposes q.m u (g.zc u) (g.wc u) := by
  rw [zc,wc,dite_eq_left hu,dite_eq_left hu]
  exact (g.chart.chart u hu).choose_spec.choose_spec.2.1

theorem assembles (hu : ‖u‖ ≤ g.ε) : q.reassemble (g.zc u) (g.wc u) = u :=
  (show u = q.reassemble _ _ from g.decomp hu).symm

theorem small (hu : ‖u‖ ≤ g.ε) : ‖g.zc u‖+‖g.wc u‖ < g.r := by
  rw [zc,wc,dite_eq_left hu,dite_eq_left hu]
  exact (g.chart.chart u hu).choose_spec.choose_spec.1

theorem size (hu : ‖u‖ ≤ g.ε) : ‖g.zc u‖ + ‖g.wc u‖ ≤ 4*‖u‖ :=
  g.chart.size (g.small hu) (g.decomp hu)

theorem center_le (hu : ‖u‖ ≤ g.ε) : ‖g.zc u‖ ≤ 4*‖u‖ :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (g.size hu)

theorem stable_le (hu : ‖u‖ ≤ g.ε) : ‖g.wc u‖ ≤ 4*‖u‖ :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans (g.size hu)

theorem center_one (hu : ‖u‖ ≤ g.ε) : ‖g.zc u‖ ≤ 1 := by linarith [g.center_le hu,g.eps]

theorem read (hu : ‖u‖ ≤ g.ε) (hz : ‖z‖ + ‖w‖ < g.r) (he : Decomposes q.m u z w) :
    g.zc u = z ∧ g.wc u = w :=
  g.chart.compare hu hz he (g.small hu) (g.decomp hu)

theorem coord_dist (hu : ‖u‖ ≤ g.ε) (hv : ‖v‖ ≤ g.ε) :
    ‖g.zc u - g.zc v‖ + ‖g.wc u - g.wc v‖ ≤ 4 * ‖u-v‖ := by
  have hh := g.chart.inverse (g.zc u) (g.zc v)
    (by linarith [g.small hu,norm_nonneg (g.wc u)]) (by linarith [g.small hv,norm_nonneg (g.wc v)])
    (g.wc u) (g.wc v)
  rwa [g.assembles hu,g.assembles hv] at hh

theorem coord_cont : ContinuousOn g.zc (Metric.closedBall 0 g.ε) := by
  suffices LipschitzOnWith 4 g.zc (Metric.closedBall 0 g.ε) from this.continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [Metric.mem_closedBall,dist_zero_right] at hu hv
  rw [dist_eq_norm,dist_eq_norm]
  push_cast
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (g.coord_dist hu hv)

theorem next_step (hu : ‖u‖ ≤ g.ε) :
    ∃ y, q.StepControl g.hT g.C (g.zc u) (g.wc u) y (g.zc (q.U u T)) (g.wc (q.U u T)) := by
  obtain ⟨y,p,v,hy⟩ := g.step _ _ ((g.size hu).trans (by linarith))
  have he : q.actual (g.zc u) (g.wc u) T = q.U u T := by rw [actual,g.assembles hu]
  have ht := g.in_ball hu g.hT.le
  have hs := hy.small
  have hd := hy.decomp
  rw [he] at hs hd
  obtain ⟨h1,h2⟩ := g.read ht (by linarith [g.chart.gap,g.pos]) hd
  rw [h1,h2]
  exact ⟨y,hy⟩

theorem actual_eq (hu : ‖u‖ ≤ g.ε) : q.actual (g.zc u) (g.wc u) = q.U u := by
  rw [actual,g.assembles hu]

theorem center_delta (hu : ‖u‖ ≤ g.ε) :
    ‖u - (g.zc u:State N)‖ ≤ g.C * (4*‖u‖)^2 + ‖g.wc u‖ := by
  have he : u - (g.zc u:State N) = q.remW (g.zc u) + (g.wc u:State N) := by
    have h := g.assembles hu
    rw [reassemble,q.W_eq,add_assoc] at h
    exact sub_eq_iff_eq_add'.mpr h.symm
  rw [he]
  apply (norm_add_le _ _).trans
  exact add_le_add ((g.rem _ (g.center_one hu)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (g.center_le hu) _) g.positive.le)) le_rfl

end Kdv.Proof.NormalForm.Regime
