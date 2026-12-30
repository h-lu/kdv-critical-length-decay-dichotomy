module

public import KdvSolution.Proof.TrackingData

/-!
# Comparison in the neutral directions before the stopping time
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm.Regime.Tracking


variable {N : ℕ} {T s t a b ε r C : ℝ} {u v : State N} {z : Z N} {w : Stable N}
  {q : NormalForm N}
variable {g : q.Regime T} (d : g.Tracking) {n : ℕ}

def refState (u : State N) := graphPoint d.γ (Q N u)
def error (u : State N) (n : ℕ) :=
  ‖q.U u (n*T) - q.U (d.refState u) (n*T) - (u-d.refState u)‖
def budget (u : State N) (n : ℕ) :=
  4*d.L*gap d.γ u*((n:ℝ)*gap d.γ u + 2*d.C*‖u‖*(1-η n))

theorem ref_bound (hu : ‖u‖ ≤ d.e) (n : ℕ) :
    ‖q.U (d.refState u) (n*T)‖ ≤ d.C*η n*‖u‖ :=
  d.germ.close (hu.trans d.graph.le) n

theorem budget_cap (hu : ‖u‖ ≤ d.e) (hn : (n:ℝ)*gap d.γ u ≤ d.δ) :
    d.budget u n ≤ gap d.γ u/4 := by
  have hc := d.germ.constant
  have ha := d.lp
  have h := mul_le_mul_of_nonneg_left (add_le_add hn
    ((mul_le_of_le_one_right (by positivity : 0 ≤ 2*d.C*‖u‖)
      (sub_le_self _ (eta_pos n).le)).trans (mul_le_mul_of_nonneg_left hu (by positivity))))
      (show 0 ≤ 4*d.L by positivity)
  unfold budget
  linarith [mul_le_mul_of_nonneg_right (h.trans d.err) (gap_nn d.γ u)]

theorem approx_step (hu : ‖u‖ ≤ d.e) (n : ℕ) :
    d.error u (n+1) ≤ d.error u n +
      d.L*(‖q.U u (n*T)‖+‖q.U (d.refState u) (n*T)‖)*
        ‖q.U u (n*T)-q.U (d.refState u) (n*T)‖ := by
  have ht := g.hT
  have ha := g.in_ball (hu.trans d.chart) (by positivity : 0 ≤ (n:ℝ)*T)
  have hb : ‖d.refState u‖ ≤ 1 := by
    apply (norm_add_le (d.γ (Q N u):State N) (Q N u:State N)).trans
    change ‖d.γ (Q N u)‖ + ‖Q N u‖ ≤ 1
    linarith [d.germ.small _ ((Q_norm u).trans (hu.trans d.graph.le)),Q_norm u,d.chart,g.eps]
  have hv := (flow_noninc q.length _ (by positivity : 0 ≤ (n:ℝ)*T)).trans hb
  have he : u - d.refState u = ((P N u - d.γ (Q N u):Z N):State N) :=
    graph_projection _ _
  unfold error
  rw [g.U_succ,g.U_succ,he]
  exact g.compare_step d.lip (g.one ha) hv _

theorem distance_bound (h : d.error u n ≤ gap d.γ u/4) :
    ‖q.U u (n*T)-q.U (d.refState u) (n*T)‖ ≤ 2*gap d.γ u := by
  have he : ‖u-d.refState u‖ = gap d.γ u := (gap_eq _ _).symm
  unfold error at h
  linarith [norm_le_norm_sub_add (q.U u (n*T)-q.U (d.refState u) (n*T)) (u-d.refState u),
    gap_nn d.γ u]

theorem early (hu : ‖u‖ ≤ d.e) (hn : (n:ℝ)*gap d.γ u ≤ d.δ) :
    d.error u n ≤ d.budget u n := by
  induction n with
  | zero => simp [error,budget,eta_zero,U_zero]
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    have h₀ := gap_nn d.γ u
    have h₁ := d.lp
    have h₂ := eta_pos n
    have h₃ := d.germ.constant
    have hm : (n:ℝ)*gap d.γ u ≤ d.δ := by linarith
    have hd := d.distance_bound ((ih hm).trans (d.budget_cap hu hm))
    have hb := d.ref_bound hu n
    have hs : ‖q.U u (n*T)‖ + ‖q.U (d.refState u) (n*T)‖ ≤
        2*gap d.γ u + 2*d.C*η n*‖u‖ := by
      linarith [norm_le_norm_sub_add (q.U u (n*T)) (q.U (d.refState u) (n*T))]
    apply (d.approx_step hu n).trans
    apply (add_le_add (ih hm) (mul_le_mul (mul_le_mul_of_nonneg_left hs h₁.le) hd
      (norm_nonneg _) (by positivity))).trans
    unfold budget
    rw [eta_succ,Nat.cast_succ]
    exact le_of_eq (by ring)

theorem early_bounds (hu : ‖u‖ ≤ d.e) (hn : (n:ℝ)*gap d.γ u ≤ d.δ) :
    ‖q.U u (n*T)‖ ≤ 2*gap d.γ u + d.C*η n*‖u‖ ∧
    3*gap d.γ u/4 ≤ ‖q.U u (n*T)‖ + d.C*η n*‖u‖ := by
  have h := (d.early hu hn).trans (d.budget_cap hu hn)
  have hv := d.ref_bound hu n
  constructor
  · exact (norm_le_norm_sub_add _ _).trans (add_le_add (d.distance_bound h) hv)
  have he : ‖u-d.refState u‖ = gap d.γ u := (gap_eq _ _).symm
  unfold error at h
  rw [norm_sub_rev] at h
  linarith [norm_le_norm_sub_add (u-d.refState u) (q.U u (n*T)-q.U (d.refState u) (n*T)),
    norm_sub_le (q.U u (n*T)) (q.U (d.refState u) (n*T))]

end Kdv.Proof.NormalForm.Regime.Tracking
