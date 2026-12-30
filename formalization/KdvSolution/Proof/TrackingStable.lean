module

public import KdvSolution.Proof.TrackingEarly

/-!
# Stable remainder at the end of the initial interval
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

theorem power_four {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^4 ≤ 16*(x^4+y^4) := by
  rcases le_total x y with h|h
  · linarith [pow_le_pow_left₀ (by positivity : 0 ≤ x+y) (show x+y ≤ 2*y by linarith) 4,
      show 0 ≤ x^4 by positivity]
  · linarith [pow_le_pow_left₀ (by positivity : 0 ≤ x+y) (show x+y ≤ 2*x by linarith) 4,
      show 0 ≤ y^4 by positivity]

def transientK := 4 + 6*(1024*g.C)*(256+16*d.C^4)
theorem transient_pos : 0 < d.transientK := by
  have hc := g.positive
  unfold transientK
  positivity

theorem early_fourth (hu : ‖u‖ ≤ d.e) (hn : (n:ℝ)*gap d.γ u ≤ d.δ) :
    ‖q.U u (n*T)‖^4 ≤ (256+16*d.C^4)*(gap d.γ u^4 + η n) := by
  have he := eta_pos n
  have ha := gap_nn d.γ u
  have hc := d.germ.constant
  have h₁ := (d.early_bounds hu hn).1
  have h₂ : ‖q.U u (n*T)‖ ≤ 2*gap d.γ u + d.C*η n :=
    h₁.trans (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (g.one (hu.trans d.chart))))
  have h₃ : η n ^ 4 ≤ η n := by
    simpa using pow_le_pow_of_le_one he.le (eta_le n) (by decide : 1 ≤ 4)
  apply (pow_le_pow_left₀ (norm_nonneg _) h₂ 4).trans
  apply (power_four (by positivity) (by positivity)).trans
  rw [mul_pow,mul_pow]
  linarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ d.C^4 by positivity),
    show 0 ≤ d.C^4*gap d.γ u^4 by positivity]

theorem early_stable (hu : ‖u‖ ≤ d.e) (hn : (n:ℝ)*gap d.γ u ≤ d.δ) :
    ‖g.wc (q.U u (n*T))‖ ≤ d.transientK*(gap d.γ u^4 + η n) := by
  have hp := g.hT
  have hc := g.positive
  have he := gap_nn d.γ u
  have hh := d.transient_pos
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,U_zero,eta_zero]
    have h₁ : 4 ≤ d.transientK := by
      unfold transientK
      exact le_add_of_nonneg_right (by positivity)
    linarith [g.stable_le (hu.trans d.chart),g.one (hu.trans d.chart),
      show 0 ≤ d.transientK*gap d.γ u^4 by positivity]
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    have hm : (n:ℝ)*gap d.γ u ≤ d.δ := by linarith
    have hn' := eta_pos n
    have hl : 6*(1024*g.C)*(256+16*d.C^4) ≤ d.transientK :=
      le_add_of_nonneg_left (by norm_num)
    have h₁ := mul_le_mul_of_nonneg_right hl
      (by positivity : 0 ≤ gap d.γ u^4 + η n)
    have h₂ := mul_le_mul_of_nonneg_left (d.early_fourth hu hm)
      (by positivity : 0 ≤ 1024*g.C)
    rw [g.U_succ,eta_succ]
    apply (g.stable_step (g.in_ball (hu.trans d.chart) (by positivity))).trans
    linarith [ih hm,show 0 ≤ d.transientK*gap d.γ u^4 by positivity]

def stop (u : State N) := ⌊d.δ/gap d.γ u⌋₊

theorem stop_le (u : State N) : (d.stop u:ℝ)*gap d.γ u ≤ d.δ := by
  have hp := d.dp
  rcases (gap_nn d.γ u).eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact hp.le
  exact (le_div_iff₀ h).mp (Nat.floor_le (by positivity))

theorem stop_state (hu : ‖u‖ ≤ d.e) (hr : 0 < gap d.γ u) :
    gap d.γ u / 2 ≤ ‖q.U u (d.stop u*T)‖ ∧ ‖q.U u (d.stop u*T)‖ ≤ 3*gap d.γ u ∧
    ‖g.wc (q.U u (d.stop u*T))‖ ≤ 16*d.transientK*(1+d.B)*‖q.U u (d.stop u*T)‖^4 := by
  have hc := d.germ.constant
  have hb := d.bp
  have h₀ := d.germ.gap_upper (hu.trans d.graph.le)
  have h₁ : η (d.stop u) ≤ d.B*gap d.γ u^4 := d.eta _ hr
  have h₂ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le
    (show gap d.γ u ≤ 2*d.e by linarith) 3) (show 0 ≤ d.C*d.B by positivity)).trans d.tail
  have h₃ : d.C*η (d.stop u)*‖u‖ ≤ gap d.γ u/4 := by
    apply (mul_le_of_le_one_right (mul_nonneg hc.le (eta_pos _).le)
      (g.one (hu.trans d.chart))).trans
    linarith [mul_le_mul_of_nonneg_left h₁ hc.le,mul_le_mul_of_nonneg_right h₂ hr.le]
  obtain ⟨ha,hl⟩ := d.early_bounds hu (d.stop_le u)
  have hf : gap d.γ u / 2 ≤ ‖q.U u (d.stop u*T)‖ := by linarith
  refine ⟨hf,by linarith,?_⟩
  apply (d.early_stable hu (d.stop_le u)).trans
  have hk := d.transient_pos
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hf 4)
    (show 0 ≤ d.transientK*(1+d.B) by positivity),mul_le_mul_of_nonneg_left h₁ hk.le]

end Kdv.Proof.NormalForm.Regime.Tracking
