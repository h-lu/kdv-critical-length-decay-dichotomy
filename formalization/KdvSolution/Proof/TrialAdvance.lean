module

public import KdvSolution.Proof.TrialSmall

/-!
# The trial stable components stay in an inverse-square bound and the center error is quartic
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
variable {n j m : ℕ} {X M : ℝ}
variable {H B : ℝ} {x : Z N} {d : ℝ × Stable N}

variable {g}

theorem Inside.fourth (h : g.Inside H ε n x d) :
    (n:ℝ)^2 * ‖state q T n x d‖^4 ≤ H^4 := by
  have he := pow_le_pow_left₀ (by positivity) h.bound 4
  rw [mul_pow,show (4:ℕ) = 2*2 by decide, pow_mul (Real.sqrt n),
    Real.sq_sqrt (by positivity)] at he
  exact he

theorem Inside.stable (h : g.Inside H ε n x d)
    (hb : 6 * (1024*g.C*H^4) ≤ B) (hw : (n:ℝ)^2 * ‖d.2‖ ≤ B) :
    ((n+1:ℕ):ℝ)^2 * ‖(g.advance n x d).2‖ ≤ B := by
  have hn : 4 ≤ (n:ℝ) := by exact_mod_cast h.index
  have h1 : ((n+1:ℕ):ℝ)^2 ≤ 2 * (n:ℝ)^2 := by rw [Nat.cast_succ]; nlinarith
  have h2 := g.stable_step h.internal
  rw [h.chart.2] at h2
  apply (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans
  linarith only [hb,hw,mul_le_mul_of_nonneg_left h.fourth
    (show 0 ≤ 1024*g.C from mul_nonneg (by norm_num) g.positive.le)]

theorem Inside.center (h : g.Inside H ε n x d) (hw : (n:ℝ)^2 * ‖d.2‖ ≤ B) :
    (n:ℝ)^2 * ‖R (-(g.advance n x d).1) (g.zc (forward q T n x d)) -
      q.Φ T (R (-d.1) (node T n x d))‖ ≤ 1024*g.C*H^4+B := by
  have h0 := g.center_step h.internal
  rw [h.chart.1,h.chart.2] at h0
  have ha : R (-(g.advance n x d).1) (q.path T (node T n x d)) =
      q.Φ T (R (-d.1) (node T n x d)) := by
    rw [q.Φ_rotate _ g.hT.le,advance,path,← rotate_add q.crit]
    congr 1
    ring
  rw [← ha]
  change (n:ℝ)^2 * ‖rotation q.crit _ _ - rotation q.crit _ _‖ ≤ _
  rw [← map_sub]
  apply (mul_le_mul_of_nonneg_left (norm_rotate q.crit _ _).le (sq_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_left h0 (sq_nonneg (n:ℝ))).trans
  have he : 16*g.C*‖state q T n x d‖ ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left h.internal g.positive.le,g.close]
  rw [mul_add,mul_left_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left h.fourth
    (mul_nonneg (by norm_num) g.positive.le)) ((mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) he) (sq_nonneg _)).trans hw)

def localSample (T : ℝ) (n : ℕ) (x : Z N) (d : ℝ × Stable N) :=
  R (-d.1) (node T n x d)

theorem Inside.unscaled (h : g.Inside H ε n x d) (hw : (n:ℝ)^2 * ‖d.2‖ ≤ B)
    (hc : 0 < C) (he : ∀ z, ‖q.Φ T z - z - T • q.m.K₃ z‖ ≤ C * ‖z‖ ^ 5) :
    (n:ℝ)^2 * ‖R (-(g.advance n x d).1) (g.zc (forward q T n x d)) -
      localSample T n x d - T • q.m.K₃ (localSample T n x d)‖ ≤
      1024*g.C*H^4+B+C*4^4*H^4 := by
  let z := localSample T n x d
  have hl : ‖z‖ = ‖g.zc (state q T n x d)‖ := by
    rw [h.chart.1]
    exact norm_rotate q.crit _ _
  have h1 : ‖z‖ ≤ 1 := hl.le.trans (g.center_one h.internal)
  have h2 : ‖z‖ ≤ 4 * ‖state q T n x d‖ := hl.le.trans (g.center_le h.internal)
  have h3 := (pow_le_pow_of_le_one (norm_nonneg _) h1 (by decide : 4 ≤ 5)).trans
    (pow_le_pow_left₀ (norm_nonneg _) h2 4)
  have h4 := (he z).trans (mul_le_mul_of_nonneg_left h3 hc.le)
  rw [mul_pow] at h4
  apply (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ (q.Φ T z - z) _)
    (sq_nonneg _)).trans
  rw [sub_sub_sub_cancel_right,mul_add]
  refine add_le_add (h.center hw) ((mul_le_mul_of_nonneg_left h4 (sq_nonneg _)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left h.fourth hc.le]

end Kdv.Proof.NormalForm.Regime
