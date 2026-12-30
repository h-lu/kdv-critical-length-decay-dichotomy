module

public import KdvSolution.Proof.RotatedSamples

/-!
# Uniform sample estimates with a variable starting energy scale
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

structure Weighted (g : q.Regime T) (u : State N) (X M : ℝ) : Prop where
  small : ‖u‖ ≤ g.ε
  base : 8 ≤ X
  pos : 0 < M
  norm : X*‖u‖^2 ≤ M
  stable : X^2*‖g.wc u‖ ≤ M

theorem weight_all (hu : ‖u‖ ≤ g.ε) : g.Weighted u 8 256 := by
  refine ⟨hu,le_rfl,by norm_num,?_,?_⟩
  · linarith [pow_le_pow_left₀ (norm_nonneg _) (g.one hu) 2]
  · linarith [g.stable_le hu,g.one hu]

def energyK (M : ℝ) := M + g.upperK^2/T
def stableK (M : ℝ) := M + 3*(1024*g.C)*(g.energyK M)^2
def stepK (M : ℝ) := 1024*g.C*(g.energyK M)^2 + 16*g.C*g.stableK M

theorem energyK_pos (h : 0 < M) : 0 < g.energyK M := by
  have ht := g.hT
  unfold energyK
  positivity
theorem stableK_pos (h : 0 < M) : 0 < g.stableK M := by
  have hc := g.positive
  unfold stableK
  positivity
theorem stepK_pos (h : 0 < M) : 0 < g.stepK M := by
  have hc := g.positive
  have hs := g.stableK_pos h
  unfold stepK
  positivity

variable {g} (p : g.Weighted u X M)
namespace Weighted
include p

theorem weight (n : ℕ) : 8 ≤ (n:ℝ)+X := p.base.trans (le_add_of_nonneg_left (by positivity))

theorem x_pos : 0 < X := lt_of_lt_of_le (by norm_num) p.base

theorem energy (n : ℕ) :
    ((n:ℝ)+X)*‖q.U u (n*T)‖^2 ≤ g.energyK M := by
  have ht := g.hT
  have hx := p.x_pos
  have ha := pow_le_pow_left₀ (by positivity)
    (g.scaled p.small (by positivity : 0 ≤ (n:ℝ)*T)) 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at ha
  have hb : (n:ℝ)*‖q.U u (n*T)‖^2 ≤ g.upperK^2/T := (le_div_iff₀ ht).mpr (by linarith)
  have hd := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (flow_noninc q.length u (by positivity : 0 ≤ (n:ℝ)*T)) 2) hx.le
  unfold energyK
  linarith [p.norm]

theorem fourth (n : ℕ) :
    ((n:ℝ)+X)^2*‖q.U u (n*T)‖^4 ≤ (g.energyK M)^2 := by
  have hx := p.x_pos
  have h := pow_le_pow_left₀ (by positivity) (p.energy n) 2
  rwa [mul_pow,← pow_mul] at h

theorem remainder (n : ℕ) :
    ((n:ℝ)+X)^2 * ‖g.wn u n‖ ≤ g.stableK M := by
  have ht := g.hT
  have hc := g.positive
  have hm := p.pos
  induction n with
  | zero =>
    simp only [wn,Nat.cast_zero,zero_add,zero_mul,U_zero]
    exact p.stable.trans (le_add_of_nonneg_right (by positivity))
  | succ n ih =>
    have ha : ((n+1:ℕ)+X:ℝ)^2 ≤ 3/2*((n:ℝ)+X)^2 := by
      rw [Nat.cast_succ]
      nlinarith [p.weight n]
    have hs := g.stable_step (g.in_ball p.small (show 0 ≤ (n:ℝ)*T by positivity))
    unfold wn at ih ⊢
    rw [g.U_succ]
    apply (mul_le_mul ha hs (norm_nonneg _) (by positivity)).trans
    unfold stableK at ih ⊢
    linarith [mul_le_mul_of_nonneg_left (p.fourth n) hc.le]

theorem center (n : ℕ) :
    ((n:ℝ)+X)*‖g.rot u n‖^2 ≤ 16*g.energyK M := by
  have hx := p.x_pos
  linarith [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (g.rot_small p.small n) 2)
    (show 0 ≤ (n:ℝ)+X by positivity),p.energy n]

theorem iterate (n : ℕ) :
    ((n:ℝ)+X)^2 * ‖g.rot u (n+1) - q.Φ T (g.rot u n)‖ ≤ g.stepK M := by
  have hc := g.positive
  have ht := g.hT
  have hm := g.one (g.in_ball p.small (show 0 ≤ (n:ℝ)*T by positivity))
  have hh := (mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ ((n:ℝ)+X)^2 * ‖g.wn u n‖))
  apply (mul_le_mul_of_nonneg_left (g.rot_evolution p.small n) (sq_nonneg _)).trans
  unfold stepK
  have h : ((n:ℝ)+X)^2 * ‖q.U u (n*T)‖*‖g.wn u n‖ ≤ g.stableK M :=
    by linarith [p.remainder n]
  linarith [mul_le_mul_of_nonneg_left h hc.le,mul_le_mul_of_nonneg_left (p.fourth n) hc.le]

end Weighted

end Kdv.Proof.NormalForm.Regime
