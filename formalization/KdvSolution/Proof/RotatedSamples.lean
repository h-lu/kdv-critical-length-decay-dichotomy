module

public import KdvSolution.Proof.SlowSamples

/-!
# Removal of the exact accumulated phase from the center samples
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

def θ (u : State N) : ℕ → ℝ
  | 0 => 0
  | n+1 => θ u n + Kdv.shift q.Φ T (g.zn u n)

def rot (u : State N) (n : ℕ) := R (-g.θ u n) (g.zn u n)
def vn (u : State N) (n : ℕ) := Real.sqrt (n*T) • g.rot u n

theorem θ_zero (u : State N) : g.θ u 0 = 0 := by rw [θ]
theorem θ_succ (u : State N) (n : ℕ) :
    g.θ u (n+1) = g.θ u n + Kdv.shift q.Φ T (g.zn u n) := by rw [θ]

theorem rot_zero (u : State N) : g.rot u 0 = g.zc u := by
  simp only [rot,θ_zero,neg_zero,rotate_zero q.crit,zn,Nat.cast_zero,zero_mul,U_zero]

theorem rot_norm (u : State N) (n : ℕ) : ‖g.rot u n‖ = ‖g.zn u n‖ :=
  norm_rotate q.crit _ _

theorem rot_restore (u : State N) (n : ℕ) (s : ℝ) :
    R (s + g.θ u n) (g.vn u n) = Real.sqrt (n*T) • R s (g.zn u n) := by
  rw [vn,rot,R_smul q.crit,← rotate_add q.crit,add_neg_cancel_right]

theorem rot_evolution (hu : ‖u‖ ≤ g.ε) (n : ℕ) :
    ‖g.rot u (n+1) - q.Φ T (g.rot u n)‖ ≤
      1024*g.C*‖q.U u (n*T)‖^4 + 16*g.C*‖q.U u (n*T)‖*‖g.wn u n‖ := by
  have ht := g.hT
  have he : R (-g.θ u (n+1)) (q.path T (g.zn u n)) = q.Φ T (g.rot u n) := by
    rw [rot,q.Φ_rotate _ ht.le,θ_succ,path,← rotate_add q.crit]
    congr 1
    ring
  rw [← he,rot]
  change ‖rotation q.crit (-g.θ u (n+1)) _ - rotation q.crit (-g.θ u (n+1)) _‖ ≤ _
  rw [← map_sub]
  apply (norm_rotate q.crit _ _).le.trans
  unfold zn wn
  rw [g.U_succ]
  exact g.center_step (g.in_ball hu (by positivity))

theorem rot_small (hu : ‖u‖ ≤ g.ε) (n : ℕ) : ‖g.rot u n‖ ≤ 4*‖q.U u (n*T)‖ := by
  have ht := g.hT
  rw [g.rot_norm]
  exact g.center_le (g.in_ball hu (by positivity))

theorem vn_bounded (hu : ‖u‖ ≤ g.ε) (n : ℕ) : ‖g.vn u n‖ ≤ 4*g.upperK := by
  have ht := g.hT
  rw [vn,norm_smul,Real.norm_of_nonneg (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (g.rot_small hu n)
    (Real.sqrt_nonneg (n*T)),g.scaled hu (by positivity : 0 ≤ (n:ℝ)*T)]

end Kdv.Proof.NormalForm.Regime
