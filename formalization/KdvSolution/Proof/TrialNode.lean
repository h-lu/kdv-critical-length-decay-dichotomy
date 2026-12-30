module

public import KdvSolution.Proof.PhaseChoice
public import KdvSolution.Proof.EulerLog

/-!
# A single trial node and the exact time map in the small coordinate chart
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

def node (T : ℝ) (n : ℕ) (x : Z N) (d : ℝ × Stable N) :=
  (Real.sqrt (n*T))⁻¹ • R d.1 x

def state (q : NormalForm N) (T : ℝ) (n : ℕ) (x : Z N) (d : ℝ × Stable N) :=
  q.reassemble (node T n x d) d.2

def forward (q : NormalForm N) (T : ℝ) (n : ℕ) (x : Z N) (d : ℝ × Stable N) :=
  q.U (state q T n x d) T

def advance (n : ℕ) (x : Z N) (d : ℝ × Stable N) : ℝ × Stable N :=
  (d.1 + Kdv.shift q.Φ T (node T n x d), g.wc (forward q T n x d))

def output (n : ℕ) (x : Z N) (d : ℝ × Stable N) :=
  Real.sqrt ((n+1:ℕ)*T) • R (-(g.advance n x d).1) (g.zc (forward q T n x d))

theorem node_unscale (h : Critical N) (ht : 0 < T) (hn : 1 ≤ n)
    (x : Z N) (d : ℝ × Stable N) :
    Real.sqrt (n*T) • R (-d.1) (node T n x d) = x := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [node,R_smul h,← rotate_add h,neg_add_cancel,rotate_zero h,
    smul_inv_smul₀ (by positivity)]

theorem node_size (h : Critical N) (ht : 0 < T) (hn : 1 ≤ n)
    (x : Z N) (d : ℝ × Stable N) :
    Real.sqrt n * ‖node T n x d‖ = ‖x‖ / Real.sqrt T := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [node,norm_smul,norm_rotate h,Real.norm_of_nonneg (by positivity),Real.sqrt_mul hp.le]
  field_simp

theorem node_out (n : ℕ) (x : Z N) (d : ℝ × Stable N) :
    node T (n+1) (g.output n x d) (g.advance n x d) = g.zc (forward q T n x d) := by
  have := g.hT
  rw [node,output,R_smul q.crit,← rotate_add q.crit,add_neg_cancel,rotate_zero q.crit,
    inv_smul_smul₀ (by positivity)]

structure Inside (H ε : ℝ) (n : ℕ) (x : Z N) (d : ℝ × Stable N) : Prop where
  index : 4 ≤ n
  internal : ‖state q T n x d‖ ≤ g.ε
  small : ‖state q T n x d‖ < ε
  chart : g.zc (state q T n x d) = node T n x d ∧ g.wc (state q T n x d) = d.2
  bound : Real.sqrt n * ‖state q T n x d‖ ≤ H

theorem state_successor (h : g.Inside H ε n x d) :
    state q T (n+1) (g.output n x d) (g.advance n x d) = forward q T n x d := by
  rw [state,g.node_out]
  exact g.assembles (g.in_ball h.internal g.hT.le)

end Kdv.Proof.NormalForm.Regime
