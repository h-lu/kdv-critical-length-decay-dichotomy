module

public import KdvSolution.Proof.Propagation

/-!
# Error at a terminal index with an adjustable power scale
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

variable {P : ℕ} {D Y J : ℝ}

theorem amplify_scalar (ht : 0 < T) (hm : 0 < M) (hd : 0 < D) (hj : 0 ≤ J)
    (hX : 0 ≤ X) (hx : X ≤ M) (hk : 0 < C)
    (hy : 1 ≤ Y) (hf : M ≤ D*Y) (hpow : Y^(P+3) ≤ Real.sqrt M) :
    Real.sqrt (M*T)*((M-J)*C/D^2*((M+X)/D)^P) ≤
      Real.sqrt T*C*2^P/Y := by
  have hp : 0 < Y := by linarith
  have h₁ : (M+X)/D ≤ 2*Y := (div_le_iff₀ hd).mpr (by linarith)
  have h₂ : (M-J)*C/D^2 ≤ C*Y^2/M := by
    rw [div_le_div_iff₀ (by positivity) hm]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hf 2) hk.le,
      show 0 ≤ J*C*M by positivity]
  rw [Real.sqrt_mul hm.le]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul h₂
    (pow_le_pow_left₀ (by positivity) h₁ P) (by positivity) (by positivity))
      (by positivity)).trans
  rw [mul_pow (2:ℝ)]
  field_simp
  rw [pow_add] at hpow
  nlinarith [Real.sq_sqrt hm.le,mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg M)]

def factorK (M : ℝ) (P : ℕ) := g.terminalK + Real.sqrt T*g.stepK M*2^P

theorem factorK_pos (h : 0 < M) (P : ℕ) : 0 < g.factorK M P := by
  have hk := g.terminalK_pos
  have hs := g.stepK_pos h
  unfold factorK
  positivity

variable {g}

theorem Propagation.window (h : g.Propagation M P) (p : g.Weighted u X M)
    (hj : j ≤ m) (hm : 1 ≤ m) (hx : X ≤ m) (hy : 1 ≤ Y)
    (hf : (m:ℝ) ≤ (j+X)*Y) (hpow : Y^(P+3) ≤ Real.sqrt m) (hs : s ∈ Icc 0 T) :
    ‖Real.sqrt (m*T+s) • q.U u (m*T+s) -
      (R (s+g.θ u m) (Real.sqrt (m*T) • g.compareAt u j m):State N)‖ ≤
      g.factorK M P/Y := by
  have ht := g.hT
  have hk := g.stepK_pos p.pos
  have hh : 0 < (m:ℝ) := by exact_mod_cast hm
  have hY : 0 < Y := by linarith
  have hx' := p.x_pos
  have hl : Y ≤ Real.sqrt m :=
    (by simpa using pow_le_pow_right₀ hy (by omega : 1 ≤ P+3) : Y ≤ Y^(P+3)).trans hpow
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (R (s+g.θ u m) (g.vn u m):State N) _).trans
  rw [factorK,add_div]
  refine add_le_add ((g.terminal p.small hm hs).trans
    (div_le_div_of_nonneg_left g.terminalK_pos.le hY hl)) ?_
  rw [← Submodule.coe_sub]
  change ‖rotation q.crit (s+g.θ u m) (g.vn u m) -
    rotation q.crit (s+g.θ u m) (Real.sqrt (m*T) • g.compareAt u j m)‖ ≤ _
  rw [← map_sub]
  apply (norm_rotate q.crit _ _).le.trans
  rw [vn,← smul_sub (Real.sqrt (m*T)) (g.rot u m) (g.compareAt u j m),
    norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (h p j m hj) (by positivity)).trans
    (amplify_scalar ht hh (by positivity) (Nat.cast_nonneg _) hx'.le hx hk
      hy hf hpow)

end Kdv.Proof.NormalForm.Regime
