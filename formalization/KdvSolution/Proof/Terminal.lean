module

public import KdvSolution.Proof.WeightedOrbit

/-!
# Return from rotated samples to the PDE state at the actual observation time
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

theorem root_window {n : ℕ} (hn : 1 ≤ n) (hp : 0 < T) (hs : s ∈ Icc 0 T) :
    Real.sqrt (n*T) ≤ Real.sqrt (n*T+s) ∧
    Real.sqrt (n*T+s) ≤ 2*Real.sqrt T*Real.sqrt n ∧
    (Real.sqrt (n*T+s) - Real.sqrt (n*T))*Real.sqrt n ≤ Real.sqrt T := by
  obtain ⟨hs,hb⟩ := hs
  have h₀ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₁ := Real.sqrt_le_sqrt (le_add_of_nonneg_right hs : (n:ℝ)*T ≤ n*T+s)
  refine ⟨h₁,?_,?_⟩
  · apply (Real.sqrt_le_sqrt (show (n:ℝ)*T+s ≤ (n+1)*T by linarith)).trans
    rw [Real.sqrt_mul (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (RecordMean.sqrt_next _ h₀) (Real.sqrt_nonneg T)]
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hp)
  rw [mul_assoc,← Real.sqrt_mul (by positivity)]
  linarith [Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)*T),
    Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)*T+s),Real.mul_self_sqrt hp.le,
    mul_nonneg (sub_nonneg.mpr h₁) (Real.sqrt_nonneg (n*T+s))]

def stateK := 48*g.C*g.energyK 256 + 2*g.stableK 256
def terminalK := 2*Real.sqrt T*g.stateK + 4*Real.sqrt T

theorem stateK_pos : 0 < g.stateK := by
  have hc := g.positive
  have he := g.energyK_pos (show 0 < (256:ℝ) by norm_num)
  have hs := g.stableK_pos (show 0 < (256:ℝ) by norm_num)
  unfold stateK
  positivity

theorem terminalK_pos : 0 < g.terminalK := by
  have ht := g.hT
  have hs := g.stateK_pos
  unfold terminalK
  positivity

theorem state_restore (hu : ‖u‖ ≤ g.ε) (n : ℕ) (hs : s ∈ Icc 0 T) :
    n*‖q.U u (n*T+s) - (R s (g.zn u n):State N)‖ ≤ g.stateK := by
  have ht := g.hT
  have hc := g.positive
  have p := g.weight_all hu
  rw [U_add _ (by positivity) hs.1]
  apply (mul_le_mul_of_nonneg_left
    (g.state_step (g.in_ball hu (by positivity)) hs) (Nat.cast_nonneg n)).trans
  have h₁ : (n:ℝ)*‖q.U u (n*T)‖^2 ≤ g.energyK 256 :=
    (mul_le_mul_of_nonneg_right (by linarith : (n:ℝ) ≤ n+8) (sq_nonneg _)).trans (p.energy n)
  have h₂ : (n:ℝ)*‖g.wn u n‖ ≤ g.stableK 256 :=
    (mul_le_mul_of_nonneg_right (by nlinarith : (n:ℝ) ≤ (n+8)^2) (norm_nonneg _)).trans
      (p.remainder n)
  unfold wn at h₂
  unfold stateK
  linarith [mul_le_mul_of_nonneg_left h₁ hc.le]

theorem terminal (hu : ‖u‖ ≤ g.ε) (hn : 1 ≤ n) (hs : s ∈ Icc 0 T) :
    ‖Real.sqrt (n*T+s) • q.U u (n*T+s) - (R (s+g.θ u n) (g.vn u n):State N)‖ ≤
      g.terminalK / Real.sqrt n := by
  have ht := g.hT
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨ha,hb,hd⟩ := root_window hn ht hs
  let y := (R s (g.zn u n):State N)
  have hy : ‖y‖ ≤ 4 := by
    change ‖R s (g.zn u n)‖ ≤ _
    rw [norm_rotate q.crit]
    exact (g.center_one (g.in_ball hu (by positivity))).trans (by norm_num)
  rw [g.rot_restore,Submodule.coe_smul_of_tower,le_div_iff₀ (by positivity)]
  change ‖_ - Real.sqrt (n*T) • y‖ * _ ≤ _
  apply (mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _
    (Real.sqrt (n*T+s) • y) _) (Real.sqrt_nonneg _)).trans
  rw [← smul_sub,← sub_smul,norm_smul,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (sub_nonneg.mpr ha),add_mul,terminalK]
  apply add_le_add
  · have h₁ := mul_le_mul_of_nonneg_right hb
      (by positivity : 0 ≤ ‖q.U u (n*T+s)-y‖*Real.sqrt n)
    have h₂ : n*‖q.U u (n*T+s)-y‖ ≤ g.stateK := g.state_restore hu n hs
    have h₃ := mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg T)
    linarith [congrArg (fun r => Real.sqrt T * ‖q.U u (n*T+s)-y‖ * r)
      (Real.sq_sqrt hp.le)]
  linarith [mul_le_mul_of_nonneg_left hy (mul_nonneg (sub_nonneg.mpr ha) (Real.sqrt_nonneg n))]

end Kdv.Proof.NormalForm.Regime
