module

public import KdvSolution.Proof.TrialAdvance

/-!
# Euler error on every trial sequence, before imposing consistency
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

theorem trial_scale (q : NormalForm N) (ht : 0 < T) (hn : 1 ≤ n) (x : Z N) (d : ℝ × Stable N) :
    ratio n • (x + (n:ℝ)⁻¹ • q.m.K₃ x) =
      Real.sqrt ((n+1:ℕ)*T) • (localSample T n x d + T • q.m.K₃ (localSample T n x d)) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : (n:ℝ)⁻¹ * Real.sqrt (n*T)^3 = Real.sqrt (n*T)*T := by
    rw [pow_succ,Real.sq_sqrt (by positivity)]
    field_simp
  have hr : ratio n * Real.sqrt (n*T) = Real.sqrt ((n+1:ℕ)*T) := by
    rw [ratio,Real.sqrt_mul hp.le,Nat.cast_succ,Real.sqrt_mul (by positivity)]
    field_simp
  have hx : Real.sqrt (n*T) • localSample T n x d = x := node_unscale q.crit ht hn x d
  conv_lhs => rw [← hx]
  rw [q.k₃.scale,smul_smul,he,← smul_smul,← smul_add,smul_smul,hr]

theorem trial_rescale (ht : 0 < T) (hn : 1 ≤ n) {x y : Z N}
    (he : (n:ℝ)^2 * ‖x-y‖ ≤ C) :
    ‖Real.sqrt ((n+1:ℕ)*T) • x - Real.sqrt ((n+1:ℕ)*T) • y‖ ≤
      2*Real.sqrt T*C / (n*Real.sqrt n) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h1 : Real.sqrt ((n+1:ℕ)*T) ≤ 2*Real.sqrt T * Real.sqrt n := by
    rw [Nat.cast_succ,Real.sqrt_mul (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (RecordMean.sqrt_next _ (by exact_mod_cast hn : 1 ≤ (n:ℝ)))
      (Real.sqrt_nonneg T)]
  rw [← smul_sub (Real.sqrt ((n+1:ℕ)*T)) x y,norm_smul,Real.norm_of_nonneg (by positivity),le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    (by positivity)).trans
  calc
    _ = 2*Real.sqrt T * ((n:ℝ)^2*‖x-y‖) := by
      linear_combination 2*Real.sqrt T*‖x-y‖*n * Real.sq_sqrt hp.le
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

theorem output_bound (hm : 0 ≤ M) (H ε B : ℝ) :
    ∃ C, ∀ n x d, g.Inside H ε n x d → ‖x‖ ≤ M → (n:ℝ)^2 * ‖d.2‖ ≤ B →
      ‖g.output n x d - x - (n:ℝ)⁻¹ • F q.m x‖ ≤ C / (n * Real.sqrt n) := by
  obtain ⟨A,hA,ha⟩ := q.Φ_expansion g.hT
  obtain ⟨L,hL,hl⟩ := q.k₃.bound
  let C := 2*Real.sqrt T*(1024*g.C*H^4+B+A*4^4*H^4)
  let D := M+L*M^3
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨C+D,fun n x d hi hx hw => ?_⟩
  have hn := (by norm_num : 1 ≤ (4:ℕ)).trans hi.index
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have h2 : ‖x‖ + ‖q.m.K₃ x‖ ≤ D := add_le_add hx ((hl _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 3) hL.le))
  let y := ratio n • (x + (n:ℝ)⁻¹ • q.m.K₃ x)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (y-x) _).trans
  rw [sub_sub_sub_cancel_right,add_div]
  refine add_le_add ?_ ((sqrt_ratio_error h1 x).trans ?_)
  · unfold y
    rw [trial_scale q g.hT hn x d,output]
    apply trial_rescale g.hT hn
    rw [← sub_sub]
    exact hi.unscaled hw hA ha
  · apply (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans
    rw [inv_pow,inv_mul_eq_div]
    apply div_le_div_of_nonneg_left hd (by positivity)
    rw [sq]
    gcongr
    exact Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith⟩

end Kdv.Proof.NormalForm.Regime
