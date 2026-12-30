module

public import KdvSolution.Proof.DynamicBounds

/-!
# Discrete rational comparisons and the exact small-data scale
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {s t r a b E L k C : ℝ}

theorem upper_iteration {e : ℕ → ℝ} (hk : 0 < k) (hn : ∀ n, 0 ≤ e n)
    (hl : ∀ n, k*(e n)^2 ≤ e n - e (n+1)) (n : ℕ) :
    e n * (1 + n*k*e 0) ≤ e 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 := hn 0
    have he := hn n
    have hh := hl n
    have hm : 0 ≤ 1-k*e n := by
      rcases he.eq_or_lt with h|h
      · rw [← h,mul_zero,sub_zero]; exact zero_le_one
      apply nonneg_of_mul_nonneg_left _ h
      nlinarith [hn (n+1)]
    rw [Nat.cast_succ]
    have hp := mul_le_mul_of_nonneg_right ih hm
    have hq := mul_le_mul_of_nonneg_right hh
      (show 0 ≤ 1 + ((n:ℝ)+1)*k*e 0 by positivity)
    linarith [show 0 ≤ k^2*(e n)^2*e 0 by positivity]

theorem lower_iteration {e : ℕ → ℝ} (hC : 0 < C) (hn : ∀ n, 0 ≤ e n)
    (hl : ∀ n, e n ≤ e (n+1) * (1+C*e n)) (n : ℕ) :
    e 0 ≤ e n * (1+n*C*e 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 := hn 0
    have he := hn n
    rw [Nat.cast_succ]
    have hq := mul_le_mul_of_nonneg_right (hl n)
      (show 0 ≤ 1 + (n:ℝ)*C*e 0 by positivity)
    apply le_of_mul_le_mul_right _ (show 0 < 1+C*e n by positivity)
    have hr := mul_le_mul_of_nonneg_right (hl n) (show 0 ≤ C*e 0 by positivity)
    linarith

theorem scale_nonneg (ht : 0 ≤ t) (hr : 0 ≤ r) : 0 ≤ scale t r := by
  unfold scale
  positivity

theorem scale_sq (ht : 0 ≤ t) (r : ℝ) : scale t r ^ 2 = r^2 / (1+t*r^2) := by
  rw [scale,div_pow,Real.sq_sqrt (by positivity)]

theorem scale_le (ht : 0 ≤ t) (hr : 0 ≤ r) : scale t r ≤ r := by
  apply le_of_sq_le_sq _ hr
  rw [scale_sq ht,div_le_iff₀ (by positivity)]
  nlinarith [show 0 ≤ t*r^4 by positivity]

theorem scale_upper (ht : 0 ≤ t) (hr : 0 ≤ r) (hC : 0 < C)
    (h : a^2 * (1+t*r^2) ≤ C*r^2) : a ≤ Real.sqrt C*scale t r := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (scale_nonneg ht hr))
  rw [mul_pow,Real.sq_sqrt hC.le,scale_sq ht,mul_div_assoc',le_div_iff₀ (by positivity)]
  exact h

theorem scale_lower (ht : 0 ≤ t) (ha : 0 ≤ a) (hC : 0 < C)
    (h : r^2 ≤ C*a^2 * (1+t*r^2)) : (Real.sqrt C)⁻¹ * scale t r ≤ a := by
  apply le_of_sq_le_sq _ ha
  rw [mul_pow,inv_pow,Real.sq_sqrt hC.le,inv_mul_le_iff₀ hC,scale_sq ht,
    div_le_iff₀ (by positivity)]
  exact h

end Kdv.Proof
