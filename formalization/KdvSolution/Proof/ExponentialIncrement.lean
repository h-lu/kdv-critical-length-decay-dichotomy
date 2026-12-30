module

public import KdvSolution.Proof.MeanSum

/-!
# Reciprocal error for a multiplicative scalar step
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.ScalarSelection


variable {T A C x a b d : ℝ} {n j : ℕ}

theorem sqrt_ge (hx : 1 ≤ x) : 1 ≤ Real.sqrt x :=
  (Real.le_sqrt zero_le_one (by linarith)).mpr (by simpa)

theorem sqrt_le (hx : 1 ≤ x) : Real.sqrt x ≤ x :=
  (Real.sqrt_le_iff).mpr ⟨by linarith,by nlinarith⟩

theorem exp_error (hx : 1 ≤ x) (hT : 0 < T) (ha : 0 < a)
    (hu : x*a ≤ A) (hb : x*Real.sqrt x * |b - T*a| ≤ C)
    (hs : C+T*A ≤ x) :
    x*Real.sqrt x * |Real.exp b - 1 - T*a| ≤ (C+T*A)^2 + C := by
  have hp : 0 < x := by linarith
  have hv : x*|b-T*a| ≤ C := by
    apply le_trans _ hb
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hp.le (sqrt_ge hx)) (abs_nonneg _)
  have hw : x*|b| ≤ C+T*A := by
    have h1 := abs_sub_le b (T*a) 0
    rw [sub_zero,sub_zero,abs_of_pos (mul_pos hT ha)] at h1
    linarith [mul_le_mul_of_nonneg_left hu hT.le,mul_le_mul_of_nonneg_left h1 hp.le]
  have he := Real.abs_exp_sub_one_sub_id_le (show |b| ≤ 1 from
    le_of_mul_le_mul_left (by simpa using hw.trans hs) hp)
  have h2 : x*Real.sqrt x * |Real.exp b - 1 - b| ≤ (C+T*A)^2 := by
    apply (mul_le_mul_of_nonneg_left he (by positivity)).trans
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_le hx) hp.le) (sq_nonneg b)).trans
    simpa only [mul_pow,sq_abs,← sq] using pow_le_pow_left₀ (by positivity) hw 2
  linarith [mul_le_mul_of_nonneg_left (abs_sub_le (Real.exp b - 1) b (T*a))
    (show 0 ≤ x * Real.sqrt x by positivity)]

structure Samples (T A C : ℝ) (a b : ℕ → ℝ) : Prop where
  time : 0 < T
  pos : 0 < A
  err : 0 < C
  ne : ∀ n, 0 < a n
  step : ∀ n, a (n+1) = a n * Real.exp (-b n)
  upper : ∀ n, 1 ≤ n → n * a n ≤ A
  drift : ∀ n : ℕ, 1 ≤ n → n*Real.sqrt n * |b n - T*a n| ≤ C

namespace Samples

variable {a b : ℕ → ℝ} (h : Samples T A C a b)
include h

theorem cut :
    ∃ K > 0, ∃ j : ℕ, 1 ≤ j ∧ ∀ n ≥ j, 2*K ≤ Real.sqrt n ∧
      n*Real.sqrt n*|(a (n+1))⁻¹ - (a n)⁻¹ - T| ≤ K*(a n)⁻¹ := by
  let K := (C+T*A)^2 + C
  have hc := h.err
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨j,hj⟩ := exists_nat_gt (max 1 (max (C+T*A) ((2*K)^2)))
  have hj' : 1 ≤ j := by exact_mod_cast (le_max_left _ _).trans hj.le
  refine ⟨K,hk,j,hj',fun n hn => ?_⟩
  have hp : 1 ≤ n := hj'.trans hn
  have hl := max_le_iff.mp ((max_le_iff.mp (hj.le.trans (Nat.cast_le.mpr hn))).2)
  have hd := exp_error (by exact_mod_cast hp : 1 ≤ (n:ℝ)) h.time (h.ne n)
    (h.upper n hp) (h.drift n hp) hl.1
  refine ⟨(Real.le_sqrt (by positivity) (by positivity)).mpr hl.2,?_⟩
  have ha := h.ne n
  rw [h.step,Real.exp_neg,mul_inv,inv_inv,show (a n)⁻¹ * Real.exp (b n) - (a n)⁻¹ - T =
    (Real.exp (b n) - 1 - T*a n)*(a n)⁻¹ by field_simp,
    abs_mul,abs_of_pos (inv_pos.mpr ha),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd (by positivity)

end Samples

end Kdv.Proof.ScalarSelection
