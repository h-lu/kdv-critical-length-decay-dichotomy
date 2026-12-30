module

public import KdvSolution.Proof.ExponentialIncrement

/-!
# A linear reciprocal bound and the sharp square-root error
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.ScalarSelection.Samples


variable {T A C : ℝ} {a b : ℕ → ℝ} (h : Samples T A C a b)
include h

theorem increment :
    ∃ D > 0, ∃ j : ℕ, 1 ≤ j ∧ ∀ n ≥ j,
      Real.sqrt n * |(a (n+1))⁻¹ - (a n)⁻¹ - T| ≤ D := by
  obtain ⟨K,hk,j,hj,hc⟩ := h.cut
  have ht := h.time
  have hp := h.ne j
  let M := 2*T + (a j)⁻¹
  have hm : 0 < M := by unfold M; positivity
  have hs (n : ℕ) (hn : j ≤ n) (hu : (a n)⁻¹ ≤ M*n) :
      Real.sqrt n * |(a (n+1))⁻¹ - (a n)⁻¹ - T| ≤ K*M := by
    have h0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    apply le_of_mul_le_mul_left _ h0
    linarith [(hc n hn).2,mul_le_mul_of_nonneg_left hu hk.le]
  refine ⟨K*M,by positivity,j,hj,fun n hn => hs n hn ?_⟩
  induction n, hn using Nat.le_induction with
  | base =>
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ 2*T)).trans
      (le_mul_of_one_le_right hm.le (by exact_mod_cast hj))
  | succ n hn ih =>
    have hb := hs n hn ih
    have he := (mul_le_mul_of_nonneg_right (hc n hn).1
      (abs_nonneg ((a (n+1))⁻¹ - (a n)⁻¹ - T))).trans hb
    have hh : |(a (n+1))⁻¹ - (a n)⁻¹ - T| ≤ M/2 :=
      le_of_mul_le_mul_left (by linarith) hk
    have hl : 2*T ≤ M := le_add_of_nonneg_right (by positivity)
    rw [Nat.cast_succ]
    linarith [(abs_le.mp hh).2]

theorem reciprocal :
    ∃ D > 0, ∀ᶠ n in atTop, |(a n)⁻¹ - n*T| ≤ D*Real.sqrt n := by
  obtain ⟨K,hk,j,hj,hs⟩ := h.increment
  let D := |(a j)⁻¹ - j*T| + 3*K
  have hd : 0 < D := by unfold D; positivity
  have hm : 3*K ≤ D := le_add_of_nonneg_left (abs_nonneg _)
  refine ⟨D,hd,?_⟩
  filter_upwards [eventually_ge_atTop j] with n hn
  induction n, hn using Nat.le_induction with
  | base =>
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 3*K)).trans
      (le_mul_of_one_le_right hd.le (sqrt_ge (by exact_mod_cast hj)))
  | succ n hn ih =>
    have hx : 1 ≤ (n:ℝ) := by exact_mod_cast hj.trans hn
    have hp := zero_lt_one.trans_le (sqrt_ge hx)
    have he : |(a (n+1))⁻¹ - (a n)⁻¹ - T| ≤ D*(Real.sqrt (n+1)-Real.sqrt n) := by
      apply le_of_mul_le_mul_left _ hp
      linarith [mul_le_mul_of_nonneg_left (RecordMean.sqrt_increment _ hx) hd.le,hs n hn]
    rw [Nat.cast_succ]
    rw [abs_le] at ih he ⊢
    constructor <;> linarith [he.1,he.2,ih.1,ih.2]

theorem selected :
    ∃ D > 0, ∀ᶠ n : ℕ in atTop, Real.sqrt n * |n*T*a n - 1| ≤ D := by
  obtain ⟨K,hk,hb⟩ := h.reciprocal
  have ha := h.pos
  refine ⟨K*A,by positivity,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with n hn hp
  have hv := h.ne n
  rw [show (n:ℝ)*T*a n - 1 = -((a n)⁻¹ - n*T)*a n by field_simp; ring,
    abs_mul,abs_neg,abs_of_pos hv]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hv.le)
    (Real.sqrt_nonneg n)).trans
  rw [show Real.sqrt n * (K * Real.sqrt n * a n) = K*(n*a n) by
    linarith [congrArg (fun y => K * y * a n) (Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n))]]
  exact mul_le_mul_of_nonneg_left (h.upper n hp) hk.le

end Kdv.Proof.ScalarSelection.Samples
