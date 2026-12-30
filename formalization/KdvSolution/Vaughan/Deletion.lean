module

public import Mathlib.NumberTheory.Chebyshev

/- Prime-power removal excerpts. See NOTICE.md. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace OAI.Problem337

/- OAI.NumberTheory.EgyptianFractions.ThreePrimeMangoldt -/
/-- Logarithmic weight supported only on primes, unlike the von Mangoldt weight. -/
def primeLogWeight (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

lemma primeLogWeight_le_vonMangoldt (n : ℕ) :
    primeLogWeight n ≤ ArithmeticFunction.vonMangoldt n := by
  unfold primeLogWeight
  split_ifs with hn
  · exact (ArithmeticFunction.vonMangoldt_apply_prime hn).ge
  · exact ArithmeticFunction.vonMangoldt_nonneg

/-- Prime powers of exponent at least two carry exactly the difference of the
Chebyshev functions. -/
lemma sum_primePowerLogWeight (u : ℕ) :
    (∑ n ∈ Finset.Icc 1 u,
      (ArithmeticFunction.vonMangoldt n - primeLogWeight n)) =
        Chebyshev.psi u - Chebyshev.theta u := by
  rw [Finset.sum_sub_distrib]
  congr 1
  · simp only [Chebyshev.psi, Nat.floor_natCast]
    congr 1
  · simp only [Chebyshev.theta, Nat.floor_natCast, Finset.sum_filter,
      primeLogWeight]
    congr 1

/- OAI.NumberTheory.EgyptianFractions.PrimePowerFourierError -/
/-- Removing proper prime powers from a bounded complex-weighted sum costs
exactly at most the difference of the Chebyshev functions. The bound is
uniform in the phase and requires no cancellation hypothesis. -/
theorem norm_mangoldt_sum_sub_prime_sum_le (N : ℕ) (f : ℕ → ℂ)
    (hf : ∀ n ∈ Finset.Icc 1 N, ‖f n‖ ≤ 1) :
    ‖(∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * f n) -
      ∑ n ∈ Finset.Icc 1 N, (primeLogWeight n : ℂ) * f n‖ ≤
        Chebyshev.psi N - Chebyshev.theta N := by
  rw [← Finset.sum_sub_distrib, ← sum_primePowerLogWeight N]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro n hn
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (primeLogWeight_le_vonMangoldt n))]
  exact mul_le_of_le_one_right
    (sub_nonneg.mpr (primeLogWeight_le_vonMangoldt n)) (hf n hn)

/- OAI.NumberTheory.EgyptianFractions.PrimePowerPhaseError -/
/-- Removing higher prime powers from any bounded complex phase costs at most
exactly the elementary Chebyshev error. No distribution of primes is assumed. -/
theorem norm_mangoldt_sub_prime_phase_sum_le (N : ℕ) (w : ℕ → ℂ)
    (hw : ∀ n ∈ Finset.Icc 1 N, ‖w n‖ ≤ 1) :
    ‖(∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * w n) -
      ∑ n ∈ (Finset.Icc 1 N).filter Nat.Prime, (Real.log (n : ℝ) : ℂ) * w n‖ ≤
      Chebyshev.psi N - Chebyshev.theta N := by
  classical
  have hprime :
      (∑ n ∈ (Finset.Icc 1 N).filter Nat.Prime, (Real.log (n : ℝ) : ℂ) * w n) =
      ∑ n ∈ Finset.Icc 1 N, (primeLogWeight n : ℂ) * w n := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hp : n.Prime <;> simp [primeLogWeight, hp]
  rw [hprime]
  exact norm_mangoldt_sum_sub_prime_sum_le N w hw

end OAI.Problem337
