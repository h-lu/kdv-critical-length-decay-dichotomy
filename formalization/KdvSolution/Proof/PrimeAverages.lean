module

public import KdvSolution.Proof.VaughanSaving
public import KdvSolution.Vaughan.Deletion

/-!
# Fourier cancellation on primes for real algebraic irrational phases
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Bases

open OAI.Problem337 OAI.Problem337.Vaughan
open scoped ArithmeticFunction

variable {x : ℝ} {d k q : ℕ}

def χ (z : ℂ) (n : ℕ) := ePhase (z*n)

lemma chi_add (z w : ℂ) (n : ℕ) : χ (z+w) n = χ z n * χ w n := by
  rw [χ,χ,χ,ePhase,ePhase,ePhase,add_mul,mul_add,Complex.exp_add]

lemma chi_neg (z : ℂ) (n : ℕ) : χ (-z) n = (χ z n)⁻¹ := by
  rw [χ,χ,ePhase,ePhase,neg_mul,mul_neg,Complex.exp_neg]

lemma chi_sub (z w : ℂ) (n : ℕ) : χ (z-w) n = χ z n / χ w n := by
  rw [sub_eq_add_neg,chi_add,chi_neg,div_eq_mul_inv]

@[simp] lemma chi_zero (n : ℕ) : χ 0 n = 1 := by simp [χ,ePhase]
lemma chi_ne (z : ℂ) (n : ℕ) : χ z n ≠ 0 := Complex.exp_ne_zero _

lemma chi_norm (z : ℂ) (n : ℕ) : ‖χ z n‖ = Real.exp (-2*π*z.im*n) := by
  rw [χ,ePhase,Complex.norm_exp]
  congr 1
  simp
  ring

@[simp] lemma chi_real (x : ℝ) (n : ℕ) : ‖χ x n‖ = 1 := by simp [chi_norm]

lemma chi_phase (x : ℝ) (n : ℕ) : VaughanBilinear.phase (x*n) = χ x n := by
  rw [χ,ePhase,VaughanBilinear.phase,Real.fourierChar_apply]
  push_cast
  congr 1
  ring

def fullMean (w : ℕ → ℂ) (k : ℕ) : ℂ :=
  (∑ p ∈ (Finset.Ioc 0 (k^2)).filter Nat.Prime, (Real.log (p:ℝ):ℂ)*w p) / (k:ℂ)^2

lemma square_cast_atTop : Tendsto (fun k : ℕ => (k:ℝ)^2) atTop atTop := by
  simpa only [Function.comp_def,Nat.cast_pow] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp sq_atTop

lemma prime_power_error :
    Tendsto (fun k : ℕ => (Chebyshev.psi ((k:ℝ)^2)-Chebyshev.theta ((k:ℝ)^2))/(k:ℝ)^2)
      atTop (𝓝 0) :=
  Chebyshev.isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero.comp square_cast_atTop

lemma deletion_small (x : ℝ) : Tendsto (fun k : ℕ =>
    weightedSum (Finset.Ioc 0 (k^2)) (fun n => VaughanBilinear.phase (x*n)) Λ / (k:ℂ)^2 -
    fullMean (χ x) k) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun k => ?_) prime_power_error
  have h := norm_mangoldt_sub_prime_phase_sum_le (k^2) (χ x) (by simp)
  rw [show Finset.Icc 1 (k^2) = Finset.Ioc 0 (k^2) by ext; simp [Nat.succ_le_iff]] at h
  rw [Nat.cast_pow] at h
  simp only [fullMean,weightedSum,chi_phase,← sub_div,norm_div,norm_pow,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

lemma prime_small (hx : Irrational x) (ha : IsAlgebraic ℚ x) :
    Tendsto (fullMean (χ x)) atTop (𝓝 0) := by
  simpa only [sub_sub_cancel,sub_zero] using (mangoldt_small hx ha).sub (deletion_small x)

end Kdv.Proof.Bases
