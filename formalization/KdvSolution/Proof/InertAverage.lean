module

public import KdvSolution.Proof.PrimeAverages
public import KdvSolution.Eisenstein.Lattice

/-!
# Restriction to the inert primes by the three additive characters
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Bases

open OAI.CubicFirstMoment

variable {x : ℝ} {z : ℂ} {w u : ℕ → ℂ} {k : ℕ}

def inert (p : ℕ) := p.Prime ∧ p % 3 = 2

def primes (k : ℕ) := (Finset.Ioc 0 (k^2)).filter inert

def avg (w : ℕ → ℂ) (k : ℕ) :=
  2 * (∑ p ∈ primes k, (Real.log (p:ℝ):ℂ) * w p) / (k:ℂ)^2

lemma chi_third (p : ℕ) : χ (1/3) p = omega^(p%3) := by
  have hc : omega^3=1 := by linear_combination (omega-1)*omega_quadratic
  have h : χ (1/3) p = omega^p := by
    rw [χ,ePhase,omega,← Complex.exp_nat_mul]
    congr 1
    ring
  rw [h]
  calc
    _ = omega^(p%3+3*(p/3)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,hc,one_pow,mul_one]

lemma chi_indicator (p : ℕ) :
    (if p%3=2 then (3:ℂ) else 0) = 1 + omega*χ (1/3) p + omega^2*χ (2/3) p := by
  rw [show (2:ℂ)/3 = 1/3 + 1/3 by ring,chi_add,chi_third]
  rcases (show p%3=0 ∨ p%3=1 ∨ p%3=2 by omega) with h|h|h
  · rw [h,ite_eq_right (by decide),pow_zero]
    linear_combination -omega_quadratic
  · rw [h,ite_eq_right (by decide),pow_one]
    linear_combination -(omega^2-omega+1)*omega_quadratic
  · rw [h,ite_eq_left rfl]
    have hc : omega^3=1 := by linear_combination (omega-1)*omega_quadratic
    linear_combination -(omega^3+2)*hc

lemma projection (x : ℂ) (k : ℕ) :
    avg (χ x) k =
      (2/3) * (fullMean (χ x) k + omega*fullMean (χ (x+1/3)) k +
        omega^2*fullMean (χ (x+2/3)) k) := by
  have hi : primes k = ((Finset.Ioc 0 (k^2)).filter Nat.Prime).filter (fun p => p%3=2) := by
    ext p
    simp [primes,inert,and_assoc]
  simp only [avg,fullMean,hi,Finset.sum_filter (p := fun p => p%3=2),
    ← mul_div_assoc,← add_div,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := chi_indicator p
  rw [chi_add,chi_add]
  split at h <;> rename_i ht
  · rw [ite_eq_left ht]
    linear_combination 2/3*(Real.log (p:ℝ):ℂ)*χ x p*h
  · rw [ite_eq_right ht]
    linear_combination 2/3*(Real.log (p:ℝ):ℂ)*χ x p*h

lemma shift_small (hx : Irrational x) (ha : IsAlgebraic ℚ x) (t : ℚ) :
    Tendsto (fullMean (χ (x+(t:ℂ)))) atTop (𝓝 0) := by
  have hi : Irrational (x+t) := by
    rintro ⟨u,hu⟩
    apply hx
    exact ⟨u-t,by rw [Rat.cast_sub,hu,add_sub_cancel_right]⟩
  simpa using prime_small hi (ha.add (isAlgebraic_ratCast ℚ t))

lemma avg_small (hx : Irrational x) (ha : IsAlgebraic ℚ x) :
    Tendsto (avg (χ x)) atTop (𝓝 0) := by
  have h := (((prime_small hx ha).add ((shift_small hx ha (1/3)).const_mul omega)).add
    ((shift_small hx ha (2/3)).const_mul (omega^2))).const_mul (2/3)
  convert h using 1
  · funext k
    rw [projection]
    push_cast
    rfl
  · simp

def mass (k : ℕ) : ℝ := 2 * (∑ p ∈ primes k, Real.log p) / (k:ℝ)^2

lemma mass_limit : Tendsto mass atTop (𝓝 1) := by
  have h := ((Chebyshev.tendsto_sum_log_prime_modEq_div_atTop
    (by decide : Nat.Coprime 2 3)).comp square_cast_atTop).const_mul 2
  have ht : Nat.totient 3 = 2 := by rw [Nat.totient_prime (by decide)]
  rw [ht] at h
  convert h using 1
  · funext k
    have he : ⌊(k:ℝ)^2⌋₊=k^2 := by rw [← Nat.cast_pow,Nat.floor_natCast]
    simp [mass,primes,inert,Function.comp_apply,he,Nat.ModEq,mul_div_assoc,Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    split <;> simp_all only [↓reduceIte,and_self]
  · norm_num

lemma avg_const (c : ℂ) : Tendsto (avg (fun _ => c)) atTop (𝓝 c) := by
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp mass_limit).mul_const c
  simp only [Function.comp_def,Complex.ofReal_one,one_mul] at h
  apply h.congr
  intro k
  simp only [avg,mass,← Finset.sum_mul]
  push_cast
  ring

lemma avg_add (w u : ℕ → ℂ) (k : ℕ) : avg (w+u) k = avg w k + avg u k := by
  simp only [avg,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_div]

lemma avg_mul (c : ℂ) (w : ℕ → ℂ) (k : ℕ) : avg (c • w) k = c * avg w k := by
  simp only [avg,Pi.smul_apply,smul_eq_mul,mul_left_comm (↑(Real.log _):ℂ) c,
    ← Finset.mul_sum]
  ring

end Kdv.Proof.Bases
