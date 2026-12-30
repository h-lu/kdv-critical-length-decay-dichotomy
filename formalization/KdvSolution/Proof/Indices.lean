module

public import KdvSpec

/-!
# Elementary identities for the ordered representations and their signed frequencies
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {a : Pair} {σ : ℝ}

theorem pair_iff : a ∈ pairs N ↔
    1 ≤ a.1 ∧ 1 ≤ a.2 ∧ a.1 ^ 2 + a.1*a.2 + a.2 ^ 2 = N := by
  simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h,-⟩,⟨k,-⟩⟩,e⟩
    exact ⟨h,k,e⟩
  · rintro ⟨h,k,rfl⟩
    exact ⟨⟨⟨h,by nlinarith⟩,⟨k,by nlinarith⟩⟩,rfl⟩

theorem pair_pos (ha : a ∈ pairs N) : 0 < N := by
  obtain ⟨h,k,e⟩ := pair_iff.mp ha
  nlinarith

theorem index_pos (h : Critical N) : 0 < N := h.elim fun _ ha => pair_pos ha

theorem rho_pos (h : Critical N) : 0 < ρ N := by
  have := index_pos h
  unfold ρ
  positivity

theorem rho_sq (N : ℕ) : ρ N ^ 2 = 3 * N := Real.sq_sqrt (by positivity)

theorem len_eq (N : ℕ) : len N = 2 * π * ρ N / 3 := by
  have h : Real.sqrt ((N : ℝ)/3) = ρ N / 3 := by
    have hs : 0 ≤ ρ N := Real.sqrt_nonneg _
    nlinarith [Real.sq_sqrt (show 0 ≤ (N : ℝ)/3 by positivity),
      Real.sqrt_nonneg ((N : ℝ)/3),rho_sq N]
  rw [len,h,mul_div_assoc]

theorem len_pos (h : Critical N) : 0 < len N := by
  rw [len_eq]; have := rho_pos h; positivity

theorem scale_freq (h : Critical N) (a : Pair) :
    ρ N ^ 3 * freq N a = (numerator a : ℝ) :=
  mul_div_cancel₀ _ (pow_ne_zero _ (rho_pos h).ne')

theorem scale_sum (h : Critical N) (hs : σ ∈ sums N) :
    ∃ z : ℤ, ρ N ^ 3 * σ = z := by
  obtain ⟨ij,_,rfl⟩ := Finset.mem_image.mp hs
  exact ⟨numerator ij.1 + numerator ij.2, by simp [sumFreq,mul_add,scale_freq h]⟩

theorem freq_pos_iff (ha : a ∈ pairs N) : 0 < freq N a ↔ a.2 < a.1 := by
  have hr := rho_pos (N := N) ⟨a,ha⟩
  obtain ⟨hx,hy,_⟩ := pair_iff.mp ha
  rw [freq, div_pos_iff_of_pos_right (by positivity), Int.cast_pos]
  have hp : 0 < (2 * a.1 + a.2 : ℤ) := by positivity
  have hq : 0 < (a.1 + 2 * a.2 : ℤ) := by positivity
  simp only [numerator, mul_pos_iff_of_pos_right hq, mul_pos_iff_of_pos_left hp, sub_pos,
    Int.ofNat_lt]

theorem freq_ne (ha : a ∈ signed N) : freq N a ≠ 0 := by
  obtain ⟨ha,hne⟩ := Finset.mem_filter.mp ha
  have hr := rho_pos (N := N) ⟨a,ha⟩
  obtain ⟨hx,hy,_⟩ := pair_iff.mp ha
  have hn : (a.1 : ℤ) - a.2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  unfold freq numerator
  exact div_ne_zero (Int.cast_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by positivity) hn)
    (by positivity))) (by positivity)

theorem pos_signed (ha : a ∈ positive N) : a ∈ signed N :=
  Finset.mem_filter.mpr ((Finset.mem_filter.mp ha).imp_right fun h => ne_of_gt h)

theorem double_mem (ha : a ∈ signed N) : 2 * freq N a ∈ sums N := by
  rw [two_mul]
  exact Finset.mem_image.mpr ⟨(a,a), Finset.mem_product.mpr ⟨ha,ha⟩, rfl⟩

theorem phase_ne (N : ℕ) (σ : ℝ) : phase N σ ≠ 0 := Complex.exp_ne_zero _

theorem phase_form : phase N σ = ePhase (-(ρ N : ℂ)^3 * σ / 3) := by
  unfold phase ePhase
  push_cast
  congr 1
  ring

theorem phase_cube (h : Critical N) (hs : σ ∈ sums N) : phase N σ ^ 3 = 1 := by
  obtain ⟨z,hz⟩ := scale_sum h hs
  rw [phase,← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I (-z)]
  push_cast
  congr 1
  have hh : (ρ N : ℂ)^3 * σ = (z : ℂ) := by exact_mod_cast hz
  rw [← hh]
  ring

theorem omega_split (h : Critical N) (hs : σ ∈ Ω N) : SplitsAt N σ := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨_,_,heq⟩ := pair_iff.mp ha
  refine ⟨(numerator a : ℚ), by rw [scale_freq h]; norm_cast, ?_⟩
  let k : ℚ := a.1
  let l : ℚ := a.2
  have hN : k^2 + k*l + l^2 = (N : ℚ) := by unfold k l; exact_mod_cast heq
  have he :
      Polynomial.X ^ 3 - Polynomial.C (3 * (N : ℚ)) * Polynomial.X + Polynomial.C (numerator a : ℚ) =
      (Polynomial.X - Polynomial.C (-2*k-l)) * (Polynomial.X - Polynomial.C (k-l)) *
        (Polynomial.X - Polynomial.C (k+2*l)) := by
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, numerator]
    push_cast
    rw [← hN]
    dsimp [k,l]
    ring
  unfold SplitCubic
  rw [he]
  exact ((Polynomial.Splits.X_sub_C _).mul (.X_sub_C _)).mul (.X_sub_C _)

end Kdv.Proof
