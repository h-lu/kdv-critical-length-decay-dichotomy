module

public import KdvSolution.Proof.CubicRoots

/-!
# When a split cubic is off the spectrum its root is repeated
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {σ : ℝ}

theorem ordered_integer_roots {b : ℤ} (hs : SplitCubic (3 * (N : ℚ)) b) :
    ∃ x y z : ℤ, x ≤ y ∧ y ≤ z ∧ x+y+z = 0 ∧ x*y+x*z+y*z = -3*N ∧ x*y*z = -b ∧
      3 ∣ x + b ∧ 3 ∣ y + b ∧ 3 ∣ z + b := by
  obtain ⟨x,y,z,h₁,h₂,h₃,hx,hy,hz⟩ := split_integer hs
  have ord : x ≤ y ∧ y ≤ z ∨ x ≤ z ∧ z ≤ y ∨ y ≤ x ∧ x ≤ z ∨
      y ≤ z ∧ z ≤ x ∨ z ≤ x ∧ x ≤ y ∨ z ≤ y ∧ y ≤ x := by omega
  rcases ord with ⟨ha,hc⟩|⟨ha,hc⟩|⟨ha,hc⟩|⟨ha,hc⟩|⟨ha,hc⟩|⟨ha,hc⟩
  · exact ⟨x,y,z,ha,hc,h₁,h₂,h₃,hx,hy,hz⟩
  · refine ⟨x,z,y,ha,hc,by omega,?_,?_,hx,hz,hy⟩
    · linear_combination h₂
    · linear_combination h₃
  · refine ⟨y,x,z,ha,hc,by omega,?_,?_,hy,hx,hz⟩
    · linear_combination h₂
    · linear_combination h₃
  · refine ⟨y,z,x,ha,hc,by omega,?_,?_,hy,hz,hx⟩
    · linear_combination h₂
    · linear_combination h₃
  · refine ⟨z,x,y,ha,hc,by omega,?_,?_,hz,hx,hy⟩
    · linear_combination h₂
    · linear_combination h₃
  · refine ⟨z,y,x,ha,hc,by omega,?_,?_,hz,hy,hx⟩
    · linear_combination h₂
    · linear_combination h₃

theorem split_param {b : ℤ} (hs : SplitCubic (3 * (N : ℚ)) b) :
    ∃ k l : ℕ, k^2 + k*l + l^2 = N ∧ numerator (k,l) = b := by
  obtain ⟨x,y,z,xy,yz,hsum,hpair,hprod,hx,hy,hz⟩ := ordered_integer_roots hs
  let k := ((y-x)/3).toNat
  let l := ((z-y)/3).toNat
  have h0 : x = -2*(k:ℤ)-l := by unfold k l; omega
  have h1 : y = (k:ℤ)-l := by unfold k l; omega
  have h2 : z = (k:ℤ)+2*l := by unfold k l; omega
  rw [h0,h1,h2] at hpair hprod
  refine ⟨k,l,?_,?_⟩
  · have he : (k:ℤ)^2 + k*(l:ℤ) + (l:ℤ)^2 = N := by
      apply mul_left_cancel₀ (show (-3:ℤ) ≠ 0 by decide)
      linear_combination hpair
    exact_mod_cast he
  · simp only [numerator]
    linear_combination -hprod

theorem split_at_integer (h : Critical N) (hs : σ ∈ sums N) (hc : SplitsAt N σ) :
    ∃ b : ℤ, ρ N ^ 3 * σ = b ∧ SplitCubic (3 * (N:ℚ)) b := by
  obtain ⟨b,hb⟩ := scale_sum h hs
  obtain ⟨B,e,hB⟩ := hc
  have he : B = (b:ℚ) := by exact_mod_cast e.trans hb
  exact ⟨b,hb,he ▸ hB⟩

theorem split_repeated (h : Critical N) (hs : σ ∈ sums N) (hc : SplitsAt N σ)
    (ho : σ ∉ Ω N) :
    ∃ a : ℤ, a ≠ 0 ∧ (N:ℤ) = a^2 ∧ ρ N ^ 3 * σ = 2*(a:ℝ)^3 := by
  obtain ⟨b,hb,hsp⟩ := split_at_integer h hs hc
  obtain ⟨k,l,he,hf⟩ := split_param hsp
  have hh : freq N (k,l) = σ := by
    apply mul_left_cancel₀ (pow_ne_zero 3 (rho_pos h).ne')
    rw [scale_freq h,hf,hb]
  have hp := index_pos h
  by_cases hk : k = 0
  · subst k
    simp only [numerator, Nat.cast_zero] at hf
    have hl : l ≠ 0 := by intro hz; simp [hz] at he; omega
    have hN : l^2 = N := by simpa using he
    refine ⟨-(l:ℤ),by simpa using hl,by rw [neg_sq]; exact_mod_cast hN.symm,?_⟩
    rw [hb,← hf]
    push_cast
    ring
  by_cases hl : l = 0
  · subst l
    simp only [numerator, Nat.cast_zero] at hf
    have hN : k^2 = N := by simpa using he
    refine ⟨(k:ℤ),by exact_mod_cast hk,by exact_mod_cast hN.symm,?_⟩
    rw [hb,← hf]
    push_cast
    ring
  exact (ho (Finset.mem_image.mpr ⟨(k,l),pair_iff.mpr
    ⟨Nat.pos_of_ne_zero hk,Nat.pos_of_ne_zero hl,he⟩,hh⟩)).elim

theorem exp_of_integral_residue {x b : ℤ} (hx : 3 ∣ x + b)
    (hb : ρ N ^ 3 * σ = b) : Complex.exp (2 * π * Complex.I * x / 3) = phase N σ := by
  obtain ⟨k,hk⟩ := hx
  have he : (x:ℂ) + b = 3*k := by exact_mod_cast hk
  have hz : (ρ N:ℂ)^3 * σ = b := by exact_mod_cast hb
  rw [phase_form,ePhase,neg_mul,hz]
  rw [show 2 * (π:ℂ) * Complex.I * x / 3 =
      2 * (π:ℂ) * Complex.I * (-(b:ℂ)/3) + k*(2*π*Complex.I) by
        linear_combination (2*(π:ℂ)*Complex.I/3)*he,Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I,mul_one]

end Kdv.Proof
