module

public import KdvSolution.Proof.Modes
public import KdvSolution.Proof.IntegralSpectrum

/-!
# The remaining split case of the interaction response
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {σ L : ℝ}

/-- Two different exponents with a common endpoint phase, of which one is double. -/
theorem repeated_homogeneous {a b : ℂ} (hL : 0 < L)
    (ha : a^3+a = Complex.I*σ) (hb : b^3+b = Complex.I*σ)
    (hd : 3*a^2+1 = 0) (hab : a ≠ b) (he : Complex.exp (a*L) = Complex.exp (b*L)) :
    ZeroBC L σ := by
  intro u v w hu h0 h1 h2
  have h₁ := hu.endpoint hL ha h0 h1 h2
  have h₂ := hu.endpoint hL hb h0 h1 h2
  rw [← he] at h₂
  have hv : v 0 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
    linear_combination mul_left_cancel₀ (Complex.exp_ne_zero _) (h₁.symm.trans h₂)
  have hrep := hu.repeated hL ha hd L (right_mem_Icc.mpr hL.le)
  simp only [h0,h1,h2,hv,moment,mul_zero,add_zero,zero_sub,neg_eq_zero] at hrep
  have hwL : w L = 0 := (mul_eq_zero.mp hrep).resolve_left
    (Complex.ofReal_ne_zero.mpr hL.ne')
  rw [hv,mul_zero,add_zero,hwL] at h₁
  have hw := (mul_eq_zero.mp h₁.symm).resolve_left (Complex.exp_ne_zero _)
  exact hu.zero_initial hL ha hb hab h0 hv hw

theorem repeated_solution (h : Critical N) (hs : σ ∈ sums N) (hn : σ ≠ 0)
    (hc : SplitsAt N σ) (ho : σ ∉ Ω N) :
    Γ N σ = 0 ∧ UniqueBoundary N σ (phase N σ) (Γ N σ) := by
  obtain ⟨a,ha,hN,hσ⟩ := split_repeated h hs hc ho
  have hN' : (N:ℂ) = (a:ℂ)^2 := by exact_mod_cast hN
  have hσ' : (ρ N:ℂ)^3 * σ = 2*(a:ℂ)^3 := by exact_mod_cast hσ
  have ho' (z : ℤ) (hroot : z^3 - 3*(N:ℤ)*z + 2*a^3 = 0) :
      Complex.exp (exponent N (z:ℂ)*len N) = phase N σ := by
    rw [exponent_endpoint h]
    exact exp_of_integral_residue (residue hroot) (by push_cast; exact hσ)
  have hp : Complex.exp (exponent N (a:ℂ)*len N) = phase N σ :=
    ho' a (by rw [hN]; ring)
  have hq : Complex.exp (exponent N (-2*(a:ℂ))*len N) = phase N σ := by
    simpa only [Int.cast_mul,Int.cast_neg,Int.cast_ofNat] using ho' (-2*a) (by rw [hN]; ring)
  let r : Fin 2 → ℂ := ![a,-2*a]
  have hr (i : Fin 2) : r i^3 - 3*(N:ℂ)*r i + (ρ N:ℂ)^3*σ = 0 := by
    rw [hN',hσ']
    fin_cases i <;> simp [r] <;> ring
  have hdist : r 0 ≠ r 1 := by
    change (a:ℂ) ≠ -2*a
    intro he
    apply (Int.cast_ne_zero.mpr ha : (a:ℂ) ≠ 0)
    linear_combination he/3
  have hd : 3*(exponent N (r 0))^2 + 1 = 0 := by
    have hrho : (ρ N:ℂ)^2 = 3*(a:ℂ)^2 := by
      rw [← hN']
      exact_mod_cast rho_sq N
    have hne := Complex.ofReal_ne_zero.mpr (rho_pos h).ne'
    change 3*(exponent N a)^2+1=0
    unfold exponent
    field_simp
    rw [Complex.I_sq,hrho]
    ring
  have hz := repeated_homogeneous (len_pos h) (exponent_root h (hr 0))
    (exponent_root h (hr 1)) hd ((exponent_injective h).ne hdist) (hp.trans hq.symm)
  have hx (i) : Complex.exp (exponent N (r i)*len N) = phase N σ * 1 := by
    rw [mul_one]
    fin_cases i
    · exact hp
    · exact hq
  let c : Fin 2 → ℂ := ![-2/3,-1/3]
  obtain ⟨u,v,w,hu,hv⟩ := boundary_of_coeff h σ (phase N σ) r (fun _ => 1) c hr hx
    (by simp [Fin.sum_univ_two,c]; ring)
    (by simp [Fin.sum_univ_two,c]; ring)
    (by simp [Fin.sum_univ_two,c,r]; ring)
  obtain ⟨he,hb⟩ := gamma_of_solution h hn ho hz hu
  refine ⟨he.trans (hv.trans ?_),hb⟩
  rw [show ∑ i, c i * r i = 0 by simp [Fin.sum_univ_two,c,r]; ring,mul_zero]

theorem zero_response (h : σ = 0 ∨ σ ∈ Ω N) : Γ N σ = 0 := by
  unfold Γ
  split
  · rename_i he
    simpa [Responds,h] using he.exists.choose_spec
  · rfl

theorem gamma_split (h : Critical N) (hs : σ ∈ sums N) (hn : σ ≠ 0)
    (hc : SplitsAt N σ) : Γ N σ = 0 := by
  by_cases ho : σ ∈ Ω N
  · exact zero_response (Or.inr ho)
  · exact (repeated_solution h hs hn hc ho).1

end Kdv.Proof
