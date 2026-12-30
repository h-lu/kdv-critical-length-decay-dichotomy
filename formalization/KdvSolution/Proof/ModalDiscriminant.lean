module

public import KdvSolution.Proof.ModeJet
public import KdvSolution.Proof.Harmonics
public import KdvSolution.Proof.Counts

/-!
# The primitive coefficient, discriminant and the second endpoint derivative
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {a b : Pair} {p σ : ℝ}

def gapProduct (N : ℕ) (a : Pair) : ℝ :=
  27 * a.1 * a.2 * ((a.1:ℝ) + a.2) / ρ N ^ 3

theorem gapProduct_pos (ha : a ∈ pairs N) : 0 < gapProduct N a := by
  have hr := rho_pos (N:=N) ⟨a,ha⟩
  obtain ⟨hk,hl,_⟩ := pair_iff.mp ha
  unfold gapProduct
  positivity

theorem gapProduct_sq (ha : a ∈ pairs N) :
    gapProduct N a ^ 2 = 4 - 27 * freq N a ^ 2 := by
  have hr := (rho_pos (N:=N) ⟨a,ha⟩).ne'
  have hn : (a.1:ℝ)^2+a.1*a.2+(a.2:ℝ)^2 = N := by exact_mod_cast (pair_iff.mp ha).2.2
  unfold gapProduct freq numerator
  push_cast
  field_simp
  rw [show ρ N ^ 6 = (ρ N ^ 2)^3 by ring,rho_sq,← hn]
  ring

theorem disc_pos (ha : a ∈ pairs N) : 0 < 4 - 27 * freq N a ^ 2 := by
  rw [← gapProduct_sq ha]
  exact pow_pos (gapProduct_pos ha) _

theorem sqrt_disc (ha : a ∈ pairs N) : Real.sqrt (4 - 27 * freq N a ^ 2) = gapProduct N a := by
  rw [← gapProduct_sq ha,Real.sqrt_sq (gapProduct_pos ha).le]

theorem d_gap (ha : a ∈ signed N) : d N a * freq N a = -gapProduct N a := by
  rw [freq,← mul_div_assoc,d_formula ha,gapProduct]
  ring

theorem d_sq (ha : a ∈ signed N) :
    d N a ^ 2 = (4 - 27 * freq N a ^ 2) / freq N a ^ 2 := by
  rw [eq_div_iff (pow_ne_zero _ (freq_ne ha)),← mul_pow,d_gap ha,neg_sq,
    gapProduct_sq (Finset.mem_filter.mp ha).1]

theorem d_swap (ha : a ∈ signed N) : d N a.swap = -d N a := by
  have h : gapProduct N a.swap = gapProduct N a := by simp [gapProduct]; ring
  have he := d_gap (swap_signed ha)
  rw [h,freq_swap,mul_neg,neg_inj] at he
  apply mul_right_cancel₀ (freq_ne ha)
  rw [he,neg_mul,d_gap ha,neg_neg]

theorem second_initial (ha : a ∈ pairs N) : jet N a 2 0 = -(gapProduct N a : ℂ) := by
  have hr := (rho_pos (N:=N) ⟨a,ha⟩).ne'
  have hh : ∑ j, weight N a j * wave N a j ^ 2 = gapProduct N a := by
    simp [Fin.sum_univ_three,weight,wave,gapProduct]
    field_simp
    ring
  rw [jet,series_initial,← hh]
  push_cast
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [rate,mul_pow,Complex.I_sq]
  ring

theorem phase_add (N : ℕ) (p q : ℝ) : phase N (p+q) = phase N p * phase N q := by
  rw [phase,phase,phase,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem phase_stationary (hs : Stationary N) (ha : a ∈ pairs N) :
    phase N (freq N a) = 1 := by
  obtain ⟨n,_,hn⟩ := stationary_iff.mp hs
  have he : (a.1:ℤ)^2 + a.1*a.2 + (a.2:ℤ)^2 = 3*(n:ℤ)^2 := by
    exact_mod_cast (pair_iff.mp ha).2.2.trans hn
  have hd : (3:ℤ) ∣ (a.1-a.2:ℤ)^2 := ⟨(n:ℤ)^2-a.1*a.2,by linear_combination he⟩
  have hh : (3:ℤ) ∣ (a.1-a.2:ℤ) :=
    (by norm_num : Prime (3:ℤ)).dvd_of_dvd_pow hd
  have hy : (3:ℤ) ∣ numerator a := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh _) _
  obtain ⟨m,hm⟩ := hy
  have he' : (ρ N:ℂ)^3 * freq N a = 3 * (m:ℂ) := by
    exact_mod_cast (scale_freq (N:=N) ⟨a,ha⟩ a).trans (congrArg Int.cast hm)
  rw [phase,← Complex.exp_int_mul_two_pi_mul_I (-m)]
  push_cast
  congr 1
  linear_combination -2*π*Complex.I/3 * he'

end Kdv.Proof
