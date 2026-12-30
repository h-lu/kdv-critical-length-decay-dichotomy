module

public import KdvSolution.Proof.IntegralSpectrum

/-!
# From the common rational cubic obstruction to the two harmonic exclusions
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {p : ℝ} {a : Pair}

theorem exclude_multiple
    (obs : ∀ (A B : ℚ) (h : ℕ), h = 2 ∨ h = 3 →
      SplitCubic A B → SplitCubic A (h * B) → B = 0)
    (hc : Critical N) (hp : p ∈ Ω N) (hn : p ≠ 0) (h : ℕ) (hh : h = 2 ∨ h = 3) :
    ¬SplitsAt N (h*p) := by
  obtain ⟨b,hb,s⟩ := omega_split hc hp
  rintro ⟨d,hd,t⟩
  have he : d = h*b := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rw [hd,hb]
    ring
  rw [he] at t
  rw [obs _ _ _ hh s t, Rat.cast_zero] at hb
  exact mul_ne_zero (pow_ne_zero _ (rho_pos hc).ne') hn hb.symm

theorem phase_double (hc : Critical N) (ha : a ∈ pairs N) :
    Complex.exp ((4 * π * ((a.1 : ℝ) - a.2) / 3 : ℝ) * Complex.I) =
      phase N (2 * freq N a) := by
  have hm := (pair_iff.mp ha).2.2
  have hres : (3 : ℤ) ∣ ((a.1:ℤ)-a.2) + numerator a := by
    apply residue (N := N)
    rw [← hm,numerator]
    push_cast
    ring
  have hb : ρ N ^ 3 * (2 * freq N a) = ((2 * numerator a : ℤ) : ℝ) := by
    push_cast
    rw [mul_left_comm,scale_freq hc]
  rw [← exp_of_integral_residue (x:=2*((a.1:ℤ)-a.2)) (by
    rw [← mul_add]; exact dvd_mul_of_dvd_right hres 2) hb]
  push_cast
  congr 1
  ring

theorem d_formula (ha : a ∈ signed N) :
    d N a * (numerator a : ℝ) = -27 * a.1 * a.2 * ((a.1:ℝ) + a.2) := by
  obtain ⟨hs,hne⟩ := Finset.mem_filter.mp ha
  have hr := (rho_pos (N:=N) ⟨a,hs⟩).ne'
  obtain ⟨hx,hy,-⟩ := pair_iff.mp hs
  have hm : (a.1:ℝ)-a.2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hq : (a.1:ℝ)+2*a.2 ≠ 0 := by positivity
  simp [d,Fin.sum_univ_three,weight,wave,numerator]
  rw [show -(2*(a.1:ℝ))-a.2 = -(2*a.1+a.2) by ring]
  field_simp
  ring

theorem d_ne (ha : a ∈ signed N) : d N a ≠ 0 := by
  have eq := d_formula ha
  obtain ⟨hx,hy,-⟩ := pair_iff.mp (Finset.mem_filter.mp ha).1
  intro h
  rw [h,zero_mul,neg_mul,neg_mul,neg_mul,eq_neg_iff_add_eq_zero,zero_add] at eq
  exact (show 0 < 27 * (a.1:ℝ) * a.2 * ((a.1:ℝ)+a.2) by positivity).ne' eq

end Kdv.Proof
