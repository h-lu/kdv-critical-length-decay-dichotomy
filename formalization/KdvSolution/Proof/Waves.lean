module

public import KdvSolution.Proof.Harmonics

/-!
# The three ordered spatial wavenumbers and uniqueness of a frequency
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {a b : Pair}

theorem swap_mem (h : a ∈ pairs N) : a.swap ∈ pairs N := by
  obtain ⟨hk,hl,he⟩ := pair_iff.mp h
  exact pair_iff.mpr ⟨hl,hk,by simp; rw [← he]; ring⟩

theorem freq_swap (N : ℕ) (a : Pair) : freq N a.swap = -freq N a := by
  simp [freq,numerator]
  ring

theorem not_swap (ha : a ∈ signed N) : a.swap ≠ a := by
  intro h
  exact (Finset.mem_filter.mp ha).2 (congrArg Prod.snd h)

/-- Scaled roots, in increasing order. -/
def raw (a : Pair) : Fin 3 → ℤ :=
  ![-2*(a.1:ℤ)-a.2, (a.1:ℤ)-a.2, (a.1:ℤ)+2*a.2]

theorem as_wave (N : ℕ) (a : Pair) (j : Fin 3) :
    wave N a j = (raw a j:ℝ)/ρ N := by
  fin_cases j <;> simp [raw,wave]

theorem raw_lt (ha : a ∈ pairs N) :
    raw a 0 < raw a 1 ∧ raw a 1 < raw a 2 := by
  obtain ⟨hk,hl,-⟩ := pair_iff.mp ha
  simp [raw]
  omega

theorem raw_distinct (ha : a ∈ pairs N) : Function.Injective (raw a) := by
  obtain ⟨h1,h2⟩ := raw_lt ha
  intro i j
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

theorem wave_inj (ha : a ∈ pairs N) : Function.Injective (wave N a) := by
  have h := (rho_pos (N:=N) ⟨a,ha⟩).ne'
  intro i j he
  rw [as_wave,as_wave,div_left_inj₀ h] at he
  exact raw_distinct ha (Int.cast_injective he)

theorem raw_poly (ha : a ∈ pairs N) (x : ℤ) :
    x^3-3*N*x + numerator a =
    (x-raw a 0)*(x-raw a 1)*(x-raw a 2) := by
  rw [← (pair_iff.mp ha).2.2]
  simp [raw,numerator]
  ring

theorem raw_root (ha : a ∈ pairs N) (i : Fin 3) :
    (raw a i)^3-3*N*raw a i + numerator a = 0 := by
  rw [raw_poly ha]
  fin_cases i <;> simp

theorem wave_cubic (ha : a ∈ pairs N) (i : Fin 3) :
    wave N a i - (wave N a i)^3 = freq N a := by
  have he : (raw a i:ℝ)^3 - 3*N*(raw a i:ℝ) + numerator a = 0 :=
    by exact_mod_cast raw_root ha i
  have hr := (rho_pos (N:=N) ⟨a,ha⟩).ne'
  rw [as_wave,freq]
  field_simp
  rw [rho_sq]
  linear_combination -he

theorem raw_outer (ha : a ∈ pairs N) (hb : b ∈ pairs N)
    (h : numerator a = numerator b) : raw b 0 ≤ raw a 0 ∧ raw a 2 ≤ raw b 2 := by
  obtain ⟨h1,h2⟩ := raw_lt hb
  have hm (i : Fin 3) : raw b 0 ≤ raw a i ∧ raw a i ≤ raw b 2 := by
    have he := raw_root ha i
    rw [h, raw_poly hb] at he
    simp only [mul_eq_zero,sub_eq_zero] at he
    omega
  exact ⟨(hm 0).1,(hm 2).2⟩

theorem freq_inj (N : ℕ) : InjOn (freq N) (pairs N : Set Pair) := by
  intro a ha b hb he
  change a ∈ pairs N at ha
  change b ∈ pairs N at hb
  have hc : Critical N := ⟨a,ha⟩
  have h : numerator a = numerator b := by
    apply Int.cast_injective (α:=ℝ)
    rw [← scale_freq hc,← scale_freq hc,he]
  have h1 := raw_outer ha hb h
  have h2 := raw_outer hb ha h.symm
  simp [raw] at h1 h2
  ext <;> omega

theorem wave_weights (ha : a ∈ pairs N) :
    ∑ i, (weight N a i)^2 = 6 := by
  have hr := (rho_pos (N:=N) ⟨a,ha⟩).ne'
  have he : (a.1:ℝ)^2+a.1*a.2+(a.2:ℝ)^2=N := by exact_mod_cast (pair_iff.mp ha).2.2
  simp [Fin.sum_univ_three,weight,wave]
  field_simp
  rw [rho_sq]
  linear_combination 18*he

theorem weight_zero (N : ℕ) (a : Pair) : ∑ i, weight N a i = 0 := by
  simp [weight,Fin.sum_univ_three]
  ring

theorem weight_wave_zero (N : ℕ) (a : Pair) : ∑ i, weight N a i * wave N a i = 0 := by
  simp [weight,Fin.sum_univ_three]
  ring

end Kdv.Proof
