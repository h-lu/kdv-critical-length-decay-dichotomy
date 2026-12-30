module

public import KdvSolution.Proof.SevenBases
public import KdvSolution.Proof.RootClasses

/-!
# No rational root of any doubled cubic at the chosen bases
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Bases

variable {e m n N B q : ℕ} {a : Pair} {r : Fin 3 → ℂ} {σ : ℝ}

lemma seven_table : ∀ a b x : ZMod 7, a^2+a*b+b^2=0 →
    x^3+2*(2*a+b)*(a-b)*(a+2*b)=0 → a=0 ∧ b=0 ∧ x=0 := by
  decide +kernel

lemma seven_divides {a b x A : ℤ} (hA : 7 ∣ A) (ha : a^2+a*b+b^2=A)
    (hx : x^3-3*A*x+2*(2*a+b)*(a-b)*(a+2*b)=0) : 7 ∣ a ∧ 7 ∣ b ∧ 7 ∣ x := by
  have h₁ := congrArg (Int.castRingHom (ZMod 7)) ha
  have h₂ := congrArg (Int.castRingHom (ZMod 7)) hx
  have h₃ : (A:ZMod 7)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hA
  simp only [Int.coe_castRingHom] at h₁ h₂
  push_cast at h₁ h₂
  rw [h₃] at h₁
  rw [h₃,mul_zero,zero_mul,sub_zero] at h₂
  simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using seven_table a b x h₁ h₂

lemma no_double {a b x : ℤ} (he : e=1 ∨ e=3) (hn : a^2+a*b+b^2=e*7^n)
    (hb : 0 < b) (ha : b<a) (hx : x^3-3*((e:ℤ)*7^n)*x+2*(2*a+b)*(a-b)*(a+2*b)=0) :
    False := by
  induction n using Nat.strong_induction_on generalizing a b x with
  | ind n ih =>
    cases n with
    | zero =>
      rw [pow_zero,mul_one] at hn
      have hA : a ≥ 2 := by omega
      have hB : b ≥ 1 := by omega
      have hE : (e:ℤ) ≤ 3 := by omega
      nlinarith
    | succ n =>
      have hd : (7:ℤ) ∣ e*7^(n+1) := by rw [pow_succ]; exact (dvd_mul_left ..).mul_left _
      obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨y,rfl⟩⟩ := seven_divides hd hn hx
      cases n with
      | zero =>
        have : (7:ℤ) ∣ e := ⟨u^2+u*v+v^2,by
          apply mul_left_cancel₀ (by decide : (7:ℤ) ≠ 0)
          linear_combination -hn⟩
        omega
      | succ n =>
        rw [pow_succ (7:ℤ),pow_succ (7:ℤ) n] at hn hx
        have hu : u^2+u*v+v^2=e*7^n := by
          apply mul_left_cancel₀ (by decide : (49:ℤ) ≠ 0)
          linear_combination hn
        refine ih n (by omega) hu (by omega) (by omega) (x := y) ?_
        apply mul_left_cancel₀ (by decide : (343:ℤ) ≠ 0)
        linear_combination hx

lemma base_irrational (he : e=1 ∨ e=3) (ha : a ∈ positive (e*7^n))
    (hr : RootList (e*7^n) (2*freq (e*7^n) a) r) (i : Fin 3) : cl (r i) ≠ 0 := by
  obtain ⟨hp,hl⟩ := Finset.mem_filter.mp ha
  have hc : Critical (e*7^n) := ⟨_,hp⟩
  intro heq
  obtain ⟨z,hz⟩ := integer_of_rational_root hc (double_mem (pos_signed ha)) hr heq
  have ht := roots_eq hr i
  have hf : (ρ (e*7^n):ℂ)^3*freq (e*7^n) a=(numerator a:ℂ) := by
    exact_mod_cast scale_freq hc a
  rw [hz,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_left_comm _ (2:ℂ),hf] at ht
  obtain ⟨_,hb,hn⟩ := pair_iff.mp hp
  have he' : (a.1:ℤ)^2+a.1*(a.2:ℤ)+(a.2:ℤ)^2=e*7^n := by exact_mod_cast hn
  apply no_double (x := z) he he' (by omega) (by omega)
  unfold numerator at ht
  dsimp only at ht
  push_cast at ht
  simp only [mul_assoc]
  simp only [mul_assoc] at ht
  exact_mod_cast ht

end Kdv.Proof.Bases
