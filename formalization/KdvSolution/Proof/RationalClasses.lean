module

public import KdvSolution.Proof.TransferMultiples

/-!
# The nine possible classes on the split quotient
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

open Eis

lemma nat_class {a : ℕ} (ha : a ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → 3 ∣ a.factorization p) :
    ∃ i j r : ℕ, i < 3 ∧ j < 3 ∧ a=2^i*3^j*r^3 := by
  let s := insert 2 (insert 3 a.primeFactors)
  let f (p : ℕ) := a.factorization p
  refine ⟨f 2 % 3,f 3 % 3,∏ p ∈ s, p^(f p/3),Nat.mod_lt _ (by decide),
    Nat.mod_lt _ (by decide),?_⟩
  have mem (p : ℕ) (hp : p ∈ s) : p.Prime := by
    simp only [s,Finset.mem_insert] at hp
    rcases hp with rfl|rfl|hp <;> first | decide | exact Nat.prime_of_mem_primeFactors hp
  have eq : a=∏ p ∈ s, p^(f p) := by
    refine (Nat.prod_primeFactors_pow_factorization ha).trans (Finset.prod_subset ?_ ?_)
    · exact fun p hp => by simp [s,hp]
    · intro p hp hn
      have hd : ¬p ∣ a := fun hd => hn (Nat.mem_primeFactors.mpr ⟨mem p hp,hd,ha⟩)
      simp [Nat.factorization_eq_zero_of_not_dvd hd]
  have factor (p : ℕ) (hp : p ∈ s) :
      p^(f p) = ((if p=2 then p^(f p%3) else 1)*(if p=3 then p^(f p%3) else 1)) *
      (p^(f p/3))^3 := by
    rw [← pow_mul]
    rcases eq_or_ne p 2 with rfl|h₂
    · simp only [ite_true,show (2:ℕ)≠3 by decide,ite_false,mul_one,← pow_add]
      congr 1
      omega
    rcases eq_or_ne p 3 with rfl|h₃
    · simp only [ite_true,show (3:ℕ)≠2 by decide,ite_false,one_mul,← pow_add]
      congr 1
      omega
    have hh : 3 ∣ f p := h p (mem p hp) h₂ h₃
    simp only [h₂,h₃,ite_false,one_mul]
    rw [Nat.div_mul_cancel hh]
  conv_lhs => rw [eq,Finset.prod_congr rfl factor]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_pow,
    Finset.prod_ite_eq',Finset.prod_ite_eq']
  simp [s]

lemma int_order {X Y T p : ℤ} (h : (Y-T)*(Y+T)=X^3) (hx : X ≠ 0)
    (hn : ¬ p ∣ Y-T ∨ ¬ p ∣ Y+T) :
    3 ∣ (Y-T).natAbs.factorization p.natAbs := by
  have hh : (Y-T).natAbs*(Y+T).natAbs = X.natAbs^3 := by
    rw [← Int.natAbs_mul,h,Int.natAbs_pow]
  have hx' := pow_ne_zero 3 (Int.natAbs_ne_zero.mpr hx)
  have h₁ : (Y-T).natAbs ≠ 0 := left_ne_zero_of_mul (hh.symm ▸ hx')
  have h₂ : (Y+T).natAbs ≠ 0 := right_ne_zero_of_mul (hh.symm ▸ hx')
  rcases hn with hn|hn
  · rw [Nat.factorization_eq_zero_of_not_dvd (mt Int.natAbs_dvd_natAbs.mp hn)]
    exact dvd_zero _
  have he := congrArg (fun n : ℕ => n.factorization p.natAbs) hh
  simp only [Nat.factorization_mul h₁ h₂,Nat.factorization_pow,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (mt Int.natAbs_dvd_natAbs.mp hn),
    add_zero,Finsupp.smul_apply,smul_eq_mul] at he
  exact ⟨_,he⟩

lemma no_common {X Y Z a b : ℤ} (hz : IsCoprime X Z) (hb : b ∣ 2^5*3)
    (h : (Y-(a*X+b*Z^2)*Z)*(Y+(a*X+b*Z^2)*Z)=X^3)
    {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (h₃ : p ≠ 3) :
    ¬ (p:ℤ) ∣ Y-(a*X+b*Z^2)*Z ∨ ¬ (p:ℤ) ∣ Y+(a*X+b*Z^2)*Z := by
  by_contra! hn
  obtain ⟨hl,hr⟩ := hn
  have hpi := Nat.prime_iff_prime_int.mp hp
  have hn₂ : ¬(p:ℤ) ∣ 2 := by
    exact_mod_cast (fun hd : p ∣ 2 => h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
  have hn₃ : ¬(p:ℤ) ∣ 3 := by
    exact_mod_cast (fun hd : p ∣ 3 => h₃ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd))
  have hx := hpi.dvd_of_dvd_pow (n := 3) (a := X) (by rw [← h]; exact dvd_mul_of_dvd_left hl _)
  have hz' : ¬ (p:ℤ) ∣ Z := fun he => hpi.not_isUnit (hz.isUnit_of_dvd' hx he)
  have ht := dvd_sub hr hl
  rw [show Y+(a*X+b*Z^2)*Z-(Y-(a*X+b*Z^2)*Z)=2*((a*X+b*Z^2)*Z) by ring] at ht
  have hm := (hpi.dvd_or_dvd ((hpi.dvd_or_dvd ht).resolve_left hn₂)).resolve_right hz'
  have hh := dvd_sub hm (dvd_mul_of_dvd_right hx a)
  rw [add_sub_cancel_left] at hh
  have hd := (hpi.dvd_or_dvd hh).resolve_right (fun he => hz' (hpi.dvd_of_dvd_pow he))
  exact hn₂ (hpi.dvd_of_dvd_pow ((hpi.dvd_or_dvd (hd.trans hb)).resolve_right hn₃))

end Kdv.Proof.Kummer
