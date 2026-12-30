module

public import KdvSolution.Proof.PrimitiveTriples

/-!
# The two finite residue restrictions on the root triples
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

variable {a b c d m n k : ℤ} {h : ℕ}

lemma five_table : ∀ a b c d : ZMod 5, form c d = form a b →
    (prod3 c d = 2*prod3 a b ∨ prod3 c d = 3*prod3 a b) → prod3 a b = 0 := by
  decide +kernel

def choice16 (A : ZMod 16) : ZMod 16 := if A=3 ∨ A=15 then 2 else 6

lemma sixteen_table : ∀ a b : ZMod 16, 4*(form a b - 3)=0 →
    prod3 a b=choice16 (form a b) ∨ prod3 a b= -choice16 (form a b) := by
  decide +kernel

lemma Triples.modulo (ht : Triples h a b c d) (p : ℕ) :
    form (c:ZMod p) d = form (a:ZMod p) b ∧ prod3 (c:ZMod p) d = h*prod3 (a:ZMod p) b := by
  have he := congrArg (Int.castRingHom (ZMod p)) ht.norm
  have hf := congrArg (Int.castRingHom (ZMod p)) ht.product
  simpa [form,prod3] using And.intro he hf

lemma Triples.five (ht : Triples h a b c d) (hh : h=2 ∨ h=3) : (5:ℤ) ∣ prod3 a b := by
  obtain ⟨he,hf⟩ := ht.modulo 5
  have hn := five_table _ _ _ _ he (by
    rcases hh with rfl|rfl
    · exact .inl (by simpa using hf)
    · exact .inr (by simpa using hf))
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (prod3 a b) 5).mp
  simpa [prod3] using hn

lemma Triples.four (ht : Triples 3 a b c d) : ¬ (4:ℤ) ∣ form a b - 3 := by
  intro hh
  have hf : 4*(form (a:ZMod 16) b-3) = 0 := by
    have hd : 16 ∣ 4*(form a b-3) := by obtain ⟨k,hk⟩ := hh; exact ⟨k,by rw [hk]; ring⟩
    simpa [form] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mpr hd
  obtain ⟨he,hc⟩ := ht.modulo 16
  have h₁ := sixteen_table _ _ hf
  have h₂ := sixteen_table (c:ZMod 16) d (by rw [he]; exact hf)
  rw [he,hc] at h₂
  unfold choice16 at h₁ h₂
  split at h₁ <;> rename_i h
  · rw [ite_eq_left h] at h₂
    rcases h₁ with h₁|h₁ <;> rw [h₁] at h₂ <;> exact absurd h₂ (by decide)
  · rw [ite_eq_right h] at h₂
    rcases h₁ with h₁|h₁ <;> rw [h₁] at h₂ <;> exact absurd h₂ (by decide)

lemma prod_four (hs : ¬(2:ℤ) ∣ a+b) (hd : ¬(4:ℤ) ∣ form a b-3) : (4:ℤ) ∣ a*b := by
  have h₁ : (2:ZMod 4)*((a:ZMod 4)+b) ≠ 0 := by
    intro he
    have ht : (4:ℤ) ∣ 2*(a+b) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (by simpa using he)
    omega
  have h₂ : form (a:ZMod 4) b ≠ 3 := by
    intro he
    apply hd
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
    simpa [form] using sub_eq_zero.mpr he
  have hm := (by decide : ∀ x y : ZMod 4, 2*(x+y) ≠ 0 → form x y ≠ 3 → x*y=0) a b h₁ h₂
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (by simpa using hm)

end Kdv.Proof.Kummer
