module

public import KdvSolution.Proof.TripleCoordinates

/-!
# The discriminant square under a common change of scale
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

variable {a b c d m n k : ℤ} {h : ℕ}

def sextic (h : ℕ) (m n : ℤ) : ℤ :=
  (m^2+3*n^2)^3-27*(h:ℤ)^2*n^2*(m^2-n^2)^2

lemma Triples.discriminant (ht : Triples h a b c d) :
    (4*((c-d)*(2*c+d)*(c+2*d)))^2 = sextic h (a-b) (a+b) := by
  have hdisc : ((c-d)*(2*c+d)*(c+2*d))^2=4*(form c d)^3-27*(prod3 c d)^2 := by
    unfold form prod3
    ring
  rw [mul_pow,hdisc,ht.norm,ht.product]
  unfold form prod3 sextic
  ring

lemma Triples.square (ht : Triples h a b c d) (hk : k ≠ 0) (he : a-b=k*m) (hf : a+b=k*n) :
    ∃ Y : ℤ, Y^2=sextic h m n := by
  let X := 4*((c-d)*(2*c+d)*(c+2*d))
  have hX : X^2=k^6*sextic h m n := by
    unfold X
    rw [ht.discriminant,he,hf]
    unfold sextic
    ring
  have hq : ((X:ℚ)/k^3)^2=↑(sextic h m n) := by
    have hx : (X:ℚ)^2=k^6*↑(sextic h m n) := by exact_mod_cast hX
    have hne : (k:ℚ) ≠ 0 := by exact_mod_cast hk
    rw [div_pow,hx]
    field_simp
  obtain ⟨Y,hY⟩ := Eis.square_integral hq
  rw [← hY] at hq
  exact ⟨Y, by exact_mod_cast hq⟩

lemma prime_right {p : ℕ} (hp : p.Prime) (hc : IsCoprime m n) (hm : (p:ℤ) ∣ m) :
    ¬(p:ℤ) ∣ n :=
  fun hn => (Nat.prime_iff_prime_int.mp hp).not_isUnit (hc.isUnit_of_dvd' hm hn)

lemma mk_input (hc : IsCoprime m n) (hm : ¬3 ∣ m) (hn : 5 ∣ n) (hne : n ≠ 0) :
    Input m n (padicValRat 5 n) := by
  have hu : (n:ℚ) ≠ 0 := by exact_mod_cast hne
  have hs := (Reg.of_int 5 n).nonunit (mt (padicNorm.int_eq_one_iff n).mp (by simpa using hn))
  refine ⟨?_,PU.of_int hm,PU.of_int (prime_right (by decide) hc.symm hn),
    (high_iff hu).mp hs,hu,rfl⟩
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨Reg.of_int p m,Reg.of_int p n,?_⟩
  by_cases h : (p:ℤ) ∣ m
  · exact .inr (PU.of_int (prime_right hp hc h))
  · exact .inl (PU.of_int h)

lemma square_factor {x y k : ℤ} (hk : k ≠ 0) (h : y^2=k^2*x) :
    ∃ v : ℤ, v^2=x := by
  have hd : k ∣ y :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (show 2 ≠ 0 by decide)).mp ⟨x,h⟩
  obtain ⟨v,rfl⟩ := hd
  rw [mul_pow] at h
  exact ⟨v,mul_left_cancel₀ (pow_ne_zero _ hk) h⟩

lemma three_two {Y j : ℤ} (hn : ¬3 ∣ n) (he : Y^2=sextic 2 (3*j) n) : False := by
  have hx : Y^2=9^2*(9*j^6-99*j^4*n^2+27*j^2*n^4-n^6) := by
    rw [he]
    norm_num [sextic]
    ring
  obtain ⟨v,hv⟩ := square_factor (by decide) hx
  have hz : (n:ZMod 3) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp hn
  have hq := congrArg (Int.castRingHom (ZMod 3)) hv
  simp only [Int.coe_castRingHom] at hq
  push_cast at hq
  exact absurd hq ((by decide : ∀ v j n : ZMod 3, n ≠ 0 →
    v^2 ≠ 9*j^6-99*j^4*n^2+27*j^2*n^4-n^6) _ _ _ hz)

lemma three_three {Y j : ℤ} (hn : ¬3 ∣ n) (he : Y^2=sextic 3 (3*j) n) : False := by
  have hx : Y^2=3^2*(3*((3*j^2+n^2)^3-9*n^2*(9*j^2-n^2)^2)) := by
    rw [he]
    norm_num [sextic]
    ring
  obtain ⟨v,hv⟩ := square_factor (by decide) hx
  have hz : (3:ZMod 9)*n ≠ 0 := by
    intro h
    have hd : (9:ℤ) ∣ 3*n := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by simpa using h)
    omega
  have hq := congrArg (Int.castRingHom (ZMod 9)) hv
  simp only [Int.coe_castRingHom] at hq
  push_cast at hq
  exact absurd hq ((by decide +kernel : ∀ v j n : ZMod 9, 3*n ≠ 0 →
    v^2 ≠ 3*((3*j^2+n^2)^3-9*n^2*(9*j^2-n^2)^2)) _ _ _ hz)

lemma Triples.impossible (ht : Triples h a b c d) (hh : h=2 ∨ h=3) : False := by
  obtain ⟨a,b,ht,hf⟩ := ht.select hh
  obtain ⟨m,n,k,hk,he,hg,hc,hn,hne,hpar⟩ := ht.parameters hf
  obtain ⟨Y,hY⟩ := ht.square (by omega : k ≠ 0) he hg
  have hm : ¬3 ∣ m := by
    intro hd
    have h0 : ¬3 ∣ n := prime_right (by decide : Nat.Prime 3) hc hd
    obtain ⟨j,rfl⟩ := hd
    rcases hh with rfl|rfl
    · exact three_two h0 hY
    · exact three_three h0 hY
  have hi := mk_input hc hm hn hne
  unfold sextic at hY
  rcases hh with rfl|rfl
  · apply hi.sextic2 (Y := Y)
    unfold Dmn
    exact_mod_cast hY
  · apply hi.sextic3 (hpar rfl) (Y := Y)
    unfold Dmn
    exact_mod_cast hY

end Kdv.Proof.Kummer
