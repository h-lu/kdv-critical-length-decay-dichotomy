module

public import KdvSolution.Proof.TripleResidues

/-!
# Choice of the two roots and the primitive parameters m and n
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

variable {a b c d m n k : ℤ} {h : ℕ}

lemma Triples.rotate (ht : Triples h a b c d) : Triples h b (-a-b) c d := by
  have hn : form b (-a-b)=form a b := by unfold form; ring
  have he : prod3 b (-a-b)=prod3 a b := by unfold prod3; ring
  exact ⟨by simpa [sub_eq_add_neg] using (ht.prim.symm.neg_right.add_mul_left_right (-1)),
    by rw [he]; exact ht.nz,ht.norm.trans hn.symm,by rw [he]; exact ht.product⟩

lemma Triples.select (ht : Triples h a b c d) (hh : h=2 ∨ h=3) :
    ∃ x y : ℤ, Triples h x y c d ∧ 5 ∣ x+y := by
  have hp : Prime (5:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)
  rcases hp.dvd_or_dvd (ht.five hh) with he|he
  · rcases hp.dvd_or_dvd he with ha|hb
    · exact ⟨_,_,ht.rotate,by omega⟩
    · exact ⟨_,_,ht.rotate.rotate,by omega⟩
  · exact ⟨_,_,ht,he⟩

lemma primitive_halves (hab : IsCoprime a b) (he : a-b=2*m) (hf : a+b=2*n) :
    IsCoprime m n := by
  obtain ⟨x,y,h⟩ := hab
  refine ⟨x-y,x+y,?_⟩
  rw [show a=m+n by omega,show b=n-m by omega] at h
  linear_combination h

lemma primitive_whole (hab : IsCoprime a b) (he : ¬2 ∣ a+b) :
    IsCoprime (a-b) (a+b) := by
  have ht : IsCoprime (a-b) 2 := Eis.coprime_two.mpr (by omega)
  have hb : IsCoprime (a-b) b := by simpa [sub_eq_add_neg] using hab.add_mul_left_left (-1)
  rw [show a+b = 2*b+(a-b)*1 by ring]
  exact (ht.mul_right hb).add_mul_left_right _

lemma parity_whole (he : ¬(2:ℤ) ∣ a+b) (hd : ¬4 ∣ form a b-3) :
    Parity ((a-b:ℤ):ℚ) ((a+b:ℤ):ℚ) := by
  refine .inr ⟨PU.of_int (by omega),PU.of_int he,?_⟩
  rw [← Int.cast_pow,← Int.cast_pow]
  apply (near_int_iff (n := 4)).mpr
  obtain ⟨k,hk⟩ := prod_four he hd
  refine ⟨-k,?_⟩
  norm_num
  linear_combination -4*hk

lemma parity_half (hab : IsCoprime a b) (he : a-b=2*m) (hf : a+b=2*n)
    (hd : ¬4 ∣ form a b-3) : Parity (m:ℚ) (n:ℚ) := by
  have hc := primitive_halves hab he hf
  have h₀ : ¬2 ∣ a := by
    intro ha
    have hb : 2 ∣ b := by omega
    have hu := hab.isUnit_of_dvd' ha hb
    exact (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 2)).not_isUnit hu
  have hn : 2 ∣ n := by
    by_contra h
    obtain ⟨u,hu⟩ : 2 ∣ m := by omega
    obtain ⟨v,hv⟩ : ∃ v, n=2*v+1 := ⟨n/2,by omega⟩
    apply hd
    rw [show a=m+n by omega,show b=n-m by omega,hu,hv]
    exact ⟨u^2+3*v^2+3*v,by unfold form; ring⟩
  have hm : ¬2 ∣ m := Eis.odd_of_even hc.symm hn
  exact .inl ⟨PU.of_int hm, (Reg.of_int 2 n).nonunit
    (mt (padicNorm.int_eq_one_iff n).mp (by simpa using hn))⟩

lemma Triples.parameters (ht : Triples h a b c d) (hf : 5 ∣ a+b) :
    ∃ m n k : ℤ, (k=1 ∨ k=2) ∧ a-b=k*m ∧ a+b=k*n ∧ IsCoprime m n ∧ 5 ∣ n ∧
      n ≠ 0 ∧ (h=3 → Parity (m:ℚ) (n:ℚ)) := by
  have hn : a+b ≠ 0 := right_ne_zero_of_mul ht.nz
  by_cases he : 2 ∣ a+b
  · obtain ⟨m,hm⟩ : 2 ∣ a-b := by omega
    obtain ⟨n,hn'⟩ := he
    refine ⟨m,n,2,Or.inr rfl,hm,hn',primitive_halves ht.prim hm hn',by omega,by omega,?_⟩
    rintro rfl
    exact parity_half ht.prim hm hn' ht.four
  · refine ⟨a-b,a+b,1,Or.inl rfl,by ring,by ring,primitive_whole ht.prim he,hf,hn,?_⟩
    rintro rfl
    exact parity_whole he ht.four

end Kdv.Proof.Kummer
