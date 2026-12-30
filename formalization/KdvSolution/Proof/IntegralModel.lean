module

public import KdvSolution.Proof.EisensteinUnit

/-!
# Primitive integral coordinates for the two descent equations
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Eis

lemma square_integral {x : ℚ} {a : ℤ} (h : x^2 = (a:ℚ)) : ∃ y : ℤ, (y:ℚ) = x := by
  have hd := congrArg Rat.den h
  rw [Rat.den_pow,Rat.den_intCast] at hd
  exact ⟨x.num,(Rat.den_eq_one_iff x).mp (by nlinarith [x.den_pos])⟩

lemma square_den {x y : ℚ} {d a b : ℤ} (h : y^2=x^3+d*((a:ℚ)*x+b)^2) :
    ∃ X Z : ℤ, Z ≠ 0 ∧ IsCoprime X Z ∧ x = (X:ℚ)/Z^2 := by
  let X := x.num
  let N : ℤ := x.den
  have hn : 0 < N := by unfold N; exact_mod_cast x.den_pos
  have hn' : (N:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hx : (X:ℚ)/(N:ℚ) = x := by simpa [N,X] using x.num_div_den
  have hc : IsCoprime X N := Int.isCoprime_iff_nat_coprime.mpr (by simpa [N,X] using x.reduced)
  let M := X^3+d*(a*X+b*N)^2*N
  have hm : IsCoprime M N := hc.pow_left.add_mul_right_left _
  have he : (y*N)^2=(M:ℚ)/(N:ℚ) := by
    dsimp only [M]
    push_cast
    rw [mul_pow,h,← hx]
    field_simp
  have hd := Rat.den_div_eq_of_coprime hn (Int.isCoprime_iff_nat_coprime.mp hm)
  rw [← he,Rat.den_pow,Nat.cast_pow] at hd
  let Z : ℤ := (y*N).den
  have hz : Z ≠ 0 := by unfold Z; exact_mod_cast (y*N).den_nz
  have he' : Z^2 = N := hd
  refine ⟨X,Z,hz,hc.of_isCoprime_of_dvd_right ?_,?_⟩
  · rw [← he',pow_two]
    exact dvd_mul_right _ _
  · rw [← Int.cast_pow,he',hx]

lemma integral_model {x y : ℚ} {d a b : ℤ} (h : y^2=x^3+d*((a:ℚ)*x+b)^2) :
    ∃ X Y Z : ℤ, Z ≠ 0 ∧ IsCoprime X Z ∧ x = (X:ℚ)/Z^2 ∧ y = (Y:ℚ)/Z^3 ∧
      Y^2=X^3+d*((a*X+b*Z^2)*Z)^2 := by
  obtain ⟨X,Z,hz,hc,hx⟩ := square_den h
  have hz' : (Z:ℚ) ≠ 0 := by exact_mod_cast hz
  let A := X^3+d*((a*X+b*Z^2)*Z)^2
  have he : (y*Z^3)^2=(A:ℚ) := by
    dsimp only [A]
    push_cast
    rw [mul_pow,h,hx]
    field_simp
  obtain ⟨Y,hy⟩ := square_integral he
  refine ⟨X,Y,Z,hz,hc,hx,by rw [hy,mul_div_cancel_right₀ _ (pow_ne_zero _ hz')],?_⟩
  rw [← hy] at he
  exact_mod_cast he

lemma coprime_two {x : ℤ} : IsCoprime x 2 ↔ ¬(2:ℤ) ∣ x := by
  rw [Int.isCoprime_iff_nat_coprime,Nat.coprime_comm,← Int.natAbs_dvd_natAbs]
  exact Nat.prime_two.coprime_iff_not_dvd

lemma odd_of_even {x z : ℤ} (hc : IsCoprime x z) (hx : 2 ∣ x) : ¬ (2:ℤ) ∣ z :=
  coprime_two.mp (hc.of_isCoprime_of_dvd_left hx).symm

end Kdv.Proof.Eis
