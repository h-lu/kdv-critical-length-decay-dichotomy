module

public import KdvSolution.Proof.IntegralModel

/-!
# The local restriction at two in the Eisenstein descent
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Eis

open Kummer

lemma odd_sq8 {t : ℤ} (ht : ¬ 2 ∣ t) : (t:ZMod 8)^2 = 1 := by
  have h : Near 2 ((3:ℕ):ℤ) (↑(t^2):ℚ) (↑(1:ℤ):ℚ) := by
    simpa using (PU.of_int (p := 2) ht).odd_sq
  rw [near_mod] at h
  simpa using h

lemma no_five {y t c : ℤ} (ht : ¬ 2 ∣ t) (hc : 8 ∣ c) (he : y^2+3*t^2=c) : False := by
  have h := congrArg (Int.castRingHom (ZMod 8)) he
  simp only [Int.coe_castRingHom] at h
  push_cast at h
  rw [odd_sq8 ht,(ZMod.intCast_zmod_eq_zero_iff_dvd c 8).mpr hc] at h
  exact (by decide : ∀ a : ZMod 8, a^2+3*1 ≠ 0) y h

lemma no_twice {x y t : ℤ} (ht : ¬ 2 ∣ t) (hx : ¬ 2 ∣ x)
    (he : y^2+3*t^2=2*x^3) : False := by
  have h := congrArg (Int.castRingHom (ZMod 8)) he
  simp only [Int.coe_castRingHom] at h
  push_cast at h
  rw [odd_sq8 ht] at h
  exact (by decide : ∀ a b : ZMod 8, a^2=1 → b^2+3*1 ≠ 2*a^3) x y (odd_sq8 hx) h

lemma odd_product {x y : ℤ} (hx : ¬ 2 ∣ x) (hy : ¬ 2 ∣ y) : ¬ 2 ∣ x*y :=
  fun h => ((Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_or_dvd h).elim hx hy

lemma odd2 {x y z : ℤ} (hz : IsCoprime x z)
    (h : y^2+3*((3*x-3*z^2)*z)^2=x^3) : IsCoprime x 2 := by
  rw [coprime_two]
  intro hx
  have ho := odd_of_even hz hx
  have ht : ¬ 2 ∣ (3*x-3*z^2)*z := by
    apply odd_product _ ho
    have hh := odd_product ho ho
    rw [← sq] at hh
    omega
  exact no_five ht (by obtain ⟨w,rfl⟩ := hx; exact ⟨w^3,by ring⟩) h

lemma div_two {x y t : ℤ} (h : y^2+3*(2*t)^2=4*x) :
    ∃ Y : ℤ, y=2*Y ∧ Y^2+3*t^2=x := by
  have hd : 2 ∣ y := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (show 2 ≠ 0 by decide)).mp
    exact ⟨x-3*t^2,by linear_combination h⟩
  obtain ⟨Y,rfl⟩ := hd
  exact ⟨Y,rfl,by linarith⟩

lemma odd3 {x y z : ℤ} (hz : IsCoprime x z) (hx : 2 ∣ x)
    (h : y^2+3*((9*x-36*z^2)*z)^2=x^3) :
    ∃ X Y T : ℤ, x=4*X ∧ (9*x-36*z^2)*z=8*T ∧
      IsCoprime X 2 ∧ IsCoprime X z ∧ Y^2+3*T^2=X^3 := by
  have ho := odd_of_even hz hx
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨y',_,hy⟩ := div_two (x := 2*u^3) (t := (9*u-18*z^2)*z) (y := y)
    (by linear_combination h)
  have hu : 2 ∣ u := by
    by_contra he
    exact no_twice (odd_product (by omega) ho) he hy
  obtain ⟨v,rfl⟩ := hu
  obtain ⟨y'',_,hy'⟩ := div_two (x := 4*v^3) (t := (9*v-9*z^2)*z) (y := y')
    (by linear_combination hy)
  have ht : ¬2 ∣ z^2 := by rw [sq]; exact odd_product ho ho
  have hv : ¬2 ∣ v := by
    intro he
    have hd : 8 ∣ 4*v^3 := by obtain ⟨r,rfl⟩ := he; exact ⟨4*r^3,by ring⟩
    exact no_five (odd_product (by omega) ho) hd hy'
  obtain ⟨w,hw⟩ : 2 ∣ 9*v-9*z^2 := by omega
  obtain ⟨Y,_,hY⟩ := div_two (x := v^3) (t := w*z) (y := y'') (by
    rw [hw] at hy'
    simpa [mul_assoc] using hy')
  refine ⟨v,Y,w*z,by ring,?_,coprime_two.mpr hv,hz.of_isCoprime_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_mul_left _ _) _),hY⟩
  linear_combination 4*z*hw

end Kdv.Proof.Eis
