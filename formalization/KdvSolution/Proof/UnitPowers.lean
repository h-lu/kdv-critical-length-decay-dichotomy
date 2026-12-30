module

public import KdvSolution.Proof.RationalLTE

/-!
# Comparing exponents using a unit of prescribed depth
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

variable {p : ℕ} [hp : Fact p.Prime] {x y z u w : ℚ} {i j k : ℤ}

lemma near_int_iff {a b : ℤ} {n : ℕ} :
    Near p n (a:ℚ) (b:ℚ) ↔ ((p^n:ℕ):ℤ) ∣ a-b := by
  rw [Near,← Int.cast_sub,High,padicNorm.dvd_iff_norm_le]

lemma near_mod {a b : ℤ} {n : ℕ} :
    Near p n (a:ℚ) (b:ℚ) ↔ (a : ZMod (p^n)) = (b : ZMod (p^n)) := by
  rw [near_int_iff,eq_comm,ZMod.intCast_eq_intCast_iff_dvd_sub]

lemma fermat5_int {a : ℤ} (ha : PU 5 (a:ℚ)) : Near 5 1 ((a:ℚ)^4) 1 := by
  have hn : (a : ZMod 5) ≠ 0 :=
    mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((padicNorm.int_eq_one_iff a).mp ha)
  have h : Near 5 (↑(1:ℕ)) ((↑(a^4):ℚ)) ((↑(1:ℤ):ℚ)) := by
    rw [near_mod]
    simpa using ZMod.pow_card_sub_one_eq_one hn
  simpa using h

lemma PU.fermat (h : PU 5 x) : Near 5 1 (x^4) 1 := by
  have hv := h.reg.den
  have hd : PU 5 (↑(x.den:ℤ):ℚ) := by simpa using hv
  have he := (fermat5_int h.num).div_one (fermat5_int hd) (by decide)
  rwa [Int.cast_natCast,← div_pow,Rat.num_div_den] at he

lemma unit2 : PU 5 2 := PU.of_nat (n := 2) (by decide)
lemma unit3 : PU 5 3 := PU.of_nat (n := 3) (by decide)

lemma cost_unit (a b : ℕ) : PU 5 (cost a b) := (unit2.pow _).mul (unit3.pow _)

lemma cost_near (a b : ℕ) : Near 5 1 (cost a b) 1 := by
  unfold cost
  rw [pow_mul,pow_mul]
  exact (unit2.fermat.pow_one (by decide) a).prod_one (unit3.fermat.pow_one (by decide) b) (by decide)

lemma adj_near {U : Lift} (hu : PU 5 U.1) (hc : Near 5 1 x 1) : Near 5 1 (adj U x) 1 := by
  unfold adj
  rw [show 36 = 4*9 by decide,pow_mul]
  exact (hu.fermat.pow_one (by decide) 9).div_one hc (by decide)

lemma two_not_square (x : ℚ) : ¬ Near 5 1 2 (x^2) := by
  intro h
  have hu := h.symm.unit unit2 (by decide)
  have hx : PU 5 x := by
    unfold PU at *
    rw [pnorm_pow] at hu
    nlinarith [padicNorm.nonneg (p := 5) x]
  have he := (h.pow unit2.reg hu.reg 2).trans (show Near 5 1 ((x^2)^2) 1 by
    rw [← pow_mul]; exact hx.fermat)
  have h₃ : High 5 1 3 := by convert he.high using 1; norm_num
  exact absurd (unit3.exact.le h₃) (by decide)

lemma two_squares {x y : ℚ} (hx : Val 5 i (x^2)) :
    ¬ High 5 (i+1) (2*x^2-y^2) := by
  intro h
  have he := h.div_val hx
  rw [show i+1-i = 1 by ring,sub_div,mul_div_cancel_right₀ _ hx.1,← div_pow] at he
  exact two_not_square (y/x) he

lemma pull_power (hx : Near 5 1 x y) (hy : PU 5 y) {n : ℕ} (hn : n ≠ 0)
    (h : Near 5 (i+padicValRat 5 n) (x^n) (y^n)) : Near 5 i x y := by
  rcases eq_or_ne x y with rfl|hne
  · exact .refl ..
  have he : Val 5 (padicValRat 5 (x-y)) (x-y) := ⟨sub_ne_zero.mpr hne,rfl⟩
  have hh := (lte (by decide) hy he (show 0 < padicValRat 5 (x-y) by
    have := he.le hx.high; omega) hn).le h.high
  exact (high_iff he.1).mpr (by omega)

lemma power_distance (hx : Val 5 j (x-1)) (hj : 0 < j) (m n : ℕ) :
    Near 5 (j+i) (x^m) (x^n) ↔ High 5 i ((m:ℚ)-n) := by
  have hu : PU 5 x := (show Near 5 j x 1 from hx.high).one hj
  have aux (a b : ℕ) (hab : a ≤ b) :
      Near 5 (j+i) (x^b) (x^a) ↔ High 5 i ((b:ℚ)-a) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hab
    rcases eq_or_ne k 0 with rfl|hk
    · simp only [add_zero,sub_self]
      exact iff_of_true (.refl ..) (.zero ..)
    have hv := (lte_one (by decide) hx hj hk).left (hu.pow a)
    rw [mul_sub,mul_one,← pow_add] at hv
    rw [Near,high_iff hv.1,hv.2,Nat.cast_add,add_sub_cancel_left,
      high_iff (by exact_mod_cast hk : (k:ℚ) ≠ 0)]
    omega
  rcases le_total n m with h|h
  · exact aux n m h
  · refine ⟨fun he => ?_,fun he => ?_⟩
    · simpa using ((aux m n h).mp he.symm).neg
    · exact ((aux m n h).mpr (by simpa using he.neg)).symm

end Kdv.Proof.Kummer
