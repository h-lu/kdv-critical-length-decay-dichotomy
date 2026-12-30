module

public import KdvSolution.Proof.UnitChart

/-!
# Lifting the exponent over the rational local ring
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

variable {p : ℕ} [hp : Fact p.Prime] {x y z u w : ℚ} {i j k : ℤ}

lemma Reg.den (hx : Reg p x) : PU p (x.den:ℚ) := by
  apply PU.of_nat
  intro hd
  have hn : padicNorm p (x.num:ℚ) < 1 := by
    have he : padicNorm p (x.num:ℚ) ≤ padicNorm p (x.den:ℚ) := by
      apply (div_le_one (pnorm_pos p (by exact_mod_cast x.den_nz : (x.den:ℚ) ≠ 0))).mp
      rw [← padicNorm.div,Rat.num_div_den]
      exact hx
    exact he.trans_lt ((padicNorm.nat_lt_one_iff _).mpr hd)
  have hnum := Int.natCast_dvd.mp ((padicNorm.int_lt_one_iff _).mp hn)
  exact hp.out.ne_one (Nat.eq_one_of_dvd_one (by
    rw [← x.reduced]
    exact Nat.dvd_gcd hnum hd))

lemma PU.num (hx : PU p x) : PU p (x.num:ℚ) := by
  have he := hx.mul hx.reg.den
  have hx' : (x.num:ℚ) = x*x.den := (div_eq_iff (by exact_mod_cast x.den_nz)).mp (Rat.num_div_den x)
  rwa [hx']

omit hp in
lemma Val.unique (h : Val p i x) (h' : Val p j x) : i = j := h.2.symm.trans h'.2

lemma lte_int (ho : Odd p) {a b : ℤ} (ha : PU p (a:ℚ)) (he : Val p i ((a:ℚ)-b))
    (hi : 0 < i) {n : ℕ} (hn : n ≠ 0) :
    Val p (i+padicValRat p n) ((a:ℚ)^n-(b:ℚ)^n) := by
  have ha' := (padicNorm.int_eq_one_iff a).mp ha
  have hd : (p:ℤ) ∣ a-b := by
    rw [← padicNorm.int_lt_one_iff,Int.cast_sub]
    exact he.high.lt hi
  have h₀ : a-b ≠ 0 := by exact_mod_cast he.1
  have hf : FiniteMultiplicity (p:ℤ) (a-b) :=
    Int.finiteMultiplicity_iff.mpr ⟨by simpa using hp.out.ne_one,h₀⟩
  have hf' := Nat.finiteMultiplicity_iff.mpr ⟨hp.out.ne_one,Nat.pos_of_ne_zero hn⟩
  have hm := Int.emultiplicity_pow_sub_pow hp.out ho hd ha' n
  rw [hf.emultiplicity_eq_multiplicity,hf'.emultiplicity_eq_multiplicity,← Nat.cast_add] at hm
  have hg : FiniteMultiplicity (p:ℤ) (a^n-b^n) := by
    by_contra ht
    rw [emultiplicity_eq_top.mpr ht] at hm
    exact ENat.natCast_ne_top _ hm.symm
  rw [hg.emultiplicity_eq_multiplicity,ENat.natCast_inj] at hm
  rw [← Int.cast_pow,← Int.cast_pow,← Int.cast_sub]
  refine ⟨by exact_mod_cast (Int.finiteMultiplicity_iff.mp hg).2,?_⟩
  rw [padicValRat.of_int_multiplicity,hm,Nat.cast_add,padicValRat.of_nat,← he.2,
    ← Int.cast_sub,padicValRat.of_int_multiplicity]

lemma lte_one (ho : Odd p) (he : Val p i (x-1)) (hi : 0 < i) {n : ℕ} (hn : n ≠ 0) :
    Val p (i+padicValRat p n) (x^n-1) := by
  have hx := (show Near p i x 1 from he.high).one hi
  have hd := hx.reg.den
  have he' : Val p i ((x.num:ℚ)-((x.den:ℤ):ℚ)) := by
    rw [Int.cast_natCast,show (x.num:ℚ) = x*x.den from
      (div_eq_iff hd.ne).mp (Rat.num_div_den x)]
    simpa [sub_mul] using he.right hd
  have hm := (lte_int ho hx.num he' hi hn).divide (hd.pow n)
  rw [Int.cast_natCast,sub_div,← div_pow,Rat.num_div_den,div_self (hd.pow _).ne] at hm
  exact hm

lemma lte (ho : Odd p) (hy : PU p y) (he : Val p i (x-y)) (hi : 0 < i)
    {n : ℕ} (hn : n ≠ 0) : Val p (i+padicValRat p n) (x^n-y^n) := by
  have hv := he.divide hy
  rw [sub_div,div_self hy.ne] at hv
  have hh := (lte_one ho hv hi hn).right (hy.pow n)
  rwa [div_pow,sub_mul,div_mul_cancel₀ _ (hy.pow _).ne,one_mul] at hh

lemma Near.power_gain (h : Near p i x y) (ho : Odd p) (hy : PU p y) (hi : 0 < i)
    {n : ℕ} (hn : n ≠ 0) : Near p (i+padicValRat p n) (x^n) (y^n) := by
  rcases eq_or_ne x y with rfl|he
  · exact .refl ..
  have hb := (high_iff (sub_ne_zero.mpr he)).mp h
  exact (lte ho hy (show Val p _ (x-y) from ⟨sub_ne_zero.mpr he,rfl⟩)
    (hi.trans_le hb) hn).high.down (by omega)

lemma Near.pow25 (h : Near 5 i x y) (hy : PU 5 y) (hi : 0 < i) :
    Near 5 (i+2) (x^25) (y^25) := by
  have he := h.power_gain (by decide) hy hi (show (25:ℕ) ≠ 0 by decide)
  rwa [show padicValRat 5 (↑(25:ℕ):ℚ) = 2 by norm_num; exact five_sq.2] at he

end Kdv.Proof.Kummer
