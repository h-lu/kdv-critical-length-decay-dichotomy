module

public import KdvSolution.Proof.KummerOrbit

/-!
# Rational numbers integral or invertible at a prime
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

def Reg (p : ℕ) (x : ℚ) := padicNorm p x ≤ 1
def PU (p : ℕ) (x : ℚ) := padicNorm p x = 1
def Val (p : ℕ) (i : ℤ) (x : ℚ) := x ≠ 0 ∧ padicValRat p x = i

variable {p : ℕ} [hp : Fact p.Prime] {x y : ℚ} {i j : ℤ}

lemma prime_gt (p : ℕ) [h : Fact p.Prime] : (1:ℚ) < p := by exact_mod_cast h.out.one_lt

lemma pnorm_pos (p : ℕ) [Fact p.Prime] (h : x ≠ 0) : 0 < padicNorm p x :=
  lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.ne_zero h).symm

lemma pnorm_le_iff (hx : x ≠ 0) (hy : y ≠ 0) :
    padicNorm p x ≤ padicNorm p y ↔ padicValRat p y ≤ padicValRat p x := by
  rw [padicNorm.eq_zpow_of_ne_zero hx,padicNorm.eq_zpow_of_ne_zero hy,
    zpow_le_zpow_iff_right₀ (prime_gt _),neg_le_neg_iff]

lemma pnorm_pow (p : ℕ) [Fact p.Prime] (x : ℚ) (n : ℕ) :
    padicNorm p (x^n) = padicNorm p x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,padicNorm.mul,ih,pow_succ]

lemma reg_iff (hx : x ≠ 0) : Reg p x ↔ 0 ≤ padicValRat p x := by
  simpa [Reg] using pnorm_le_iff (p := p) hx one_ne_zero

omit hp in
lemma PU.ne (h : PU p x) : x ≠ 0 := by
  rintro rfl
  simp [PU] at h

omit hp in
lemma PU.reg (h : PU p x) : Reg p x := le_of_eq h

lemma PU.val (h : PU p x) : padicValRat p x = 0 := by
  apply le_antisymm _ ((reg_iff h.ne).mp h.reg)
  simpa using
    (pnorm_le_iff (p := p) one_ne_zero h.ne).mp (by rw [padicNorm.one,show padicNorm p x = 1 from h])

omit hp in
lemma Val.unit (h : Val p 0 x) : PU p x := by
  unfold PU
  rw [padicNorm.eq_zpow_of_ne_zero h.1,h.2,neg_zero,zpow_zero]

lemma Val.reg (h : Val p i x) (hi : 0 ≤ i) : Reg p x := (reg_iff h.1).mpr (h.2.symm ▸ hi)

lemma Val.mul (hx : Val p i x) (hy : Val p j y) : Val p (i+j) (x*y) :=
  ⟨mul_ne_zero hx.1 hy.1,by rw [padicValRat.mul hx.1 hy.1,hx.2,hy.2]⟩

lemma Val.pow (hx : Val p i x) (n : ℕ) : Val p (n*i) (x^n) :=
  ⟨pow_ne_zero _ hx.1,by rw [padicValRat.pow,hx.2]⟩

lemma Val.prime (p : ℕ) [h : Fact p.Prime] : Val p 1 p :=
  ⟨by exact_mod_cast h.out.ne_zero,padicValRat.self h.out.one_lt⟩

lemma PU.exact (h : PU p x) : Val p 0 x := ⟨h.ne,h.val⟩

lemma PU.one (p : ℕ) : PU p 1 := padicNorm.one

lemma PU.of_int {z : ℤ} (h : ¬(p : ℤ) ∣ z) : PU p (z : ℚ) := (padicNorm.int_eq_one_iff z).mpr h

lemma PU.of_nat {n : ℕ} (h : ¬p ∣ n) : PU p (n : ℚ) := (padicNorm.nat_eq_one_iff n).mpr h

lemma PU.mul (hx : PU p x) (hy : PU p y) : PU p (x*y) := by
  unfold PU at *
  rw [padicNorm.mul,hx,hy,one_mul]

lemma PU.div (hx : PU p x) (hy : PU p y) : PU p (x/y) := by
  unfold PU at *
  rw [padicNorm.div,hx,hy,div_one]

lemma PU.pow (hx : PU p x) (n : ℕ) : PU p (x^n) := by
  unfold PU at *
  rw [pnorm_pow,hx,one_pow]

omit hp in
lemma PU.neg (hx : PU p x) : PU p (-x) := by simpa [PU,padicNorm.neg] using hx

lemma PU.add_small (hx : PU p x) (hy : padicNorm p y < 1) : PU p (x+y) := by
  unfold PU at *
  rw [padicNorm.add_eq_max_of_ne (hx.symm ▸ hy : padicNorm p y < padicNorm p x).ne',
    hx,max_eq_left hy.le]

lemma Reg.of_int (p : ℕ) [Fact p.Prime] (n : ℤ) : Reg p (n : ℚ) := padicNorm.of_int n

lemma Reg.of_nat (p : ℕ) [Fact p.Prime] (n : ℕ) : Reg p (n : ℚ) := padicNorm.of_nat n

lemma Reg.num (p : ℕ) [Fact p.Prime] (n : ℕ) [n.AtLeastTwo] : Reg p (OfNat.ofNat n) := by
  simpa using Reg.of_nat p (OfNat.ofNat n)

lemma Reg.zero (p : ℕ) : Reg p 0 := by simp [Reg]

lemma Reg.one (p : ℕ) : Reg p 1 := (PU.one p).reg

lemma Reg.add (hx : Reg p x) (hy : Reg p y) : Reg p (x+y) :=
  padicNorm.nonarchimedean.trans (max_le hx hy)

lemma Reg.sub (hx : Reg p x) (hy : Reg p y) : Reg p (x-y) :=
  padicNorm.sub.trans (max_le hx hy)

omit hp in
lemma Reg.neg (hx : Reg p x) : Reg p (-x) := by simpa [Reg,padicNorm.neg] using hx

lemma Reg.mul (hx : Reg p x) (hy : Reg p y) : Reg p (x*y) := by
  unfold Reg at *
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) hx).trans hy

lemma Reg.div (hx : Reg p x) (hy : PU p y) : Reg p (x/y) := by
  unfold Reg PU at *
  rw [padicNorm.div,hy,div_one]
  exact hx

lemma Reg.pow (hx : Reg p x) (n : ℕ) : Reg p (x^n) := by
  unfold Reg
  rw [pnorm_pow]
  exact pow_le_one₀ (padicNorm.nonneg _) hx

/-- Closure of the local ring under integral polynomials. -/
scoped macro "solve_reg" : tactic => `(tactic|
  repeat' with_reducible (first
   | assumption
   | apply Reg.zero
   | apply Reg.one
   | apply Reg.num
   | apply Reg.of_int
   | apply Reg.of_nat
   | apply Reg.neg
   | apply Reg.add
   | apply Reg.sub
   | apply Reg.mul
   | apply Reg.pow
   | apply Reg.div
   | apply PU.reg <;> assumption))

end Kdv.Proof.Kummer
