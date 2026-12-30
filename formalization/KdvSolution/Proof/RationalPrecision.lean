module

public import KdvSolution.Proof.AdjustedHeight

/-!
# Lower bounds and exact orders in the rational local ring
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

/-- A lower bound on the order, with zero allowed. -/
def High (p : ℕ) (i : ℤ) (x : ℚ) := padicNorm p x ≤ (p:ℚ)^(-i)

def Near (p : ℕ) (i : ℤ) (x y : ℚ) := High p i (x-y)

variable {p : ℕ} [hp : Fact p.Prime] {x y z u w : ℚ} {i j k : ℤ}

lemma pos_cast (p : ℕ) [h : Fact p.Prime] : 0 < (p:ℚ) := by exact_mod_cast h.out.pos

lemma high_iff (hx : x ≠ 0) : High p i x ↔ i ≤ padicValRat p x := by
  rw [High,padicNorm.eq_zpow_of_ne_zero hx,zpow_le_zpow_iff_right₀ (prime_gt _),neg_le_neg_iff]

omit hp in
lemma High.zero (p : ℕ) (i : ℤ) : High p i 0 := by
  rw [High,padicNorm.zero]
  positivity

omit hp in
lemma high_zero : High p 0 x ↔ Reg p x := by simp [High,Reg]

omit hp in
lemma Reg.high (h : Reg p x) : High p 0 x := high_zero.mpr h

lemma Val.high (h : Val p i x) : High p i x := (high_iff h.1).mpr h.2.ge

lemma Val.le (h : Val p i x) (hh : High p j x) : j ≤ i :=
  ((high_iff h.1).mp hh).trans h.2.le

lemma High.down (h : High p i x) (he : j ≤ i) : High p j x :=
  le_trans h ((zpow_le_zpow_iff_right₀ (prime_gt _)).mpr (neg_le_neg he))

lemma High.reg (h : High p i x) (hi : 0 ≤ i) : Reg p x := high_zero.mp (h.down hi)

lemma High.lt (h : High p i x) (hi : 0 < i) : padicNorm p x < 1 := by
  refine lt_of_le_of_lt h ?_
  simpa using (zpow_lt_zpow_iff_right₀ (prime_gt p)).mpr (show -i < 0 by omega)

lemma High.add (h : High p i x) (h' : High p i y) : High p i (x+y) :=
  padicNorm.nonarchimedean.trans (max_le h h')

lemma High.sub (h : High p i x) (h' : High p i y) : High p i (x-y) :=
  padicNorm.sub.trans (max_le h h')

omit hp in
lemma High.neg (h : High p i x) : High p i (-x) := by simpa [High,padicNorm.neg] using h

lemma High.mul (h : High p i x) (h' : High p j y) : High p (i+j) (x*y) := by
  have hp' := pos_cast p
  rw [High,padicNorm.mul,neg_add,zpow_add₀ hp'.ne']
  exact mul_le_mul h h' (padicNorm.nonneg _) (by positivity)

lemma High.left (h : High p i x) (h' : Reg p y) : High p i (y*x) := by
  simpa using h'.high.mul h

lemma High.right (h : High p i x) (h' : Reg p y) : High p i (x*y) := by
  simpa using h.mul h'.high

lemma High.div (h : High p i x) (h' : PU p y) : High p i (x/y) := by
  rw [High,padicNorm.div,show padicNorm p y = 1 from h',div_one]
  exact h

lemma High.div_val (h : High p i x) (h' : Val p j y) : High p (i-j) (x/y) := by
  rcases eq_or_ne x 0 with rfl|hx
  · rw [zero_div]; exact High.zero _ _
  apply (high_iff (div_ne_zero hx h'.1)).mpr
  rw [padicValRat.div hx h'.1,h'.2]
  exact sub_le_sub ((high_iff hx).mp h) le_rfl

lemma High.pow (h : High p i x) (n : ℕ) : High p (n*i) (x^n) := by
  induction n with
  | zero => simpa using (Reg.one p).high
  | succ n ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact ih.mul h

lemma High.cancel (h : High p i (x*y)) (hy : Val p j y) : High p (i-j) x := by
  simpa [hy.1] using h.div_val hy

lemma High.exists_mul (h : High p i x) : ∃ t : ℚ, Reg p t ∧ x = (p:ℚ)^i*t := by
  have hp' := pos_cast p
  have hv : Val p i ((p:ℚ)^i) :=
    ⟨by positivity,by rw [padicValRat.zpow,(Val.prime p).2,mul_one]⟩
  refine ⟨_,(h.div_val hv).reg (by omega),mul_div_cancel₀ x hv.1 |>.symm⟩

omit hp in
lemma Val.neg (h : Val p i x) : Val p i (-x) := by
  exact ⟨neg_ne_zero.mpr h.1,by simpa using h.2⟩

lemma Val.div (h : Val p i x) (h' : Val p j y) : Val p (i-j) (x/y) :=
  ⟨div_ne_zero h.1 h'.1,by rw [padicValRat.div h.1 h'.1,h.2,h'.2]⟩

lemma Val.right (h : Val p i x) (h' : PU p y) : Val p i (x*y) := by simpa using h.mul h'.exact
lemma Val.left (h : Val p i x) (h' : PU p y) : Val p i (y*x) := by simpa using h'.exact.mul h
lemma Val.divide (h : Val p i x) (h' : PU p y) : Val p i (x/y) := by simpa using h.div h'.exact

lemma Val.perturb (h : Val p i x) (he : High p j y) (hj : i < j) : Val p i (x+y) := by
  have hu := (PU.one p).add_small ((he.div_val h).lt (by omega))
  convert h.right hu using 1
  rw [mul_add,mul_one,mul_div_cancel₀ _ h.1]

lemma Val.near (h : Val p i x) (he : Near p j y x) (hj : i < j) : Val p i y := by
  simpa using h.perturb he hj

end Kdv.Proof.Kummer
