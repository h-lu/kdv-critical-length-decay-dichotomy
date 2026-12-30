module

public import KdvSolution.Proof.RationalPrecision

/-!
# Arithmetic of congruences of rational numbers
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

variable {p : ℕ} [hp : Fact p.Prime] {x y z u w : ℚ} {i j k : ℤ}

omit hp in
lemma Near.refl (p : ℕ) (i : ℤ) (x : ℚ) : Near p i x x := by simpa [Near] using High.zero p i

omit hp in
lemma Near.high (h : Near p i x y) : High p i (x-y) := h

omit hp in
lemma High.near (h : High p i x) : Near p i x 0 := by simpa [Near] using h

omit hp in
lemma Near.symm (h : Near p i x y) : Near p i y x := by simpa [Near] using h.high.neg

lemma Near.down (h : Near p i x y) (hj : j ≤ i) : Near p j x y := h.high.down hj

lemma Near.trans (h : Near p i x y) (h' : Near p i y z) : Near p i x z := by
  simpa [Near] using h.high.add h'.high

lemma Near.add (h : Near p i x y) (h' : Near p i z w) : Near p i (x+z) (y+w) := by
  rw [Near,add_sub_add_comm]
  exact h.high.add h'.high

lemma Near.sub (h : Near p i x y) (h' : Near p i z w) : Near p i (x-z) (y-w) := by
  rw [Near,sub_sub_sub_comm]
  exact h.high.sub h'.high

omit hp in
lemma Near.neg (h : Near p i x y) : Near p i (-x) (-y) := by
  rw [Near,neg_sub_neg]
  exact h.symm

lemma Near.mul (h : Near p i x y) (h' : Near p i z w) (hy : Reg p y) (hz : Reg p z) :
    Near p i (x*z) (y*w) := by
  rw [Near,show x*z-y*w=(x-y)*z+y*(z-w) by ring]
  exact (h.high.right hz).add (h'.high.left hy)

lemma Near.mul_gain (h : Near p i x y) (h' : Near p i z w) (hy : High p j y) (hz : High p j z) :
    Near p (i+j) (x*z) (y*w) := by
  rw [Near,show x*z-y*w=(x-y)*z+(z-w)*y by ring]
  exact (h.high.mul hz).add (h'.high.mul hy)

lemma Near.left (h : Near p i x y) (hz : Reg p z) : Near p i (z*x) (z*y) := by
  rw [Near,← mul_sub]
  exact h.high.left hz

lemma Near.right (h : Near p i x y) (hz : Reg p z) : Near p i (x*z) (y*z) := by
  rw [Near,← sub_mul]
  exact h.high.right hz

lemma Near.div (h : Near p i x y) (h' : Near p i z w) (hy : Reg p y) (hz : PU p z)
    (hw : PU p w) : Near p i (x/z) (y/w) := by
  rw [Near,div_sub_div _ _ hz.ne hw.ne,mul_comm z y]
  exact (h.mul h'.symm hy hw.reg).high.div (hz.mul hw)

lemma Near.divide (h : Near p i x y) (hz : PU p z) : Near p i (x/z) (y/z) := by
  rw [Near,← sub_div]
  exact h.high.div hz

lemma Near.pow (h : Near p i x y) (hx : Reg p x) (hy : Reg p y) (n : ℕ) :
    Near p i (x^n) (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact .refl .. 
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h (hy.pow _) hx

lemma Near.reg (h : Near p i x y) (hy : Reg p y) (hi : 0 ≤ i) : Reg p x := by
  simpa using (h.high.reg hi).add hy

lemma Near.unit (h : Near p i x y) (hy : PU p y) (hi : 0 < i) : PU p x :=
  (hy.exact.near h hi).unit

lemma Near.one (h : Near p i x 1) (hi : 0 < i) : PU p x := h.unit (PU.one _) hi

lemma Near.prod_one (h : Near p i x 1) (h' : Near p i y 1) (hi : 0 < i) : Near p i (x*y) 1 := by
  simpa using h.mul h' (Reg.one _) (h'.one hi).reg

lemma Near.pow_one (h : Near p i x 1) (hi : 0 < i) (n : ℕ) : Near p i (x^n) 1 := by
  simpa using h.pow (h.one hi).reg (Reg.one _) n

lemma Near.div_one (h : Near p i x 1) (h' : Near p i y 1) (hi : 0 < i) : Near p i (x/y) 1 := by
  simpa using h.div h' (Reg.one _) (h'.one hi) (PU.one _)

lemma Near.plus (h : Near p i x y) (hz : High p i z) : Near p i (x+z) y := by
  simpa using h.add hz.near

lemma Near.minus (h : Near p i x y) (hz : High p i z) : Near p i (x-z) y := by
  simpa using h.sub hz.near

lemma Near.cancel (h : Near p i (x*z) (y*z)) (hz : PU p z) : Near p i x y := by
  simpa [hz.ne] using h.divide hz

lemma Near.shift (h : Near p i x y) (hz : Near p i z w) : Near p i (x-w) (y-z) :=
  h.sub hz.symm

lemma Near.sub_val (h : Near p i x y) (hy : Val p j (y-z)) (hj : j < i) :
    Val p j (x-z) := hy.near (h.sub (.refl p i z)) hj

lemma approx_high (h : Near p i x y) (hy : High p i y) : High p i x := by
  simpa [Near] using h.trans hy.near

lemma Val.of_high (h : High p i x) (h' : ¬High p (i+1) x) : Val p i x := by
  have hx : x ≠ 0 := by rintro rfl; exact h' (.zero ..)
  rw [high_iff hx] at h h'
  exact ⟨hx,by omega⟩

end Kdv.Proof.Kummer
