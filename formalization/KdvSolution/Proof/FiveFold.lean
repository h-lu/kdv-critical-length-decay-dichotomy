module

public import KdvSolution.Proof.LocalMultiples

/-!
# Exact and relative gain of two orders under multiplication by five
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

variable {E : Curve} {s t u v x y : ℚ} {d i j : ℤ}

lemma Good.quadraticG (h : Good 5 E) (hd : 0 < d) (hu : High 5 d u) (n : ℕ) :
    Near 5 (d+d+d) (E.G u n) ((n:ℚ)^2*u + E.a*n^2*((n:ℚ)^2-1)/3*u^2) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [Curve.G]; exact .refl ..
  | one => norm_num [Curve.G]; exact .refl ..
  | more n ih₀ ih₁ =>
    have hs := h.highG hd hu (n+1)
    have hz := h.closeZ hd hs hu
    have hl := h.linearG hd hu (n+1)
    have hf : Near 5 (d+d+d) (E.G u (n+1)*u*E.Z (E.G u (n+1)) u)
        (((↑(n+1 : ℕ):ℚ)^2*u)*u*(4*E.a)) := by
      have hm : Near 5 (d+d+d) (E.G u (n+1)*u) (((↑(n+1 : ℕ):ℚ)^2*u)*u) := by
        rw [Near,← sub_mul]
        exact hl.high.mul hu
      refine Near.trans (hm.right (h.regZ hd hs hu)) ?_
      rw [Near,← mul_sub]
      exact ((hu.left (by solve_reg)).mul hu).mul hz.high
    have he := (((ih₁.add (Near.refl _ _ u)).left (show Reg 5 2 by solve_reg)).add hf).sub ih₀
    rw [Curve.G]
    convert he using 1
    push_cast
    ring

lemma five_sq : Val 5 2 (25:ℚ) := by
  convert (Val.prime 5).pow 2 using 1 <;> norm_num

lemma Good.five_val (h : Good 5 E) (hd : 2 ≤ d) (hu : Val 5 d u) :
    Val 5 (d+2) (E.G u 5) := by
  have hq := h.quadraticG (by omega : 0 < d) hu.high 5
  have he : Near 5 (d+d+d) (E.G u 5) (25*u+25*(8*E.a)*u^2) := by
    convert hq using 1
    push_cast
    ring
  have hl : Val 5 (d+2) (25*u) := by rw [add_comm]; exact five_sq.mul hu
  have hr := (five_sq.high.right ((Reg.num 5 8).mul h.a)).mul (hu.high.pow 2)
  exact (hl.perturb hr (by norm_num; omega)).near he (by omega)

lemma Good.five_diff (h : Good 5 E) (hu : High 5 2 u) (hv : High 5 2 v)
    (huv : Near 5 i u v) : Near 5 (i+2) (E.G u 5) (E.G v 5) := by
  have he := h.diffG (by decide) hu hv huv 5
  norm_num at he
  apply approx_high he
  rw [add_comm]
  exact five_sq.high.mul huv.high

lemma Good.five_high (h : Good 5 E) (hd : 2 ≤ d) (hu : High 5 d u) :
    High 5 (d+2) (E.G u 5) := by
  simpa [Near,E.G_zero] using h.five_diff (hu.down hd) (.zero ..) hu.near

lemma Good.three_val (h : Good 5 E) (hd : 0 < d) (hu : Val 5 d u) :
    Val 5 d (E.G u 3) := by
  have h₃ : PU 5 (↑(3:ℕ):ℚ) := PU.of_nat (by decide)
  exact (hu.left (h₃.pow 2)).near (h.linearG hd hu.high 3) (by omega)

end Kdv.Proof.Kummer
