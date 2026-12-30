module

public import KdvSolution.Proof.LocalBiQuadratic

/-!
# The two recurrences in the unit chart and their Lipschitz estimates
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

def Curve.G (E : Curve) (u : ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => u
  | n+2 => 2*(E.G u (n+1)+u) + E.G u (n+1)*u*E.Z (E.G u (n+1)) u - E.G u n

def Curve.B (E : Curve) (u : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | n+2 => E.B u (n+1)^2*E.L (E.G u (n+1)) u/E.B u n

variable {E : Curve} {s t u v x y : ℚ} {d i j : ℤ}

lemma Curve.G_zero (E : Curve) (n : ℕ) : E.G 0 n = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih₀ ih₁ => rw [Curve.G,ih₁,ih₀]; ring

lemma Good.highG (h : Good 5 E) (hd : 0 < d) (hu : High 5 d u) (n : ℕ) : High 5 d (E.G u n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact High.zero .. 
  | one => exact hu
  | more n ih₀ ih₁ =>
    rw [Curve.G]
    exact (((ih₁.add hu).left (by solve_reg)).add
      ((ih₁.right (hu.reg hd.le)).right (h.regZ hd ih₁ hu))).sub ih₀

lemma Good.closeB (h : Good 5 E) (hd : 0 < d) (hu : High 5 d u) (n : ℕ) :
    Near 5 (d+d) (E.B u n) 1 := by
  have hd' : 0 < d+d := by omega
  induction n using Nat.twoStepInduction with
  | zero => exact Near.refl .. 
  | one => exact Near.refl ..
  | more n ih₀ ih₁ =>
    rw [Curve.B]
    exact ((ih₁.pow_one hd' 2).prod_one (h.closeL hd (h.highG hd hu _) hu) hd').div_one ih₀ hd'

lemma Good.unitB (h : Good 5 E) (hd : 0 < d) (hu : High 5 d u) (n : ℕ) :
    PU 5 (E.B u n) := (h.closeB hd hu n).one (by omega)

private lemma less_prec {n : ℕ} (h : Near 5 (i+d) (x-y) ((n:ℚ)^2*(u-v))) (hd : 0 < d)
    (huv : Near 5 i u v) : Near 5 i x y :=
  approx_high (h.down (by omega)) (huv.high.left (by solve_reg))

lemma Good.diffG (h : Good 5 E) (hd : 0 < d) (hu : High 5 d u) (hv : High 5 d v)
    (huv : Near 5 i u v) (n : ℕ) :
    Near 5 (i+d) (E.G u n-E.G v n) ((n:ℚ)^2*(u-v)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [Curve.G,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_self]; exact .refl ..
  | one => simp only [Curve.G,Nat.cast_one,one_pow,one_mul]; exact .refl ..
  | more n ih₀ ih₁ =>
    have hs := h.highG hd hu (n+1)
    have ht := h.highG hd hv (n+1)
    have hst := less_prec ih₁ hd huv
    have hz := h.nearZ hd hs hu ht hv hst huv
    have hz' := h.regZ hd hs hu
    have hf := (hst.mul_gain huv ht hu).right hz'
    have hg : Near 5 (i+d) (E.G v (n+1)*v*E.Z (E.G u (n+1)) u)
        (E.G v (n+1)*v*E.Z (E.G v (n+1)) v) := by
      rw [Near,← mul_sub,mul_comm]
      exact hz.high.mul ((ht.mul hv).down (by omega))
    have hp := ((((ih₁.add (Near.refl _ _ (u-v))).left (show Reg 5 2 by solve_reg)).plus
      (hf.trans hg).high).sub ih₀)
    simp only [Curve.G]
    convert hp using 1 <;> push_cast <;> ring

lemma Good.linearG (h : Good 5 E) (hd : 0 < d) (hu : High 5 d u) (n : ℕ) :
    Near 5 (d+d) (E.G u n) ((n:ℚ)^2*u) := by
  simpa [E.G_zero] using h.diffG hd hu (High.zero ..) hu.near n

lemma Good.diffB (h : Good 5 E) (hd : 0 < d) (hu : High 5 d u) (hv : High 5 d v)
    (huv : Near 5 i u v) (n : ℕ) :
    Near 5 (i+d) (E.B u n) (E.B v n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact .refl ..
  | one => exact .refl ..
  | more n ih₀ ih₁ =>
    have hs := h.highG hd hu (n+1)
    have ht := h.highG hd hv (n+1)
    have hst := less_prec (h.diffG hd hu hv huv (n+1)) hd huv
    have hL := h.nearL hd hs hu ht hv hst huv
    have hB := h.unitB hd hu (n+1)
    have hB' := h.unitB hd hv (n+1)
    have hh := (ih₁.pow hB.reg hB'.reg 2).mul hL (hB'.reg.pow _) (h.unitL hd hs hu).reg
    simp only [Curve.B]
    exact hh.div ih₀ ((hB'.reg.pow _).mul (h.unitL hd ht hv).reg)
      (h.unitB hd hu _) (h.unitB hd hv _)

end Kdv.Proof.Kummer
