module

public import KdvSolution.Proof.ClassGenerators

/-!
# The product of the split descent factors along a chord
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

variable {E A B : Curve} {P Q : E.Pt} {U V : Lift} {m b c x y : ℚ}

lemma chord_product {a u s t : ℚ} (hx : x ≠ u)
    (h₁ : (s*x+t)^2 = x^3+(a*x+b)^2)
    (h₂ : (s*u+t)^2 = u^3+(a*u+b)^2) :
    let z := s^2-a^2-x-u
    (s*x+t-(a*x+b))*(s*u+t-(a*u+b))*(s*z+t-(a*z+b)) = (t-b)^3 := by
  let z := s^2-a^2-x-u
  have he : x*u+(x+u)*z = -2*(s*t-a*b) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
    unfold z
    linear_combination h₁-h₂
  have hv : x*u*z=t^2-b^2 := by
    unfold z at he ⊢
    linear_combination x*he - h₁
  dsimp only
  unfold z at he hv
  linear_combination (s-a)^2*(t-b)*he + (s-a)^3*hv

lemma factor_ne {a : ℚ} (he : y^2=x^3+(a*x+b)^2) (hx : x ≠ 0) :
    y-(a*x+b) ≠ 0 := by
  intro hh
  apply pow_ne_zero 3 hx
  rw [sub_eq_zero.mp hh] at he
  linarith

lemma factor_ratio {z w r t : ℚ} (hz : z ≠ 0) (hw : w^2=z^3+t^2) (hr : r ≠ 0)
    {e : ℚ} (he : r*(-w-t)=e^3) :
    ∃ q : ℚ, w-t=r*q^3 := by
  have hv : (w-t)*(-w-t) = -z^3 := by linear_combination -hw
  have hu : -w-t ≠ 0 := right_ne_zero_of_mul (by rw [hv]; exact neg_ne_zero.mpr (pow_ne_zero 3 hz))
  have hn : e ≠ 0 := fun hn => mul_ne_zero hr hu (by rw [he,hn]; norm_num)
  refine ⟨-z/e,?_⟩
  apply mul_right_cancel₀ hu
  rw [hv,mul_right_comm,he,div_pow,mul_div_cancel₀ _ (pow_ne_zero 3 hn)]
  ring

lemma Isogenies.sq (h : Isogenies A B m b c) : B.a = (3*m)^2 := by
  have h₀ := h.second 0
  have h₁ := h.second 1
  have h₂ := h.second (-1)
  unfold Curve.F at *
  dsimp only at h₀ h₁ h₂
  linear_combination (h₁+h₂)/2-h₀

lemma Isogenies.chord (h : Isogenies A B m b c) {u v : ℚ}
    (h₁ : B.W.Nonsingular x y) (h₂ : B.W.Nonsingular u v)
    (hxu : x ≠ u) (hx : x ≠ 0) (hv : v-(3*m*u+b) ≠ 0)
    (hz : B.W.addX x u (B.W.slope x u y v) ≠ 0) :
    ∃ q : ℚ, B.W.addY x u y (B.W.slope x u y v) -
      (3*m*B.W.addX x u (B.W.slope x u y v)+b) =
      (y-(3*m*x+b))*(v-(3*m*u+b))*q^3 := by
  let s := B.W.slope x u y v
  let t := y-s*x
  have ha : s*x+t=y := by unfold t; ring
  have hb : s*u+t=v := by
    unfold t s
    rw [slope_of_X_ne hxu]
    field_simp
    ring
  have hf := equation h₁
  have hg := equation h₂
  rw [h.second] at hf hg
  have hh := chord_product (s := s) (t := t) (a := 3*m) (b := b) hxu
    (by rw [ha]; exact hf) (by rw [hb]; exact hg)
  let z := B.W.addX x u s
  let w := B.W.addY x u y s
  have ez : s^2-(3*m)^2-x-u=z := by simp [z,addX,h.sq]
  have ew : s*z+t= -w := by
    simp [w,z,t,addY,negY,negAddY]; ring
  dsimp only at hh
  rw [ha,hb,ez,ew] at hh
  have hn := nonsingular_add h₁ h₂ (fun he => hxu he.1)
  have hm := equation hn
  rw [h.second] at hm
  exact factor_ratio hz hm (mul_ne_zero (factor_ne hf hx) hv) hh

end Kdv.Proof.Kummer
