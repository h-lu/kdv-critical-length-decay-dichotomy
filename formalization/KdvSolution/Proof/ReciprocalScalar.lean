module

public import KdvSolution.Proof.FastDichotomy
public import KdvSolution.Proof.OpenRays

/-!
# A scalar reciprocal increment from the boundary trace and the center norm
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {x y z R S r b L B K : ℝ}

theorem quotient_sq {W : ℝ} (hx : 0 < x) (hy : x/2 ≤ y)
    (hR : 0 ≤ R) (hr : 0 ≤ r) (hW : 0 < W) (hK : 0 ≤ K)
    (hu : R + r*x*y ≤ W*x^2) (he : |R-r*x*y| ≤ K*x^3)
    (heq : R^2 = x^2-y^2) :
    |(y^2)⁻¹ - (x^2)⁻¹ - r^2| ≤ 4*K*W*x := by
  have hy' : 0 < y := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < (x*y)^2 by positivity)
  rw [← abs_of_pos (show 0 < (x*y)^2 by positivity),← abs_mul]
  have h : ((y^2)⁻¹ - (x^2)⁻¹ - r^2)*(x*y)^2 = (R-r*x*y)*(R+r*x*y) := by
    field_simp
    linarith
  rw [h,abs_mul,abs_of_nonneg (show 0 ≤ R+r*x*y by positivity)]
  apply (mul_le_mul he hu (by positivity) (by positivity)).trans
  rw [abs_of_nonneg (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy 2)
    (show 0 ≤ K*W*x^3 by positivity)]

theorem trace_reciprocal (hx : 0 < x) (hx' : x ≤ 1) (hy : x/2 ≤ y) (hy' : y ≤ x)
    (hz : 0 ≤ z) (hz' : z ≤ 4*x) (hR : 0 ≤ R)
    (hr : 0 ≤ r) (hr' : r ≤ b) (hb : 0 < b)
    (hL : 0 < L) (hB : 0 < B)
    (he : |R-r*z^2| ≤ L*x^3) (hd : |x-z| ≤ B*x^2)
    (heq : R^2 = x^2-y^2) :
    let W := L + 17*b
    let K := L + b*(5*B+W^2)
    |(y^2)⁻¹ - (x^2)⁻¹ - r^2| ≤ 4*K*W*x := by
  let W := L + 17*b
  have hw : 0 < W := by unfold W; positivity
  have hy₀ : 0 < y := by linarith
  have hu : R + r*x*y ≤ W*x^2 := by
    have h₁ := mul_le_mul hr' (pow_le_pow_left₀ hz hz' 2) (by positivity) hb.le
    have h₂ := mul_le_mul hr' (mul_le_mul_of_nonneg_left hy' hx.le) (by positivity) hb.le
    unfold W
    linarith [(abs_le.mp he).2,mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx.le hx' (by decide : 2 ≤ 3)) hL.le]
  have ht : x^2-y^2 ≤ W^2*x^4 := by
    rw [← heq]
    have h := pow_le_pow_left₀ hR
      ((le_add_of_nonneg_right (by positivity : 0 ≤ r*x*y)).trans hu) 2
    rwa [mul_pow,← pow_mul] at h
  have he' : |x^2-z^2| ≤ 5*B*x^3 := by
    rw [sq_sub_sq,abs_mul,abs_of_pos (by positivity : 0 < x+z)]
    have h := mul_le_mul hd (show x+z ≤ 5*x by linarith) (by positivity)
      (by positivity)
    linarith
  have h₁ : |z^2-x*y| ≤ (5*B+W^2)*x^3 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp he'
    have hh := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx.le hx' (by decide : 3 ≤ 4)) (sq_nonneg W)
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left hy' hx.le,
      mul_le_mul_of_nonneg_right hy' hy₀.le,show 0 ≤ W^2*x^3 by positivity]
  apply quotient_sq hx hy hR hr hw (by positivity) hu _ heq
  rw [show R-r*x*y = R-r*z^2 + r*(z^2-x*y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hr]
  exact (add_le_add he (mul_le_mul hr' h₁ (abs_nonneg _) hb.le)).trans_eq (by ring)

end Kdv.Proof
