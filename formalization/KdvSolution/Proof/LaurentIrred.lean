module

public import KdvSpec

/-!
# Irreducibility over ℂ(w) by two Laurent approximants
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


open Polynomial
local notation "𝕏" => Polynomial.X
local notation "𝕎" => (RatFunc.X : RatFunc ℂ)
local notation "ι" => algebraMap ℂ[X] (RatFunc ℂ)

variable {c d : ℂ} {n : ℕ}

theorem cubic_degree {K : Type} [Field K] (f : K) :
    (𝕏 ^ 3 - 3 * 𝕏 + C f).natDegree = 3 := by
  have h : ((3 : K[X])*𝕏).natDegree ≤ 1 := by
    simpa using (natDegree_mul_le (p:=(3:K[X])) (q:=𝕏))
  have he := natDegree_sub_eq_left_of_natDegree_lt
    (show ((3 : K[X])*𝕏).natDegree < (𝕏 ^ 3 : K[X]).natDegree by simp; omega)
  rw [natDegree_add_eq_left_of_natDegree_lt,he,natDegree_X_pow]
  rw [he,natDegree_X_pow,natDegree_C]
  decide

theorem integral_cubic {P Q : ℂ[X]} {r : RatFunc ℂ}
    (h : r ^ 3 - ι P * r + ι Q = 0) : IsIntegral ℂ[X] r := by
  refine ⟨𝕏 ^ 3 + (C Q - C P * 𝕏),monic_X_pow_add ?_,?_⟩
  · have hd : (C Q - C P * 𝕏).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact natDegree_mul_le.trans (by simp)
    exact lt_of_le_of_lt (natDegree_le_iff_degree_le.mp hd) (by norm_num)
  · rw [← aeval_def]
    simp only [map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C]
    linear_combination h

/-- Each choice of a cube root gives an exact, nonzero constant remainder. -/
theorem constant_remainder (hc : c^2 = -4) (hd : d^3 = -c) (P R : ℂ[X])
    (hr : R^3 - 3*P*R + C c * (P^3-1) = 0) :
    IsUnit (R - (C d * P + C d⁻¹)) := by
  have hcn : c ≠ 0 := by rintro rfl; norm_num at hc
  have hdn : d ≠ 0 := by intro h; rw [h] at hd; simp [hcn] at hd
  have hv : c - (d⁻¹)^3 ≠ 0 := by
    rw [inv_pow,hd]
    intro h
    have hh := sub_eq_zero.mp h
    have hu : c * -c = 1 := (congrArg (· * -c) hh).trans (inv_mul_cancel₀ (neg_ne_zero.mpr hcn))
    have hbad : (3 : ℂ) = 0 := by linear_combination hc + hu
    norm_num at hbad
  let T := C d * P + C d⁻¹
  have ht : T^3 - 3*P*T + C c * (P^3-1) = -C (c - (d⁻¹)^3) := by
    have hu : C d * C d⁻¹ = (1:ℂ[X]) := by rw [← map_mul,mul_inv_cancel₀ hdn,map_one]
    have hh : C d ^ 3 = -C c := by rw [← map_pow,hd,map_neg]
    dsimp [T]
    rw [map_sub,map_pow]
    linear_combination P^3 * hh + (3*C d*P^2 + 3*P*C d⁻¹) * hu
  apply isUnit_of_dvd_unit (y:=C (c - (d⁻¹)^3)) _ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hv))
  refine ⟨R^2 + R*T + T^2 - 3*P,?_⟩
  change _ = (R-T)*_
  linear_combination ht - hr

/-- Evaluating a unit at 1 and 0 gives the same constant. -/
theorem approximant_slope (hc : c^2 = -4) (hd : d^3 = -c) (hn : 0 < n) (R : ℂ[X])
    (hr : R^3 - 3*𝕏^n*R + C c * ((𝕏^n)^3-1) = 0) :
    eval 1 R - eval 0 R = d := by
  have he := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit
    (constant_remainder hc hd _ _ hr))
  have h := congrArg (fun P : ℂ[X] => eval 1 P - eval 0 P) he
  simp [zero_pow hn.ne'] at h
  linear_combination h

theorem no_poly_root (hc : c^2 = -4) (hn : 0 < n) (R : ℂ[X])
    (hr : R^3 - 3*𝕏^n*R + C c * ((𝕏^n)^3-1) = 0) : False := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (-c) (show 0 < 3 by decide)
  obtain ⟨ζ,hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ 3 :=
    ⟨_,Complex.isPrimitiveRoot_exp _ (by decide)⟩
  have he := (approximant_slope hc hd hn R hr).symm.trans
    (approximant_slope hc (d:=d*ζ) (by rw [mul_pow,hζ.pow_eq_one,mul_one,hd]) hn R hr)
  have hdn : d ≠ 0 := by
    intro hz
    rw [hz] at hd
    simp at hd
    rw [hd] at hc
    norm_num at hc
  exact hζ.ne_one (by decide) (mul_left_cancel₀ hdn (he.symm.trans (mul_one d).symm))


theorem irreducible_laurent (hc : c^2 = -4) {j : ℕ} (hj : 0 < j) :
    Irreducible (𝕏 ^ 3 - 3*𝕏 + C (RatFunc.C c * (𝕎^(3*j) - (𝕎^(3*j))⁻¹))) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [cubic_degree]; decide
  intro r hr
  simp [IsRoot] at hr
  let P : ℂ[X] := 𝕏^(2*j)
  let Q := C c * (P^3-1)
  have he : (𝕎^j * r)^3 - ι (3*P) * (𝕎^j*r) + ι Q = 0 := by
    simp only [P,Q,map_mul,map_ofNat,map_pow,map_sub,map_one,RatFunc.algebraMap_X,
      RatFunc.algebraMap_C]
    rw [show 𝕎^(2*j) = (𝕎^j)^2 by rw [← pow_mul,Nat.mul_comm]]
    rw [show 𝕎^(3*j) = (𝕎^j)^3 by rw [← pow_mul,Nat.mul_comm]] at hr
    have hne := pow_ne_zero j (RatFunc.X_ne_zero (K:=ℂ))
    field_simp [hne] at hr
    linear_combination hr
  obtain ⟨R,hR⟩ := IsIntegrallyClosed.isIntegral_iff.mp (integral_cubic he)
  rw [← hR] at he
  apply no_poly_root hc (show 0 < 2*j by omega) R
  apply RatFunc.algebraMap_injective
  change ι (R^3 - 3*P*R + Q) = ι 0
  rw [map_add,map_sub,map_pow,map_mul,map_zero]
  exact he

theorem laurent_forms (k : ℕ) (f : RatFunc ℂ) (hf : f ∈ ({laurent k,-laurent k} : Set _)) :
    ∃ c : ℂ, c^2 = -4 ∧ f = RatFunc.C c * (𝕎^k - (𝕎^k)⁻¹) := by
  have he : (2 / Complex.I)^2 = -4 := by
    rw [div_pow,Complex.I_sq]; norm_num
  have hh : laurent k = RatFunc.C (2 / Complex.I) * (𝕎^k - (𝕎^k)⁻¹) := by
    rw [laurent,map_div₀,map_ofNat]; ring
  simp at hf
  rcases hf with rfl | rfl
  · exact ⟨_,he,hh⟩
  · exact ⟨-(2 / Complex.I),by rw [neg_sq,he],by rw [hh,map_neg,neg_mul]⟩

end Kdv.Proof
