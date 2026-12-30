module

public import KdvSolution.Proof.LaurentIrred

/-!
# A simple cyclotomic zero distinguishing each pair of discriminants
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


open Polynomial
local notation "𝕏" => Polynomial.X
local notation "ι" => algebraMap ℂ[X] (RatFunc ℂ)

/-- The exponent is doubled in the application. -/
def D (k : ℕ) : ℂ[X] := (𝕏^k)^2 - 𝕏^k + 1

theorem D_mul (k : ℕ) : D k * (𝕏^k+1) = 𝕏^(3*k)+1 := by
  rw [Nat.mul_comm 3 k,pow_mul,D]; ring

theorem D_simple {k : ℕ} (hk : 0 < k) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (6*k)) :
    eval ζ (D k) = 0 ∧ eval ζ (derivative (D k)) ≠ 0 := by
  have hh : ζ^(3*k) = -1 := by
    apply (sq_eq_one_iff.mp _).resolve_left (hz.pow_ne_one_of_pos_of_lt (by omega) (by omega))
    rw [← pow_mul,show 3*k*2=6*k by omega,hz.pow_eq_one]
  have hg : ζ^k+1 ≠ 0 := by
    intro h
    have he : ζ^k = -1 := by linear_combination h
    apply hz.pow_ne_one_of_pos_of_lt (l:=k*2) (by omega) (by omega)
    rw [pow_mul,he]; norm_num
  have hv := congrArg (eval ζ) (D_mul k)
  simp only [eval_mul,eval_add,eval_pow,eval_X,eval_one,hh,neg_add_cancel] at hv
  have he := (mul_eq_zero.mp hv).resolve_right hg
  refine ⟨he,?_⟩
  intro hd
  have ht := congrArg (fun p : ℂ[X] => eval ζ (derivative p)) (D_mul k)
  simp only [derivative_mul,derivative_add,derivative_one,derivative_X_pow,eval_add,
    eval_mul,eval_pow,eval_X,eval_C,he,hd,zero_mul,add_zero] at ht
  have hn : (3*k:ℕ) ≠ 0 := by omega
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hn)
    (pow_ne_zero _ (hz.ne_zero (by omega))) ht.symm

theorem D_other {k l : ℕ} (hl : l < k) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (6*k)) :
    eval ζ (D l) ≠ 0 := by
  by_cases h : l = 0
  · simp [D,h]
  intro he
  have hv := congrArg (eval ζ) (D_mul l)
  simp only [eval_mul,eval_add,eval_pow,eval_X,eval_one,he,zero_mul] at hv
  have ht : ζ^(3*l) = -1 := by linear_combination -hv
  apply hz.pow_ne_one_of_pos_of_lt (l:=3*l*2) (by omega) (by omega)
  rw [pow_mul,ht]; norm_num

theorem nonsquare_simple {P : ℂ[X]} {ζ : ℂ}
    (hv : eval ζ P = 0) (hd : eval ζ (derivative P) ≠ 0) :
    ¬IsSquare (ι P) := by
  intro h
  obtain ⟨r,he⟩ := (isSquare_iff_exists_sq _).mp h
  have hr : IsIntegral ℂ[X] r :=
    .of_pow (show 0 < 2 by decide) (he ▸ (isIntegral_algebraMap (x:=P)))
  obtain ⟨p,hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr
  rw [← hp,← map_pow] at he
  rw [RatFunc.algebraMap_injective _ he,pow_two] at hv hd
  rw [eval_mul] at hv
  have hz := mul_self_eq_zero.mp hv
  apply hd
  rw [derivative_mul,eval_add,eval_mul,eval_mul,hz,mul_zero,zero_mul,add_zero]

theorem D_nonsquare {k l : ℕ} (hl : l < k) :
    ¬IsSquare (ι (D k) * ι (D l)) := by
  obtain ⟨ζ,hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (6*k) :=
    ⟨_,Complex.isPrimitiveRoot_exp _ (by omega)⟩
  obtain ⟨h,h'⟩ := D_simple (by omega) hζ
  rw [← map_mul]
  apply nonsquare_simple (ζ:=ζ)
  · rw [eval_mul,h,zero_mul]
  rw [derivative_mul,eval_add,eval_mul,eval_mul,h,zero_mul,add_zero]
  exact mul_ne_zero h' (D_other hl hζ)


local notation "𝕎" => (RatFunc.X : RatFunc ℂ)

theorem disc_reduce (k : ℕ) :
    ι (D (2*k)) = discFactor k * (𝕎^k / RatFunc.C (2 / Complex.I))^2 := by
  have hi : RatFunc.C (2 / Complex.I) ^ 2 = (-4 : RatFunc ℂ) := by
    rw [← map_pow,div_pow,Complex.I_sq]; norm_num; exact map_ofNat _ _
  have he : laurent k = RatFunc.C (2 / Complex.I) * (𝕎^k - (𝕎^k)⁻¹) := by
    rw [laurent,map_div₀,map_ofNat]; ring
  rw [discFactor,he,mul_pow,div_pow,hi,D,map_add,map_sub,map_pow,map_pow,map_one,
    RatFunc.algebraMap_X,Nat.mul_comm 2 k,pow_mul]
  have hw := pow_ne_zero k (RatFunc.X_ne_zero (K:=ℂ))
  field_simp
  ring

theorem disc_nonsquare {k : ℕ} (hk : 0 < k) : ¬IsSquare (discFactor k) := by
  intro h
  apply D_nonsquare (k:=2*k) (l:=0) (by omega)
  rw [disc_reduce]
  have h0 : D 0 = 1 := by simp [D]
  rw [h0,map_one,mul_one]
  exact h.mul (IsSquare.sq _)

theorem disc_ne {k : ℕ} (hk : 0 < k) : discFactor k ≠ 0 := by
  intro h
  exact disc_nonsquare hk (by rw [h]; exact IsSquare.zero)

theorem distinct_disc {k l : ℕ} (hl : 0 < l) (he : k ≠ l) :
    ¬IsSquare (discFactor k / discFactor l) := by
  intro h
  have hs : IsSquare (discFactor k * discFactor l) := by
    have ht := h.mul (IsSquare.sq (discFactor l))
    rw [sq,← mul_assoc,div_mul_cancel₀ _ (disc_ne hl)] at ht
    exact ht
  have hd : IsSquare (ι (D (2*k)) * ι (D (2*l))) := by
    rw [disc_reduce,disc_reduce,mul_mul_mul_comm]
    exact hs.mul ((IsSquare.sq _).mul (IsSquare.sq _))
  rcases lt_or_gt_of_ne he with hlt | hlt
  · rw [mul_comm] at hd
    exact D_nonsquare (by omega) hd
  exact D_nonsquare (by omega) hd

end Kdv.Proof
