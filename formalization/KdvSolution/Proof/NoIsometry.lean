module

public import KdvSolution.Proof.FiniteIsometry
public import KdvSolution.Proof.Complement

/-!
# Absence of isometric trajectories on the stable subspace
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {L : ℝ}

theorem imaginary_of_isometric (hL : 0 < L) {x : H L ℂ} {c : ℂ}
    (ha : Forward x (c • x)) (hne : x ≠ 0)
    (hi : ∀ t ≥ 0, ‖(maximal hL ℂ).S t x‖ = ‖x‖) : c.re = 0 := by
  let A := maximal hL ℂ
  have hd := MD.norm_within (𝕜:=ℂ) (A.S_deriv ha (le_refl 0))
  have he : HasDerivWithinAt (fun s => ‖A.S s x‖^2) 0 (Ici 0) 0 := by
    apply (hasDerivAt_const (0:ℝ) (‖x‖^2)).hasDerivWithinAt.congr
    · intro s hs
      rw [hi s hs]
    rw [A.S_zero]
  have hz := hd.derivWithin (uniqueDiffWithinAt_Ici 0)
  rw [he.derivWithin (uniqueDiffWithinAt_Ici 0),A.S_zero,A.S_zero,inner_smul_right,
    inner_self_eq_norm_sq_to_K] at hz
  change 0 = 2 * (c * (‖x‖:ℂ)^2).re at hz
  rw [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_left two_ne_zero)).resolve_right
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))

theorem no_isometry (hL : 0 < L) (x : H L ℂ)
    (h : x ∈ (maximal hL ℂ).isometricPart (complement L)) : x = 0 := by
  let A := maximal hL ℂ
  let K := A.isometricPart (complement L)
  by_contra hn
  have : Nontrivial K := ⟨⟨⟨x,h⟩,0,fun he => hn (congrArg Subtype.val he)⟩⟩
  have : FiniteDimensional ℂ K := A.isometric_finite (complement_closed L) (time_one_compact hL)
  obtain ⟨B,hB⟩ := A.restricted_end (A.isometric_invariant (complement_invariant hL))
  obtain ⟨c,hc⟩ := B.exists_eigenvalue
  obtain ⟨y,hy⟩ := hc.exists_hasEigenvector
  have hn' : (y : H L ℂ) ≠ 0 := fun he => hy.2 (Subtype.ext he)
  have hy' := hB y
  rw [hy.apply_eq_smul] at hy'
  change Forward (y : H L ℂ) (c • (y:H L ℂ)) at hy'
  have hz := imaginary_of_isometric hL hy' hn' y.2.2
  have he : c = -Complex.I * (↑(-c.im) : ℂ) := by
    apply Complex.ext <;> simp [hz]
  rw [he] at hy'
  exact hn' (complement_no_tone (p:=-c.im) y.2.1 hy')

end Kdv.Proof
