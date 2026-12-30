module

public import Mathlib

/-!
# Eisenstein integers from OpenAI math, revision 231fff3d
Apache-2.0. See LICENSE and NOTICE.md in this directory.
Selected and joined the lattice and unit lemmas, updated the header for Lean 4.36.
-/

@[expose] public section
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
namespace OAI.CubicFirstMoment

/- lean/OAI/NumberTheory/CubicGram/Definitions.lean -/
def omega : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

def eisensteinRing : Subalgebra ℤ ℂ := Algebra.adjoin ℤ {omega}
abbrev Eisenstein := eisensteinRing

def omegaE : Eisenstein :=
  ⟨omega, Algebra.subset_adjoin (Set.mem_singleton omega)⟩

def norm (a : Eisenstein) : ℝ := Complex.normSq (a : ℂ)

def normNat (a : Eisenstein) : ℕ := ⌊norm a⌋₊


/- lean/OAI/NumberTheory/CubicGram/Coordinates.lean -/
lemma omega_eq : omega = (-1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
  have harg : (2 : ℂ) * (Real.pi : ℂ) * Complex.I / 3 =
      ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [omega, harg, Complex.exp_mul_I]
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hcos, hsin]
  push_cast
  ring

@[simp] lemma omega_re : omega.re = -1 / 2 := by rw [omega_eq]; simp
@[simp] lemma omega_im : omega.im = Real.sqrt 3 / 2 := by rw [omega_eq]; simp

lemma omega_quadratic : omega ^ 2 + omega + 1 = 0 := by
  apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im]
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · ring

lemma exists_coordinates (z : Eisenstein) : ∃ a b : ℤ, (z : ℂ) = a + b * omega := by
  refine Algebra.adjoin_induction (p := fun z _ => ∃ a b : ℤ, z = a + b * omega)
    ?_ ?_ ?_ ?_ z.property
  · intro x hx
    obtain rfl : x = omega := Set.mem_singleton_iff.mp hx
    exact ⟨0, 1, by simp⟩
  · intro a
    exact ⟨a, 0, by simp⟩
  · rintro x y _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    refine ⟨a+c,b+d,?_⟩
    push_cast
    ring
  · rintro x y _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    refine ⟨a*c-b*d, a*d+b*c-b*d, ?_⟩
    have h : omega ^ 2 = -omega - 1 := by linear_combination omega_quadratic
    push_cast
    ring_nf
    rw [h]
    ring

lemma coordinates_norm (a b : ℤ) :
    Complex.normSq ((a : ℂ) + b * omega) = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im, omega_re, omega_im]
  push_cast
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

lemma coordinates_unique {a b c d : ℤ}
    (h : (a : ℂ) + b * omega = (c : ℂ) + d * omega) : a = c ∧ b = d := by
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, omega_im, omega_re, zero_mul, add_zero, zero_add] at him
  have hs : (Real.sqrt 3 / 2 : ℝ) ≠ 0 := by positivity
  have hb : b = d := by
    exact_mod_cast mul_right_cancel₀ hs him
  subst d
  have ha : (a : ℂ) = c := add_right_cancel h
  exact ⟨by exact_mod_cast ha, rfl⟩

lemma norm_nonneg (z : Eisenstein) : 0 ≤ norm z := Complex.normSq_nonneg _

lemma normNat_cast (z : Eisenstein) : (normNat z : ℝ) = norm z := by
  obtain ⟨a,b,hz⟩ := exists_coordinates z
  have hn : norm z = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
    rw [norm, hz, coordinates_norm]
  have hm : 0 ≤ a ^ 2 - a * b + b ^ 2 := by exact_mod_cast hn ▸ norm_nonneg z
  have hn' : norm z = ((a ^ 2 - a * b + b ^ 2).toNat : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hm, hn]
  rw [normNat, hn', Nat.floor_natCast]

def ofCoords (a b : ℤ) : Eisenstein := a + b * omegaE

@[simp] lemma ofCoords_coe (a b : ℤ) : (ofCoords a b : ℂ) = a + b * omega := rfl

lemma ofCoords_surjective : Function.Surjective (fun p : ℤ × ℤ => ofCoords p.1 p.2) := by
  intro z
  obtain ⟨a,b,h⟩ := exists_coordinates z
  exact ⟨(a,b), Subtype.ext h.symm⟩

lemma ofCoords_injective : Function.Injective (fun p : ℤ × ℤ => ofCoords p.1 p.2) := by
  intro ⟨a,b⟩ ⟨c,d⟩ h
  have hh := coordinates_unique (congrArg (fun z : Eisenstein => (z : ℂ)) h)
  exact Prod.ext hh.1 hh.2


/- lean/OAI/NumberTheory/CubicGram/IntegerBasis.lean -/
lemma ofCoords_mul (a b c d : ℤ) :
    ofCoords a b * ofCoords c d = ofCoords (a*c-b*d) (a*d+b*c-b*d) := by
  apply Subtype.ext
  change ((a : ℂ) + b * omega) * (c + d * omega) = _
  rw [ofCoords_coe]
  have h : omega^2 = -omega - 1 := by linear_combination omega_quadratic
  push_cast
  ring_nf
  rw [h]
  ring

lemma ofCoords_mul_omega (a b : ℤ) : ofCoords a b * omegaE = ofCoords (-b) (a-b) := by
  rw [show omegaE = ofCoords 0 1 by simp [ofCoords], ofCoords_mul]
  simp

lemma norm_eq_zero_iff {z : Eisenstein} : norm z = 0 ↔ z = 0 := by
  rw [norm, Complex.normSq_eq_zero]
  constructor
  · exact fun h => Subtype.ext h
  · rintro rfl
    rfl

lemma normNat_ne_zero {z : Eisenstein} (hz : z ≠ 0) : normNat z ≠ 0 := by
  intro h
  apply hz
  apply norm_eq_zero_iff.mp
  rw [← normNat_cast, h, Nat.cast_zero]


/- lean/OAI/NumberTheory/CubicGram/EuclideanDomain.lean -/
@[simp] lemma normNat_mul (x y : Eisenstein) : normNat (x*y) = normNat x * normNat y := by
  apply Nat.cast_injective (R := ℝ)
  simp only [Nat.cast_mul, normNat_cast]
  exact Complex.normSq_mul _ _

@[simp] lemma normNat_one : normNat 1 = 1 := by
  apply Nat.cast_injective (R := ℝ)
  simp only [normNat_cast, Nat.cast_one]
  exact Complex.normSq_one

@[simp] lemma normNat_zero : normNat 0 = 0 := by
  apply Nat.cast_injective (R := ℝ)
  simp only [normNat_cast, Nat.cast_zero]
  exact Complex.normSq_zero

lemma real_coordinates_norm (a b : ℝ) :
    Complex.normSq ((a : ℂ) + (b : ℂ)*omega) = a^2-a*b+b^2 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, omega_re, omega_im]
  ring_nf
  norm_num [Real.sq_sqrt]
  ring

def nearestEisenstein (z : ℂ) : Eisenstein :=
  ofCoords (round (z.re + z.im / Real.sqrt 3)) (round (2*z.im / Real.sqrt 3))

lemma complex_coordinates (z : ℂ) :
    z = ((z.re + z.im / Real.sqrt 3 : ℝ) : ℂ) +
      ((2*z.im / Real.sqrt 3 : ℝ) : ℂ)*omega := by
  have hs : Real.sqrt (3 : ℝ) ≠ 0 := by positivity
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, omega_re, zero_mul, sub_zero]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, omega_im, zero_mul, add_zero, zero_add]
    field_simp

lemma nearestEisenstein_normSq_lt (z : ℂ) :
    Complex.normSq (z - (nearestEisenstein z : ℂ)) < 1 := by
  let a : ℝ := z.re + z.im / Real.sqrt 3
  let b : ℝ := 2*z.im / Real.sqrt 3
  have hdist : z - (nearestEisenstein z : ℂ) =
      ((a - round a : ℝ) : ℂ) + ((b - round b : ℝ) : ℂ)*omega := by
    conv_lhs => lhs; rw [complex_coordinates z]
    simp only [nearestEisenstein, ofCoords_coe]
    dsimp only [a, b]
    push_cast
    ring
  have ha : (a - round a)^2 ≤ (1/2 : ℝ)^2 :=
    sq_le_sq.mpr (by simpa using (abs_sub_round a))
  have hb : (b - round b)^2 ≤ (1/2 : ℝ)^2 :=
    sq_le_sq.mpr (by simpa using (abs_sub_round b))
  rw [hdist, real_coordinates_norm]
  nlinarith [sq_nonneg (a-round a + (b-round b))]

@[simp] lemma nearestEisenstein_zero : nearestEisenstein 0 = 0 := by
  simp [nearestEisenstein, ofCoords]

def latticeQuotient (x y : Eisenstein) : Eisenstein :=
  nearestEisenstein ((x : ℂ)/(y : ℂ))

def latticeRemainder (x y : Eisenstein) : Eisenstein := x-y*latticeQuotient x y

lemma normNat_latticeRemainder_lt (x : Eisenstein) {y : Eisenstein} (hy : y ≠ 0) :
    normNat (latticeRemainder x y) < normNat y := by
  have hy' : (y : ℂ) ≠ 0 := fun h => hy (Subtype.ext h)
  have hrepr : (latticeRemainder x y : ℂ) = (y : ℂ) *
      ((x : ℂ)/(y : ℂ) - (nearestEisenstein ((x : ℂ)/(y : ℂ)) : ℂ)) := by
    simp only [latticeRemainder, latticeQuotient, Subalgebra.coe_sub, Subalgebra.coe_mul,
      mul_sub, mul_div_cancel₀ _ hy']
  have hnorm : norm (latticeRemainder x y) < norm y := by
    rw [norm, hrepr, Complex.normSq_mul]
    exact mul_lt_of_lt_one_right (Complex.normSq_pos.mpr hy') (nearestEisenstein_normSq_lt _)
  rwa [← normNat_cast, ← normNat_cast, Nat.cast_lt] at hnorm

instance eisensteinEuclideanDomain : EuclideanDomain Eisenstein where
  quotient := latticeQuotient
  quotient_zero x := by simp [latticeQuotient]
  remainder := latticeRemainder
  quotient_mul_add_remainder_eq x y := by simp [latticeRemainder]
  r x y := normNat x < normNat y
  r_wellFounded := (measure normNat).wf
  remainder_lt := normNat_latticeRemainder_lt
  mul_left_not_lt x y hy := by
    change ¬ normNat (x*y) < normNat x
    rw [normNat_mul, not_lt]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (normNat_ne_zero hy))

open UniqueFactorizationMonoid

instance eisensteinNormalization : StrongNormalizationMonoid Eisenstein :=
  UniqueFactorizationMonoid.strongNormalizationMonoid

def normNatHom : Eisenstein →* ℕ where
  toFun := normNat
  map_one' := normNat_one
  map_mul' := normNat_mul

lemma associated_normNat {x y : Eisenstein} (h : Associated x y) :
    normNat x = normNat y :=
  associated_iff_eq.mp (h.map normNatHom)


/- lean/OAI/NumberTheory/CubicGram/Conjugation.lean -/
open UniqueFactorizationMonoid
lemma star_omega_linear : star omega = -omega - 1 := by
  apply Complex.ext <;> simp [omega_re, omega_im]; ring

lemma star_omega : star omega = omega^2 := by
  rw [star_omega_linear]
  linear_combination -omega_quadratic

lemma star_mem_eisenstein (z : Eisenstein) : star (z : ℂ) ∈ eisensteinRing := by
  obtain ⟨a,b,h⟩ := exists_coordinates z
  have hstar : star (z : ℂ) = (ofCoords (a-b) (-b) : ℂ) := by
    rw [h]
    simp only [star_add, star_mul, star_intCast, star_omega_linear, ofCoords_coe]
    push_cast
    ring
  rw [hstar]
  exact (ofCoords (a-b) (-b)).property

def conjugate : Eisenstein ≃+* Eisenstein where
  toFun z := ⟨star (z : ℂ), star_mem_eisenstein z⟩
  invFun z := ⟨star (z : ℂ), star_mem_eisenstein z⟩
  left_inv z := Subtype.ext (star_star _)
  right_inv z := Subtype.ext (star_star _)
  map_mul' z w := Subtype.ext (by simp)
  map_add' z w := Subtype.ext (by simp)

@[simp] lemma conjugate_coe (z : Eisenstein) : (conjugate z : ℂ) = star (z : ℂ) := rfl

@[simp] lemma conjugate_conjugate (z : Eisenstein) : conjugate (conjugate z) = z :=
  Subtype.ext (star_star _)

@[simp] lemma conjugate_omegaE : conjugate omegaE = omegaE^2 := Subtype.ext star_omega

@[simp] lemma norm_conjugate (z : Eisenstein) : norm (conjugate z) = norm z :=
  Complex.normSq_conj _

@[simp] lemma normNat_conjugate (z : Eisenstein) : normNat (conjugate z) = normNat z := by
  simp only [normNat, norm_conjugate]


/- lean/OAI/NumberTheory/CubicGauss/Reciprocity.lean -/
lemma normNat_cast_eq_mul_conjugate (p : Eisenstein) :
    (normNat p : Eisenstein) = p * conjugate p := by
  apply Subtype.ext
  change (normNat p : ℂ) = (p : ℂ) * (starRingEnd ℂ) (p : ℂ)
  rw [Complex.mul_conj]
  exact_mod_cast normNat_cast p


/- lean/OAI/NumberTheory/CubicGauss/HeckeIdeals.lean -/
lemma normNat_of_isUnit {u : Eisenstein} (hu : IsUnit u) : normNat u = 1 :=
  Nat.isUnit_iff.mp (hu.map normNatHom)

lemma norm_of_isUnit {u : Eisenstein} (hu : IsUnit u) : norm u = 1 := by
  rw [← normNat_cast, normNat_of_isUnit hu, Nat.cast_one]

namespace HeckeTheta

lemma norm_ofCoords_eq_one_iff (a b : ℤ) :
    norm (ofCoords a b)=1 ↔ a^2-a*b+b^2=1 := by
  rw [norm,ofCoords_coe,coordinates_norm]
  exact_mod_cast (Iff.rfl : a^2-a*b+b^2=1 ↔ a^2-a*b+b^2=1)

lemma norm_one_isUnit {z : Eisenstein} (hz : norm z=1) : IsUnit z := by
  obtain ⟨⟨a,b⟩,rfl⟩ := ofCoords_surjective z
  have hh := (norm_ofCoords_eq_one_iff a b).mp hz
  apply isUnit_iff_exists_inv.mpr
  refine ⟨ofCoords (a-b) (-b), ?_⟩
  rw [ofCoords_mul, show a*(a-b)-b*(-b)=1 by nlinarith [hh],
    show a*(-b)+b*(a-b)-b*(-b)=0 by ring]
  simp [ofCoords]

def sixUnitCoords : Finset (ℤ × ℤ) :=
  {(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)}

lemma mem_sixUnitCoords (a b : ℤ) :
    (a,b) ∈ sixUnitCoords ↔ a^2-a*b+b^2=1 := by
  constructor
  · intro h
    simp only [sixUnitCoords, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at h
    rcases h with h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl⟩ <;> norm_num
  · intro h
    have ha : -1 ≤ a ∧ a ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (a-2*b),sq_nonneg (a-2),sq_nonneg (a+2)]
    have hb : -1 ≤ b ∧ b ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (b-2*a),sq_nonneg (b-2),sq_nonneg (b+2)]
    obtain ⟨ha1,ha2⟩ := ha
    obtain ⟨hb1,hb2⟩ := hb
    interval_cases a <;> interval_cases b <;> norm_num [sixUnitCoords] at *

end HeckeTheta
end OAI.CubicFirstMoment
