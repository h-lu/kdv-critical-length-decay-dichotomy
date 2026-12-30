module

public import KdvSolution.Proof.EisensteinUnit
public import KdvSolution.Proof.Indices

/-!
# Two nonassociate primes over seven and the ramified initial factor
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Bases

open OAI.CubicFirstMoment OAI.CubicFirstMoment.HeckeTheta Eis

variable {z w : Zω} {e n i j k l : ℕ}

def α : Zω := ofCoords 2 (-1)
def β (e : ℕ) : Zω := if e=1 then 1 else axis

lemma norm_alpha : normNat α=7 := by
  apply Nat.cast_injective (R := ℤ)
  rw [α,norm_coords]
  norm_num

lemma conj_alpha : conjugate α = ofCoords 3 1 := by
  simp [α,ofCoords,map_ofNat]
  linear_combination -omega_rel

lemma norm_beta (he : e=1 ∨ e=3) : normNat (β e) = e := by
  rcases he with rfl|rfl <;> simp [β,norm_axis]

lemma alpha_prime : Prime α := (irreducible_of_norm (by rw [norm_alpha]; decide)).prime

lemma alpha_separate : ¬α ∣ conjugate α := by
  rintro ⟨r,h⟩
  obtain ⟨⟨a,b⟩,rfl⟩ := ofCoords_surjective r
  rw [conj_alpha,α,ofCoords_mul] at h
  obtain ⟨h₁,h₂⟩ := coords_inj h
  dsimp at h₁ h₂
  omega

lemma norm_dvd (h : z ∣ w) : normNat z ∣ normNat w := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨_,normNat_mul z u⟩

lemma beta_separate (he : e=1 ∨ e=3) : ¬α ∣ β e := by
  intro h
  have hd := norm_dvd h
  rw [norm_alpha,norm_beta he] at hd
  omega

lemma splits_over {p : Zω} (hp : Prime p) (h : normNat p ∣ normNat z) :
    p ∣ z ∨ conjugate p ∣ z := by
  have hd : (normNat p : Zω) ∣ (normNat z : Zω) := Nat.cast_dvd_cast h
  rw [normNat_cast_eq_mul_conjugate,normNat_cast_eq_mul_conjugate] at hd
  rcases hp.dvd_or_dvd ((dvd_mul_right _ _).trans hd) with h|h
  · exact .inl h
  · right
    simpa using map_dvd conjugate h

lemma beta_base (he : e=1 ∨ e=3) (h : normNat z=e) : Associated z (β e) := by
  rcases he with rfl|rfl
  · apply associated_one_iff_isUnit.mpr
    apply norm_one_isUnit
    rw [← normNat_cast,h,Nat.cast_one]
  · have hz := irreducible_of_norm (z := z) (by rw [h]; decide)
    have hd := splits_over (z := z) axis_irred.prime (by rw [norm_axis,h])
    rw [conj_axis,neg_dvd] at hd
    exact (axis_irred.associated_of_dvd hz (hd.elim id id)).symm

def model (e i j : ℕ) := α^i * (β e * conjugate α^j)

lemma norm_model (he : e=1 ∨ e=3) (i j : ℕ) :
    normNat (model e i j) = e*7^(i+j) := by
  have hp (z : Zω) (n : ℕ) : normNat (z^n) = normNat z ^ n := map_pow normNatHom _ _
  rw [model,normNat_mul,normNat_mul,hp,hp,norm_beta he,normNat_conjugate,norm_alpha,pow_add]
  ring

lemma model_factor (he : e=1 ∨ e=3) (h : normNat z = e*7^n) :
    ∃ i j : ℕ, i+j=n ∧ Associated z (model e i j) := by
  induction n generalizing z with
  | zero =>
    simp only [pow_zero,mul_one] at h
    exact ⟨0,0,rfl,by simpa [model] using beta_base he h⟩
  | succ n ih =>
    rw [pow_succ,← mul_assoc] at h
    rcases splits_over (z := z) alpha_prime (by rw [norm_alpha,h]; exact dvd_mul_left _ _) with
      ⟨w,rfl⟩ | ⟨w,rfl⟩
    · rw [normNat_mul,norm_alpha,mul_comm] at h
      obtain ⟨i,j,hij,hz⟩ := ih (Nat.eq_of_mul_eq_mul_right (by decide) h)
      refine ⟨i+1,j,by omega,?_⟩
      rw [show model e (i+1) j = α * model e i j by unfold model; ring]
      exact hz.mul_left α
    · rw [normNat_mul,normNat_conjugate,norm_alpha,mul_comm] at h
      obtain ⟨i,j,hij,hz⟩ := ih (Nat.eq_of_mul_eq_mul_right (by decide) h)
      refine ⟨i,j+1,by omega,?_⟩
      rw [show model e i (j+1) = conjugate α * model e i j by unfold model; ring]
      exact hz.mul_left (conjugate α)

lemma model_le (he : e=1 ∨ e=3) (h : Associated (model e i j) (model e k l)) : i ≤ k := by
  by_contra! hlt
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hlt
  rw [show i=k+(r+1) by omega] at h
  unfold model at h
  rw [pow_add,mul_assoc] at h
  have hh := h.of_mul_left (Associated.refl _) (pow_ne_zero _ alpha_prime.ne_zero)
  have hd : α ∣ β e * conjugate α^l := hh.dvd_iff_dvd_right.mp
    (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  rcases alpha_prime.dvd_or_dvd hd with hd|hd
  · exact beta_separate he hd
  · exact alpha_separate (alpha_prime.dvd_of_dvd_pow hd)

lemma model_inj (he : e=1 ∨ e=3) (h : Associated (model e i j) (model e k l)) : i=k :=
  le_antisymm (model_le he h) (model_le he h.symm)

end Kdv.Proof.Bases
