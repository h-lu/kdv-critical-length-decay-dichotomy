module

public import KdvSolution.Proof.ConjugateCube

/-!
# The ramified factor and the common divisors of the two descent factors
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Eis

open OAI.CubicFirstMoment OAI.CubicFirstMoment.HeckeTheta

def axis : Zω := 1+2*omegaE
def desc (y t : ℤ) : Zω := y-axis*t

lemma omega_rel : omegaE^2+omegaE+1 = 0 := by
  apply Subtype.ext
  exact omega_quadratic

lemma axis_sq : axis^2 = -3 := by
  unfold axis
  linear_combination 4*omega_rel

lemma conj_axis : conjugate axis = -axis := by
  simp [axis,map_ofNat]
  linear_combination 2*omega_rel

lemma norm_coords (a b : ℤ) : (normNat (ofCoords a b) : ℤ) = a^2-a*b+b^2 := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_natCast,normNat_cast,OAI.CubicFirstMoment.norm,ofCoords_coe,coordinates_norm]

lemma norm_axis : normNat axis = 3 := by
  apply Nat.cast_injective (R := ℤ)
  rw [show axis = ofCoords 1 2 by simp [axis,ofCoords],norm_coords]
  norm_num

lemma irreducible_of_norm {z : Zω} (h : (normNat z).Prime) : Irreducible z := by
  have aux (w : Zω) (hw : IsUnit (normNat w)) : IsUnit w := by
    apply norm_one_isUnit
    rw [← normNat_cast,Nat.isUnit_iff.mp hw,Nat.cast_one]
  apply irreducible_iff.mpr
  refine ⟨fun hu => h.ne_one (normNat_of_isUnit hu),?_⟩
  intro a b he
  have hv := (Nat.prime_iff.mp h).irreducible
  exact (hv.isUnit_or_isUnit (by rw [he,normNat_mul] : normNat z = normNat a * normNat b)).imp
    (aux a) (aux b)

lemma axis_irred : Irreducible axis := irreducible_of_norm (by rw [norm_axis]; decide)

lemma stable {p : Zω} (hp : Prime p) (hd : p ∣ axis) : Associated (conjugate p) p := by
  have he := hp.irreducible.associated_of_dvd axis_irred hd
  have hh := he.map conjugate
  rw [conj_axis] at hh
  exact hh.trans he.symm.neg_left

lemma desc_coords (y t : ℤ) : desc y t = ofCoords (y-t) (-2*t) := by
  simp [desc,axis,ofCoords]
  ring

lemma desc_conj (y t : ℤ) : conjugate (desc y t) = y+axis*t := by
  simp [desc,conj_axis]

lemma desc_norm {x y t : ℤ} (h : y^2+3*t^2=x^3) :
    desc y t * conjugate (desc y t) = (x:Zω)^3 := by
  rw [desc_conj,desc,mul_comm,← sq_sub_sq,mul_pow,axis_sq]
  have hh : (y:Zω)^2+3*t^2=(x:Zω)^3 := by exact_mod_cast h
  linear_combination hh

lemma of_int_coprime {x z : ℤ} (h : IsCoprime x z) : IsCoprime (x:Zω) (z:Zω) :=
  h.map (Int.castRingHom Zω)

lemma common_cube {x y t z a c d : ℤ} (h : y^2+3*t^2=x^3)
    (ho : IsCoprime x 2) (hz : IsCoprime x z)
    (ht : d*t=a*x+c*z^3) (hc : c ∣ 2^2*3^2) :
    ∃ r : Zω, Associated (r^3) (desc y t) := by
  have hx : x ≠ 0 := by
    intro he
    rw [he,Int.isCoprime_iff_nat_coprime] at ho
    norm_num at ho
  have hn := desc_norm h
  apply associated_cube (by exact_mod_cast hx : (x:Zω) ≠ 0) hn
  intro p hp h₁ h₂
  have px : p ∣ (x:Zω) := hp.dvd_of_dvd_pow (hn ▸ dvd_mul_of_dvd_left h₁ _)
  have pn : ¬ p ∣ (2:Zω) := by
    have h₂' := of_int_coprime ho
    norm_num at h₂'
    exact fun he => hp.not_isUnit (h₂'.isUnit_of_dvd' px he)
  have pz : ¬ p ∣ (z:Zω) := fun he => hp.not_isUnit ((of_int_coprime hz).isUnit_of_dvd' px he)
  have pd : p ∣ (2:Zω)*(axis*t) := by
    have hh := dvd_sub h₂ h₁
    rw [desc_conj,desc] at hh
    convert hh using 1
    ring
  rcases hp.dvd_or_dvd ((hp.dvd_or_dvd pd).resolve_left pn) with pa|pt
  · exact stable hp pa
  have pc : p ∣ (c:Zω) := by
    have he : (d:Zω)*t = a*x+c*z^3 := by exact_mod_cast ht
    have hh := dvd_sub (dvd_mul_of_dvd_right pt (d:Zω)) (dvd_mul_of_dvd_right px (a:Zω))
    rw [he,add_sub_cancel_left] at hh
    exact (hp.dvd_or_dvd hh).resolve_right (fun hd => pz (hp.dvd_of_dvd_pow hd))
  have pc' : (c:Zω) ∣ 2^2*3^2 := by
    obtain ⟨v,hv⟩ := hc
    exact ⟨v,by exact_mod_cast hv⟩
  have h₃ := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd (pc.trans pc')).resolve_left
    (fun he => pn (hp.dvd_of_dvd_pow he)))
  apply stable hp
  apply hp.dvd_of_dvd_pow (n := 2)
  rw [axis_sq]
  exact dvd_neg.mpr h₃

end Kdv.Proof.Eis
