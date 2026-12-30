module

public import KdvSolution.Eisenstein.Lattice
public import KdvSolution.Proof.TwoQuotients

/-!
# Extracting cubes using the valuations of conjugate factors
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Eis

open OAI.CubicFirstMoment OAI.CubicFirstMoment.HeckeTheta
abbrev Zω := OAI.CubicFirstMoment.Eisenstein

open Associates

variable {p x z : Zω}

lemma power_conj {n : ℕ} (hp : Associated (conjugate p) p) (h : p^n ∣ z) :
    p^n ∣ conjugate z := by
  have hh := map_dvd conjugate h
  rw [map_pow] at hh
  rw [← mk_le_mk_iff_dvd,mk_pow,mk_eq_mk_iff_associated.mpr hp.symm,← mk_pow,mk_le_mk_iff_dvd]
  exact hh

lemma count_conj (hz : z ≠ 0) (hp : Irreducible (Associates.mk p)) (ha : Associated (conjugate p) p) :
    (Associates.mk p).count (Associates.mk z).factors = (Associates.mk p).count (Associates.mk (conjugate z)).factors := by
  have hx : Associates.mk z ≠ 0 := mk_ne_zero.mpr hz
  have hy : Associates.mk (conjugate z) ≠ 0 := mk_ne_zero.mpr (by simpa using hz)
  have he (n : ℕ) : n ≤ (Associates.mk p).count (Associates.mk z).factors ↔ n ≤ (Associates.mk p).count (Associates.mk (conjugate z)).factors := by
    rw [← prime_pow_dvd_iff_le hx hp,← prime_pow_dvd_iff_le hy hp,← mk_pow,
      mk_le_mk_iff_dvd,mk_le_mk_iff_dvd]
    exact ⟨power_conj ha,fun h => by simpa using power_conj ha h⟩
  exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

lemma associated_cube (hx : x ≠ 0) (h : z * conjugate z = x^3)
    (hd : ∀ p : Zω, Prime p → p ∣ z → p ∣ conjugate z → Associated (conjugate p) p) :
    ∃ r : Zω, Associated (r^3) z := by
  have hz : z ≠ 0 := left_ne_zero_of_mul (by rw [h]; exact pow_ne_zero 3 hx)
  have hy : conjugate z ≠ 0 := right_ne_zero_of_mul (by rw [h]; exact pow_ne_zero 3 hx)
  suffices ht : ∃ r : Associates Zω, Associates.mk z = r^3 by
    obtain ⟨r,hr⟩ := ht
    obtain ⟨v,rfl⟩ := mk_surjective r
    exact ⟨v,mk_eq_mk_iff_associated.mp (by rw [mk_pow,hr])⟩
  apply is_pow_of_dvd_count (mk_ne_zero.mpr hz)
  intro q hq
  obtain ⟨p,rfl⟩ := mk_surjective q
  have he := count_mul (mk_ne_zero.mpr hz) (mk_ne_zero.mpr hy) hq
  rw [mk_mul_mk,h,mk_pow,count_pow (mk_ne_zero.mpr hx) hq] at he
  by_cases hp₁ : (Associates.mk p).count (Associates.mk z).factors = 0
  · rw [hp₁]; exact dvd_zero _
  by_cases hp₂ : (Associates.mk p).count (Associates.mk (conjugate z)).factors = 0
  · rw [hp₂,add_zero] at he
    exact ⟨_,he.symm⟩
  have ha := hd p (irreducible_mk.mp hq).prime (mk_le_mk_iff_dvd.mp (le_of_count_ne_zero hq hp₁))
    (mk_le_mk_iff_dvd.mp (le_of_count_ne_zero hq hp₂))
  rw [← count_conj hz hq ha] at he
  omega

end Kdv.Proof.Eis
