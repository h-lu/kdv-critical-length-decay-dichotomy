module

public import KdvSolution.Proof.EisensteinAxis

/-!
# The unit class modulo two and the rational coordinates of a cube
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Eis

open OAI.CubicFirstMoment OAI.CubicFirstMoment.HeckeTheta

lemma coords_cube (a b : ℤ) :
    (ofCoords a b)^3 = ofCoords (a^3-3*a*b^2+b^3) (3*a*b*(a-b)) := by
  rw [pow_succ,pow_two,ofCoords_mul,ofCoords_mul]
  congr 1 <;> ring

lemma coords_inj {a b c d : ℤ} (he : ofCoords a b = ofCoords c d) : a = c ∧ b = d := by
  have h : (a,b) = (c,d) := ofCoords_injective he
  exact Prod.mk.inj h

lemma coord_nonzero {x y t : ℤ} (h : y^2+3*t^2=x^3) (ho : IsCoprime x 2) :
    ((y:ZMod 2)-t) ≠ 0 := by
  have hx : (x:ZMod 2) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
    exact (Nat.prime_two.coprime_iff_not_dvd).mp
      (by simpa using (Int.isCoprime_iff_nat_coprime.mp ho).symm)
  have he := congrArg (Int.castRingHom (ZMod 2)) h
  simp only [map_add,map_pow,map_mul,map_ofNat,Int.coe_castRingHom] at he
  exact (by decide : ∀ a b c : ZMod 2, a ≠ 0 → b^2+3*c^2=a^3 → b-c ≠ 0) x y t hx he

lemma unit_of_desc {x y t : ℤ} (h : y^2+3*t^2=x^3) (ho : IsCoprime x 2)
    {r : Zω} {u : Zωˣ} (hu : r^3*u = desc y t) : (u:Zω) = 1 ∨ (u:Zω) = -1 := by
  obtain ⟨⟨a,b⟩,ha⟩ := ofCoords_surjective r
  obtain ⟨⟨c,d⟩,hc⟩ := ofCoords_surjective (u:Zω)
  change ofCoords a b = r at ha
  change ofCoords c d = u at hc
  have hn : (c,d) ∈ sixUnitCoords := by
    rw [mem_sixUnitCoords,← norm_ofCoords_eq_one_iff,hc]
    exact norm_of_isUnit u.isUnit
  rw [← hc,← ha,coords_cube,ofCoords_mul,desc_coords] at hu
  obtain ⟨he,hf⟩ := coords_inj hu
  have he' := congrArg (Int.castRingHom (ZMod 2)) he
  have hf' := congrArg (Int.castRingHom (ZMod 2)) hf
  simp only [Int.coe_castRingHom] at he' hf'
  push_cast at he' hf'
  have h₀ : (3:ZMod 2)*a*b*((a:ZMod 2)-b) = 0 := by
    exact (by decide : ∀ a b : ZMod 2, 3*a*b*(a-b) = 0) a b
  rw [h₀,zero_mul,sub_zero] at he'
  rw [h₀,zero_mul,zero_mul,add_zero,sub_zero,show (-2:ZMod 2)=0 by decide,zero_mul] at hf'
  have hd : (d:ZMod 2) = 0 := (mul_eq_zero.mp hf').resolve_left (fun h' =>
    coord_nonzero h ho (by rw [← he',h',zero_mul]))
  simp only [sixUnitCoords,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hn
  rw [← hc]
  rcases hn with hh|hh|hh|hh|hh|hh <;> rcases hh with ⟨rfl,rfl⟩ <;> first | solve | norm_num [ofCoords] | norm_num at hd

lemma exact_cube {x y t z a c d : ℤ} (h : y^2+3*t^2=x^3)
    (ho : IsCoprime x 2) (hz : IsCoprime x z)
    (ht : d*t=a*x+c*z^3) (hc : c ∣ 2^2*3^2) :
    ∃ r : Zω, r^3 = desc y t := by
  obtain ⟨r,u,hu⟩ := common_cube h ho hz ht hc
  rcases unit_of_desc h ho hu with he|he
  · exact ⟨r,by simpa [he] using hu⟩
  · exact ⟨-r,by rw [← hu,he]; ring⟩

lemma descent_components {x y t : ℤ} (h : y^2+3*t^2=x^3)
    {r : Zω} (hr : r^3 = desc y t) :
    ∃ u v : ℚ, (x:ℚ) = u^2+3*v^2 ∧ (t:ℚ) = -3*u^2*v+3*v^3 := by
  have hn : (normNat r:ℤ) = x := by
    apply (show Odd 3 by decide).pow_inj.mp
    apply Int.cast_injective (α := Zω)
    push_cast
    rw [normNat_cast_eq_mul_conjugate,mul_pow,← map_pow,hr,desc_norm h]
  obtain ⟨⟨a,b⟩,rfl⟩ := ofCoords_surjective r
  rw [norm_coords] at hn
  rw [coords_cube,desc_coords] at hr
  have he := (coords_inj hr).2
  have hh : 3*(a:ℚ)*b*((a:ℚ)-b) = -2*t := by exact_mod_cast he
  refine ⟨(a:ℚ)-b/2,(b:ℚ)/2,?_,?_⟩
  · rw [← hn]
    push_cast
    ring
  · linear_combination hh/2

end Kdv.Proof.Eis
