module

public import KdvSolution.Proof.RationalClasses

/-!
# Generators on the split quotient, modulo rational cubes
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

def Generate (r t : ℚ) :=
  ∀ i j : ℕ, i < 3 → j < 3 → ∃ k l : ℕ, ∃ a : ℚ, 2^i*3^j*r^k*t^l = a^3

lemma classes2 : Generate (-3/8) (-6) := by
  intro i j hi hj
  interval_cases i <;> interval_cases j
  · exact ⟨0,0,1,by norm_num⟩
  · exact ⟨2,0,3/4,by norm_num⟩
  · exact ⟨1,0,-3/2,by norm_num⟩
  · exact ⟨1,2,-3,by norm_num⟩
  · exact ⟨0,2,6,by norm_num⟩
  · exact ⟨2,2,9/2,by norm_num⟩
  · exact ⟨2,1,-3/2,by norm_num⟩
  · exact ⟨1,1,3,by norm_num⟩
  · exact ⟨0,1,-6,by norm_num⟩

lemma classes3 : Generate (-16) (-192) := by
  intro i j hi hj
  interval_cases i <;> interval_cases j
  · exact ⟨0,0,1,by norm_num⟩
  · exact ⟨0,2,48,by norm_num⟩
  · exact ⟨0,1,-12,by norm_num⟩
  · exact ⟨2,0,8,by norm_num⟩
  · exact ⟨2,2,384,by norm_num⟩
  · exact ⟨2,1,-96,by norm_num⟩
  · exact ⟨1,0,-4,by norm_num⟩
  · exact ⟨1,2,-192,by norm_num⟩
  · exact ⟨1,1,48,by norm_num⟩

lemma class_factor {x y : ℚ} {a b : ℤ} (hb : b ∣ 2^5*3)
    (hx : x ≠ 0) (he : y^2=x^3+((a:ℚ)*x+b)^2) {r t : ℚ} (hgen : Generate r t) :
    ∃ k l : ℕ, ∃ w : ℚ, (y-(a*x+b))*r^k*t^l=w^3 := by
  obtain ⟨X,Y,Z,hz,hc,hX,hY,h⟩ := Eis.integral_model (x := x) (y := y) (d := 1) (a := a)
    (b := b) (by simpa using he)
  have h₀ : X ≠ 0 := fun h₀ => hx (by rw [hX,h₀]; simp)
  let T := (a*X+b*Z^2)*Z
  have hm : (Y-T)*(Y+T)=X^3 := by unfold T; linear_combination h
  have hn : (Y-T).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (left_ne_zero_of_mul
    (by rw [hm]; exact pow_ne_zero 3 h₀))
  obtain ⟨i,j,q,hi,hj,hq⟩ := nat_class hn (by
    intro p hp h₂ h₃
    simpa using int_order hm h₀ (no_common hc hb hm hp h₂ h₃))
  obtain ⟨k,l,w,hw⟩ := hgen i j hi hj
  have hv : ∃ v : ℚ, (↑(Y-T):ℚ) = 2^i*3^j*v^3 := by
    rcases Int.natAbs_eq (Y-T) with h|h
    · exact ⟨q,by rw [h,hq]; push_cast; rfl⟩
    · exact ⟨-q,by rw [h,hq]; push_cast; ring⟩
  obtain ⟨v,hv⟩ := hv
  have hz' : (Z:ℚ) ≠ 0 := by exact_mod_cast hz
  have hh : y-((a:ℚ)*x+b)=(↑(Y-T):ℚ)/Z^3 := by
    rw [hX,hY]
    unfold T
    push_cast
    field_simp
  refine ⟨k,l,w*v/Z,?_⟩
  rw [hh,hv,div_pow,mul_pow,← hw]
  ring

end Kdv.Proof.Kummer
