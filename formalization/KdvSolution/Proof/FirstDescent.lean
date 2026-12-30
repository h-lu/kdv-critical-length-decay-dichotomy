module

public import KdvSolution.Proof.DescentParity

/-!
# Triviality of the Eisenstein descent class on the first quotient
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Eis

lemma primitive_cube {X Y Z a b : ℤ}
    (hab : (a=3 ∧ b= -3) ∨ (a=9 ∧ b= -36)) (hc : IsCoprime X Z)
    (h : Y^2+3*((a*X+b*Z^2)*Z)^2=X^3) :
    ∃ u v : ℚ, (X:ℚ) = u^2+3*v^2 ∧ ((a*X+b*Z^2)*Z:ℤ) = -3*u^2*v+3*v^3 := by
  by_cases hx : 2 ∣ X
  · rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (coprime_two.mp (odd2 hc (y := Y) (by linear_combination h)) hx).elim
    · obtain ⟨x,y,t,he,ht,ho,hz,hy⟩ := odd3 hc hx (y := Y) (by linear_combination h)
      obtain ⟨r,hr⟩ := exact_cube hy ho hz (a := 36*Z) (c := -36) (d := 8)
        (by rw [← ht,he]; ring) (by decide)
      obtain ⟨u,v,hu,hv⟩ := descent_components hy hr
      refine ⟨2*u,2*v,?_,?_⟩
      · rw [he]; push_cast; rw [hu]; ring
      · rw [show (9*X+ -36*Z^2)*Z=8*t by linear_combination ht]
        push_cast
        rw [hv]
        ring
  · have hb : b ∣ 2^2*3^2 := by rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    obtain ⟨r,hr⟩ := exact_cube h (coprime_two.mpr hx) hc (a := a*Z) (d := 1) (by ring) hb
    exact descent_components h hr

lemma first_descent {x y : ℚ} {a c : ℤ} (hab : (a=3 ∧ c= -3) ∨ (a=9 ∧ c= -36))
    (h : y^2=x^3-3*((a:ℚ)*x+c)^2) :
    ∃ u v : ℚ, x=u^2+3*v^2 ∧ a*x+c = -3*u^2*v+3*v^3 := by
  obtain ⟨X,Y,Z,hz,hc,hx,_,hy⟩ := integral_model (a := a) (b := c) (d := -3) (x := x) (y := y)
    (by push_cast; linear_combination h)
  obtain ⟨u,v,hu,hv⟩ := primitive_cube (Y := Y) hab hc (by linear_combination hy)
  have hz' : (Z:ℚ) ≠ 0 := by exact_mod_cast hz
  push_cast at hv
  refine ⟨u/Z,v/Z,?_,?_⟩
  · rw [hx,hu]
    field_simp
  · rw [hx]
    field_simp
    linear_combination hv

end Kdv.Proof.Eis
