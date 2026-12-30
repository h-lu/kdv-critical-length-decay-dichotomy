module

public import KdvSolution.Proof.Determinants

/-!
# Cramer numerators at the right endpoint and the left derivative
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {r x : Fin 3 → ℂ}

/-- Numerator of the coefficient of the j-th mode in (4.2). -/
def topCoeff (r x : Fin 3 → ℂ) (j : Fin 3) : ℂ :=
  -diffRoot r j * (x j)⁻¹ + r (j+2)*x (j+2) - r (j+1)*x (j+1)

theorem top_zero (r x : Fin 3 → ℂ) : ∑ j, topCoeff r x j = -detD r (fun i => (x i)⁻¹) := by
  rw [Fin.sum_univ_three,detD_three]
  simp only [topCoeff,diffRoot,show (0:Fin 3)+1=1 by decide,show (0:Fin 3)+2=2 by decide,
    show (1:Fin 3)+1=2 by decide,show (1:Fin 3)+2=0 by decide,show (2:Fin 3)+1=0 by decide,
    show (2:Fin 3)+2=1 by decide]
  ring

theorem top_deriv (r x : Fin 3 → ℂ) : ∑ j, topCoeff r x j * r j = -detB r x := by
  rw [Fin.sum_univ_three,detB_three]
  simp only [topCoeff,diffRoot,show (0:Fin 3)+1=1 by decide,show (0:Fin 3)+2=2 by decide,
    show (1:Fin 3)+1=2 by decide,show (1:Fin 3)+2=0 by decide,show (2:Fin 3)+1=0 by decide,
    show (2:Fin 3)+2=1 by decide]
  ring

theorem top_right (r : Fin 3 → ℂ) (hx : ∏ j, x j = 1) :
    (∑ j, topCoeff r x j * x j = -detD r (fun i => (x i)⁻¹)) ∧
      ∑ j, topCoeff r x j * r j * x j = 0 := by
  rw [Fin.prod_univ_three] at hx
  have h0 : (x 0)⁻¹ = x 1*x 2 := inv_eq_of_mul_eq_one_right (by rw [← mul_assoc]; exact hx)
  have h1 : (x 1)⁻¹ = x 0*x 2 := inv_eq_of_mul_eq_one_right
    (by rw [← mul_assoc,mul_comm (x 1)]; exact hx)
  have h2 : (x 2)⁻¹ = x 0*x 1 := inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact hx)
  simp only [Fin.sum_univ_three,detD_three,topCoeff,diffRoot,show (0:Fin 3)+1=1 by decide,
    show (0:Fin 3)+2=2 by decide,show (1:Fin 3)+1=2 by decide,show (1:Fin 3)+2=0 by decide,
    show (2:Fin 3)+1=0 by decide,show (2:Fin 3)+2=1 by decide,h0,h1,h2]
  constructor <;> ring

theorem coefficient_law (hx : ∏ j, x j = 1) (hd : detD r (fun j => (x j)⁻¹) ≠ 0) :
    ∃ c : Fin 3 → ℂ, (∑ j, c j = -1) ∧ (∑ j, c j * x j = -1) ∧
      (∑ j, c j * r j * x j = 0) ∧
        ∑ j, c j * r j = -detB r x / detD r (fun j => (x j)⁻¹) := by
  obtain ⟨he,hf⟩ := top_right r hx
  refine ⟨fun j => topCoeff r x j / detD r (fun i => (x i)⁻¹),?_,?_,?_,?_⟩
  · rw [← Finset.sum_div,top_zero,neg_div,div_self hd]
  · simp only [div_mul_eq_mul_div,← Finset.sum_div,he,neg_div,div_self hd]
  · simp only [div_mul_eq_mul_div,← Finset.sum_div,hf,zero_div]
  · simp only [div_mul_eq_mul_div,← Finset.sum_div,top_deriv]

/-- The homogeneous endpoint equations force the terminal second derivative to vanish. -/
theorem homogeneous_det {α z b c : ℂ}
    (he : ∀ i, z = α * x i * (b+r i*c)) (hx : ∀ i, x i ≠ 0)
    (hd : detD r (fun i => (x i)⁻¹) ≠ 0) : z = 0 := by
  have h i : z * (x i)⁻¹ = α * (b+r i*c) := by
    rw [he i]
    field_simp [hx i]
  apply mul_right_cancel₀ hd
  rw [zero_mul,detD_three]
  calc
    _ = (r 2-r 1)*(z*(x 0)⁻¹) + (r 0-r 2)*(z*(x 1)⁻¹) +
        (r 1-r 0)*(z*(x 2)⁻¹) := by ring
    _ = 0 := by rw [h,h,h]; ring

end Kdv.Proof
