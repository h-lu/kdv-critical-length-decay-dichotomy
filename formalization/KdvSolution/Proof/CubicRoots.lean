module

public import KdvSolution.Proof.Indices

/-!
# Vieta formulas and rational factorization for the frequency polynomial
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


open Polynomial
open Polynomial renaming X → Xₚ

section Ring
variable {R : Type} [CommRing R] [IsDomain R]

/-- Depressed monic cubic. -/
def poly (A B : R) := Xₚ^3 - C A * Xₚ + C B

theorem poly_degree (A B : R) : (poly A B).Monic ∧ (poly A B).natDegree = 3 := by
  have hd : (poly A B).natDegree ≤ 3 := by
    refine (natDegree_add_le _ _).trans <| max_le ((natDegree_sub_le _ _).trans <|
      max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))) (by simp)
  have hc : (poly A B).coeff 3 = 1 := by simp [poly, coeff_X_pow]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one 3 hd hc,
    natDegree_eq_of_le_of_coeff_ne_zero hd (by rw [hc]; exact one_ne_zero)⟩

theorem factor_triple {A B : R} (h : (poly A B).Splits) :
    ∃ r : Fin 3 → R, poly A B = ∏ i, (Xₚ - C (r i)) := by
  obtain ⟨x,y,z,he⟩ := Multiset.card_eq_three.mp
    (h.natDegree_eq_card_roots.symm.trans (poly_degree A B).2)
  have he' := h.eq_prod_roots_of_monic (poly_degree A B).1
  rw [he] at he'
  exact ⟨![x,y,z], by simpa [Fin.prod_univ_three,mul_assoc] using he'⟩

omit [IsDomain R] in
theorem factor_eval {A B : R} {r : Fin 3 → R}
    (h : poly A B = ∏ i, (Xₚ - C (r i))) (x : R) :
    x^3 - A*x + B = (x-r 0)*(x-r 1)*(x-r 2) := by
  simpa [poly, Fin.prod_univ_three] using congrArg (Polynomial.eval x) h

theorem vieta [CharZero R] {A B : R} {r : Fin 3 → R}
    (h : poly A B = ∏ i, (Xₚ - C (r i))) :
    r 0 + r 1 + r 2 = 0 ∧ r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = -A ∧ r 0 * r 1 * r 2 = -B := by
  have h₀ := factor_eval h 0
  have h₁ := factor_eval h 1
  have h₂ := factor_eval h (-1)
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ (show (2 : R) ≠ 0 by norm_num)
    linear_combination h₁ + h₂ - 2*h₀
  · apply mul_left_cancel₀ (show (2 : R) ≠ 0 by norm_num)
    linear_combination h₂ - h₁
  · linear_combination h₀

theorem factor_of_vieta [Infinite R] {A B a b c : R} (h1 : a+b+c=0)
    (h2 : a*b+a*c+b*c = -A) (h3 : a*b*c = -B) :
    poly A B = (Xₚ - C a) * (Xₚ - C b) * (Xₚ - C c) := by
  apply Polynomial.funext
  intro x
  simp [poly]
  linear_combination x^2*h1 - x*h2 + h3

theorem cubic_splits [Infinite R] {A B a b c : R} (h1 : a+b+c=0)
    (h2 : a*b+a*c+b*c = -A) (h3 : a*b*c = -B) : (poly A B).Splits := by
  rw [factor_of_vieta h1 h2 h3]
  exact ((Splits.X_sub_C _).mul (.X_sub_C _)).mul (.X_sub_C _)

omit [IsDomain R] in
theorem root_eq {A B : R} {r : Fin 3 → R}
    (h : poly A B = ∏ i, (Xₚ - C (r i))) (i : Fin 3) :
    r i^3 - A * r i + B = 0 := by
  rw [factor_eval h]
  fin_cases i <;> simp

end Ring

variable {N : ℕ} {σ : ℝ} {r : Fin 3 → ℂ}

theorem roots_exist (N : ℕ) (σ : ℝ) : ∃ r, RootList N σ r :=
  factor_triple (IsAlgClosed.splits _)

theorem roots_vieta (hr : RootList N σ r) :
    r 0 + r 1 + r 2 = 0 ∧ r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = -3*N ∧
      r 0 * r 1 * r 2 = -(ρ N : ℂ)^3 * σ := by
  simpa only [neg_mul] using vieta (R := ℂ) (A := 3*N) (B := (ρ N : ℂ)^3 * σ) hr

theorem roots_eq (hr : RootList N σ r) (i : Fin 3) :
    r i^3 - 3*(N:ℂ)*r i + (ρ N : ℂ)^3 * σ = 0 :=
  root_eq (r := r) hr i

theorem roots_nz (h : Critical N) (hn : σ ≠ 0) (hr : RootList N σ r) (i : Fin 3) :
    r i ≠ 0 := by
  intro hi
  have hρ := (rho_pos h).ne'
  simpa [hi,hρ,hn] using roots_eq hr i

theorem integer_root {b : ℤ} {q : ℚ}
    (h : q^3 - 3*(N:ℚ)*q + b = 0) : ∃ x : ℤ, (x : ℚ) = q := by
  apply (IsIntegrallyClosed.isIntegral_iff (R := ℤ)).mp
  refine ⟨_,(poly_degree (3*(N : ℤ)) b).1,?_⟩
  change Polynomial.aeval q (poly (3*(N:ℤ)) b) = 0
  simp only [poly,map_add,map_sub,map_pow,map_mul,aeval_X,aeval_C]
  simpa using h

theorem residue {x b : ℤ} (h : x^3 - 3*(N:ℤ)*x + b = 0) : (3 : ℤ) ∣ x+b := by
  have he := congrArg (fun z : ℤ => (z : ZMod 3)) h
  have h3 : (3 : ZMod 3) = 0 := by decide
  have hc : ∀ t : ZMod 3, t^3 = t := by decide
  have e : ((0:ℤ) : ZMod 3) = ((x + b : ℤ) : ZMod 3) := by
    simpa [h3,hc,eq_comm] using he
  simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).mp e

theorem split_integer {b : ℤ} (hs : SplitCubic (3 * (N : ℚ)) b) :
    ∃ x y z : ℤ, x+y+z = 0 ∧ x*y+x*z+y*z = -3*N ∧ x*y*z = -b ∧
      3 ∣ x + b ∧ 3 ∣ y + b ∧ 3 ∣ z + b := by
  obtain ⟨r, hr⟩ := factor_triple (A := 3*(N:ℚ)) (B := (b:ℚ)) hs
  have f (i : Fin 3) : ∃ x : ℤ, (x : ℚ) = r i ∧ 3 ∣ x+b := by
    have hi := root_eq hr i
    obtain ⟨x,hx⟩ := integer_root hi
    rw [← hx] at hi
    exact ⟨x,hx,residue (N := N) (by exact_mod_cast hi)⟩
  obtain ⟨x,hx,rx⟩ := f 0
  obtain ⟨y,hy,ry⟩ := f 1
  obtain ⟨z,hz,rz⟩ := f 2
  have h := vieta hr
  rw [← hx,← hy,← hz,← neg_mul] at h
  exact ⟨x,y,z,by exact_mod_cast h.1,by exact_mod_cast h.2.1,by exact_mod_cast h.2.2,rx,ry,rz⟩

end Kdv.Proof
