module

public import KdvSolution.Proof.ScaledResponses
public import KdvSolution.Proof.SevenObstruction
public import KdvSolution.Proof.DetNonzero
public import KdvSolution.Proof.JointSelection

/-!
# The six numerator exponents and three denominator exponents
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Bases

variable {e m n N B q : ℕ} {a : Pair} {r : Fin 3 → ℂ} {σ : ℝ}

abbrev Six := Bool × Fin 3

def arg (r : Fin 3 → ℂ) (i : Six) : ℂ := if i.1 then -(r i.2/3) else r i.2/3

def topCoef (r : Fin 3 → ℂ) (α : ℂ) (i : Six) : ℂ :=
  r i.2 * diffRoot r i.2 * (if i.1 then α else α⁻¹)

def botCoef (r : Fin 3 → ℂ) (α : ℂ) (i : Fin 3) : ℂ := diffRoot r i * α

lemma top_expansion (r : Fin 3 → ℂ) (α : ℂ) (q : ℕ) :
    detB r (endpoint r α q) = waves (arg r) (topCoef r α) q := by
  rw [waves,Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [topCoef,arg,endpoint,↓reduceIte,Bool.false_eq_true,chi_neg,div_eq_mul_inv,
    mul_inv_rev,inv_inv]
  ring

lemma bot_expansion (r : Fin 3 → ℂ) (α : ℂ) (q : ℕ) :
    detD r (fun i => (endpoint r α q i)⁻¹) =
      waves (fun i => arg r (true,i)) (botCoef r α) q := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [botCoef,arg,endpoint,↓reduceIte,chi_neg,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

lemma arg_third (z : ℂ) : z/3 = (1/3:ℚ) • z := by
  rw [Rat.smul_def]
  push_cast
  ring

lemma arg_alg (h : Critical B) (hs : σ ∈ sums B) (hr : RootList B σ r) (i : Six) :
    IsAlgebraic ℚ (arg r i) := by
  have ha := (algebraic_roots h hs hr i.2).smul (1/3:ℚ)
  rw [arg,arg_third]
  split
  · exact ha.neg
  · exact ha

lemma no_opposite (hr : RootList B σ r) (hc : ∀ i, cl (r i) ≠ 0) (i j : Fin 3) :
    -cl (r i) ≠ cl (r j) := by
  have he : cl (r 0)+cl (r 1)+cl (r 2) = 0 := by
    rw [← map_add,← map_add,(roots_vieta hr).1,map_zero]
  by_cases hij : i=j
  · subst j
    intro h
    have h2 : (2:ℚ) • cl (r i) = 0 := by
      rw [two_smul]
      exact neg_eq_iff_add_eq_zero.mp h
    apply hc i
    simpa only [inv_smul_smul₀ (show (2:ℚ) ≠ 0 by norm_num),smul_zero] using
      congrArg (fun z => (2:ℚ)⁻¹ • z) h2
  intro hh
  have ht := neg_eq_iff_add_eq_zero.mp hh
  have hs : ∃ k, cl (r i) + cl (r j) + cl (r k) = 0 := by
    rw [← he]
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    · exact ⟨2,rfl⟩
    · exact ⟨1,add_right_comm _ _ _⟩
    · exact ⟨2,congrArg (· + cl (r 2)) (add_comm _ _)⟩
    · exact ⟨0,(add_comm _ _).trans (add_assoc _ _ _).symm⟩
    · exact ⟨1,(add_assoc _ _ _).trans (add_comm _ _)⟩
    · exact ⟨0,by rw [add_comm,add_assoc]; exact congrArg (cl (r 0)+·) (add_comm _ _)⟩
  obtain ⟨k,hk⟩ := hs
  exact hc k (by simpa only [ht,zero_add] using hk)

lemma arg_inj (hr : RootList B σ r) (hc : ∀ i, cl (r i) ≠ 0)
    (hi : Function.Injective (cl ∘ r)) : Function.Injective (cl ∘ arg r) := by
  have hsep (x y : ℂ) (he : cl (x/3) = cl (y/3)) : cl x = cl y := by
    rw [arg_third,arg_third,map_smul,map_smul] at he
    simpa only [inv_smul_smul₀ (show (1/3:ℚ) ≠ 0 by norm_num)] using
      congrArg (fun z => (1/3:ℚ)⁻¹ • z) he
  rintro ⟨s,i⟩ ⟨t,j⟩ h
  cases s <;> cases t <;> simp only [Function.comp_apply,arg,↓reduceIte,Bool.false_eq_true,
    Prod.mk.injEq,← neg_div] at h ⊢
  · exact ⟨trivial,hi (hsep _ _ h)⟩
  · have hh := hsep _ _ h.symm
    rw [map_neg] at hh
    exact (no_opposite hr hc j i hh).elim
  · have hh := hsep _ _ h
    rw [map_neg] at hh
    exact (no_opposite hr hc i j hh).elim
  · have hh := hsep _ _ h
    rw [map_neg,map_neg,neg_inj] at hh
    exact ⟨trivial,hi hh⟩

end Kdv.Proof.Bases
