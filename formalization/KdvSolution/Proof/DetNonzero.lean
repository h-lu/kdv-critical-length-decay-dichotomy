module

public import KdvSolution.Proof.RootClasses

/-!
# Nonvanishing of the numerator under phase separation
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {σ : ℝ} {r : Fin 3 → ℂ}

theorem root_diff_ne (hi : Function.Injective r) (i : Fin 3) : diffRoot r i ≠ 0 :=
  sub_ne_zero.mpr (hi.ne (fun e => (show (2:Fin 3) ≠ 1 by decide) (add_left_cancel e)))

/-- Select the unique rational root if present, and otherwise the first root.
Only the selected root can contribute to its phase class. -/
theorem select_class (hr : RootList N σ r) (hc : Function.Injective (cl ∘ r)) :
    ∃ i : Fin 3, (∀ j, -cl (r j) = cl (r i) → j = i) ∧
      (-cl (r i) = cl (r i) → cl (r i) = 0) := by
  by_cases h : ∃ i, cl (r i) = 0
  · obtain ⟨i,hi⟩ := h
    refine ⟨i,fun j hj => hc ?_,fun _ => hi⟩
    simpa [Function.comp_apply,hi] using hj
  push Not at h
  exact ⟨0,fun j hj => (opposite_classes hr h j hj).elim,
    fun he => (opposite_classes hr h 0 he).elim⟩

theorem numerator_nonzero (sep : Separated) (h : Critical N) (hs : σ ∈ sums N)
    (hn : σ ≠ 0) (hr : RootList N σ r) (hns : ¬SplitsAt N σ) {k : ℕ} (hk : 0 < k) :
    detB r (rootPhase N σ r k) ≠ 0 := by
  let x := rootPhase N σ r k
  have hc := cl_injective h hs hn hr hns
  obtain ⟨i,hi,he⟩ := select_class hr hc
  obtain ⟨L,hL⟩ := root_project sep h hs hr hk (r i)
  have halg (j) : IsAlgebraic ℚ (r j*diffRoot r j) :=
    (algebraic_roots h hs hr _).mul
      ((algebraic_roots h hs hr _).sub (algebraic_roots h hs hr _))
  have hne : L (x i + (x i)⁻¹) ≠ 0 := by
    rw [map_add,(hL i).1,(hL i).2,ite_eq_left rfl]
    split
    · rename_i hh
      exact root_phase_add_inv h hs hr (he hh) k
    · rw [add_zero]
      exact div_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)) (phase_ne _ _)
  have hzero (j : Fin 3) (hj : j ≠ i) : L (x j + (x j)⁻¹) = 0 := by
    have hh : cl (r j) ≠ cl (r i) := hc.ne hj
    have hh' : -cl (r j) ≠ cl (r i) := fun e => hj (hi j e)
    rw [map_add,(hL j).1,(hL j).2,ite_eq_right hh,ite_eq_right hh',add_zero]
  intro hz
  have ht := congrArg L hz
  rw [map_zero,detB,map_sum,Finset.sum_eq_single i] at ht
  · rw [map_alg_mul L (halg i)] at ht
    exact mul_ne_zero (mul_ne_zero (roots_nz h hn hr i)
      (root_diff_ne (roots_injective h hs hn hr hns) i)) hne ht
  · intro j _ hji
    rw [map_alg_mul L (halg j),hzero j hji,mul_zero]
  · simp

end Kdv.Proof
