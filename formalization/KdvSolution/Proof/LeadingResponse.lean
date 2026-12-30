module

public import KdvSolution.Proof.DoubledWaves

/-!
# Removing the common exponential magnitude from the response ratio
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Bases

variable {e m n N B q : ℕ} {a : Pair} {r : Fin 3 → ℂ} {σ : ℝ}

lemma same_rate (hr : RootList B σ r) (hi : Function.Injective r) (t : Six) (j : Fin 3)
    (ht : ∀ i, (arg r t).im ≤ (arg r i).im)
    (hj : ∀ i, (arg r (true,j)).im ≤ (arg r (true,i)).im) :
    (arg r t).im = (arg r (true,j)).im := by
  apply le_antisymm (ht (true,j))
  obtain ⟨g,_,hg⟩ := conj_permutation hr hi
  rcases t with ⟨s,i⟩
  cases s
  · apply (hj (g i)).trans
    simp [arg,← hg,neg_div]
  · exact hj i

lemma factor_response {L : Direction} (ha : a ∈ positive B) (hr : RootList B (2*freq B a) r)
    (hk : Function.Injective (key L ∘ arg r)) :
    ∃ f g : ℕ → ℂ, Leading L f ∧ Leading L g ∧ ∀ q, inert q →
      ‖Γ (multiple B q) (2*freq B a)‖ = ‖f q‖/(ρ B * ‖g q‖) := by
  have hc : Critical B := ⟨a,(Finset.mem_filter.mp ha).1⟩
  let α := phase B (2*freq B a)^2
  have hα : α ≠ 0 := pow_ne_zero _ (phase_ne _ _)
  have hs := double_mem (pos_signed ha)
  have hi := roots_injective hc hs (double_ne ha) hr (nonsplit_double ha)
  have alg := arg_alg hc hs hr
  have ht (i) : topCoef r α i ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (roots_nz hc (double_ne ha) hr _) (root_diff_ne hi _)) ?_
    split
    · exact hα
    · exact inv_ne_zero hα
  have hb (i) : botCoef r α i ≠ 0 := mul_ne_zero (root_diff_ne hi _) hα
  have hkb : Function.Injective (key L ∘ fun i => arg r (true,i)) := by
    intro i j he
    exact congrArg Prod.snd (hk (a₁ := (true,i)) (a₂ := (true,j)) he)
  obtain ⟨t,hmin,f,hf,hf'⟩ := leading_waves _ _ ht alg hk
  obtain ⟨j,hmin',g,hg,hg'⟩ := leading_waves _ _ hb (fun i => alg (true,i)) hkb
  have hrate := same_rate hr hi t j hmin hmin'
  refine ⟨f,g,hf,hg,fun q hq => ?_⟩
  have hnorm : ‖χ (arg r t) q‖ = ‖χ (arg r (true,j)) q‖ := by rw [chi_norm,chi_norm,hrate]
  rw [gamma_dilate ha hr hq,top_expansion,bot_expansion,hf',hg']
  rw [norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,norm_mul,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (rho_pos hc).le,hnorm,mul_left_comm (ρ B),
    mul_div_mul_left _ _ (norm_ne_zero_iff.mpr (chi_ne _ _))]

end Kdv.Proof.Bases
