module

public import KdvSolution.Proof.PrimeSelection
public import KdvSolution.Proof.PhaseClass

/-!
# A common additive ordering for finitely many phase classes
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Bases

abbrev Direction := Module.Dual ℚ (ℂ ⧸ Submodule.span ℚ ({1} : Set ℂ))

def key (L : Direction) (z : ℂ) : ℝ ×ₗ ℚ := toLex (z.im,L (cl z))

variable {L : Direction} {z z' c : ℂ} {w u : ℕ → ℂ}

lemma key_add (L : Direction) (z w : ℂ) : key L (z+w) = key L z + key L w := by
  unfold key
  rw [← toLex_add]
  simp

lemma key_sub (L : Direction) (z w : ℂ) : key L (z-w) = key L z - key L w := by
  unfold key
  rw [← toLex_sub]
  simp

lemma key_le (h : key L z ≤ key L z') : z.im ≤ z'.im := by
  rcases Prod.Lex.le_iff.mp h with h|h
  · exact le_of_lt h
  · exact le_of_eq h.1

lemma choose_key {ι τ : Type} [Finite ι] [Finite τ] (b : ι → τ → ℂ)
    (hb : ∀ i, Function.Injective (cl ∘ b i)) :
    ∃ L : Direction, ∀ i, Function.Injective (key L ∘ b i) := by
  let J := {p : τ × τ // p.1 ≠ p.2}
  let v (p : ι × J) := cl (b p.1 p.2.val.1)-cl (b p.1 p.2.val.2)
  have hv (p : ι × J) : v p ≠ 0 := sub_ne_zero.mpr ((hb p.1).ne p.2.property)
  obtain ⟨L,hL⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) v hv
  refine ⟨L,fun i j k he => ?_⟩
  by_contra hj
  apply hL (i,⟨(j,k),hj⟩)
  unfold v
  rw [map_sub,sub_eq_zero]
  exact congrArg (fun x => (ofLex x).2) he

lemma key_cases (h : 0 < key L z) :
    0 < z.im ∨ z.im = 0 ∧ cl z ≠ 0 := by
  rcases Prod.Lex.lt_iff.mp h with h|⟨he,ht⟩
  · exact .inl h
  · change (0:ℚ) < L (cl z) at ht
    exact .inr ⟨he.symm,fun hh => ht.ne (by rw [hh,map_zero])⟩

lemma chi_decay (hz : 0 < z.im) : Tendsto (χ z) atTop (𝓝 0) := by
  have he : -2*π*z.im < 0 := by
    rw [neg_mul,neg_mul]
    exact neg_neg_of_pos (by positivity)
  refine squeeze_zero_norm (fun n => (chi_norm z n).le) ?_
  exact Real.tendsto_exp_atBot.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg he)

lemma avg_key (h : 0 < key L z) (ha : IsAlgebraic ℚ z) : Tendsto (avg (χ z)) atTop (𝓝 0) := by
  rcases key_cases h with h|⟨hi,hc⟩
  · exact avg_zero (chi_decay h)
  have hr : (z.re:ℂ) = z := by apply Complex.ext <;> simp [hi]
  have hir : Irrational z.re := by
    rintro ⟨q,hq⟩
    apply hc
    exact cl_zero.mpr ⟨q,by rw [← hr,← hq]; norm_cast⟩
  have hal : IsAlgebraic ℚ z.re :=
    (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mp
      (show IsAlgebraic ℚ (z.re:ℂ) by rwa [hr])
  rw [← hr]
  exact avg_small hir hal

end Kdv.Proof.Bases
