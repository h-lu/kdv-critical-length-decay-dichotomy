module

public import KdvSolution.Proof.CubicRoots

/-!
# Rational classes of the roots of a nonsplitting frequency cubic
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {σ : ℝ} {r : Fin 3 → ℂ}

/-- A rational difference fixes the square of the remaining root.
Its cubic equation then makes the remaining root rational. -/
theorem split_of_gap {z : ℤ} (hz : z ≠ 0) {a b c : ℂ}
    (hs : a + b + c = 0) (ht : a*b+a*c+b*c = -3*N)
    (hu : a*b*c = -(z:ℂ)) {d : ℚ} (hd : a - b = d) :
    SplitCubic (3*(N:ℚ)) z := by
  let s : ℚ := (3*(N:ℚ)-d^2)/3
  have hs' : a*b = (s : ℂ) := by
    dsimp [s]
    push_cast
    linear_combination (-1/3:ℂ) * ht + ((a+b)/3)*hs - ((a-b+d)/3)*hd
  have hne : (s : ℂ) ≠ 0 := by
    intro h
    rw [hs',h,zero_mul,eq_comm,neg_eq_zero] at hu
    exact hz (by exact_mod_cast hu)
  let c' : ℚ := -(z:ℚ)/s
  let a' : ℚ := (d-c')/2
  let b' : ℚ := (-d-c')/2
  have hc : c = (c':ℂ) := by
    dsimp [c']
    push_cast
    rw [eq_div_iff hne, mul_comm,← hs']
    exact hu
  have ha : a = (a':ℂ) := by
    dsimp [a']; push_cast
    linear_combination (hs+hd-hc)/2
  have hb : b = (b':ℂ) := by
    dsimp [b']; push_cast
    linear_combination (hs-hd-hc)/2
  rw [ha,hb,hc] at hs ht hu
  apply cubic_splits (a := a') (b := b') (c := c')
  · exact_mod_cast hs
  · rw [neg_mul] at ht
    exact_mod_cast ht
  · exact_mod_cast hu

/-- Nonsplitting excludes a rational gap between any two separately indexed roots,
including the zero gap of a repeated root. -/
theorem gap_irrational (h : Critical N) (hs : σ ∈ sums N) (hn : σ ≠ 0)
    (hr : RootList N σ r) (hns : ¬SplitsAt N σ)
    (i j : Fin 3) (hij : i ≠ j) (q : ℚ) : r i - r j ≠ (q:ℂ) := by
  obtain ⟨z,hz⟩ := scale_sum h hs
  have hzc : (ρ N : ℂ)^3 * σ = (z : ℂ) := by exact_mod_cast hz
  have hne : z ≠ 0 := by
    intro he
    rw [he,Int.cast_zero] at hz
    exact mul_ne_zero (pow_ne_zero _ (rho_pos h).ne') hn hz
  obtain ⟨he,hf,hg⟩ := roots_vieta hr
  rw [neg_mul,hzc] at hg
  intro hq
  apply hns
  refine ⟨(z:ℚ),by rw [hz]; norm_cast,?_⟩
  have go (a b c : ℂ) (hs' : a+b+c = 0) (ht' : a*b+a*c+b*c = -3*N)
      (hu' : a*b*c = -(z:ℂ)) (hd : a-b = q) : SplitCubic (3*(N:ℚ)) z :=
    split_of_gap hne hs' ht' hu' hd
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  · exact go _ _ _ he hf hg hq
  · exact go (r 0) (r 2) (r 1) (by linear_combination he)
      (by linear_combination hf) (by linear_combination hg) hq
  · exact go (r 1) (r 0) (r 2) (by linear_combination he)
      (by linear_combination hf) (by linear_combination hg) hq
  · exact go (r 1) (r 2) (r 0) (by linear_combination he)
      (by linear_combination hf) (by linear_combination hg) hq
  · exact go (r 2) (r 0) (r 1) (by linear_combination he)
      (by linear_combination hf) (by linear_combination hg) hq
  · exact go (r 2) (r 1) (r 0) (by linear_combination he)
      (by linear_combination hf) (by linear_combination hg) hq

theorem roots_injective (h : Critical N) (hs : σ ∈ sums N) (hn : σ ≠ 0)
    (hr : RootList N σ r) (hns : ¬SplitsAt N σ) : Function.Injective r := by
  intro i j he
  by_contra hne
  exact gap_irrational h hs hn hr hns i j hne 0 (by simp [he])

/-- The three normalized phases are distinct without any transcendence assumption. -/
theorem root_phase_injective (h : Critical N) (hs : σ ∈ sums N) (hn : σ ≠ 0)
    (hr : RootList N σ r) (hns : ¬SplitsAt N σ) :
    Function.Injective (rootPhase N σ r 1) := by
  intro i j he
  by_contra hij
  simp only [rootPhase,pow_one,div_left_inj₀ (phase_ne _ _)] at he
  have he' : Complex.exp (2 * π * Complex.I * r i / 3 - 2 * π * Complex.I * r j / 3) = 1 := by
    rw [Complex.exp_sub, he, div_self (Complex.exp_ne_zero _)]
  obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp he'
  apply gap_irrational h hs hn hr hns i j hij (3*(z:ℚ))
  push_cast
  apply mul_left_cancel₀ (show 2*(π:ℂ)*Complex.I ≠ 0 from mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  linear_combination 3*hz

end Kdv.Proof
