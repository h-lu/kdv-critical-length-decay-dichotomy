module

public import KdvSolution.Proof.TwoWindows

/-!
# Uniform two-sided coordinate loss on the two-period window
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm

variable {N : ℕ} (q : NormalForm N)

variable {T r m M₀ C A ε lo hi : ℝ} {z : Z N} {w : Stable N}

omit q in
theorem norm_to_loss {s d a b m M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 < m)
    (hM : 0 < M) (h₁ : m * (a+b) ≤ s) (h₂ : s ≤ M * (a+b))
    (hl : s ≤ 32 * d) (hu : d ≤ 3 * s) :
    (m/32)^2 * (a^2+b^2) ≤ d^2 ∧ d^2 ≤ 18*M^2 * (a^2+b^2) := by
  have hh : m/32*(a+b) ≤ d := by linarith
  have hd : 0 ≤ d := le_trans (by positivity) hh
  constructor
  · apply le_trans _ (pow_le_pow_left₀ (by positivity) hh 2)
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  apply le_trans (pow_le_pow_left₀ hd (hu.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))) 2)
  linarith [show 0 ≤ M^2*(a-b)^2 by positivity]

theorem weighted_loss (test : DoubleTest N) (hg : GoodPeriod N T) :
    ∃ r > 0, ∃ k₁ > 0, ∃ k₂ > 0, ∀ z : Z N, ∀ w : Stable N, ‖z‖+‖w‖ ≤ r →
      let d := decrement T (q.actual z w)
      k₁ * (‖z‖ ^ 4 + ‖w‖ ^ 2) ≤ d ∧ d ≤ k₂ * (‖z‖ ^ 4 + ‖w‖ ^ 2) := by
  have ht := good_pos q.crit hg
  have ht' : 0 < 2*T := by positivity
  obtain ⟨lo,hi,he,_⟩ := q.extrema test
  let m := min (Real.sqrt (T*lo)) 1
  let B := max (Real.sqrt (T*hi)) 1
  have hl := he.1
  have hm : 0 < m := by unfold m; positivity
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨r,hr,h⟩ := q.small_trace ht (show 0 < m/100 by positivity)
  obtain ⟨r',hr',h'⟩ := q.small_trace ht' (show 0 < m/100 by positivity)
  refine ⟨min r r',by positivity,(m/32)^2,by positivity,18*B^2,by positivity,
    fun z w hw => ?_⟩
  obtain ⟨ha,hb⟩ := q.signal_est hg he z
  have h1 : m * (‖z‖^2 + ‖w‖) ≤ ‖q.signal T z‖ + ‖w‖ := by
    rw [mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans ha)
      (mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _))
  have h2 : ‖q.signal T z‖ + ‖w‖ ≤ B * (‖z‖^2 + ‖w‖) := by
    rw [mul_add]
    exact add_le_add (hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))
  have hs : m / 100 * (‖z‖^2+‖w‖) ≤ (‖q.signal T z‖ + ‖w‖)/100 := by linarith
  obtain ⟨hu,hv⟩ := le_min_iff.mp hw
  obtain ⟨h₁,h₂⟩ := q.windows hg ht' ((h z w hu).trans hs) ((h' z w hv).trans hs)
  have hh := norm_to_loss (sq_nonneg _) (norm_nonneg _) hm hB h1 h2 h₁ h₂
  rw [q.record_sq,← pow_mul] at hh
  simp only [decrement,actual,flow_zero]
  exact hh

end Kdv.Proof.NormalForm
