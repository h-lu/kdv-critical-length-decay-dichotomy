module

public import KdvSolution.Proof.WeightedLoss
public import KdvSolution.Proof.LocalChart

/-!
# The full-state decrement and the pure stable case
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
theorem fourth_sum (a b : ℝ) (hb : b ≤ 1) (h0 : 0 ≤ b) :
    (a+b)^4 ≤ 8 * (a^4+b^2) := by
  have h1 : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h3 := pow_le_pow_left₀ h0 hb 2
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg b)
  linarith [sq_nonneg (a^2-b^2)]

theorem loss (test : DoubleTest N) (hg : GoodPeriod N T) :
    LossBounds q.m (flow q.length) T := by
  obtain ⟨r,hr,k₁,h₁,k₂,h₂,hh⟩ := q.weighted_loss test hg
  obtain ⟨C,hC,hb⟩ := q.reassemble_size
  obtain ⟨e,a,ha,h⟩ := q.chart_below (lt_min hr zero_lt_one)
  refine ⟨e,h.pos,a,h.radius_pos,h.chart,k₁/(8*C^4),by positivity,k₁,h₁,k₂,h₂,fun u hu => ?_⟩
  obtain ⟨z,w,hz,hd,hi⟩ := h.chart u hu
  have hw := hz.trans_le (ha.trans (min_le_right _ _))
  have hf : ‖u‖^4 ≤ 8*C^4 * (‖z‖^4 + ‖w‖^2) := by
    have h₀ : ‖u‖ ≤ C*(‖z‖+‖w‖) := by
      change u = q.reassemble z w at hd
      rw [hd]
      exact hb z (by linarith [norm_nonneg w]) w
    refine (pow_le_pow_left₀ (norm_nonneg _) h₀ 4).trans ?_
    rw [mul_pow,mul_assoc]
    have h₃ := fourth_sum ‖z‖ ‖w‖ (by linarith [norm_nonneg z]) (norm_nonneg _)
    linarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ C^4 by positivity)]
  have he := hh z w (hz.le.trans (ha.trans (min_le_left _ _)))
  change u = q.reassemble z w at hd
  unfold actual at he
  rw [← hd] at he
  refine ⟨le_trans ?_ he.1,?_⟩
  · apply (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ k₁/(8*C^4))).trans
    apply le_of_eq
    field_simp
  intro y v hy hv
  obtain ⟨rfl,rfl⟩ := hi y v hy hv
  refine ⟨he.1,he.2,fun hz' => ?_⟩
  subst y
  rw [reassemble,q.W_zero,zero_add] at hd
  rw [hd] at he ⊢
  simp only [norm_zero,zero_pow (by decide : (4:ℕ) ≠ 0),zero_add] at he
  exact he

end Kdv.Proof.NormalForm
