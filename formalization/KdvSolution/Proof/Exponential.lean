module

public import KdvSpec

/-!
# From a discrete contraction to continuous-time exponential decay
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {E : Type} [NormedAddCommGroup E] {T r : ℝ}

theorem decay_step (hr : r ∈ Ioo (0 : ℝ) 1) {t : ℝ} :
    r ^ ⌊t/T⌋₊ ≤ r⁻¹ * Real.exp (-(-Real.log r / T) * t) := by
  have hp := hr.1
  have hn := Real.log_neg hr.1 hr.2
  conv_lhs => lhs; rw [← Real.exp_log hp]
  rw [← Real.exp_nat_mul,← Real.exp_log hp,← Real.exp_neg,← Real.exp_add,Real.exp_le_exp]
  rw [Real.log_exp]
  calc
    _ ≤ (t/T - 1) * Real.log r :=
      mul_le_mul_of_nonpos_right (by linarith [Nat.lt_floor_add_one (t/T)]) hn.le
    _ = _ := by ring

theorem exp_decay (F : E → ℝ → E) (W : Set E)
    (hz : ∀ x, F x 0 = x) (hc : ∀ x, ∀ t ≥ 0, ‖F x t‖ ≤ ‖x‖)
    (ha : ∀ x, ∀ s ≥ 0, ∀ t ≥ 0, F x (s+t) = F (F x s) t)
    (hi : ∀ x ∈ W, ∀ t ≥ 0, F x t ∈ W)
    (hT : 0 < T) (hr : r ∈ Ioo (0 : ℝ) 1) (hs : ∀ x ∈ W, ‖F x T‖ ≤ r * ‖x‖) :
    ∃ C > 0, ∃ ω > 0, ∀ t ≥ 0, ∀ x ∈ W, ‖F x t‖ ≤ C * Real.exp (-ω * t) * ‖x‖ := by
  refine ⟨r⁻¹,inv_pos.mpr hr.1,-Real.log r / T,
    div_pos (neg_pos.mpr (Real.log_neg hr.1 hr.2)) hT,?_⟩
  intro t ht x hx
  have hn (n : ℕ) : ‖F x (n * T)‖ ≤ r ^ n * ‖x‖ := by
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,ha x _ (by positivity) _ hT.le,
        pow_succ',mul_assoc]
      exact (hs _ (hi x hx _ (by positivity))).trans (mul_le_mul_of_nonneg_left ih hr.1.le)
  let n := ⌊t/T⌋₊
  have he : n * T ≤ t := (le_div_iff₀ hT).mp (Nat.floor_le (by positivity))
  calc
    _ = ‖F (F x (n*T)) (t-n*T)‖ := by
      rw [← ha x _ (by positivity) _ (sub_nonneg.mpr he),add_sub_cancel]
    _ ≤ _ := (hc _ _ (sub_nonneg.mpr he)).trans ((hn n).trans
      (mul_le_mul_of_nonneg_right (decay_step hr) (norm_nonneg x)))

theorem exp_tends {C ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun t => C * Real.exp (-ω*t)) atTop (𝓝 0) := by
  have he : Tendsto (fun t : ℝ => -ω*t) atTop atBot := by
    simp only [neg_mul]
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hω)
  simpa only [Function.comp_def,mul_zero] using
    (Real.tendsto_exp_atBot.comp he).const_mul C

end Kdv.Proof
