module

public import KdvSolution.Proof.ContinuousScale

/-!
# The square-root scaling and separation from exponential trajectories
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {T ε r a b k C : ℝ} {γ : Stable N → Z N} {u v : State N}

variable {t s : ℝ}

theorem scale_sqrt_upper (ht : 0 ≤ t) (r : ℝ) : Real.sqrt t * scale t r ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,Real.sq_sqrt ht,scale_sq ht,mul_div_assoc',one_pow,div_le_iff₀ (by positivity)]
  linarith

theorem scale_sqrt_lower (ht : 0 ≤ t) (hr : 0 ≤ r) (h : 1 ≤ t*r^2) :
    1/2 ≤ Real.sqrt t * scale t r := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (scale_nonneg ht hr))
  rw [mul_pow,Real.sq_sqrt ht,scale_sq ht,mul_div_assoc',le_div_iff₀ (by positivity)]
  linarith

theorem eventually_scale (hr : 0 < r) :
    ∀ᶠ t : ℝ in atTop, 1/2 ≤ Real.sqrt t * scale t r := by
  filter_upwards [eventually_ge_atTop (1/r^2)] with t ht
  exact scale_sqrt_lower ((by positivity : 0 ≤ 1/r^2).trans ht) hr.le
    ((div_le_iff₀ (by positivity)).mp ht)

theorem slow_of_bounds {f : ℝ → State N} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (hl : ∀ t ≥ 0, a*scale t r ≤ ‖f t‖) (hu : ∀ t ≥ 0, ‖f t‖ ≤ b*scale t s) :
    SlowRates f := by
  refine ⟨a/2,by positivity,b,hb,?_⟩
  filter_upwards [eventually_ge_atTop 0,eventually_scale hr] with t ht ht'
  have h₁ : a/2 ≤ Real.sqrt t*‖f t‖ := by
    linarith [mul_le_mul_of_nonneg_left (hl t ht) (Real.sqrt_nonneg t),
      mul_le_mul_of_nonneg_left ht' ha.le]
  have h₂ : Real.sqrt t*‖f t‖ ≤ b := by
    linarith [mul_le_mul_of_nonneg_left (hu t ht) (Real.sqrt_nonneg t),
      mul_le_mul_of_nonneg_left (scale_sqrt_upper ht s) hb.le]
  have h₃ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₄ := pow_le_pow_left₀ (by positivity) h₂ 2
  rw [mul_pow,Real.sq_sqrt ht] at h₃ h₄
  exact ⟨⟨h₁,h₂⟩,h₃,h₄⟩

theorem fast_tends {L : ℝ} {f : ℝ → H L ℝ} (h : Fast f) :
    Tendsto (fun t => Real.sqrt t * ‖f t‖) atTop (𝓝 0) := by
  obtain ⟨M,hm,ω,hω,h⟩ := h
  have hv := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) ω hω).const_mul M
  rw [mul_zero] at hv
  refine squeeze_zero' (Eventually.of_forall (fun t => by positivity)) ?_ hv
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [← Real.sqrt_eq_rpow]
  linarith [mul_le_mul_of_nonneg_left (h t ht) (Real.sqrt_nonneg t)]

theorem slow_not_fast {f : ℝ → State N} (h : SlowRates f) : ¬Fast f := by
  obtain ⟨a,ha,b,-,h⟩ := h
  intro hf
  obtain ⟨t,ht,ht'⟩ := (h.and ((fast_tends hf).eventually (eventually_lt_nhds ha))).exists
  exact ht'.not_ge ht.1.1

theorem fast_forward {L : ℝ} {hL : 0 < L} {x : H L ℝ}
    (hf : Fast (flow hL x)) (ht : 0 ≤ t) : Fast (flow hL (flow hL x t)) := by
  obtain ⟨M,hm,ω,hω,h⟩ := hf
  refine ⟨M,hm,ω,hω,fun s hs => ?_⟩
  rw [← flow_add _ _ ht hs]
  exact (flow_antitone _ _ hs (le_add_of_nonneg_left ht)).trans (h s hs)

end Kdv.Proof
