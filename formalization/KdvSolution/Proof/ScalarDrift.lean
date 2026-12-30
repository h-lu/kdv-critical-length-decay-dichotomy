module

public import KdvSolution.Proof.ScalarCrossing

/-!
# A convergent sequence with a limiting logarithmic increment has zero drift
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.ScalarAsymptotic

variable {u : ℕ → ℝ} {f : ℝ → ℝ} {x y a b : ℝ}

theorem drift_nonpos (hu : Tendsto u atTop (𝓝 x)) (hd : Tendsto (drift u) atTop (𝓝 y)) :
    y ≤ 0 := by
  by_contra! hy
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hd.eventually_const_le (half_lt_self hy))
  have he : ∀ᶠ n : ℕ in atTop, y/4 ≤ u (n+n)-u n := by
    filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 1] with n hn hn'
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn'
    have h (k : ℕ) (hk : k ≤ n) : k*(y/2) ≤ 2*n*(u (n+k)-u n) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := hm (n+k) (by omega)
        rw [drift, Nat.cast_add] at h1
        have ht : (k:ℝ) ≤ n := by exact_mod_cast (Nat.le_of_succ_le hk)
        have h2 : 0 ≤ u (n+k+1) - u (n+k) :=
          nonneg_of_mul_nonneg_right ((half_pos hy).le.trans h1) (by positivity)
        rw [Nat.cast_succ,← Nat.add_assoc n k]
        linarith only [ih (by omega), h1, mul_le_mul_of_nonneg_right ht h2]
    apply le_of_mul_le_mul_left _ hp
    linarith only [h n le_rfl]
  have hl := (hu.comp (tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id)).sub hu
  rw [sub_self] at hl
  exact (by positivity : 0 < y/4).not_ge (ge_of_tendsto hl he)

theorem drift_zero (hu : Tendsto u atTop (𝓝 x)) (hd : Tendsto (drift u) atTop (𝓝 y)) :
    y = 0 := by
  apply le_antisymm (drift_nonpos hu hd)
  have h : Tendsto (drift (fun n => -u n)) atTop (𝓝 (-y)) := by
    apply hd.neg.congr
    intro n
    rw [drift,drift]
    ring
  exact neg_nonpos.mp (drift_nonpos hu.neg h)

theorem limit_root (h₀ : ∀ n, a ≤ u n) (h₁ : ∀ n, u n ≤ b)
    (hd : Follows u f) (he : Tendsto (fun n => u (n+1) - u n) atTop (𝓝 0))
    (hf : {x | f x = 0}.Finite) : ∃ x, Tendsto u atTop (𝓝 x) ∧ f x = 0 := by
  obtain ⟨x,hx⟩ := convergence h₀ h₁ hd he hf
  exact ⟨x,hx,drift_zero hx (hd _ le_rfl x hx)⟩

end Kdv.Proof.ScalarAsymptotic
