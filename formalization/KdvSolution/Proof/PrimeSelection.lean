module

public import KdvSolution.Proof.InertAverage

/-!
# Small tails and nonzero averages on the inert primes
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Bases

variable {x : ℝ} {z : ℂ} {w u : ℕ → ℂ} {k : ℕ}

lemma avg_bound {ε : ℝ} (he : 0 ≤ ε) {M : ℕ} (hw : ∀ p ≥ M, inert p → ‖w p‖ ≤ ε)
    (k : ℕ) :
    ‖avg w k‖ ≤ (2*(∑ p ∈ Finset.range M, Real.log p * ‖w p‖))/(k:ℝ)^2 + mass k*ε := by
  let F (p : ℕ) := Real.log p * ‖w p‖
  have hF (p : ℕ) : 0 ≤ F p := mul_nonneg (Real.log_natCast_nonneg _) (norm_nonneg _)
  have hp : ∑ p ∈ primes k, F p ≤
      (∑ p ∈ Finset.range M, F p) + (∑ p ∈ primes k, Real.log p)*ε := by
    rw [← Finset.sum_filter_add_sum_filter_not (primes k) (· < M) F,Finset.sum_mul]
    apply add_le_add
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun p h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2
      · exact fun p _ _ => hF p
    · apply le_trans (b := ∑ p ∈ (primes k).filter (¬ · < M), Real.log p * ε)
      · refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
          (hw p (not_lt.mp (Finset.mem_filter.mp hp).2)
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2) (Real.log_natCast_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun _ _ _ => mul_nonneg (Real.log_natCast_nonneg _) he)
  have ht : ‖∑ p ∈ primes k, (Real.log (p:ℝ):ℂ)*w p‖ ≤ ∑ p ∈ primes k, F p := by
    apply (norm_sum_le ..).trans
    apply Finset.sum_le_sum
    intro p _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
  rw [avg,norm_div,norm_pow,Complex.norm_natCast,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ht.trans hp)
    (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _)).trans
  unfold mass F
  exact le_of_eq (by ring)

lemma avg_tail {ε η : ℝ} (he : 0 ≤ ε) (hlt : ε < η)
    (hw : ∀ᶠ p in atTop, inert p → ‖w p‖ ≤ ε) :
    ∀ᶠ k in atTop, ‖avg w k‖ < η := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 hw
  have ht := (square_cast_atTop.const_div_atTop
    (2*(∑ p ∈ Finset.range M, Real.log p * ‖w p‖))).add (mass_limit.mul_const ε)
  rw [one_mul,zero_add] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hlt)] with k hk
  exact (avg_bound he hM k).trans_lt hk

lemma avg_zero (h : Tendsto w atTop (𝓝 0)) : Tendsto (avg w) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  simp only [dist_zero_right]
  apply avg_tail (half_pos he).le (half_lt_self he)
  filter_upwards [h.norm.eventually (gt_mem_nhds (by simpa using half_pos he : ‖(0:ℂ)‖ < ε/2))]
    with p hp
  exact fun _ => le_of_lt hp

lemma avg_large (h : Tendsto (avg w) atTop (𝓝 z)) (hz : z ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ q : ℕ → ℕ, StrictMono q ∧
      ∀ j, inert (q j) ∧ c ≤ ‖w (q j)‖ := by
  let c := ‖z‖/2
  have hc : 0 < c := half_pos (norm_pos_iff.mpr hz)
  let P (p : ℕ) := inert p ∧ c ≤ ‖w p‖
  have hi : (Set.ofPred P).Infinite := by
    intro hf
    obtain ⟨M,hM⟩ := hf.bddAbove
    have ht : ∀ᶠ p in atTop, inert p → ‖w p‖ ≤ c := by
      filter_upwards [eventually_gt_atTop M] with p hp hin
      exact le_of_not_ge (fun h => hp.not_ge (hM (show p ∈ Set.ofPred P from ⟨hin,h⟩)))
    obtain ⟨η,hη,he⟩ := exists_between (half_lt_self (norm_pos_iff.mpr hz))
    obtain ⟨k,hk,hk'⟩ := ((avg_tail hc.le hη ht).and (h.norm.eventually (lt_mem_nhds he))).exists
    exact hk.not_ge (le_of_lt hk')
  exact ⟨c,hc,Nat.nth P,Nat.nth_strictMono hi,Nat.nth_mem_of_infinite hi⟩

end Kdv.Proof.Bases
