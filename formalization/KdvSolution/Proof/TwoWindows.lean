module

public import KdvSolution.Proof.ObservedEnergy

/-!
# Separation using the norms on the nested windows T and 2T
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm

variable {N : ℕ} (q : NormalForm N)

variable {T r m M₀ C A ε lo hi : ℝ} {z : Z N} {w : Stable N}

theorem signal_est (hg : GoodPeriod N T) (he : Extrema q.m lo hi) (z : Z N) :
    Real.sqrt (T*lo)*‖z‖^2 ≤ ‖q.signal T z‖ ∧
      ‖q.signal T z‖ ≤ Real.sqrt (T*hi)*‖z‖^2 := by
  have ht := good_pos q.crit hg
  have hl := he.1
  have hh := hl.trans_le he.2.1
  obtain ⟨h1,h2⟩ := d_bounds q he z
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [q.signal_sq hg,mul_pow,Real.sq_sqrt (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h1 ht.le]
  apply le_of_sq_le_sq _ (by positivity)
  rw [q.signal_sq hg,mul_pow,Real.sq_sqrt (by positivity)]
  linarith [mul_le_mul_of_nonneg_left h2 ht.le]

theorem small_trace (ht : 0 < T) {δ : ℝ} (hd : 0 < δ) :
    ∃ r > 0, ∀ z : Z N, ∀ w : Stable N, ‖z‖+‖w‖ ≤ r →
      ‖q.timeError ht z w‖ ≤ δ * (‖z‖^2 + ‖w‖) := by
  obtain ⟨a,ha,B,hB,h⟩ := q.window_control ht
  refine ⟨min a (δ/B),by positivity,fun z w hw => ?_⟩
  obtain ⟨h1,h2⟩ := le_min_iff.mp hw
  obtain ⟨y,hy⟩ := h z w h1
  have he : B*(‖z‖+‖w‖) ≤ δ := by rw [mul_comm]; exact (le_div_iff₀ hB).mp h2
  apply hy.trace.trans
  calc
    _ ≤ B * (‖z‖+‖w‖) * (‖z‖^2+‖w‖) := by
      unfold traceError
      linarith [show 0 ≤ B*‖w‖*‖z‖^2 by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)

omit q in
theorem triple {E : Type} [NormedAddCommGroup E] (u v w : E) :
    ‖v‖ ≤ ‖u‖ + ‖w‖ + ‖u-v-w‖ ∧
    ‖w‖ ≤ ‖u‖ + ‖v‖ + ‖u-v-w‖ ∧
    ‖u‖ ≤ ‖v‖ + ‖w‖ + ‖u-v-w‖ := by
  have h1 := (norm_sub_le (u-w) (u-v-w)).trans (add_le_add (norm_sub_le u w) le_rfl)
  have h2 := (norm_sub_le (u-v) (u-v-w)).trans (add_le_add (norm_sub_le u v) le_rfl)
  have h3 := (norm_add_le (v+w) (u-v-w)).trans (add_le_add (norm_add_le v w) le_rfl)
  rw [show u-w-(u-v-w)=v by abel] at h1
  rw [show u-v-(u-v-w)=w by abel] at h2
  rw [show v+w+(u-v-w)=u by abel] at h3
  exact ⟨h1,h2,h3⟩

/-- The free trace on T has norm at least 0.9 times the stable norm, whereas
the free trace on 2T has norm at most the stable norm. The signal on 2T has
norm √2 times its norm on T. This also rules out simultaneous cancellation. -/
theorem windows (hg : GoodPeriod N T) (ht : 0 < 2*T)
    (h1 : ‖q.timeError (good_pos q.crit hg) z w‖ ≤ (‖q.signal T z‖ + ‖w‖)/100)
    (h2 : ‖q.timeError ht z w‖ ≤ (‖q.signal T z‖ + ‖w‖)/100) :
    ‖q.signal T z‖ + ‖w‖ ≤ 32 * ‖q.record ht (q.reassemble z w)‖ ∧
      ‖q.record ht (q.reassemble z w)‖ ≤ 3 * (‖q.signal T z‖ + ‖w‖) := by
  have hT := good_pos q.crit hg
  have hm := q.record_mono hT ht (by linarith) (q.reassemble z w)
  have hw := free_lower q.crit hg w
  have hv : ‖freeTrace q.length ht (w:State N)‖ ≤ ‖w‖ := free_upper q.length ht (w:State N)
  have hs := q.signal_twice hg z
  have h₃ : 4/3 * ‖q.signal T z‖ ≤ ‖q.signal (2*T) z‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    nlinarith [sq_nonneg ‖q.signal T z‖]
  have h₄ : ‖q.signal (2*T) z‖ ≤ 2 * ‖q.signal T z‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg ‖q.signal T z‖]
  have h₅ := (triple (q.record hT (q.reassemble z w)) (freeTrace q.length hT (w:State N))
    (q.signal T z)).1
  have h₆ := (triple (q.record ht (q.reassemble z w)) (freeTrace q.length ht (w:State N))
    (q.signal (2*T) z)).2
  unfold timeError at h1 h2
  constructor <;> linarith [h₆.1,h₆.2,norm_nonneg (q.signal T z),norm_nonneg w]

end Kdv.Proof.NormalForm
