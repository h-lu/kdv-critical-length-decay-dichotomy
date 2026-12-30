module

public import KdvSolution.Proof.Loss
public import KdvSolution.Proof.ExactRotation

/-!
# Uniform choices of periods, coordinate chart, loss and one-step controls
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm


variable {N : ℕ} {T s t a b ε r C : ℝ} {u v : State N} {z : Z N} {w : Stable N}
  {q : NormalForm N}

abbrev U (q : NormalForm N) := flow q.length

structure Regime (q : NormalForm N) (T : ℝ) where
  test : DoubleTest N
  good : GoodPeriod N T
  r : ℝ
  ε : ℝ
  C : ℝ
  k : ℝ
  chart : q.LocalChart ε r
  eps : 4*ε ≤ 1
  positive : 0 < C
  close : C*(4*ε) ≤ 1/48
  lossPos : 0 < k
  loss : ∀ u : State N, ‖u‖ ≤ ε → k*‖u‖^4 ≤ ‖u‖^2 - ‖q.U u (2*T)‖^2
  rem : ∀ z : Z N, ‖z‖ ≤ 1 → ‖q.remW z‖ ≤ C*‖z‖^2
  step : ∀ z : Z N, ∀ w : Stable N, ‖z‖ + ‖w‖ ≤ 4 * ε →
    ∃ y z' w', q.StepControl (good_pos q.crit good) C z w y z' w'

theorem StepControl.enlarge {ht : 0 < T} {y : ℝ → Z N} {p : Z N} {v : Stable N}
    (h : q.StepControl ht a z w y p v) (hab : a ≤ b) :
    q.StepControl ht b z w y p v := by
  have hn : 0 ≤ stepError z w := by unfold stepError; positivity
  have hc := h.window.path
  refine ⟨⟨⟨hc.solves,hc.bounded,fun t ht => (hc.near t ht).trans
    (mul_le_mul_of_nonneg_right hab (sq_nonneg _))⟩,?_,fun t ht => (h.window.uniform t ht).trans
      (mul_le_mul_of_nonneg_right hab hn),h.window.trace.trans
        (mul_le_mul_of_nonneg_right hab (by unfold traceError; positivity))⟩,h.decomp,
      h.close.trans (mul_le_mul_of_nonneg_right (by linarith) hn),h.small⟩
  obtain ⟨x,hx,hb⟩ := h.window.state
  exact ⟨x,hx,hb.trans (mul_le_mul_of_nonneg_right hab hn)⟩

theorem regime (q : NormalForm N) (test : DoubleTest N) (hg : GoodPeriod N T) :
    Nonempty (q.Regime T) := by
  obtain ⟨b,hb,_,_,_,k,hk,_,_,_,_,h⟩ := q.loss test hg
  obtain ⟨d,hd,A,hA,hs⟩ := q.step_control (good_pos q.crit hg)
  obtain ⟨B,hB,hr⟩ := q.rem_bound
  let C := max A B
  have hc : 0 < C := hA.trans_le (le_max_left _ _)
  obtain ⟨e,r,hr',he⟩ := q.chart_below hd
  let ε := min (min b e) (min (1/4) (1/(192*C)))
  have he' := he.pos
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨h1,h2⟩ := le_min_iff.mp (show ε ≤ min (min b e) (min (1/4) (1/(192*C))) from le_rfl)
  have hl := he.restrict hε (le_min_iff.mp h1).2
  obtain ⟨h3,h4⟩ := le_min_iff.mp h2
  have hu := (le_div_iff₀ (by positivity : 0 < 192*C)).mp h4
  refine ⟨⟨test,hg,r,ε,C,k,hl,by linarith,hc,by linarith,hk,?_,?_,?_⟩⟩
  · intro u hu
    simpa only [U,decrement,flow_zero] using (h u (hu.trans (le_min_iff.mp h1).1)).1
  · intro z hz
    exact (hr z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  intro z w hw
  obtain ⟨y,p,v,hy⟩ := hs z w (by linarith [hl.gap])
  exact ⟨y,p,v,hy.enlarge (le_max_left _ _)⟩

end Kdv.Proof.NormalForm
