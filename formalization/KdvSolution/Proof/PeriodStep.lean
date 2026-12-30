module

public import KdvSolution.Proof.WindowComparison

/-!
# Coordinates at the end of a full window and the frozen trace estimate
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm

variable {N : ℕ} (q : NormalForm N)
variable {T r C A : ℝ} {z : Z N} {w : Stable N} {y : ℝ → Z N}

variable {z' : Z N} {w' : Stable N} {hT : 0 < T}

theorem timeError_ae (hT : 0 < T) (z : Z N) (w : Stable N) :
    ⇑(q.timeError hT z w) =ᵐ[interval T] fun s =>
      observed q.length (q.reassemble z w) s - freeTrace q.length hT (w:State N) s -
        G q.m z s := by
  let p := q.record hT (q.reassemble z w)
  let u := freeTrace q.length hT (w:State N)
  have he : observed q.length (q.reassemble z w) =ᵐ[interval T] ⇑p := observed_ae q.length hT _
  change ⇑(p-u-q.signal T z) =ᵐ[interval T] _
  filter_upwards [Lp.coeFn_sub (p-u) (q.signal T z),Lp.coeFn_sub p u,he,q.signal_ae T z]
    with s h1 h2 h3 h4
  rw [h1,Pi.sub_apply,h2,Pi.sub_apply,h3,h4]

structure StepControl (hT : 0 < T) (C : ℝ) (z : Z N) (w : Stable N) (y : ℝ → Z N)
    (z' : Z N) (w' : Stable N) : Prop where
  window : q.WindowControl hT C z w y
  decomp : Decomposes q.m (q.actual z w T) z' w'
  close : ‖z' - y T‖ + ‖w' - stableMap q.crit T w‖ ≤ 4*C * stepError z w
  small : ‖z'‖ + ‖w'‖ ≤ 4 * ‖q.actual z w T‖

theorem step_control (hT : 0 < T) :
    ∃ r > 0, ∃ C > 0, ∀ z : Z N, ∀ w : Stable N, ‖z‖+‖w‖ ≤ r →
      ∃ y z' w', q.StepControl hT C z w y z' w' := by
  obtain ⟨r,hr,C,hC,hb⟩ := q.window_control hT
  obtain ⟨ε,hε,a,ha,hc,hi⟩ := q.local_coordinates
  obtain ⟨K,hK,hk⟩ := q.reassemble_size
  refine ⟨min (min r 1) (min (a/2) (ε/K)),by positivity,C,hC,fun z w h => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₁
  obtain ⟨h₅,h₆⟩ := le_min_iff.mp h₂
  obtain ⟨y,hy⟩ := hb z w h₃
  have ht : T ∈ Icc (0:ℝ) T := ⟨hT.le,le_rfl⟩
  have hx : ‖q.actual z w T‖ ≤ ε :=
    (flow_noninc q.length (q.reassemble z w) hT.le).trans
      ((hk z (by linarith [norm_nonneg w]) w).trans (by rw [mul_comm]; exact (le_div_iff₀ hK).mp h₆))
  obtain ⟨p,v,hp,he,_⟩ := hc _ hx
  have hp' : ‖p‖ ≤ a := by linarith [norm_nonneg v]
  have he' : q.actual z w T = q.reassemble p v := he
  refine ⟨y,p,v,hy,he,?_,?_⟩
  · have hy' : ‖y T‖ ≤ a := by linarith [hy.path.bounded T ht,norm_nonneg w]
    have hh := hi p _ hp' hy' v (stableMap q.crit T w)
    rw [← he',reassemble,stableMap_apply q.crit hT.le,← sub_sub] at hh
    rw [mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left (hy.uniform T ht) (by norm_num))
  have hh := hi p 0 hp' (by simpa using ha.le) v 0
  rw [sub_zero,sub_zero,← he',show q.reassemble 0 0 = 0 by simp [reassemble,q.W_zero],
    sub_zero] at hh
  exact hh

variable {q}

theorem WindowControl.trace_estimate (h : q.WindowControl hT C z w y) (hC : 0 < C) :
    TraceEstimate q.m (semi q.crit) T (4*C) z w (q.actual z w) := by
  refine ⟨_,_,observed_left q.length (q.reassemble z w), freeTrace_spec q.length hT (w:State N),?_⟩
  have he := norm2_sq (q.timeError hT z w)
  have he' : (∫ s, ‖q.timeError hT z w s‖^2 ∂interval T) =
      ∫ s, (observed q.length (q.reassemble z w) s - freeTrace q.length hT (w:State N) s -
        G q.m z s)^2 ∂interval T := by
    apply integral_congr_ae
    filter_upwards [q.timeError_ae hT z w] with s hs
    rw [hs,Real.norm_eq_abs,sq_abs]
  rw [← he',← he,Real.sqrt_sq (norm_nonneg _)]
  exact h.trace.trans (mul_le_mul_of_nonneg_right (by linarith) (by unfold traceError; positivity))

theorem StepControl.estimates (h : q.StepControl hT C z w y z' w') (hC : 0 < C) :
    Approximation q.m T z y ∧ StateEstimate q.m (semi q.crit) T (4*C) z w (q.actual z w) y ∧
    TraceEstimate q.m (semi q.crit) T (4*C) z w (q.actual z w) ∧
    StepEstimate q.m (semi q.crit) T (4*C) z w (q.actual z w) y := by
  refine ⟨h.window.path.solves,?_,h.window.trace_estimate hC,z',w',h.decomp,?_,?_⟩
  · obtain ⟨v,hv,hb⟩ := h.window.state
    exact ⟨v,hv,hb.trans (mul_le_mul_of_nonneg_right (by linarith) (by unfold stepError; positivity))⟩
  · exact (le_add_of_nonneg_right (norm_nonneg _)).trans h.close
  rw [← stableMap_apply q.crit hT.le,← Submodule.coe_sub]
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans h.close

end Kdv.Proof.NormalForm
