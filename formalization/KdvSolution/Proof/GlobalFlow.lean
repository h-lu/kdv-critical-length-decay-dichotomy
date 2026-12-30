module

public import KdvSolution.Proof.FiniteTime

/-!
# Global energy evolution and compatibility of the finite-time records
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {L T t R : ℝ} {hL : 0 < L} {u v f p q k : ℝ → H L ℝ} {g r : ℝ → ℝ}
  {x y : H L ℝ}

theorem select_source (hL : 0 < L) (hT : 0 < T) (x : H L ℝ) :
    ∃ b : Force L T, Semi hL T x (evolved hL (x,b)) b := by
  obtain ⟨u,f,h⟩ := finite_exists hL hT x
  exact ⟨h.data.2,h.congr h.represented h.eqn.1.coeFn_toL1.symm⟩

def input (hL : 0 < L) (hT : 0 < T) (x : H L ℝ) : Data L T :=
  (x,(select_source hL hT x).choose)

theorem selected (hL : 0 < L) (hT : 0 < T) (x : H L ℝ) :
    Semi hL T x (evolved hL (input hL hT x)) (input hL hT x).2 :=
  (select_source hL hT x).choose_spec

theorem input_unique (h : Semi hL T x u f) (hT : 0 < T) : h.data = input hL hT x := by
  have he := (h.unique (selected hL hT x) hT).2
  exact Prod.ext rfl (Lp.ext (h.eqn.1.coeFn_toL1.trans he))

theorem input_of_fixed (hL : 0 < L) (hT : 0 < T) {z : Data L T}
    (hf : z.2 = nonlinear hL hT z z) : z = input hL hT z.1 := by
  have h := input_unique (Semi.of_fixed hL hT hf) hT
  simpa only [Semi.data,Integrable.toL1_coeFn] using h

theorem horizon (s : ℝ) : 0 < |s| + 1 := by positivity

def flow (hL : 0 < L) : Flow L := fun x t => evolved hL (input hL (horizon t) x) t

theorem Semi.eq_flow (h : Semi hL T x u f) (hT : 0 < T) : EqOn u (flow hL x) (Icc 0 T) := by
  intro s hs
  exact h.agree (selected hL (horizon s) x) hT (horizon s)
    (show s ∈ Icc 0 (min T (|s|+1)) from ⟨hs.1,le_min hs.2
      ((le_abs_self s).trans (by linarith))⟩)

theorem on_window (hL : 0 < L) (hT : 0 < T) (x : H L ℝ) :
    Semi hL T x (flow hL x) (input hL hT x).2 :=
  (selected hL hT x).congr ((selected hL hT x).eq_flow hT) .rfl

theorem flow_zero (hL : 0 < L) (x : H L ℝ) : flow hL x 0 = x :=
  (on_window hL zero_lt_one x).init zero_le_one

theorem orbit_solves (hL : 0 < L) (x : H L ℝ) : Solves x (flow hL x) := by
  refine ⟨flow_zero hL x,(maximal hL ℝ).S,generation hL ℝ,fun T hT => ?_⟩
  have h := on_window hL hT x
  exact ⟨_,_,h.nonlin.choose_spec,h.eqn⟩

theorem solves_window (hL : 0 < L) (h : Solves x u) (hT : 0 < T) :
    ∃ f, Semi hL T x u f := by
  obtain ⟨_,S,hs,h⟩ := h
  obtain ⟨v,f,hv,hf⟩ := h T hT
  exact ⟨f,hf.semigroup (generated_unique hL hs),v,hv⟩

theorem evolves (hL : 0 < L) : Evolution (flow hL) := by
  refine fun x => ⟨orbit_solves hL x,fun u h t ht => ?_⟩
  obtain ⟨_,hh⟩ := solves_window hL h (horizon t)
  exact hh.eq_flow (horizon t) ⟨ht,(le_abs_self _).trans (by linarith)⟩

theorem flow_cont (hL : 0 < L) (x : H L ℝ) (hT : 0 < T) :
    ContinuousOn (flow hL x) (Icc 0 T) := (on_window hL hT x).cont

theorem flow_add (hL : 0 < L) (x : H L ℝ) {s : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flow hL x (s+t) = flow hL (flow hL x s) t := by
  have hp := horizon t
  have h := (on_window hL (add_pos_of_nonneg_of_pos hs hp) x).restart hs hp.le
  exact h.eq_flow hp ⟨ht,(le_abs_self _).trans (by linarith)⟩

theorem flow_noninc (hL : 0 < L) (x : H L ℝ) (ht : 0 ≤ t) : ‖flow hL x t‖ ≤ ‖x‖ :=
  (on_window hL (horizon t) x).dissipates (horizon t) ⟨ht,(le_abs_self _).trans (by linarith)⟩

theorem flow_zero_data (hL : 0 < L) (ht : 0 ≤ t) : flow hL 0 t = 0 :=
  norm_eq_zero.mp (((flow_noninc hL 0 ht).trans_eq norm_zero).antisymm (norm_nonneg _))

def windows (hL : 0 < L) (hT : 0 < T) (x : H L ℝ) := run hL hT (input hL hT x)

theorem records (hL : 0 < L) (hT : 0 < T) : Records (flow hL) (windows hL hT) := by
  intro x
  have h := on_window hL hT x
  refine ⟨fun t => (selected hL hT x).eq_flow hT t.2,(input hL hT x).2,?_⟩
  have hh := h.record hT
  rw [input_unique h hT] at hh
  exact hh

end Kdv.Proof
