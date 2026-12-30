module

public import KdvSolution.Proof.GlobalFlow

/-!
# A single global observation and the exact nonlinear energy law
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {L T t R : ℝ} {hL : 0 < L} {u v f p q k : ℝ → H L ℝ} {g r : ℝ → ℝ}
  {x y : H L ℝ}

theorem unique_force (hL : 0 < L) (h : NonlinearOn T u v f) (j : NonlinearOn T u q k) :
    f =ᵐ[interval T] k := by
  have he := h.1.unique hL j.1 (fun _ _ => rfl)
  filter_upwards [he,h.2.2,j.2.2] with t ht h1 h2
  rw [ht] at h1
  exact Lp.ext (EventuallyEq.trans h1 (EventuallyEq.symm h2))

theorem observation_unique (hL : 0 < L) (hT : 0 < T)
    (h : NonlinearOn T u v f) (j : NonlinearOn T u q k)
    (hg : TraceOn T x u f g) (hr : TraceOn T x u k r) : g =ᵐ[interval T] r :=
  trace_unique hL hT (hg.congr (show EqOn u u (Icc 0 T) from fun _ _ => rfl)
    (unique_force hL h j) .rfl) hr

theorem observation (hL : 0 < L) (hT : 0 < T) (x : H L ℝ) :
    TraceOn T x (flow hL x) (input hL hT x).2 (windows hL hT x).2.2 := by
  have h := on_window hL hT x
  have hh := (h.record hT).2
  rw [input_unique h hT] at hh
  exact hh

theorem compatible (hL : 0 < L) (x : H L ℝ) (hT : 0 < T) (hR : 0 < R) :
    ⇑(windows hL hT x).2.2 =ᵐ[interval (min T R)] ⇑(windows hL hR x).2.2 := by
  have h := (on_window hL hT x).mono (min_le_left T R)
  have j := (on_window hL hR x).mono (min_le_right T R)
  exact observation_unique hL (lt_min hT hR) h.nonlin.choose_spec j.nonlin.choose_spec
    ((observation hL hT x).mono (min_le_left T R)) ((observation hL hR x).mono (min_le_right T R))

theorem nat_window (n : ℕ) : 0 < (n:ℝ)+1 := by positivity

def observed (hL : 0 < L) (x : H L ℝ) (t : ℝ) :=
  (windows hL (nat_window ⌊t⌋₊) x).2.2 t

theorem observed_ae (hL : 0 < L) (hT : 0 < T) (x : H L ℝ) :
    observed hL x =ᵐ[interval T] ⇑(windows hL hT x).2.2 := by
  have he (n : ℕ) : ∀ᵐ s : ℝ, s ∈ Ioo 0 (min ((n:ℝ)+1) T) →
      (windows hL (nat_window n) x).2.2 s = (windows hL hT x).2.2 s :=
    (ae_restrict_iff' measurableSet_Ioo).mp (compatible hL x (nat_window n) hT)
  filter_upwards [ae_open T,ae_restrict_of_ae (ae_all_iff.mpr he)] with s hs hh
  exact hh ⌊s⌋₊ ⟨hs.1,lt_min (Nat.lt_floor_add_one s) hs.2⟩

theorem trace_global (hL : 0 < L) (hT : 0 < T) (x : H L ℝ) :
    TraceOn T x (flow hL x) (input hL hT x).2 (observed hL x) :=
  (observation hL hT x).congr (fun _ _ => rfl) .rfl (observed_ae hL hT x).symm

theorem global_balance (hL : 0 < L) : Balance (flow hL) := by
  intro x
  have hg : LeftTrace (flow hL x) (observed hL x) := by
    intro T ht
    rw [flow_zero hL x]
    exact ⟨_,_,(on_window hL ht x).nonlin.choose_spec,trace_global hL ht x⟩
  refine ⟨observed hL x,hg,?_,?_⟩
  · intro g' hg' T ht
    obtain ⟨v,f,h1,h2⟩ := hg' T ht
    obtain ⟨q,k,h3,h4⟩ := hg T ht
    exact observation_unique hL ht h1 h3 h2 h4
  intro t ht
  have hh := (on_window hL (horizon t) x).energy (horizon t) (trace_global hL (horizon t) x)
    (t:=t) ⟨ht,(le_abs_self t).trans (by linarith)⟩
  simpa only [Real.norm_eq_abs] using hh

end Kdv.Proof
