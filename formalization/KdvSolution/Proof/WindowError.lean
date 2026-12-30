module

public import KdvSolution.Proof.InputError

/-!
# Propagating the input error through the exact linear window map
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {L T : ℝ}

theorem x_output (hL : 0 < L) (hT : 0 < T) (p : Data L T) {u : ℝ → H L ℝ}
    (he : ∀ s : Icc (0:ℝ) T, (run hL hT p).1 s = u s) :
    InX T u (run hL hT p).2.1 ∧
    xNorm T u (run hL hT p).2.1 ≤ 2 * linearConstant L T * ‖p‖ ∧
    ∀ t ∈ Icc (0:ℝ) T, ‖u t‖ ≤ 2 * ‖p‖ := by
  have eqn : EqOn (evolved hL p) u (Icc 0 T) := fun t ht => he ⟨t,ht⟩
  have hx := (run_spec hL hT p).space.congr eqn (Filter.EventuallyEq.rfl)
  have hb : ∀ t ∈ Icc (0:ℝ) T, ‖u t‖ ≤ 2 * ‖p‖ :=
    fun t ht => by rw [← eqn ht]; exact evolved_bound hL p t ht
  have hd := (choose_output hL hT p).choose_spec.2
  have hh := x_bound hL.le (show T ∈ Icc 0 T from ⟨hT.le,le_rfl⟩) (by positivity)
    hx.1 hb hd.1 hd.2
  refine ⟨hx,?_,hb⟩
  rw [mul_comm 2,mul_assoc]
  exact le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hh

def freeTrace (hL : 0 < L) (hT : 0 < T) (w : H L ℝ) :=
  (run hL hT (w,0)).2.2

theorem freeTrace_spec (hL : 0 < L) (hT : 0 < T) (w : H L ℝ) :
    TraceOn T w (fun s => (maximal hL ℝ).S s w) 0 (freeTrace hL hT w) := by
  exact (run_spec hL hT (w,0)).trace.congr
    (fun s hs => run_zero_force hL hT w ⟨s,hs⟩) (Lp.coeFn_zero _ _ _) .rfl

theorem observed_left (hL : 0 < L) (x : H L ℝ) :
    LeftTrace (flow hL x) (observed hL x) := by
  intro T hT
  rw [flow_zero]
  exact ⟨_,_,(on_window hL hT x).nonlin.choose_spec,trace_global hL hT x⟩

namespace NormalForm
variable {N : ℕ} (q : NormalForm N) {A : ℝ} {z : Z N} {y : ℝ → Z N}

def actual (z : Z N) (w : Stable N) := flow q.length (q.reassemble z w)

def diffState (z : Z N) (w : Stable N) (y : ℝ → Z N) (s : ℝ) :=
  q.actual z w s - Kdv.W q.m (y s) - semi q.crit s (w:State N)

variable {q}

def CenterPath.err (h : q.CenterPath T A z y) (hT : 0 < T) (w : Stable N) :=
  input q.length hT (q.reassemble z w) - h.data - ((w:State N),0)

theorem CenterPath.window (h : q.CenterPath T A z y) (hT : 0 < T) (w : Stable N)
    (s : Icc (0:ℝ) T) :
    (run q.length hT (h.err hT w)).1 s = q.diffState z w y s := by
  have hx := (records q.length hT (q.reassemble z w)).1 s
  unfold windows at hx
  simp only [err,map_sub,Prod.fst_sub,ContinuousMap.sub_apply,hx,(h.record hT).1,
    run_zero_force]
  rfl

theorem CenterPath.trace_err (h : q.CenterPath T A z y) (hT : 0 < T) (w : Stable N) :
    ⇑(run q.length hT (h.err hT w)).2.2 =ᵐ[interval T]
      fun t => observed q.length (q.reassemble z w) t - q.traceW (y t) -
        freeTrace q.length hT (w:State N) t := by
  simp only [err,map_sub,Prod.snd_sub]
  let x := q.reassemble z w
  let v := (run q.length hT h.data).2.2
  let p := (windows q.length hT x).2.2
  let t := freeTrace q.length hT (w:State N)
  change ⇑(p-v-t) =ᵐ[interval T] _
  filter_upwards [Lp.coeFn_sub (p-v) t,Lp.coeFn_sub p v,observed_ae q.length hT x,
    (h.record hT).2.2] with s e₁ e₂ e₃ e₄
  rw [e₁,Pi.sub_apply,e₂,Pi.sub_apply]
  change p s - v s - t s = observed q.length x s - _ - t s
  exact congrArg (fun a => a - t s) (congrArg₂ (· - ·) e₃.symm e₄)
end NormalForm

end Kdv.Proof
