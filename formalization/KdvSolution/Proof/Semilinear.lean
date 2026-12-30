module

public import KdvSolution.Proof.QuadraticData

/-!
# Equivalence of a forcing fixed point and an energy solution on a finite window
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {L T t R : ℝ} {hL : 0 < L} {u v f p q k : ℝ → H L ℝ} {g r : ℝ → ℝ}
  {x y : H L ℝ}

structure Semi (hL : 0 < L) (T : ℝ) (x : H L ℝ) (u f : ℝ → H L ℝ) : Prop where
  eqn : Duhamel (maximal hL ℝ).S T x u f
  nonlin : ∃ v, NonlinearOn T u v f

namespace Semi

theorem cont (h : Semi hL T x u f) : ContinuousOn u (Icc 0 T) := h.nonlin.choose_spec.1.1

theorem init (h : Semi hL T x u f) (ht : 0 ≤ T) : u 0 = x := by
  rw [(h.eqn.2 0 (left_mem_Icc.mpr ht)).2,(maximal hL ℝ).S_zero,integral_0,add_zero]

theorem mono (h : Semi hL T x u f) (ht : t ≤ T) : Semi hL t x u f := by
  obtain ⟨v,hv,hf,he⟩ := h.nonlin
  have he' := h.eqn.mono ht
  exact ⟨he',v,hv.mono ht,he'.1,he.filter_mono (ae_mono (small_interval ht))⟩

theorem congr (h : Semi hL T x u f) (hu : EqOn u p (Icc 0 T)) (hf : f =ᵐ[interval T] k) :
    Semi hL T x p k := by
  obtain ⟨v,hv,hf',he⟩ := h.nonlin
  refine ⟨h.eqn.congr hu hf,v,hv.congr hu .rfl,hf'.congr hf,?_⟩
  filter_upwards [he,ae_of_eqOn hu,hf] with t ht h1 h2
  rwa [← h1,← h2]

def data (h : Semi hL T x u f) : Data L T := (x,h.eqn.1.toL1 _)

theorem represented (h : Semi hL T x u f) : EqOn u (evolved hL h.data) (Icc 0 T) :=
  h.eqn.unique (mild_duhamel hL _ (L1.integrable_coeFn h.data.2)) h.eqn.1.coeFn_toL1.symm

theorem record (h : Semi hL T x u f) (hT : 0 < T) :
    NonlinearOn T u (run hL hT h.data).2.1 f ∧ TraceOn T x u f (run hL hT h.data).2.2 := by
  have hs := run_spec hL hT h.data
  have hq := hs.space.congr h.represented.symm .rfl
  refine ⟨⟨hq,h.eqn.1,?_⟩,hs.trace.congr h.represented.symm h.eqn.1.coeFn_toL1 .rfl⟩
  obtain ⟨v,hv,_,he⟩ := h.nonlin
  have hh := hv.unique hL hq (fun _ _ => rfl)
  filter_upwards [hh,he] with t ht he'
  rwa [← ht]

theorem fixed (h : Semi hL T x u f) (hT : 0 < T) :
    h.data.2 = nonlinear hL hT h.data h.data := by
  apply Lp.ext
  have he := (h.record hT).1.2.2
  filter_upwards [nonlinear_values hL hT h.data h.data,he,h.eqn.1.coeFn_toL1,
    ae_of_eqOn h.represented] with t h1 h2 h3 h4
  change (h.eqn.1.toL1 _) t = _
  rw [h3]
  rw [← h4] at h1
  exact Lp.ext (EventuallyEq.trans h2 (EventuallyEq.symm h1))

theorem of_fixed (hL : 0 < L) (hT : 0 < T) {p : Data L T}
    (hf : p.2 = nonlinear hL hT p p) : Semi hL T p.1 (evolved hL p) p.2 := by
  have hs := run_spec hL hT p
  refine ⟨hs.eqn,_,hs.space,hs.eqn.1,?_⟩
  have hh : ⇑p.2 =ᵐ[interval T] ⇑(nonlinear hL hT p p) :=
    .of_forall fun t => congrArg (fun a : Force L T => a t) hf
  filter_upwards [hh,nonlinear_values hL hT p p] with t ht he
  rw [ht]
  exact he

theorem energy (h : Semi hL T x u f) (hT : 0 < T) (hg : TraceOn T x u f g)
    (ht : t ∈ Icc 0 T) :
    ‖u t‖ ^ 2 + (∫ s, ‖g s‖ ^ 2 ∂interval t) = ‖x‖ ^ 2 := by
  obtain ⟨v,hv,_,he⟩ := h.nonlin
  have his : (∫ s, RCLike.re (inner ℝ (u s) (f s)) ∂interval t) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hv.2.2.2.filter_mono (ae_mono (small_interval ht.2)),
      he.filter_mono (ae_mono (small_interval ht.2))] with s h1 h2
    exact cubic_zero hL h1 h2
  rw [h.eqn.balance hL hT hg ht,his,mul_zero,add_zero]

theorem dissipates (h : Semi hL T x u f) (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    ‖u t‖ ≤ ‖x‖ := by
  have hg := (h.record hT).2
  have hi := integral_nonneg (μ := interval t) (fun s => sq_nonneg ‖(run hL hT h.data).2.2 s‖)
  nlinarith [h.energy hT hg ht,norm_nonneg x]

end Semi
end Kdv.Proof
