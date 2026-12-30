module

public import KdvSolution.Proof.Balance
public import KdvSolution.Proof.Implicit

/-!
# Lipschitz and real analytic dependence in the window norm and linearization
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {L T t R : ℝ} {hL : 0 < L} {u v f p q k : ℝ → H L ℝ} {g r : ℝ → ℝ}
  {x y : H L ℝ}

theorem input_bound (hL : 0 < L) (hT : 0 < T) (hR : 0 < R) :
    ∃ k, LipschitzOnWith k (input hL hT) (Metric.closedBall 0 R) := by
  obtain ⟨C,hC⟩ := finite_control hL hR hT
  refine ⟨⟨max 1 C,zero_le_one.trans (le_max_left _ _)⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [Metric.mem_closedBall,dist_zero_right] at hx hy
  have h := on_window hL hT x
  have j := on_window hL hT y
  have hh := hC.compare hx hy h j
  rw [← h.diff_cost j,input_unique h hT,input_unique j hT] at hh
  rw [dist_eq_norm,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  refine max_le ?_ (hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  change ‖x-y‖ ≤ max 1 C * ‖x-y‖
  exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)

theorem input_analytic (hL : 0 < L) (hT : 0 < T) :
    AnalyticAt ℝ (input hL hT) 0 ∧
    HasFDerivAt (input hL hT) (ContinuousLinearMap.inl ℝ (H L ℝ) (Force L T)) 0 :=
  quadratic_analytic (nonlinear hL hT) (input hL hT) fun _ => input_of_fixed hL hT

theorem window_analytic (hL : 0 < L) (hT : 0 < T) :
    AnalyticAt ℝ (windows hL hT) 0 :=
  ((run hL hT).analyticAt _).comp (input_analytic hL hT).1

theorem dependence (hL : 0 < L) : Dependence (flow hL) := by
  intro T hT
  refine ⟨windows hL hT,records hL hT,?_,?_⟩
  · intro R hR
    obtain ⟨k,hk⟩ := input_bound hL hT hR
    exact ⟨_,(run hL hT).lipschitzWith.comp_lipschitzOnWith hk⟩
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (window_analytic hL hT).eventually_analyticAt
  exact ⟨r,hr,fun _ hx => h hx⟩

def viewAt (L : ℝ) {T : ℝ} (t : Icc 0 T) : Window L T →L[ℝ] H L ℝ :=
  (ContinuousMap.evalCLM ℝ t).comp (ContinuousLinearMap.fst ℝ _ _)

theorem run_zero_force (hL : 0 < L) (hT : 0 < T) (x : H L ℝ) (s : Icc 0 T) :
    (run hL hT (x,0)).1 s = (maximal hL ℝ).S s x := by
  rw [run_state,evolved,MD.mild,MD.conv]
  have he : (∫ z, (maximal hL ℝ).S ((s:ℝ)-z) ((0:Force L T) z) ∂interval s) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [short_ae (Lp.coeFn_zero (H L ℝ) 1 (interval T)) s.2.2] with z hz
    rw [hz,Pi.zero_apply,map_zero]
  exact (congrArg (_ + ·) he).trans (add_zero _)

theorem flow_deriv (hL : 0 < L) (ht : 0 ≤ t) :
    HasFDerivAt (fun x => flow hL x t) ((maximal hL ℝ).S t) 0 := by
  have hp := horizon t
  let s : Icc (0:ℝ) (|t|+1) := ⟨t,ht,(le_abs_self _).trans (by linarith)⟩
  have hh := (viewAt L s).hasFDerivAt.comp 0
    ((run hL hp).hasFDerivAt.comp 0 (input_analytic hL hp).2)
  have he : (viewAt L s) ∘ ((run hL hp) ∘ input hL hp) = fun x => flow hL x t :=
    funext fun x => (records hL hp x).1 s
  rw [he] at hh
  apply hh.congr_fderiv
  exact ContinuousLinearMap.ext fun x => run_zero_force hL hp x s

theorem flow_analytic (hL : 0 < L) (ht : 0 ≤ t) : AnalyticAt ℝ (fun x => flow hL x t) 0 := by
  let s : Icc (0:ℝ) (|t|+1) := ⟨t,ht,(le_abs_self _).trans (by linarith)⟩
  have h := ((viewAt L s).analyticAt _).comp (window_analytic hL (horizon t))
  exact h.congr (.of_forall fun x => (records hL (horizon t) x).1 s)

end Kdv.Proof
