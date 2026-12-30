module

public import KdvSolution.Proof.ComparisonWindow
public import KdvSolution.Proof.AngularMaximum

/-!
# Continuity of the shift and cancellation of the final rotation
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm.Regime


variable {N : ℕ} {T s t a b ε r C : ℝ} {u v : State N} {z : Z N} {w : Stable N}
  {q : NormalForm N}
variable (g : q.Regime T)
variable {n j m : ℕ} {X M : ℝ}

theorem shift_cont : Continuous (Kdv.shift q.Φ T) := by
  have hh : Continuous (fun a => ∫ t, c (q.Φ t a) ∂interval T) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    apply tendsto_integral_filter_of_dominated_convergence
      (fun _ => ‖standing N‖*(‖a‖+1))
    · refine .of_forall fun b => ?_
      have h : ContinuousOn (fun t => c (q.Φ t b)) (Icc 0 T) :=
        (standing N).continuous.comp_continuousOn ((q.Φ_path b).mono Icc_subset_Ici_self).cont
      exact (integral_closed h).aestronglyMeasurable
    · filter_upwards [continuousAt_id.norm.eventually (eventually_lt_nhds (lt_add_one ‖a‖))] with b hb
      filter_upwards [ae_closed T] with t ht
      exact ((standing N).le_opNorm (q.Φ t b)).trans (mul_le_mul_of_nonneg_left
        ((q.Φ_norm ht.1 b).trans hb.le) (norm_nonneg (standing N)))
    · exact integrable_const _
    filter_upwards [ae_closed T] with t ht
    exact ((standing N).continuous.comp (q.Φ_cont ht.1)).tendsto _
  exact continuous_const.add (continuous_const.mul hh)

theorem data_cont (ht : 0 ≤ t) :
    ContinuousOn (fun u => q.U u t) (Metric.closedBall 0 g.ε) := by
  have hp := horizon t
  let s : Icc (0:ℝ) (|t|+1) := ⟨t,ht,(le_abs_self _).trans (by linarith)⟩
  obtain ⟨k,hk⟩ := input_bound q.length hp g.pos
  have he : (fun u => q.U u t) = viewAt (len N) s ∘ run q.length hp ∘ input q.length hp :=
    funext fun u => ((records q.length hp u).1 s).symm
  rw [he]
  exact (viewAt _ _).continuous.comp_continuousOn
    ((run _ _).continuous.comp_continuousOn hk.continuousOn)

theorem θ_cont (n : ℕ) :
    ContinuousOn (fun u => g.θ u n) (Metric.closedBall 0 g.ε) := by
  have hp := g.hT
  induction n with
  | zero => simp only [θ_zero]; exact continuousOn_const
  | succ n ih =>
    simp only [θ_succ]
    apply ih.add
    apply (shift_cont (q:=q) (T:=T)).comp_continuousOn
    apply g.coord_cont.comp' (g.data_cont (by positivity : 0 ≤ (n:ℝ)*T))
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right] at hx ⊢
    exact g.in_ball hx (by positivity)

theorem fix_phase (m : ℕ) (s : ℝ) (f : ℝ → State N) (hf : Continuous f)
    (he : f T = f 0) (h : ∀ β, ‖f β‖ ≤ g.ε) :
    ∃ β, ∀ z : Z N, R (s+g.θ (f β) m) (R β z) = z := by
  have ht := g.hT
  let A := fun β => s+g.θ (f β) m + β
  have h₁ : Continuous A := (continuous_const.add ((g.θ_cont m).comp_continuous hf
    (fun β => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h β)))).add continuous_id
  have h₂ : A T = A 0 + T := by unfold A; rw [he,add_zero]
  let k := ⌈A 0/T⌉
  have h₃ : (k:ℝ)*T ∈ Icc (A 0) (A T) := by
    refine ⟨(div_le_iff₀ ht).mp (Int.le_ceil _),?_⟩
    rw [h₂,← le_div_iff₀ ht,add_div,div_self ht.ne']
    exact (Int.ceil_lt_add_one _).le
  obtain ⟨β,-,hβ⟩ := intermediate_value_Icc ht.le h₁.continuousOn h₃
  refine ⟨β,fun z => ?_⟩
  have h₄ : Function.Periodic (fun b => R b z) T := by
    intro x
    change R (x+T) z = R x z
    rw [rotate_add q.crit,good_return q.crit g.good]
  rw [← rotate_add q.crit]
  change R (A β) z = z
  rw [hβ,h₄.int_mul_eq k,rotate_zero q.crit]

end Kdv.Proof.NormalForm.Regime
