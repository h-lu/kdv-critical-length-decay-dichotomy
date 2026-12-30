module

public import KdvSolution.Proof.TrialEuler

/-!
# Continuity of each reconstructed coordinate as a function of the input sequence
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
variable {H B : ℝ} {x : Z N} {d : ℝ × Stable N}
variable {V : Type} [TopologicalSpace V] {S : Set V} {f : V → Z N} {p : V → ℝ × Stable N}

theorem stable_cont : ContinuousOn g.wc (Metric.closedBall 0 g.ε) := by
  suffices LipschitzOnWith 4 g.wc (Metric.closedBall 0 g.ε) from this.continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [Metric.mem_closedBall,dist_zero_right] at hu hv
  rw [dist_eq_norm,dist_eq_norm]
  push_cast
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans (g.coord_dist hu hv)

theorem node_cont (T : ℝ) (n : ℕ) (hf : ContinuousOn f S) (hp : ContinuousOn p S) :
    ContinuousOn (fun v => node T n (f v) (p v)) S :=
  ((R_joint N).comp_continuousOn (hp.fst.prodMk hf)).const_smul (Real.sqrt (n*T))⁻¹

theorem state_cont (q : NormalForm N) (T : ℝ) (n : ℕ) (hf : ContinuousOn f S)
    (hp : ContinuousOn p S) : ContinuousOn (fun v => state q T n (f v) (p v)) S := by
  have hw : Continuous (Kdv.W q.m) := continuous_iff_continuousAt.mpr
    (fun z => (q.W_analytic z).continuousAt)
  exact (hw.comp_continuousOn (node_cont T n hf hp)).add
    (continuous_subtype_val.comp_continuousOn hp.snd)

theorem node_outputs_cont (hf : ContinuousOn f S) (hp : ContinuousOn p S)
    (hi : ∀ v ∈ S, g.Inside H ε n (f v) (p v)) :
    ContinuousOn (fun v => g.advance n (f v) (p v)) S ∧
    ContinuousOn (fun v => g.output n (f v) (p v)) S := by
  have h1 : ContinuousOn (fun v => forward q T n (f v) (p v)) S := by
    apply (g.data_cont g.hT.le).comp' (state_cont q T n hf hp)
    intro v hv
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hi v hv).internal
  have h2 : MapsTo (fun v => forward q T n (f v) (p v)) S (Metric.closedBall 0 g.ε) := by
    intro v hv
    rw [Metric.mem_closedBall,dist_zero_right]
    exact g.in_ball (hi v hv).internal g.hT.le
  have h3 : ContinuousOn (fun v => (g.advance n (f v) (p v)).1) S :=
    hp.fst.add ((shift_cont (q := q) (T := T)).comp_continuousOn (node_cont T n hf hp))
  exact ⟨h3.prodMk (g.stable_cont.comp' h1 h2),
    ((R_joint N).comp_continuousOn (h3.neg.prodMk (g.coord_cont.comp' h1 h2))).const_smul
      (Real.sqrt ((n+1:ℕ)*T))⟩

end Kdv.Proof.NormalForm.Regime
