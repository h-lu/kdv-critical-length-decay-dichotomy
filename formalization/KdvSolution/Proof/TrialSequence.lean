module

public import KdvSolution.Proof.TrialContinuity

/-!
# Prescribed amplitudes at all large indices with exact phase and stable recursions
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

def Allowed (M H ε B C : ℝ) (n : ℕ) : Prop :=
  ∀ x : Z N, ‖x‖ ≤ M → ∀ d : ℝ × Stable N, (n:ℝ)^2 * ‖d.2‖ ≤ B →
    g.Inside H ε n x d ∧ ((n+1:ℕ):ℝ)^2 * ‖(g.advance n x d).2‖ ≤ B ∧
      ‖g.output n x d - x - (n:ℝ)⁻¹ • F q.m x‖ ≤ C / (n * Real.sqrt n)

theorem allowed_late (hm : 0 ≤ M) (hε : 0 < ε) :
    ∃ H > 0, ∃ B > 0, ∃ C, ∀ᶠ n : ℕ in atTop, g.Allowed M H ε B C n := by
  obtain ⟨H,hH,h⟩ := g.uniform_small hm hε
  let B := 6 * (1024*g.C*H^4)
  have hp := g.positive
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨C,hC⟩ := g.output_bound hm H ε B
  refine ⟨H,hH,B,hb,C,?_⟩
  filter_upwards [h B] with n hn
  intro x hx d hd
  have hi := hn x hx d hd
  exact ⟨hi,hi.stable le_rfl hd,hC n x d hi hx hd⟩

def guide (m : ℕ) (X : ℕ → Z N) : ℕ → ℝ × Stable N
  | 0 => 0
  | j+1 => g.advance (m+j) (X j) (guide m X j)

theorem guide_next (m : ℕ) (X : ℕ → Z N) (j : ℕ) :
    g.guide m X (j+1) = g.advance (m+j) (X j) (g.guide m X j) := by rw [guide]

variable {V : Type} [TopologicalSpace V] {S : Set V} {U : V → ℕ → Z N}

theorem guide_bounds (hb : 0 < B) (ha : ∀ j, g.Allowed M H ε B C (m+j))
    (hc : ∀ j, ContinuousOn (fun v => U v j) S) (hu : ∀ j, ∀ v ∈ S, ‖U v j‖ ≤ M)
    (j : ℕ) : ContinuousOn (fun v => g.guide m (U v) j) S ∧
      ∀ v ∈ S, ((m+j:ℕ):ℝ)^2 * ‖(g.guide m (U v) j).2‖ ≤ B := by
  induction j with
  | zero =>
    simp only [guide]
    exact ⟨continuousOn_const,fun _ _ => by simpa using hb.le⟩
  | succ j ih =>
    simp only [guide_next]
    exact ⟨(g.node_outputs_cont (hc j) ih.1 (fun v hv =>
      (ha j _ (hu j v hv) _ (ih.2 v hv)).1)).1,
      fun v hv => (ha j _ (hu j v hv) _ (ih.2 v hv)).2.1⟩

theorem guide_output (hb : 0 < B) (ha : ∀ j, g.Allowed M H ε B C (m+j))
    (hc : ∀ j, ContinuousOn (fun v => U v j) S) (hu : ∀ j, ∀ v ∈ S, ‖U v j‖ ≤ M)
    (j : ℕ) :
    ContinuousOn (fun v => g.output (m+j) (U v j) (g.guide m (U v) j)) S ∧
    ∀ v ∈ S, g.Inside H ε (m+j) (U v j) (g.guide m (U v) j) ∧
      ‖g.output (m+j) (U v j) (g.guide m (U v) j) - U v j -
        ((m+j:ℕ):ℝ)⁻¹ • F q.m (U v j)‖ ≤ C / ((m+j:ℕ)*Real.sqrt (m+j:ℕ)) := by
  obtain ⟨hp,hd⟩ := g.guide_bounds hb ha hc hu j
  have hi (v) (hv : v ∈ S) := ha j _ (hu j v hv) _ (hd v hv)
  exact ⟨(g.node_outputs_cont (hc j) hp fun v hv => (hi v hv).1).2,
    fun v hv => ⟨(hi v hv).1,(hi v hv).2.2⟩⟩

end Kdv.Proof.NormalForm.Regime
