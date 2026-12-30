module

public import KdvSpec
public import KdvSolution.Proof.PeriodStep

/-!
# One-period state, trace and time-map comparison
The signatures are frozen. See the per-declaration proof inventory for verification status.
Haibo Lu, A sharp decay dichotomy for the Korteweg–de Vries equation at critical lengths.
Source revision 59d85fd7f6fe5fdc0cce71a5ebc0c2f0d336cfde.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv

/-- Lemma 3.1 and its differential residual, for every sufficiently long common period. -/
theorem one_period (N : ℕ) (hN : Critical N) :
    WithModel N fun m => Residual m ∧
      ∃ U : Flow (len N), Evolution U ∧ ∃ S : LinearFamily (len N) ℝ, Generates S ∧
        (∃ T, GoodPeriod N T) ∧ ∀ T, GoodPeriod N T →
        ∃ r > 0, ∃ C > 0, ∀ z : Z N, ∀ w : Stable N, ‖z‖ + ‖w‖ ≤ r →
          let u := U (W m z + (w : State N))
          ∃ y, Approximation m T z y ∧ StateEstimate m S T C z w u y ∧
            TraceEstimate m S T C z w u ∧ StepEstimate m S T C z w u y := by
  apply Proof.with_normal hN
  intro q
  refine ⟨q.residual,Proof.flow q.length,Proof.evolves q.length,Proof.semi q.crit,
    Proof.generation q.length ℝ,Proof.good q.crit,fun T hg => ?_⟩
  obtain ⟨r,hr,C,hC,h⟩ := q.step_control (Proof.good_pos q.crit hg)
  refine ⟨r,hr,4*C,by positivity,fun z w hz => ?_⟩
  obtain ⟨y,z',w',hs⟩ := h z w hz
  exact ⟨y,hs.estimates hC⟩

end Kdv
