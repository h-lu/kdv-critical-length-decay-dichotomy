module

public import KdvSpec
public import KdvSolution.Proof.SlowSamples
public import KdvSolution.Proof.Loss

/-!
# Two consecutive periods and the fixed-orbit coefficient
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

/-- §5.1 and (5.1). There are admissible periods, and any one of them works. -/
theorem two_period_loss (N : ℕ) (hN : Critical N) (test : DoubleTest N) :
    WithModel N fun m => ∃ U : Flow (len N), Evolution U ∧
      (∃ T, GoodPeriod N T) ∧ ∀ T, GoodPeriod N T → LossBounds m U T := by
  apply Proof.with_normal hN
  intro q
  exact ⟨Proof.flow q.length,Proof.evolves q.length,Proof.good hN,
    fun _ hg => q.loss test hg⟩

/-- (5.12), including the convergence criterion and both limiting bounds. -/
theorem slow_mean (N : ℕ) (hN : Critical N) (test : DoubleTest N) :
    WithModel N fun m => ∃ U : Flow (len N), Evolution U ∧
      ∃ lo hi, Extrema m lo hi ∧ (∃ T, GoodPeriod N T) ∧
        ∀ T, GoodPeriod N T → ∃ ε > 0, ∃ r > 0, Chart m ε r ∧
          ∀ u₀, ‖u₀‖ ≤ ε → ¬Fast (U u₀) → IndividualMean m T r lo hi (U u₀) := by
  apply Proof.with_normal hN
  intro q
  obtain ⟨lo,hi,he,-⟩ := q.extrema test
  refine ⟨q.U,Proof.evolves q.length,lo,hi,he,Proof.good hN,fun T hT => ?_⟩
  obtain ⟨g⟩ := q.regime test hT
  obtain ⟨d⟩ := g.tracking
  exact ⟨d.radius,d.radius_pos,g.r,by linarith [g.chart.gap,g.pos],
    (g.chart.restrict d.radius_pos d.radius_eps).chart,fun _ hu hf => d.individual he hu hf⟩

end Kdv
