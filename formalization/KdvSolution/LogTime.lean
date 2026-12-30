module

public import KdvSpec
public import KdvSolution.Proof.LogPath

/-!
# Continuous-time reconstruction and slow dynamics in logarithmic time
Haibo Lu, A sharp decay dichotomy for the Korteweg–de Vries equation at critical lengths.
Source revision 59d85fd7f6fe5fdc0cce71a5ebc0c2f0d336cfde.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv

/-- (6.15), (6.21)–(6.23) and the interpolation at the end of §6.4. -/
theorem logarithmic_dynamics (N : ℕ) (hN : Critical N) (test : DoubleTest N) :
    WithModel N fun m => ∃ Φ, Cubic m Φ ∧
      ∃ U : Flow (len N), Evolution U ∧ (∃ T, GoodPeriod N T) ∧
        ∀ T, GoodPeriod N T → ∃ ε > 0, ∃ r > 0, Chart m ε r ∧
          ∀ u₀, ‖u₀‖ ≤ ε → ¬Fast (U u₀) → LogPath m Φ T r (U u₀) := by
  apply Proof.with_normal hN
  intro q
  refine ⟨q.Φ,q.cubic,q.U,Proof.evolves q.length,Proof.good hN,fun T hT => ?_⟩
  obtain ⟨g⟩ := q.regime test hT
  exact ⟨g.ε,g.pos,g.r,by linarith [g.chart.gap,g.pos],g.chart.chart,
    fun _ hu _ => g.log_path hu⟩

end Kdv
