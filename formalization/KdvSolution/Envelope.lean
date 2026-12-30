module

public import KdvSpec
public import KdvSolution.Proof.FixedInput

/-!
# The optimal uniform coefficient and rescaled solution sets
Haibo Lu, A sharp decay dichotomy for the Korteweg–de Vries equation at critical lengths.
Source revision 59d85fd7f6fe5fdc0cce71a5ebc0c2f0d336cfde.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv

/-- Theorem 6.3, (6.17)–(6.18) and (1.6), including the fixed-input statement.
The model, cubic flow and positive coefficient are the same for all radii and times. -/
theorem optimal_uniform (N : ℕ) (hN : Critical N) (test : DoubleTest N) :
    WithCubic N fun m Φ C =>
      ∃ U : Flow (len N), Evolution U ∧ Envelope U Φ C ∧ FixedInput m U Φ := by
  apply Proof.with_normal hN
  intro q
  obtain ⟨T,hT⟩ := Proof.good hN
  obtain ⟨g⟩ := q.regime test hT
  exact ⟨q.Φ,q.radius,q.cubic,q.optimal test,q.U,Proof.evolves q.length,
    g.envelope,Proof.NormalForm.Regime.fixed_input q test⟩

end Kdv
