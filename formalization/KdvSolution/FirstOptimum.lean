module

public import KdvSpec
public import KdvSolution.FirstMixed
public import KdvSolution.Proof.SmallRadii
public import KdvSolution.Proof.SharpUniform

/-!
# The unconditional uniform optimum at 14π
Haibo Lu, A sharp decay dichotomy for the Korteweg–de Vries equation at critical lengths.
Source revision 59d85fd7f6fe5fdc0cce71a5ebc0c2f0d336cfde.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv

/-- §§8.4–9. The oscillatory value is the actual uniform optimum at the first mixed length. -/
theorem first_uniform :
    len 147 = 14 * π ∧ DoubleTest 147 ∧
    WithCubic 147 fun _ Φ C =>
      C = oscillatory 147 (11,2) ∧
      ∃ U : Flow (len 147), Evolution U ∧ Envelope U Φ C := by
  have ha := Proof.Ball.first_positive
  have hs : Stationary 147 := first_mixed.2.2.1.2
  have hcrit {N : ℕ} (h : Stationary N) : Critical N := h.elim fun i hi => ⟨i,hi.1⟩
  have hN := hcrit hs
  have test := first_mixed.2.2.2.2.2.1
  refine ⟨first_mixed.1,test,?_⟩
  apply Proof.with_normal hN
  intro m
  obtain ⟨T,hT⟩ := Proof.good hN
  obtain ⟨g⟩ := m.regime test hT
  have hm := Proof.ActionFlow.three m test ha hs
  have hc := (hm.2.2.2.2.1 first_enclosures.2.2.1.le).1
  exact ⟨m.Φ,m.radius,m.cubic,m.optimal test,hc,m.U,Proof.evolves m.length,g.envelope⟩

end Kdv
