module

public import KdvSpec
public import KdvSolution.Proof.SmallRadii

/-!
# Uniform constants through dimension three
Haibo Lu, A sharp decay dichotomy for the Korteweg–de Vries equation at critical lengths.
Source revision 59d85fd7f6fe5fdc0cce71a5ebc0c2f0d336cfde.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv

/-- Theorem 8.3, uniform constants in dimensions one and two, and §8.4 in dimension three.
The coefficient here is (6.7), the same supremum as in optimal_uniform. -/
theorem low_dimensional_optimum (N : ℕ) (hN : Critical N) (test : DoubleTest N)
    (hd : dim N ≤ 3) :
    WithCubic N fun _ _ C =>
      (dim N = 1 → C = 3) ∧
      (dim N = 2 → ∃ a, positive N = {a} ∧ 0 < δ N a ∧ C = oscillatory N a) ∧
      (dim N = 3 → ∃ a, positive N = {a} ∧ ThreeOptimum N a C) := by
  apply Proof.with_normal hN
  intro m
  refine ⟨m.Φ,m.radius,m.cubic,m.optimal test,m.radius_one test,?_,?_⟩
  · intro h
    obtain ⟨hs,ha⟩ := Proof.dim_two h
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp ha
    exact ⟨a,ha,Proof.delta_pos hN test (Proof.only_mode ha),m.radius_two test hs ha⟩
  intro h
  obtain ⟨hs,ha⟩ := Proof.dim_three h
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp ha
  exact ⟨a,ha,Proof.ActionFlow.three m test ha hs⟩

end Kdv
