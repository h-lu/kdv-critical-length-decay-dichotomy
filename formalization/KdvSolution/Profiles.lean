module

public import KdvSpec
public import KdvSolution.Proof.ContinuousProfile

/-!
# Realization of rotating profiles by exact PDE solutions
Haibo Lu, A sharp decay dichotomy for the Korteweg–de Vries equation at critical lengths.
Source revision 59d85fd7f6fe5fdc0cce71a5ebc0c2f0d336cfde.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv

/-- Theorem 7.1, including neutral and unstable directions, with no spectral side condition. -/
theorem rotating_profiles (N : ℕ) (hN : Critical N) (test : DoubleTest N) :
    WithModel N fun m => ∃ U : Flow (len N), Evolution U ∧
      ∀ A, Symmetry m A → ∀ h : Z N, h ≠ 0 → F m h = A h →
        ∀ ε > 0, ∃ u₀ : State N, 0 < ‖u₀‖ ∧ ‖u₀‖ < ε ∧ Rotating A h (U u₀) := by
  apply Proof.with_normal hN
  intro q
  obtain ⟨T,hT⟩ := Proof.good hN
  obtain ⟨g⟩ := q.regime test hT
  exact ⟨q.U,Proof.evolves q.length,fun _ ha _ hn hh _ hε => g.rotating ha hn hh hε⟩

end Kdv
