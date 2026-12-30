module

public import KdvSpec
public import KdvSolution.Proof.Noncritical
public import KdvSolution.Proof.Dependence

/-!
# Linear estimate and global real energy solutions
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

/-- Lemma 2.1, real and complex, for all positive lengths. -/
theorem forced_linear (L : ℝ) (hL : 0 < L) : Forced L ℝ ∧ Forced L ℂ := by
  exact ⟨Proof.forced hL ℝ,Proof.forced hL ℂ⟩

/-- Proposition 2.2, including (2.4) and the joint state and trace dependence. -/
theorem global_energy (L : ℝ) (hL : 0 < L) :
    ∃ U : Flow L, Evolution U ∧ Balance U ∧ Dependence U := by
  exact ⟨Proof.flow hL, Proof.evolves hL, Proof.global_balance hL, Proof.dependence hL⟩

/-- The noncritical comparison in §1.1 for arbitrary positive lengths outside (1.2). -/
theorem noncritical (L : ℝ) (hL : 0 < L) (hout : ∀ N, Critical N → L ≠ len N) :
    (∃ S : LinearFamily L ℝ, Generates S ∧ ∃ t > 0, ‖S t‖ < 1) ∧
    ∃ U : Flow L, Evolution U ∧ ∃ ε > 0, ∃ C > 0, ∃ ω > 0,
      ∀ u₀, ‖u₀‖ ≤ ε → ∀ t ≥ 0, ‖U u₀ t‖ ≤ C * Real.exp (-ω*t) * ‖u₀‖ := by
  obtain ⟨T,hT,hl⟩ := Proof.stable_time hL hout
  exact ⟨⟨(Proof.maximal hL ℝ).S, Proof.generation hL ℝ, T, hT, hl⟩,
    Proof.flow hL, Proof.evolves hL, Proof.stable_ball hL hT hl⟩

/-- §1.1 and (5.4). The linearized time map is the actual generator semigroup. -/
theorem time_map_derivative (L : ℝ) (hL : 0 < L) :
    ∃ U : Flow L, Evolution U ∧ ∃ S : LinearFamily L ℝ, Generates S ∧
      ∀ t ≥ 0, HasFDerivAt (fun u₀ => U u₀ t) (S t) 0 := by
  exact ⟨Proof.flow hL, Proof.evolves hL, (Proof.maximal hL ℝ).S, Proof.generation hL ℝ,
    fun _ ht => Proof.flow_deriv hL ht⟩

end Kdv
