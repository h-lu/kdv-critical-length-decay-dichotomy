module

public import KdvSpec
public import KdvSolution.Proof.Chart

/-!
# Homogeneous corrections, resonant projection and corrected coordinates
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

/-- (3.1)–(3.7). The mean normalizes the correction, even in the presence of resonances. -/
theorem polynomial_model (N : ℕ) (hN : Critical N) :
    WithModel N PolynomialModel := by
  exact Proof.with_normal hN (fun q => q.polynomial)

end Kdv
