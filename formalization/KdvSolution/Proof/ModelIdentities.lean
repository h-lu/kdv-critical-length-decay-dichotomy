module

public import KdvSolution.Proof.QuotientMaps

/-!
# Composition and compatibility of the two degree-three maps
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

set_option maxHeartbeats 1000000 in
lemma iso2 : Isogenies A2 B2 1 3 (-3) := by
  refine ⟨?_,?_,by norm_num,by norm_num,by norm_num,?_,?_⟩
  · intro x; dsimp [A2,Curve.F]; ring
  · intro x; dsimp [B2,Curve.F]; ring
  · intro U
    ext <;> dsimp [B2,Curve.T,Curve.J,Curve.F,Curve.Fx,phi,cubicMap,psi] <;> ring
  · intro t
    funext i
    fin_cases i <;> dsimp [A2,B2,Curve.A,phiSym,cubicSym] <;> ring

set_option maxHeartbeats 1000000 in
lemma iso3 : Isogenies A3 B3 3 96 (-36) := by
  refine ⟨?_,?_,by norm_num,by norm_num,by norm_num,?_,?_⟩
  · intro x; dsimp [A3,Curve.F]; ring
  · intro x; dsimp [B3,Curve.F]; ring
  · intro U
    ext <;> dsimp [B3,Curve.T,Curve.J,Curve.F,Curve.Fx,phi,cubicMap,psi] <;> ring
  · intro t
    funext i
    fin_cases i <;> dsimp [A3,B3,Curve.A,phiSym,cubicSym] <;> ring

end Kdv.Proof.Kummer
