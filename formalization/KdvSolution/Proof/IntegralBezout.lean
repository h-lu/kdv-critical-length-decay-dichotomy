module

public import KdvSolution.Proof.PrimitiveLifts
import all Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap

/-!
# Integrality of the symmetric map and its Bézout coefficients
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

structure Good (p : ℕ) (E : Curve) : Prop where
  a : Reg p E.a
  b : Reg p E.b
  c : Reg p E.c

variable {p : ℕ} [hp : Fact p.Prime] {E : Curve} {s : Triple}

lemma Good.A (h : Good p E) (hs : Prim3 p s) (i : Fin 3) : Reg p (E.A s i) := by
  obtain ⟨ha,hb,hc⟩ := h
  have h₀ := hs.reg 0
  have h₁ := hs.reg 1
  have h₂ := hs.reg 2
  fin_cases i <;> dsimp [Curve.A] <;> solve_reg

lemma Good.bs (h : Good p E) :
    Reg p E.W.b₂ ∧ Reg p E.W.b₄ ∧ Reg p E.W.b₆ ∧ Reg p E.W.b₈ := by
  obtain ⟨ha,hb,hc⟩ := h
  simp only [WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  exact ⟨by solve_reg,by solve_reg,by solve_reg,by solve_reg⟩

set_option maxHeartbeats 650000 in
lemma Good.coeff (h : Good p E) (hs : Prim3 p s) (i j : Fin 3) :
    Reg p ((E.W.addSubMapCoeff (i,j)).eval s) := by
  obtain ⟨ha,hb,hc,hd⟩ := h.bs
  have h₀ := hs.reg 0
  have h₁ := hs.reg 1
  have h₂ := hs.reg 2
  fin_cases i <;> fin_cases j <;>
    simp [WeierstrassCurve.addSubMapCoeff] <;> solve_reg

end Kdv.Proof.Kummer
