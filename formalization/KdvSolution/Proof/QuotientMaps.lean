module

public import KdvSolution.Proof.FirstDescent

/-!
# The two degree-three maps between the elliptic quotients
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

variable {E A B : Curve} {P Q : E.Pt} {U V : Lift} {m b c x y : ℚ}

lemma equation (h : E.W.Nonsingular x y) : y^2 = E.F (x,1) := by
  simpa [Curve.F] using (equation_iff x y).mp h.1

lemma point [E.W.IsElliptic] (h : y^2 = E.F (x,1)) : E.W.Nonsingular x y := by
  rw [← equation_iff_nonsingular,equation_iff]
  simpa [Curve.F] using h

lemma rep_some (h : E.W.Nonsingular x y) :
    Rep (WeierstrassCurve.Affine.Point.some x y h) (x,1) := rep_base _

lemma base_some (h : E.W.Nonsingular x y) :
    base (WeierstrassCurve.Affine.Point.some x y h) = (x,1) := by simp [base]

lemma Rep.eq_or_neg (h : Rep P U) (h' : Rep Q U) : P = Q ∨ P = -Q := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,he'⟩ := h'
  have hh := he.symm.trans he'
  cases P <;> cases Q
  · exact Or.inl rfl
  · simp [base,← zero_def,hb.symm] at hh
  · simp [base,← zero_def,ha] at hh
  · apply X_eq_iff.mp
    simp [base] at hh
    rw [← hh.2] at hh
    exact mul_left_cancel₀ ha hh.1

def cubicMap (u v w : ℚ) (U : Lift) : Lift :=
  (U.1^3+u*U.1^2*U.2+v*U.1*U.2^2+w*U.2^3,U.1^2*U.2)

def cubicSym (u v w : ℚ) (t : Triple) : Triple :=
  let s := t 0
  let r := t 1
  let z := t 2
  ![s^3+u*s^2*r+v*s*(r^2-2*s*z)+w*(r^3-3*s*r*z)+u^2*s^2*z+u*v*s*r*z+
    u*w*z*(r^2-2*s*z)+v^2*s*z^2+v*w*r*z^2+w^2*z^3,
    s^2*r+2*u*s^2*z+v*s*r*z+w*z*(r^2-2*s*z),s^2*z]

lemma map_sym (u v w : ℚ) (U V : Lift) :
    sym (cubicMap u v w U) (cubicMap u v w V) = cubicSym u v w (sym U V) := by
  funext i
  fin_cases i <;> dsimp [cubicMap,cubicSym,sym] <;> ring

def phi (m b : ℚ) := cubicMap (12*m^2) (12*m*b) (4*b^2)
def phiSym (m b : ℚ) := cubicSym (12*m^2) (12*m*b) (4*b^2)
def psi (m c : ℚ) (U : Lift) : Lift :=
  (U.1^3-36*m^2*U.1^2*U.2-36*m*c*U.1*U.2^2-12*c^2*U.2^3,9*U.1^2*U.2)

lemma phi_scale (m b a : ℚ) (U : Lift) : phi m b (a • U) = (a^3) • phi m b U := by
  ext <;> simp [phi,cubicMap] <;> ring

lemma psi_scale (m c a : ℚ) (U : Lift) : psi m c (a • U) = (a^3) • psi m c U := by
  ext <;> simp [psi] <;> ring

lemma phi_origin (m b : ℚ) : phi m b origin = origin := by simp [phi,cubicMap,origin]

lemma phi_ne (hb : b ≠ 0) (h : U ≠ 0) : phi m b U ≠ 0 := by
  intro he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp [phi,cubicMap] at h₁ h₂
  rcases h₂ with hx|hz
  · simp [hx,hb] at h₁
    exact h (Prod.ext hx h₁)
  · simp [hz] at h₁
    exact h (Prod.ext h₁ hz)

structure Isogenies (A B : Curve) (m b c : ℚ) : Prop where
  first : ∀ x, A.F (x,1) = x^3-3*(3*m*x+c)^2
  second : ∀ x, B.F (x,1) = x^3+(3*m*x+b)^2
  rel : c = 3*b-12*m^3
  bn : b ≠ 0
  cn : c ≠ 0
  triple : ∀ U, psi m c (phi m b U) = B.T U
  commute : ∀ t, phiSym m b (B.A t) = A.A (phiSym m b t)

end Kdv.Proof.Kummer
