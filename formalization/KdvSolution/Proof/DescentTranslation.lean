module

public import KdvSolution.Proof.ChordProduct

/-!
# Translating outside the subgroup of descent representatives
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

variable {E A B : Curve} {P Q : E.Pt} {U V : Lift} {m b c x y : ℚ}

def Reach (R T P : E.Pt) : Prop :=
  ∃ i j : ℤ, ∃ Q : E.Pt, P = i • R + j • T + 3 • Q

variable {R T : E.Pt}

lemma Reach.zero (R T : E.Pt) : Reach R T 0 := ⟨0,0,0,by simp⟩
lemma Reach.left (R T : E.Pt) : Reach R T R := ⟨1,0,0,by simp⟩
lemma Reach.right (R T : E.Pt) : Reach R T T := ⟨0,1,0,by simp⟩

lemma Reach.neg (h : Reach R T P) : Reach R T (-P) := by
  obtain ⟨i,j,Q,rfl⟩ := h
  refine ⟨-i,-j,-Q,?_⟩
  rw [neg_zsmul,neg_zsmul]
  simp only [three_nsmul]
  abel

lemma Reach.sub (h : Reach R T P) (h' : Reach R T Q) : Reach R T (P-Q) := by
  obtain ⟨i,j,V,rfl⟩ := h
  obtain ⟨k,l,W,rfl⟩ := h'
  refine ⟨i-k,j-l,V-W,?_⟩
  rw [sub_zsmul,sub_zsmul]
  simp only [three_nsmul]
  abel

lemma Reach.translate (h : Reach R T Q) (hp : ¬Reach R T P) : ¬ Reach R T (P+Q) := by
  intro he
  exact hp (by simpa using he.sub h)

lemma outside_x {u v : ℚ} {h₁ : E.W.Nonsingular x y} {h₂ : E.W.Nonsingular u v}
    (hh : ¬ Reach R T (Point.some _ _ h₁)) (hw : Reach R T (Point.some _ _ h₂)) : x ≠ u := by
  intro he
  rcases (X_eq_iff (h₁ := h₁) (h₂ := h₂)).mp he with hh'|hh'
  · exact hh (hh' ▸ hw)
  · rw [hh'] at hh; exact hh hw.neg

def Tagged (m b : ℚ) (P : E.Pt) (r : ℚ) : Prop :=
  ∃ x y : ℚ, ∃ h : E.W.Nonsingular x y, P = Point.some x y h ∧
    ∃ z : ℚ, y-(3*m*x+b) = r*z^3

variable {R' T' W : B.Pt} {u v r : ℚ}

lemma Isogenies.tag_step (hi : Isogenies A B m b c) (hT : ∃ w : ℚ,
    ∃ h : B.W.Nonsingular 0 w, T' = Point.some 0 w h)
    (hw : B.W.Nonsingular u v) (hW : Reach R' T' (Point.some _ _ hw)) (hv : v-(3*m*u+b) ≠ 0)
    (hp : ¬ Reach R' T' W) (ht : Tagged m b W r) :
    Tagged m b (W+Point.some _ _ hw) (r*(v-(3*m*u+b))) := by
  obtain ⟨x,y,hx,rfl,z,hz⟩ := ht
  obtain ⟨w,hh,ht⟩ := hT
  have h₀ : Reach R' T' (Point.some 0 w hh) := ht ▸ Reach.right R' T'
  have hne := outside_x hp hW
  have hnp := hW.translate hp
  rw [add_of_X_ne hne] at hnp ⊢
  obtain ⟨q,hq⟩ := hi.chord hx hw hne (outside_x hp h₀) hv (outside_x hnp h₀)
  refine ⟨_,_,_,rfl,z*q,?_⟩
  rw [hq,hz]
  ring

lemma Isogenies.tag_steps (hi : Isogenies A B m b c) (hT : ∃ w : ℚ,
    ∃ h : B.W.Nonsingular 0 w, T' = Point.some 0 w h)
    (hw : B.W.Nonsingular u v) (hW : Reach R' T' (Point.some _ _ hw)) (hv : v-(3*m*u+b) ≠ 0)
    (hp : ¬ Reach R' T' W) (ht : Tagged m b W r) (n : ℕ) :
    ¬ Reach R' T' (W+n • Point.some _ _ hw) ∧
    Tagged m b (W+n • Point.some _ _ hw) (r*(v-(3*m*u+b))^n) := by
  induction n with
  | zero => simpa using And.intro hp ht
  | succ n ih =>
    rw [succ_nsmul,← add_assoc,pow_succ,← mul_assoc]
    exact ⟨hW.translate ih.1,hi.tag_step hT hw hW hv ih.1 ih.2⟩

end Kdv.Proof.Kummer
