module

public import KdvSolution.Proof.DescentTranslation

/-!
# Descent modulo three on the split quotient
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

variable {E A B : Curve} {P Q : E.Pt} {U V : Lift} {m b c x y : ℚ}

lemma Isogenies.descent [A.W.IsElliptic] (hi : Isogenies A B m b c) (hc : Covers A B m b)
    {a d : ℤ} (ha : (a:ℚ)=3*m) (hd : (d:ℚ)=b) (hb : d ∣ 2^5*3)
    {u v w : ℚ} (hr : B.W.Nonsingular u v) (ht : B.W.Nonsingular 0 w)
    (hv : v-(3*m*u+b) ≠ 0) (hw : w-(3*m*0+b) ≠ 0)
    (hg : Generate (v-(3*m*u+b)) (w-(3*m*0+b))) (P : B.Pt) :
    Reach (Point.some u v hr) (Point.some 0 w ht) P := by
  cases P with
  | zero => exact Reach.zero _ _
  | some x y he =>
    by_contra hn
    let R : B.Pt := Point.some u v hr
    let T : B.Pt := Point.some 0 w ht
    have ht' : ∃ t : ℚ, ∃ h : B.W.Nonsingular 0 t, T = Point.some _ _ h := ⟨w,ht,rfl⟩
    have hx := outside_x hn (Reach.right R T)
    have hf := equation he
    rw [hi.second,← ha,← hd] at hf
    obtain ⟨k,l,q,hq⟩ := class_factor hb hx hf hg
    rw [ha,hd] at hq
    have h₀ : Tagged m b (Point.some _ _ he) (y-(3*m*x+b)) := ⟨x,y,he,rfl,1,by ring⟩
    obtain ⟨hn',h'⟩ := hi.tag_steps ht' hr (Reach.left R T) hv hn h₀ k
    obtain ⟨hn'',X,Y,hX,hP,z,hz⟩ := hi.tag_steps ht' ht (Reach.right R T) hw hn' h' l
    rw [hP] at hn''
    rw [hq,← mul_pow] at hz
    obtain ⟨Q,hQ⟩ := hi.triple_point hc hX (outside_x hn'' (Reach.right R T)) hz
    exact hn'' ⟨0,0,Q,by simpa using hQ⟩

lemma Rep.zero_of_z (h : Rep P U) (hz : U.2 = 0) : P = 0 := by
  have hx : U.1 ≠ 0 := fun hx => h.ne (Prod.ext hx hz)
  have hu : Rep (0:E.Pt) U := ⟨U.1,hx,by ext <;> simp [base,hz]⟩
  simpa using h.eq_or_neg hu

lemma three_torsion (h : E.b^2 = 4*E.a*E.c) (ht : E.W.Nonsingular 0 y) :
    (3:ℕ) • Point.some 0 y ht = 0 := by
  apply (rep_some ht).tri.zero_of_z
  simp [Curve.T,Curve.J,Curve.F,Curve.Fx,h]
  ring

lemma des2 {r : B2.W.Nonsingular (-3/4) (3/8)} {t : B2.W.Nonsingular 0 (-3)} (P : B2.Pt) :
    Reach (Point.some _ _ r) (Point.some _ _ t) P := by
  apply iso2.descent cover2 (a := 3) (d := 3) (by norm_num) (by norm_num)
    (by decide) r t (by norm_num) (by norm_num)
  norm_num
  simpa [neg_div] using classes2

lemma des3 {r : B3.W.Nonsingular (-8) 8} {t : B3.W.Nonsingular 0 (-96)} (P : B3.Pt) :
    Reach (Point.some _ _ r) (Point.some _ _ t) P := by
  apply iso3.descent cover3 (a := 9) (d := 96) (by norm_num) (by norm_num)
    (by decide) r t (by norm_num) (by norm_num)
  norm_num
  exact classes3

end Kdv.Proof.Kummer
