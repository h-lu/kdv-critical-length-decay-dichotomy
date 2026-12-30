module

public import KdvSolution.Proof.ModelIdentities

/-!
# Rational preimages from the descent classes
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

variable {E A B : Curve} {P Q : E.Pt} {U V : Lift} {m b c x y : ℚ}

def Covers (A B : Curve) (m b : ℚ) : Prop :=
  ∀ P : A.Pt, ∃ Q : B.Pt, Rep P (phi m b (base Q))

lemma Isogenies.liftFirst [B.W.IsElliptic] (h : Isogenies A B m b c)
    {u v : ℚ} (hx : x=u^2+3*v^2) (hv : 3*m*x+c= -3*u^2*v+3*v^3) :
    ∃ Q : B.Pt, ∃ a : ℚ, a ≠ 0 ∧ phi m b (base Q) = a • ((x,1) : Lift) := by
  let q := u^2-(2*m-v)^2
  have hb : b= -(m+v)*q := by
    unfold q
    linear_combination hv/3 - m*hx - h.rel/3
  have hq : q ≠ 0 := fun he => h.bn (by rw [hb,he,mul_zero])
  have he : B.W.Nonsingular q (u*q) := by
    apply point
    rw [h.second,hb]
    unfold q
    ring
  refine ⟨Point.some _ _ he,q^2,pow_ne_zero _ hq,?_⟩
  rw [base_some,hb,hx]
  ext <;> simp [phi,cubicMap,q]; ring

lemma Isogenies.cover [B.W.IsElliptic] (h : Isogenies A B m b c) {a d : ℤ}
    (ha : (a:ℚ) = 3*m) (hd : (d:ℚ) = c)
    (hab : (a=3 ∧ d= -3) ∨ (a=9 ∧ d= -36)) :
    Covers A B m b := by
  intro P
  cases P with
  | zero =>
    refine ⟨0,?_⟩
    change Rep (0 : A.Pt) (phi m b origin)
    rw [phi_origin]
    exact rep_zero _
  | some x y he =>
    have hy := equation he
    rw [h.first,← ha,← hd] at hy
    obtain ⟨u,v,hx,hv⟩ := Eis.first_descent hab hy
    rw [ha,hd] at hv
    obtain ⟨Q,z,hz,ht⟩ := h.liftFirst hx hv
    exact ⟨Q,z,hz,by rw [base_some,ht]⟩

lemma cover2 : Covers A2 B2 1 3 := iso2.cover (a := 3) (d := -3)
    (by norm_num) (by norm_num) (.inl ⟨rfl,rfl⟩)

lemma cover3 : Covers A3 B3 3 96 := iso3.cover (a := 9) (d := -36)
    (by norm_num) (by norm_num) (.inr ⟨rfl,rfl⟩)

lemma split_components {z : ℚ} (hx : x ≠ 0) (hy : y^2=x^3+(3*m*x+b)^2)
    (hz : y-(3*m*x+b)=z^3) : ∃ u v : ℚ, x=u^2-v^2 ∧ 3*m*x+b= -3*u^2*v-v^3 := by
  have he : (y+(3*m*x+b))*z^3=x^3 := by rw [← hz,← sq_sub_sq]; linear_combination hy
  have hn : z ≠ 0 := by
    intro hh
    simp [hh] at he
    exact pow_ne_zero 3 hx he.symm
  let w := x/z
  have hw : w^3 = y+(3*m*x+b) := by
    unfold w
    rw [div_pow,← he, mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
  have hw' : w*z=x := div_mul_cancel₀ _ hn
  refine ⟨(z+w)/2,(z-w)/2,?_,?_⟩
  · linear_combination -hw'
  · linear_combination -hw/2 - hz/2

lemma Isogenies.liftSecond [A.W.IsElliptic] (h : Isogenies A B m b c)
    {z : ℚ} (he : B.W.Nonsingular x y) (hx : x ≠ 0) (hz : y-(3*m*x+b)=z^3) :
    ∃ P : A.Pt, Rep (Point.some x y he) (psi m c (base P)) := by
  have hy := equation he
  rw [h.second] at hy
  obtain ⟨u,v,hu,hv⟩ := split_components hx hy hz
  let q := 9*u^2+3*(2*m-v)^2
  have hc : c= -(m+v)*q := by
    unfold q
    linear_combination h.rel + 3*hv - 9*m*hu
  have hq : q ≠ 0 := fun hq => h.cn (by rw [hc,hq,mul_zero])
  have hd : A.W.Nonsingular q (3*u*q) := by
    apply point
    rw [h.first,hc]
    unfold q
    ring
  refine ⟨Point.some _ _ hd,9*q^2,by positivity,?_⟩
  rw [base_some,base_some,hc]
  ext <;> simp [psi,hu,q]; ring

lemma Isogenies.triple_point [A.W.IsElliptic] (h : Isogenies A B m b c)
    (hφ : Covers A B m b) {z : ℚ} (he : B.W.Nonsingular x y)
    (hx : x ≠ 0) (hz : y-(3*m*x+b)=z^3) :
    ∃ Q : B.Pt, Point.some x y he = 3 • Q := by
  obtain ⟨P,hP⟩ := h.liftSecond he hx hz
  obtain ⟨Q,a,ha,hQ⟩ := hφ P
  have hr := hP.smul (pow_ne_zero 3 ha)
  rw [← psi_scale,← hQ,h.triple] at hr
  rcases hr.eq_or_neg (rep_base Q).tri with hq|hq
  · exact ⟨Q,hq⟩
  · exact ⟨-Q,by rw [hq]; simp [three_nsmul]⟩

end Kdv.Proof.Kummer
