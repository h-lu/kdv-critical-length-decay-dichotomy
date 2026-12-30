module

public import KdvSolution.Proof.Intervals

/-!
# Homogeneous coordinates for the two elliptic quotients in Appendix A
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

/-- Coefficients in the chart y² = x³ + ax² + bx + c. -/
structure Curve where
  a : ℚ
  b : ℚ
  c : ℚ

abbrev Curve.W (E : Curve) : WeierstrassCurve.Affine ℚ := ⟨0,E.a,0,E.b,E.c⟩
abbrev Curve.Pt (E : Curve) := E.W.Point
abbrev Lift := ℚ × ℚ
abbrev Triple := Fin 3 → ℚ

def origin : Lift := (1,0)

def sym (U V : Lift) : Triple := ![U.1*V.1,U.1*V.2+U.2*V.1,U.2*V.2]

def Curve.A (E : Curve) (s : Triple) : Triple :=
  ![s 0 ^ 2 - 2*E.b*s 0*s 2 - 4*E.c*s 1*s 2 + (E.b^2-4*E.a*E.c)*s 2^2,
    2*s 1*s 0 + 4*E.a*s 0*s 2 + 2*E.b*s 1*s 2 + 4*E.c*s 2^2,
    s 1 ^ 2 - 4*s 0*s 2]

def Curve.F (E : Curve) (U : Lift) : ℚ :=
  U.1^3+E.a*U.1^2*U.2+E.b*U.1*U.2^2+E.c*U.2^3

def Curve.Fx (E : Curve) (U : Lift) : ℚ := 3*U.1^2+2*E.a*U.1*U.2+E.b*U.2^2

def Curve.J (E : Curve) (U : Lift) : ℚ :=
  4*E.F U*(3*U.1+E.a*U.2)-E.Fx U^2

def Curve.D (E : Curve) (U : Lift) : Lift :=
  (U.1^4-2*E.b*U.1^2*U.2^2-8*E.c*U.1*U.2^3+(E.b^2-4*E.a*E.c)*U.2^4,4*U.2*E.F U)

def Curve.T (E : Curve) (U : Lift) : Lift :=
  (U.1*E.J U^2-8*E.F U*E.Fx U*E.J U+64*E.F U^3,U.2*E.J U^2)

def base {E : Curve} (P : E.Pt) : Lift := (P.xRep 0,P.xRep 1)

def Rep {E : Curve} (P : E.Pt) (U : Lift) : Prop := ∃ t : ℚ, t ≠ 0 ∧ U = t • base P

variable {E : Curve} {P Q : E.Pt} {U V : Lift}

lemma rep_base (P : E.Pt) : Rep P (base P) := ⟨1,one_ne_zero,by simp⟩

lemma rep_zero (E : Curve) : Rep (0 : E.Pt) origin := rep_base _

lemma Rep.neg (h : Rep P U) : Rep (-P) U := by
  simpa [Rep,base] using h

lemma Rep.ne (h : Rep P U) : U ≠ 0 := by
  obtain ⟨t,ht,rfl⟩ := h
  refine smul_ne_zero ht ?_
  intro he
  apply P.xRep_ne_zero
  funext i
  fin_cases i
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

lemma Rep.scale (h : Rep P U) (hv : Rep P V) : ∃ t : ℚ, t ≠ 0 ∧ U = t • V := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := hv
  exact ⟨x/y,div_ne_zero hx hy,by rw [smul_smul,div_mul_cancel₀ _ hy]⟩

lemma sym_scale (x y : ℚ) (U V : Lift) : sym (x • U) (y • V) = (x*y) • sym U V := by
  funext i
  fin_cases i <;> simp [sym] <;> ring

lemma sym_inj (hv : V ≠ 0) : Function.Injective (fun U => sym U V) := by
  intro U W h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  dsimp [sym] at h0 h1 h2
  by_cases hx : V.1 = 0
  · have hz : V.2 ≠ 0 := fun hz => hv (Prod.ext hx hz)
    rw [hx,mul_zero,mul_zero,add_zero,add_zero] at h1
    exact Prod.ext (mul_right_cancel₀ hz h1) (mul_right_cancel₀ hz h2)
  · have he := mul_right_cancel₀ hx h0
    rw [he] at h1
    exact Prod.ext he (mul_right_cancel₀ hx (add_left_cancel h1))

lemma Curve.A_eq (E : Curve) (s : Triple) :
    E.A s = fun i => (E.W.addSubMap i).eval s := by
  funext i
  fin_cases i <;> simp [A,WeierstrassCurve.addSubMap,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  ring

lemma Curve.A_scale (E : Curve) (x : ℚ) (s : Triple) : E.A (x • s) = (x^2) • E.A s := by
  funext i
  fin_cases i <;> simp [A] <;> ring

lemma sym_step {S : Lift} (hu : Rep P U) (hv : Rep Q V) (hs : Rep (P-Q) S) :
    ∃ R, Rep (P+Q) R ∧ sym R S = E.A (sym U V) := by
  obtain ⟨x,hx,rfl⟩ := hu
  obtain ⟨y,hy,rfl⟩ := hv
  obtain ⟨z,hz,rfl⟩ := hs
  obtain ⟨t,ht,he⟩ := P.sym2x_add_sub_eq_addSubMap_sym2x Q
  have hb (R S : E.Pt) : sym (base R) (base S) = R.sym2x S := WeierstrassCurve.Affine.Point.sym2x_eq.symm
  refine ⟨_,⟨(x*y)^2*t/z,by positivity,rfl⟩,?_⟩
  rw [sym_scale,sym_scale,E.A_scale,hb,hb,E.A_eq,← he,smul_smul,div_mul_cancel₀ _ hz]

end Kdv.Proof.Kummer
