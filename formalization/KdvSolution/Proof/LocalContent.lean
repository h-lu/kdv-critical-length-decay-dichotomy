module

public import KdvSolution.Proof.IntegralBezout

/-!
# Content change bounded by the discriminant
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

variable {p : ℕ} [hp : Fact p.Prime] {E : Curve} [E.W.IsElliptic] {s t : Triple} {x y : ℚ}

lemma bezout (E : Curve) [E.W.IsElliptic] (s : Triple) (i : Fin 3) :
    ∑ j, (E.W.addSubMapCoeff (i,j)).eval s * (E.A s j) = E.W.Δ * s i ^ 4 := by
  have he := E.W.addSubMapCoeff_condition s i
  simp only [MvPolynomial.eval_mul,MvPolynomial.eval_C,mul_assoc] at he
  rw [← Finset.mul_sum,Units.inv_mul_eq_iff_eq_mul,WeierstrassCurve.coe_Δ'] at he
  rw [E.A_eq]
  exact he

lemma Good.scale_bounds (h : Good p E) (hs : Prim3 p s) (ht : Prim3 p t) (hx : x ≠ 0)
    (hy : y ≠ 0) (he : y • t = x • E.A s) :
    padicValRat p x ≤ padicValRat p y ∧
    padicValRat p y ≤ padicValRat p x + padicValRat p E.W.Δ := by
  have hxy (i : Fin 3) : y * t i = x * E.A s i := congrFun he i
  constructor
  · obtain ⟨i,hi⟩ := ht.unit
    apply (pnorm_le_iff hy hx).mp
    have hn := congrArg (padicNorm p) (hxy i)
    rw [padicNorm.mul,padicNorm.mul,show padicNorm p (t i) = 1 from hi,mul_one] at hn
    rw [hn]
    exact mul_le_of_le_one_right (padicNorm.nonneg _) (h.A hs i)
  · obtain ⟨i,hi⟩ := hs.unit
    have hd : E.W.Δ ≠ 0 := E.W.Δ'.ne_zero
    rw [← padicValRat.mul hx hd]
    apply (pnorm_le_iff (mul_ne_zero hx hd) hy).mp
    have hm : padicNorm p ((x*E.W.Δ)*s i^4) ≤ padicNorm p y := by
      rw [mul_assoc,← bezout,Finset.mul_sum]
      apply padicNorm.sum_le Finset.univ_nonempty
      intro j _
      rw [mul_left_comm,← hxy,padicNorm.mul,padicNorm.mul]
      exact (mul_le_of_le_one_left (mul_nonneg (padicNorm.nonneg _) (padicNorm.nonneg _))
        (h.coeff hs i j)).trans (mul_le_of_le_one_right (padicNorm.nonneg _) (ht.reg j))
    rwa [padicNorm.mul,show padicNorm p (s i ^ 4) = 1 from hi.pow _,mul_one] at hm

lemma Good.content (h : Good p E) {U V R S : Lift}
    (hu : U ≠ 0) (hv : V ≠ 0) (hr : R ≠ 0) (hs : S ≠ 0)
    (he : sym R S = E.A (sym U V)) :
    2*(ord p U+ord p V) ≤ ord p R+ord p S ∧
    ord p R+ord p S ≤ 2*(ord p U+ord p V)+padicValRat p E.W.Δ := by
  obtain ⟨u,U',hu',hu₁,rfl,eu⟩ := normalized p hu
  obtain ⟨v,V',hv',hv₁,rfl,ev⟩ := normalized p hv
  obtain ⟨r,R',hr',hr₁,rfl,er⟩ := normalized p hr
  obtain ⟨s,S',hs',hs₁,rfl,es⟩ := normalized p hs
  rw [sym_scale,sym_scale,E.A_scale] at he
  have H := h.scale_bounds (hu₁.sym hv₁) (hr₁.sym hs₁) (by positivity) (by positivity) he
  rw [padicValRat.pow,padicValRat.mul hu' hv',padicValRat.mul hr' hs'] at H
  rw [eu,ev,er,es]
  exact H

lemma Good.dup (h : Good p E) (hd : PU p E.W.Δ) {P : E.Pt} {U : Lift} (hu : Rep P U) :
    ord p (E.D U) = 4*ord p U := by
  have H := h.content hu.ne hu.ne hu.dup.ne (rep_zero E).ne (E.D_sym U)
  rw [hd.val,(Prim.origin p).ord] at H
  omega

end Kdv.Proof.Kummer
