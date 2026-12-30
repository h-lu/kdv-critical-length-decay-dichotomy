module

public import KdvSolution.Proof.HeightDescent

/-!
# Rational dependence on a fixed point by finite bounded descent
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

variable {E A B : Curve} {P Q : E.Pt} {U V : Lift} {m b c x y : ℚ}

variable {R T : E.Pt}

lemma repeated_descent {a b i j : ℤ}
    (hi : P = a • R + i • Q) (hj : P = b • R + j • Q) :
    (j-i) • P = (j*a-i*b) • R := by
  rw [sub_zsmul,sub_zsmul,mul_zsmul,mul_zsmul]
  conv_lhs =>
    lhs
    rw [hi,zsmul_add]
  conv_lhs =>
    rhs
    rw [hj,zsmul_add]
  rw [smul_comm j i]
  abel

lemma dependence [E.W.IsElliptic] (ht : (3:ℕ) • T = 0) (hd : ∀ P, Reach R T P) (P : E.Pt) :
    Dependent P R := by
  let X := (3:ℕ) • P
  let S := (3:ℕ) • R
  obtain ⟨M,hm,hM⟩ := height_bound S X
  let F := {Y : E.Pt | Y.naiveHeight ≤ M}
  have hf : F.Finite := finite_naiveHeight_le E.W _
  let : Fintype F := hf.fintype
  have it (n : ℕ) : ∃ V : E.Pt, (3:ℕ) • V ∈ F ∧
      ∃ a : ℤ, X = a • S + (3:ℤ)^n • ((3:ℕ) • V) := by
    induction n with
    | zero => exact ⟨P,hm,0,by simp [X]⟩
    | succ n ih =>
      obtain ⟨V,hV,a,ha⟩ := ih
      obtain ⟨i,hi,hi',U,he⟩ := (hd V).reduce ht
      refine ⟨U,hM _ _ i hi hi' hV he,a+3^n*i,?_⟩
      rw [ha,he,zsmul_add,pow_succ,mul_zsmul,add_zsmul,mul_zsmul,add_assoc]
      norm_num [S]
      rw [← natCast_zsmul ((3:ℕ) • U) 3]
      rfl
  choose V hv a ha using it
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨_,hv n⟩ : F))
  have hh : (3:ℕ) • V i = (3:ℕ) • V j := congrArg Subtype.val he
  have hn : (3:ℤ)^i ≠ 3^j := (pow_right_strictMono₀ (by decide : (1:ℤ)<3)).injective.ne hij
  have h₁ := ha i
  rw [hh] at h₁
  have hg := repeated_descent h₁ (ha j)
  unfold X S at hg
  rw [← natCast_zsmul P 3,← natCast_zsmul R 3,← mul_zsmul,← mul_zsmul] at hg
  exact dep_integer (mul_ne_zero (sub_ne_zero.mpr hn.symm) (by norm_num)) hg

lemma rank2 {r : B2.W.Nonsingular (-3/4) (3/8)} (P : B2.Pt) :
    Dependent P (Point.some _ _ r) := by
  have ht : B2.W.Nonsingular 0 (-3) := point (by norm_num [B2,Curve.F])
  exact dependence (three_torsion (by norm_num [B2]) ht) (des2 (r := r) (t := ht)) P

lemma rank3 {r : B3.W.Nonsingular (-8) 8} (P : B3.Pt) :
    Dependent P (Point.some _ _ r) := by
  have ht : B3.W.Nonsingular 0 (-96) := point (by norm_num [B3,Curve.F])
  exact dependence (three_torsion (by norm_num [B3]) ht) (des3 (r := r) (t := ht)) P

end Kdv.Proof.Kummer
