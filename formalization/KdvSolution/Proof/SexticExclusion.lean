module

public import KdvSolution.Proof.RankBound

/-!
# Exclusion of primitive inputs on the two discriminant sextics
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

variable {E A B : Curve} {P Q : E.Pt} {U V : Lift} {m b c x y : ℚ}

lemma point_lift [E.W.IsElliptic] (hz : U.2 ≠ 0) (h : y^2=E.F (U.1/U.2,1)) :
    ∃ P : E.Pt, Rep P U := by
  refine ⟨Point.some _ _ (point h),U.2,hz,?_⟩
  rw [base_some]
  ext <;> simp [mul_div_cancel₀ _ hz]

variable {n Y : ℚ} {e : ℤ}

lemma Input.sextic2 (h : Input m n e)
    (he : Y^2=(Dmn m n)^3-27*2^2*n^2*(m^2-n^2)^2) : False := by
  have hm := h.five.ne
  have hn := h.val.1
  have hr : A2.W.Nonsingular 1 1 := point (by norm_num [A2,Curve.F])
  have hs : B2.W.Nonsingular (-3/4) (3/8) := point (by norm_num [B2,Curve.F])
  have hR : Rep (Point.some _ _ hr) ra2 := rep_some hr
  have hS : Rep (Point.some _ _ hs) rb2 :=
    ⟨4,by norm_num,by rw [base_some]; ext <;> norm_num [rb2]⟩
  obtain ⟨P,hP⟩ := point_lift (E := A2) (U := ua2 m n) (y := Y/(8*n^3))
    (by dsimp [ua2]; positivity) (by
      dsimp [Curve.F,A2,ua2,Dmn]
      unfold Dmn at he
      field_simp
      linear_combination 64*he)
  obtain ⟨Q,hQ⟩ := point_lift (E := B2) (U := ub2 m n) (y := 3*Y/(8*m^3))
    (by dsimp [ub2]; positivity) (by
      dsimp [Curve.F,B2,ub2,Dmn]
      unfold Dmn at he
      field_simp
      linear_combination 576*he)
  exact h.exclude2 hP hQ hR hS
    (iso2.depend cover2 (dataA2.infinite intA2 hR (ra2_corr hR)) (rank2 (r := hs)) P) (rank2 Q)

lemma Input.sextic3 (h : Input m n e) (hpar : Parity m n)
    (he : Y^2=(Dmn m n)^3-27*3^2*n^2*(m^2-n^2)^2) : False := by
  have hm := h.five.ne
  have hn := h.val.1
  have hr : A3.W.Nonsingular 4 8 := point (by norm_num [A3,Curve.F])
  have hs : B3.W.Nonsingular (-8) 8 := point (by norm_num [B3,Curve.F])
  have hR : Rep (Point.some _ _ hr) ra3 := rep_some hr
  have hS : Rep (Point.some _ _ hs) rb3 := rep_some hs
  obtain ⟨P,hP⟩ := point_lift (E := A3) (U := ua3 m n) (y := Y/n^3)
    (by dsimp [ua3]; positivity) (by
      dsimp [Curve.F,A3,ua3,Dmn]
      unfold Dmn at he
      field_simp
      linear_combination he)
  obtain ⟨Q,hQ⟩ := point_lift (E := B3) (U := ub3 m n) (y := 8*Y/m^3)
    (by dsimp [ub3]; positivity) (by
      dsimp [Curve.F,B3,ub3,Dmn]
      unfold Dmn at he
      field_simp
      linear_combination 64*he)
  exact h.exclude3 hpar hP hQ hR hS
    (iso3.depend cover3 (dataA3.infinite intA3 hR (ra3_corr hR)) (rank3 (r := hs)) P) (rank3 Q)

end Kdv.Proof.Kummer
