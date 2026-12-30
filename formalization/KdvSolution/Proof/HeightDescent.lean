module

public import KdvSolution.Proof.SplitDescent

/-!
# Bounded descent using the approximate parallelogram law and Northcott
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

lemma Reach.reduce (h : Reach R T P) (ht : (3:ℕ) • T = 0) :
    ∃ j : ℤ, 0 ≤ j ∧ j < 3 ∧ ∃ V : E.Pt,
      (3:ℕ) • P = j • ((3:ℕ) • R) + (3:ℕ) • ((3:ℕ) • V) := by
  obtain ⟨a,b,Q,rfl⟩ := h
  refine ⟨a%3,Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide),(a/3) • R + Q,?_⟩
  have hh : a • R = (a%3) • R + (3:ℕ) • ((a/3) • R) := by
    rw [← natCast_zsmul,← mul_zsmul,← add_zsmul]
    norm_num [Int.emod_add_mul_ediv]
  rw [nsmul_add,nsmul_add,smul_comm (3:ℕ) b,ht,zsmul_zero,add_zero,hh,
    nsmul_add,nsmul_add,smul_comm (3:ℕ) (a%3),add_assoc,nsmul_add]

lemma naive_nonneg (P : E.Pt) : 0 ≤ P.naiveHeight := by
  rw [naiveHeight_eq_logHeight]
  exact Height.logHeight_nonneg _

lemma height_bound [E.W.IsElliptic] (R P : E.Pt) :
    ∃ M : ℝ, P.naiveHeight ≤ M ∧
      ∀ (X Y : E.Pt) (i : ℤ), 0 ≤ i → i < 3 → X.naiveHeight ≤ M →
      X = i • R + 3 • Y → Y.naiveHeight ≤ M := by
  obtain ⟨C,hC⟩ := approx_parallelogram_law E.W
  have hc := le_trans (abs_nonneg _) (hC R P)
  let B := (0:E.Pt).naiveHeight + R.naiveHeight + ((2:ℤ) • R).naiveHeight
  have hb : 0 ≤ B := by
    unfold B
    exact add_nonneg (add_nonneg (naive_nonneg _) (naive_nonneg _)) (naive_nonneg _)
  refine ⟨max P.naiveHeight (B+C),le_max_left ..,?_⟩
  intro X Y i hi hi' hx he
  have hh : (i • R).naiveHeight ≤ B := by
    unfold B
    have h₀ := naive_nonneg (0:E.Pt)
    have h₁ := naive_nonneg R
    have h₂ := naive_nonneg ((2:ℤ) • R)
    interval_cases i
    · rw [zero_zsmul]; linarith
    · rw [one_zsmul]; linarith
    · linarith
  have h₀ : (0:E.Pt).naiveHeight ≤ B := by
    unfold B
    linarith [naive_nonneg R,naive_nonneg ((2:ℤ) • R)]
  have hy := (abs_le.mp (hC Y Y)).1
  rw [sub_self,← two_nsmul] at hy
  have hz := (abs_le.mp (hC (2 • Y) Y)).1
  rw [show 2 • Y + Y = 3 • Y from (succ_nsmul Y 2).symm,
    show 2 • Y - Y = Y by rw [two_nsmul,add_sub_cancel_right]] at hz
  have hq := (abs_le.mp (hC X (i • R))).2
  rw [show X-i • R=3 • Y by rw [he,add_sub_cancel_left]] at hq
  linarith only [hx,hh,h₀,hy,hz,hq,le_max_right P.naiveHeight (B+C),
    naive_nonneg (X+i • R),hc,hb]

lemma dep_integer {a b : ℤ} (ha : a ≠ 0) (he : a • P = b • R) : Dependent P R := by
  refine ⟨a.natAbs,b.natAbs,Int.natAbs_ne_zero.mpr ha,?_⟩
  rcases Int.natAbs_eq a with h|h <;> rcases Int.natAbs_eq b with g|g <;>
    rw [h,g] at he <;> simp only [neg_zsmul,natCast_zsmul,neg_inj] at he
  · exact .inl he
  · exact .inr he
  · exact .inr (by rw [← he,neg_neg])
  · exact .inl he

end Kdv.Proof.Kummer
