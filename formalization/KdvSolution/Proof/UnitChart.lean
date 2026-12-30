module

public import KdvSolution.Proof.FiveFold

/-!
# Connecting the local recurrences to the actual lifts
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

def chart (U : Lift) := U.2/U.1

variable {E : Curve} {P Q : E.Pt} {U V : Lift}

lemma chart_rep (h : U.1 ≠ 0) : U = U.1 • ((1,chart U) : Lift) := by
  ext <;> simp [chart,mul_div_cancel₀ _ h]

lemma chart_scale {x : ℚ} (h : x ≠ 0) (U : Lift) : chart (x • U) = chart U := by
  simp [chart,mul_div_mul_left _ _ h]

lemma Rep.chart (h : Rep P U) (h' : Rep P V) : Kummer.chart U = Kummer.chart V := by
  obtain ⟨x,hx,rfl⟩ := h.scale h'
  exact chart_scale hx _

lemma step_xy {R S : Lift} (he : sym R S = E.A (sym U V)) (hu : U.1 ≠ 0) (hv : V.1 ≠ 0) :
    R.1*S.1 = (U.1*V.1)^2*E.L (chart U) (chart V) ∧
    R.1*S.2+R.2*S.1 = (U.1*V.1)^2*E.H (chart U) (chart V) := by
  have hh := congrArg E.A (sym_scale U.1 V.1 (1,chart U) (1,chart V))
  rw [← chart_rep hu,← chart_rep hv,E.A_scale] at hh
  replace he := he.trans hh
  constructor
  · refine (congrFun he 0).trans ?_
    simp [hu,hv,sym,Curve.A,Curve.L,Curve.L₁]
    ring
  · refine (congrFun he 1).trans ?_
    simp [hu,hv,sym,Curve.A,Curve.H,Curve.H₁]
    ring

lemma step_chart {R S : Lift} (he : sym R S = E.A (sym U V)) (hu : U.1 ≠ 0) (hv : V.1 ≠ 0)
    (hr : R.1 ≠ 0) (hs : S.1 ≠ 0) :
    chart R + chart S = E.H (chart U) (chart V)/E.L (chart U) (chart V) := by
  obtain ⟨h₀,h₁⟩ := step_xy he hu hv
  rw [← mul_div_mul_left _ _ (pow_ne_zero 2 (mul_ne_zero hu hv)),← h₀,← h₁]
  unfold chart
  field_simp
  ring

private lemma scale_sq (x : ℚ) (n : ℕ) :
    x^((n+2)^2) * x^(n^2) = (x^((n+1)^2)*x)^2 := by
  rw [← pow_add,← pow_succ,← pow_mul]
  congr 1
  ring

variable {m : ℕ → Lift} {d : ℤ}

lemma Orbit.formula (hm : Orbit P U m) (h : Good 5 E) (hd : 0 < d)
    (hx : PU 5 U.1) (hu : High 5 d (chart U)) (n : ℕ) :
    (m n).1 = U.1^(n^2)*E.B (chart U) n ∧ chart (m n) = E.G (chart U) n := by
  have hn (n : ℕ) : PU 5 (U.1^(n^2)*E.B (chart U) n) :=
    (hx.pow _).mul (h.unitB hd hu _)
  induction n using Nat.twoStepInduction with
  | zero => simp [hm.zero,origin,chart,Curve.B,Curve.G]
  | one => simp [hm.one,Curve.B,Curve.G]
  | more n ih₀ ih₁ =>
    have h₀ : (m n).1 ≠ 0 := by rw [ih₀.1]; exact (hn _).ne
    have h₁ : (m (n+1)).1 ≠ 0 := by rw [ih₁.1]; exact (hn _).ne
    have hx' : (m (n+2)).1 = U.1^((n+2)^2)*E.B (chart U) (n+2) := by
      apply mul_right_cancel₀ h₀
      rw [(step_xy (hm.step n) h₁ hx.ne).1,ih₀.1,ih₁.1,ih₁.2,Curve.B]
      have hB := (h.unitB hd hu n).ne
      have hs := scale_sq U.1 n
      field_simp
      linear_combination -E.B (chart U) (n+1)^2*E.L (E.G (chart U) (n+1)) (chart U)*hs
    have h₂ : (m (n+2)).1 ≠ 0 := by rw [hx']; exact (hn _).ne
    refine ⟨hx',?_⟩
    have hs := step_chart (hm.step n) h₁ hx.ne h₂ h₀
    rw [ih₀.2,ih₁.2,Curve.quotient (h.unitL hd (h.highG hd hu _) hu).ne] at hs
    rw [Curve.G]
    exact eq_sub_of_add_eq hs

lemma Orbit.unit (hm : Orbit P U m) (h : Good 5 E) (hd : 0 < d)
    (hx : PU 5 U.1) (hu : High 5 d (chart U)) (n : ℕ) :
    PU 5 (m n).1 := by
  rw [(hm.formula h hd hx hu n).1]
  exact (hx.pow _).mul (h.unitB hd hu _)

lemma Orbit.adjust (hm : Orbit P U m) (h : Good 5 E) (hd : 0 < d)
    (hx : PU 5 U.1) (hu : High 5 d (chart U)) (n : ℕ) (C : ℚ) :
    adj (m n) (C^(n^2)) = (adj U C)^(n^2) * E.B (chart U) n ^ 36 := by
  rw [adj,(hm.formula h hd hx hu n).1,mul_pow,adj,div_pow,← pow_mul,← pow_mul,
    Nat.mul_comm (n^2)]
  ring

end Kdv.Proof.Kummer
