module

public import KdvSolution.Proof.Signal

/-!
# Uniform local estimates for reconstructed center and stable coordinates
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm

variable {N : ℕ} (q : NormalForm N)

def remW (z : Z N) := q.m.H₂ z + q.m.H₃ z

theorem W_eq (z : Z N) : Kdv.W q.m z = (z:State N) + q.remW z := add_assoc _ _ _

theorem W_zero : Kdv.W q.m 0 = 0 := by
  simp [Kdv.W,q.h₂.vanish (by decide),q.h₃.vanish (by decide)]

theorem W_analytic (z : Z N) : AnalyticAt ℝ (Kdv.W q.m) z :=
  (((M N).subtypeL.analyticAt z).add (q.h₂.analytic z)).add (q.h₃.analytic z)

theorem W_deriv : HasFDerivAt (Kdv.W q.m) (M N).subtypeL 0 := by
  have he := ((M N).subtypeL.hasFDerivAt.add (q.h₂.diff 0).hasFDerivAt).add (q.h₃.diff 0).hasFDerivAt
  rw [q.h₂.dzero (by decide),q.h₃.dzero (by decide),add_zero,add_zero] at he
  exact he

theorem PW_deriv : HasFDerivAt (fun z => P N (Kdv.W q.m z)) (ContinuousLinearMap.id ℝ (Z N)) 0 := by
  have he : (P N).comp (M N).subtypeL = ContinuousLinearMap.id ℝ (Z N) :=
    ContinuousLinearMap.ext P_self
  rw [← he]
  exact (P N).hasFDerivAt.comp _ q.W_deriv

theorem rem_strict : HasStrictFDerivAt q.remW (0 : Z N →L[ℝ] State N) 0 := by
  have hd := (q.h₂.diff 0).hasFDerivAt.add (q.h₃.diff 0).hasFDerivAt
  have hs := ((q.h₂.analytic 0).add (q.h₃.analytic 0)).hasStrictFDerivAt
  rw [hd.fderiv,q.h₂.dzero (by decide),q.h₃.dzero (by decide),add_zero] at hs
  exact hs

theorem strict_small {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hd : HasStrictFDerivAt f (0 : E →L[ℝ] F) 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ z y : E, ‖z‖ ≤ r → ‖y‖ ≤ r →
      ‖f z - f y‖ ≤ δ * ‖z-y‖ := by
  have hf := hd.isLittleO.bound hδ
  simp only [zero_apply,sub_zero] at hf
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hf
  refine ⟨r,hr,fun z y hz hy => ?_⟩
  have ht : (z,y) ∈ Metric.closedBall ((0,0) : E × E) r := by
    rw [Metric.mem_closedBall,Prod.dist_eq,dist_zero_right,dist_zero_right]
    exact max_le hz hy
  exact hb ht

theorem near_identity {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ z y : Z N, ‖z‖ ≤ r → ‖y‖ ≤ r →
      ‖q.remW z - q.remW y‖ ≤ δ * ‖z-y‖ := strict_small q.rem_strict hδ

def reassemble (z : Z N) (w : Stable N) := Kdv.W q.m z + (w:State N)

theorem metric_control :
    ∃ r > 0, ∀ z y : Z N, ‖z‖ ≤ r → ‖y‖ ≤ r → ∀ w v : Stable N,
      ‖z-y‖ + ‖w-v‖ ≤ 4 * ‖q.reassemble z w - q.reassemble y v‖ := by
  obtain ⟨r,hr,hb⟩ := q.near_identity (show (0:ℝ) < 1/4 by norm_num)
  refine ⟨r,hr,fun z y hz hy w v => ?_⟩
  let a := q.reassemble z w - q.reassemble y v
  have he : a - (q.remW z - q.remW y) = ((z-y:Z N):State N) + ((w-v:Stable N):State N) := by
    simp only [a,reassemble,q.W_eq,Submodule.coe_sub]
    abel
  have hx := P_norm (a - (q.remW z - q.remW y))
  have hw := Q_norm (a - (q.remW z - q.remW y))
  rw [he,map_add,P_self,P_stable,add_zero,← he] at hx
  rw [he,map_add,Q_mode,Q_self,zero_add,← he] at hw
  change _ ≤ 4 * ‖a‖
  linarith [norm_sub_le a (q.remW z - q.remW y),hb z y hz hy,norm_nonneg (w-v)]

end Kdv.Proof.NormalForm
