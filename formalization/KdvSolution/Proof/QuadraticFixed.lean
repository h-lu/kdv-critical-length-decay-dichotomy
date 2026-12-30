module

public import KdvSpec

/-!
# The quadratic fixed point on a closed forcing ball
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {R : ℝ} 
open scoped NNReal

theorem quadratic_diff (A : E →L[ℝ] E →L[ℝ] F) (ha : ‖A‖ * R ≤ 1/4)
    {x y : E} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖A x x - A y y‖ ≤ 1/2 * ‖x-y‖ := by
  have he : A x x - A y y = A x (x-y) + A (x-y) y := by
    rw [map_sub,map_sub,sub_apply]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  have h1 := (A.le_opNorm₂ x (x-y)).trans
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hx (norm_nonneg A)).trans ha)
      (norm_nonneg _))
  have h2 := (A.le_opNorm₂ (x-y) y).trans
    (mul_le_mul_of_nonneg_left hy (by positivity))
  linarith [mul_le_mul_of_nonneg_right ha (norm_nonneg (x-y))]

theorem quadratic_small (A : E →L[ℝ] E →L[ℝ] F) (ha : ‖A‖ * R ≤ 1/4)
    {x : E} (hx : ‖x‖ ≤ R) : ‖A x x‖ ≤ 1/4 * R := by
  refine (A.le_opNorm₂ x x).trans ?_
  exact mul_le_mul ((mul_le_mul_of_nonneg_left hx (norm_nonneg A)).trans ha)
    hx (norm_nonneg _) (by norm_num)

theorem solve_quadratic [CompleteSpace F] (A : E × F →L[ℝ] E × F →L[ℝ] F)
    (ha : ‖A‖ * R ≤ 1/4) {x : E} (hx : ‖x‖ ≤ R) :
    ∃ y : F, ‖y‖ ≤ R ∧ y = A (x,y) (x,y) := by
  have hr := (norm_nonneg x).trans hx
  let f := fun y : F => A (x,y) (x,y)
  let s := Metric.closedBall (0 : F) R
  have hs : ∀ y : F, y ∈ s ↔ ‖y‖ ≤ R := fun _ => by rw [Metric.mem_closedBall,dist_zero_right]
  have hb (y : F) (hy : y ∈ s) : ‖(x,y)‖ ≤ R := max_le hx ((hs _).mp hy)
  have hm : MapsTo f s s := by
    intro y hy
    exact (hs _).mpr ((quadratic_small A ha (hb y hy)).trans (by linarith))
  have hc : ContractingWith (1/2 : ℝ≥0) (hm.restrict f s s) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun y z => ?_⟩
    change dist (f y) (f z) ≤ (↑(1/2 : ℝ≥0) : ℝ) * dist (y : F) (z : F)
    have he : ‖(x,(y:F)) - (x,(z:F))‖ = ‖(y:F)-(z:F)‖ := by
      rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_eq_right (norm_nonneg _)]
    push_cast
    rw [dist_eq_norm,dist_eq_norm,← he]
    exact quadratic_diff A ha (hb y y.2) (hb z z.2)
  obtain ⟨y,hy,hf,_⟩ := ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hm hc ((hs 0).mpr (by simpa using hr)) (edist_ne_top _ _)
  exact ⟨y,(hs _).mp hy,hf.symm⟩

theorem quadratic_compare (A : E × F →L[ℝ] E × F →L[ℝ] F) (ha : ‖A‖ * R ≤ 1/4)
    {x y : E} {v w : F} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R) (h1 : v = A (x,v) (x,v)) (h2 : w = A (y,w) (y,w)) :
    ‖v-w‖ ≤ ‖x-y‖ := by
  have h := quadratic_diff A ha (x:=(x,v)) (y:=(y,w)) (max_le hx hv) (max_le hy hw)
  rw [← h1,← h2,Prod.norm_def,Prod.fst_sub,Prod.snd_sub] at h
  change ‖v-w‖ ≤ 1/2 * max ‖x-y‖ ‖v-w‖ at h
  rcases le_total ‖v-w‖ ‖x-y‖ with he|he
  · exact he
  rw [max_eq_right he] at h
  linarith [norm_nonneg (x-y)]

end Kdv.Proof
