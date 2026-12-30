module

public import KdvSolution.Proof.Resolvent

/-!
# Dense range and strong resolvent convergence
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.MD


variable {𝕜 : Type} {E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
  {A : E → E → Prop} (H : MD 𝕜 A)


theorem J_dense (n : ℕ) : DenseRange (H.J n) := by
  change Dense (((H.J n).toLinearMap.range : Submodule 𝕜 E) : Set E)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro x hx
  have he : ⟪H.J n x,x⟫_𝕜 = 0 := (Submodule.mem_orthogonal _ _).mp hx _ ⟨x,rfl⟩
  have ht := H.resolvent_bound (H.J_graph n x) (dt_pos n).le
  rw [H.J_eq,he,map_zero] at ht
  have hz : H.J n x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (H.J n x)])
  have hh := H.J_graph n x
  rw [hz] at hh
  have hu := H.J_eq n x
  rw [hz,H.single hh,smul_zero,sub_zero] at hu
  exact hu.symm

omit [CompleteSpace E] in
theorem J_dist (n : ℕ) (x y : E) : dist (H.J n x) (H.J n y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]; exact H.J_norm _ _

omit [CompleteSpace E] in
theorem J_dist_graph (n : ℕ) {x y : E} (h : A x y) :
    dist (H.J n x) x ≤ dt n * ‖y‖ := by
  have he : H.J n x - x = dt n • H.J n y := by
    rw [← H.B_of n h]
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp (H.J_eq n x)).trans (add_comm _ _))
  rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos (dt_pos n)]
  exact mul_le_mul_of_nonneg_left (H.J_norm n y) (dt_pos n).le

theorem J_lim (x : E) : Tendsto (fun n => H.J n x) atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨y,hy⟩ := (H.J_dense 0).exists_dist_lt x (show 0 < ε/3 by positivity)
  have ht : Tendsto (fun n => dt n * ‖H.B 0 y‖) atTop (𝓝 0) := by
    simpa using dt_limit.mul_const ‖H.B 0 y‖
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity))] with n hn
  change dt n * ‖H.B 0 y‖ < ε/3 at hn
  calc
    _ ≤ dist (H.J n x) (H.J n (H.J 0 y)) +
        (dist (H.J n (H.J 0 y)) (H.J 0 y) + dist (H.J 0 y) x) :=
      (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
    _ < _ := by
      rw [dist_comm (H.J 0 y) x]
      linarith only [H.J_dist n x (H.J 0 y),H.J_dist_graph n (H.J_graph 0 y),hy,hn]

theorem B_lim {x y : E} (h : A x y) : Tendsto (fun n => H.B n x) atTop (𝓝 y) := by
  simp_rw [H.B_of _ h]
  exact H.J_lim _

omit [CompleteSpace E] in
theorem B_comm (m n : ℕ) : Commute (H.B m) (H.B n) := by
  exact (((H.J_comm m n).sub_left (Commute.one_left _)).sub_right
    (Commute.one_right _)).smul_left _ |>.smul_right _

omit [CompleteSpace E] in
theorem BJ_comm (m n : ℕ) : Commute (H.B m) (H.J n) :=
  ((H.J_comm m n).sub_left (Commute.one_left _)).smul_left _

end Kdv.Proof.MD
