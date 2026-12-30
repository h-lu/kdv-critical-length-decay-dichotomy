module

public import KdvSolution.Proof.CubicOptimum

/-!
# Quantitative Taylor remainder for the cubic time map
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm

variable {N : ℕ} (q : NormalForm N)

variable {t s T lo hi : ℝ} {z a : Z N}

theorem k₃_lip :
    ∃ B > 0, ∀ r : ℝ, ∀ x y : Z N, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖q.m.K₃ x - q.m.K₃ y‖ ≤ B*r^2*‖x-y‖ := by
  obtain ⟨B,hB,hb⟩ := (q.k₃.derivative (k:=2) (by decide)).bound
  refine ⟨B,hB,fun r x y hx hy => ?_⟩
  apply (convex_closedBall (0:Z N) r).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) (fun x _ => q.k₃.diff x) _
    (Metric.mem_closedBall.mpr (by rwa [dist_zero_right]))
    (Metric.mem_closedBall.mpr (by rwa [dist_zero_right]))
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right] at hz
  exact (hb z).trans (by gcongr)

theorem Φ_increment :
    ∃ B > 0, ∀ s ≥ 0, ∀ z : Z N, ‖q.Φ s z - z‖ ≤ B*s*‖z‖^3 := by
  obtain ⟨B,hB,hb⟩ := q.k₃.bound
  refine ⟨B,hB,fun s hs z => ?_⟩
  have he := (convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    ((q.Φ_path z).mono Icc_subset_Ici_self)
    (C:=B*‖z‖^3) (fun t ht => (hb _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (q.Φ_norm ht.1 z) _) hB.le))
    (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs)
  rw [q.Φ_zero,sub_zero,Real.norm_of_nonneg hs] at he
  exact he.trans_eq (by ring)

theorem Φ_expansion (ht : 0 < T) :
    ∃ C > 0, ∀ z : Z N, ‖q.Φ T z - z - T • q.m.K₃ z‖ ≤ C * ‖z‖ ^ 5 := by
  obtain ⟨B,hB,hb⟩ := q.k₃_lip
  obtain ⟨A,hA,ha⟩ := q.Φ_increment
  refine ⟨B*A*T^2,by positivity,fun z => ?_⟩
  let u := fun s : ℝ => q.Φ s z - s • q.m.K₃ z
  let v := fun s : ℝ => q.m.K₃ (q.Φ s z) - q.m.K₃ z
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivWithinAt u (v s) (Icc 0 T) s := by
    simpa only [one_smul,u,v] using
      ((q.Φ_path z).mono Icc_subset_Ici_self s hs).fun_sub
        (((hasDerivAt_id' s).smul_const (q.m.K₃ z)).hasDerivWithinAt)
  have hv (s : ℝ) (hs : s ∈ Icc 0 T) : ‖v s‖ ≤ B*‖z‖^2*(A*T*‖z‖^3) := by
    apply (hb _ _ _ (q.Φ_norm hs.1 z) le_rfl).trans
    exact mul_le_mul_of_nonneg_left ((ha s hs.1 z).trans (by gcongr; exact hs.2)) (by positivity)
  have he := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hv (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le)
  dsimp only [u] at he
  rw [q.Φ_zero,zero_smul,sub_zero,sub_zero,Real.norm_of_nonneg ht.le,sub_right_comm] at he
  exact he.trans_eq (by ring)

end Kdv.Proof.NormalForm
