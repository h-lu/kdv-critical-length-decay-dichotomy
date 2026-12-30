module

public import KdvSolution.Proof.Quartic

/-!
# Attainment and homogeneous extension of both sharp quartic bounds
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ}

theorem crit_nontrivial (h : Critical N) : Nontrivial (Z N) := by
  apply (Module.finrank_pos_iff (R:=ℝ)).mp
  change 0 < dim N
  rw [dim_eq]
  exact Finset.card_pos.mpr h

theorem sphere_exists (h : Critical N) : (sphereM N).Nonempty := by
  let := crit_nontrivial h
  exact NormedSpace.sphere_nonempty.mpr (by norm_num)

theorem sphere_norm {z : Z N} : z ∈ sphereM N ↔ ‖z‖ = 1 := by
  rw [sphereM,Metric.mem_sphere,dist_zero_right]

theorem d_bounds (q : NormalForm N) {lo hi : ℝ} (he : Extrema q.m lo hi) (z : Z N) :
    lo * ‖z‖ ^ 4 ≤ D q.m z ∧ D q.m z ≤ hi * ‖z‖ ^ 4 := by
  by_cases hz : z = 0
  · subst z
    simp [q.D_hom.vanish (by decide)]
  have hp := norm_pos_iff.mpr hz
  let u := ‖z‖⁻¹ • z
  have hu : u ∈ sphereM N := sphere_norm.mpr (by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne'])
  have heq : ‖z‖ • u = z := smul_inv_smul₀ hp.ne' _
  have hd := q.D_hom.scale ‖z‖ u
  rw [heq,smul_eq_mul,mul_comm] at hd
  rw [hd]
  exact ⟨mul_le_mul_of_nonneg_right (he.2.2.1.2 ⟨_,hu,rfl⟩) (by positivity),
    mul_le_mul_of_nonneg_right (he.2.2.2.2 ⟨_,hu,rfl⟩) (by positivity)⟩

theorem NormalForm.extrema (q : NormalForm N) (test : DoubleTest N) :
    ∃ lo hi, Extrema q.m lo hi ∧ ∀ z : Z N,
      lo * ‖z‖ ^ 4 ≤ D q.m z ∧ D q.m z ≤ hi * ‖z‖ ^ 4 := by
  have hc : IsCompact (sphereM N) := isCompact_sphere _ _
  obtain ⟨x,hx,hl⟩ := hc.exists_isMinOn (sphere_exists q.crit) q.D_hom.cont.continuousOn
  obtain ⟨y,hy,hh⟩ := hc.exists_isMaxOn (sphere_exists q.crit) q.D_hom.cont.continuousOn
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [sphere_norm.mp hx]; norm_num)
  have he : Extrema q.m (D q.m x) (D q.m y) := by
    refine ⟨?_,hl hy,⟨⟨x,hx,rfl⟩,?_⟩,⟨⟨y,hy,rfl⟩,?_⟩⟩
    · rw [q.parseval]; exact quartic_pos q.crit test hn
    · rintro _ ⟨z,hz,rfl⟩
      exact hl hz
    · rintro _ ⟨z,hz,rfl⟩
      exact hh hz
  exact ⟨_,_,he,d_bounds q he⟩

end Kdv.Proof
