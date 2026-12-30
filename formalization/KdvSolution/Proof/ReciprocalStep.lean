module

public import KdvSolution.Proof.ReciprocalScalar

/-!
# The resolved leading coefficient of the reciprocal energy increment
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm.Regime


variable {N : ℕ} {T s t a b ε r C : ℝ} {u v : State N} {z : Z N} {w : Stable N}
  {q : NormalForm N}
variable (g : q.Regime T)

variable {lo hi A : ℝ}

theorem D_dir (he : Extrema q.m lo hi) (hz : z ≠ 0) :
    D q.m (unitDir z) ∈ Icc lo hi :=
  ⟨he.2.2.1.2 ⟨_,unitDir_mem hz,rfl⟩,he.2.2.2.2 ⟨_,unitDir_mem hz,rfl⟩⟩

include g in
theorem signal_norm_dir (z : Z N) :
    ‖q.signal T z‖ = Real.sqrt (T*D q.m (unitDir z))*‖z‖^2 := by
  have ht := g.hT
  have hd := q.D_nonneg (unitDir z)
  have h := q.D_hom.scale ‖z‖ (unitDir z)
  rw [unitDir_mul,smul_eq_mul] at h
  rw [← Real.sqrt_sq (norm_nonneg (q.signal T z)),q.signal_sq g.good,h,
    show T*(‖z‖^4*D q.m (unitDir z)) = T*D q.m (unitDir z)*(‖z‖^2)^2 by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_sq (sq_nonneg _)]

theorem ready_center (hu : ‖u‖ ≤ g.ε) (hA : 0 < A) (ha : g.Ready A u) :
    ‖u - (g.zc u:State N)‖ ≤ (16*g.C+A)*‖u‖^2 := by
  unfold Ready at ha
  linarith [g.center_delta hu,mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (norm_nonneg _) (g.one hu) (by decide : 2 ≤ 4)) hA.le]

theorem ready_trace (hu : ‖u‖ ≤ g.ε) (hA : 0 < A) (ha : g.Ready A u) :
    |‖q.record g.hT u‖ - Real.sqrt (T*D q.m (unitDir (g.zc u)))*‖g.zc u‖^2| ≤
      (64*g.C+2*A)*‖u‖^3 := by
  rw [← g.signal_norm_dir]
  apply (abs_norm_sub_norm_le _ _).trans
  unfold Ready at ha
  linarith [g.trace_step hu,mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (norm_nonneg _) (g.one hu) (by decide : 3 ≤ 4)) hA.le]

theorem increment (he : Extrema q.m lo hi) (hA : 0 < A) :
    ∃ C > 0, ∀ u : State N, ‖u‖ ≤ g.ε → 0 < ‖u‖ → g.Ready A u →
      ‖u‖/2 ≤ ‖g.zc u‖ → 9/10*‖u‖^2 ≤ ‖q.U u T‖^2 →
      |(‖q.U u T‖^2)⁻¹ - (‖u‖^2)⁻¹ - T*D q.m (unitDir (g.zc u))| ≤ C*‖u‖ := by
  let b := Real.sqrt (T*hi)
  let L := 64*g.C+2*A
  let B := 16*g.C+A
  let W := L+17*b
  have ht := g.hT
  have hc := g.positive
  have hm := he.1.trans_le he.2.1
  have hb : 0 < b := by unfold b; positivity
  have hl : 0 < L := by unfold L; positivity
  have hB : 0 < B := by unfold B; positivity
  have hw : 0 < W := by unfold W; positivity
  refine ⟨4*(L+b*(5*B+W^2))*W,by positivity,fun u hu hp hr hz hy => ?_⟩
  have hn : g.zc u ≠ 0 := norm_pos_iff.mp (by linarith)
  have hd := D_dir he hn
  have hv : ‖u‖/2 ≤ ‖q.U u T‖ := le_of_sq_le_sq
    (by linarith [sq_nonneg ‖u‖]) (norm_nonneg _)
  have hh : |‖u‖-‖g.zc u‖| ≤ B*‖u‖^2 :=
    (abs_norm_sub_norm_le u (g.zc u:State N)).trans (g.ready_center hu hA hr)
  have h := trace_reciprocal hp (g.one hu) hv (flow_noninc q.length u ht.le)
    (norm_nonneg _) (g.center_le hu) (norm_nonneg (q.record g.hT u)) (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd.2 ht.le)) hb hl hB
    (g.ready_trace hu hA hr) hh (q.record_sq g.hT u)
  dsimp only at h
  rw [Real.sq_sqrt (mul_nonneg ht.le (he.1.le.trans hd.1))] at h
  exact h

end Kdv.Proof.NormalForm.Regime
