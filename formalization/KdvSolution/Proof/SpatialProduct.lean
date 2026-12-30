module

public import KdvSolution.Proof.TimeL2

/-!
# Multiplication by the Dirichlet primitive on the spatial Hilbert space
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {L : ℝ} (hL : 0 < L)

def anti (u : H L ℝ) (s : ℝ) := ∫ z, u z ∂interval s

include hL in
theorem anti_bound (u : H L ℝ) (s : ℝ) (hs : s ∈ Icc 0 L) : ‖anti u s‖ ≤ √L * ‖u‖ := by
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_measure (small_interval hs.2) (.of_forall fun z => norm_nonneg (u z))
    (int2 u).norm).trans
  simpa using l1_l2 hL.le (Lp.memLp u)

include hL in
theorem anti_mem (v w : H L ℝ) : MemLp (fun s => -(anti v s * w s)) 2 (interval L) := by
  have hc : ContinuousOn (anti v) (Icc 0 L) := primitive_cont (int2 v) hL.le
  refine (Lp.memLp w).of_le_mul (c := √L*‖v‖)
    ((integral_closed hc).aestronglyMeasurable.mul (Lp.memLp w).aestronglyMeasurable).neg ?_
  filter_upwards [ae_closed L] with s hs
  rw [norm_neg,norm_mul]
  exact mul_le_mul_of_nonneg_right (anti_bound hL v s hs) (norm_nonneg _)

def fieldTerm (v w : H L ℝ) : H L ℝ := (anti_mem hL v w).toLp _

theorem field_ae (v w : H L ℝ) :
    ⇑(fieldTerm hL v w) =ᵐ[interval L] fun s => -(anti v s * w s) :=
  (anti_mem hL v w).coeFn_toLp

theorem field_bound (v w : H L ℝ) : ‖fieldTerm hL v w‖ ≤ √L * ‖v‖ * ‖w‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [field_ae hL v w,ae_closed L] with s he hs
  rw [he,norm_neg,norm_mul]
  exact mul_le_mul_of_nonneg_right (anti_bound hL v s hs) (norm_nonneg _)

theorem anti_add (v w : H L ℝ) {s : ℝ} (hs : s ≤ L) :
    anti (v+w) s = anti v s + anti w s := by
  have he := (Lp.coeFn_add v w).filter_mono (ae_mono (small_interval hs))
  exact (integral_congr_ae he).trans (integral_add ((int2 v).mono_measure (small_interval hs))
    ((int2 w).mono_measure (small_interval hs)))

theorem anti_smul (v : H L ℝ) (c : ℝ) {s : ℝ} (hs : s ≤ L) : anti (c•v) s = c * anti v s := by
  have he := (Lp.coeFn_smul c v).filter_mono (ae_mono (small_interval hs))
  exact (integral_congr_ae he).trans (integral_smul c (⇑v))

def flux : H L ℝ →L[ℝ] H L ℝ →L[ℝ] H L ℝ := by
  refine (LinearMap.mk₂ ℝ (fieldTerm hL) ?_ ?_ ?_ ?_).mkContinuous₂ (√L) (field_bound hL)
  · intro x y v
    apply Lp.ext
    filter_upwards [ae_closed L,field_ae hL (x+y) v,field_ae hL x v,field_ae hL y v,
      Lp.coeFn_add (fieldTerm hL x v) (fieldTerm hL y v)] with s hs h1 h2 h3 h4
    rw [h1,h4,Pi.add_apply,h2,h3,anti_add x y hs.2]
    ring
  · intro c x v
    apply Lp.ext
    filter_upwards [ae_closed L,field_ae hL (c•x) v,field_ae hL x v,
      Lp.coeFn_smul c (fieldTerm hL x v)] with s hs h1 h2 h3
    rw [h1,h3,Pi.smul_apply,h2,anti_smul x c hs.2,smul_eq_mul]
    ring
  · intro x u v
    apply Lp.ext
    filter_upwards [Lp.coeFn_add u v,field_ae hL x (u+v),field_ae hL x u,field_ae hL x v,
      Lp.coeFn_add (fieldTerm hL x u) (fieldTerm hL x v)] with s hs h1 h2 h3 h4
    rw [h1,h4,Pi.add_apply,h2,h3,hs,Pi.add_apply]
    ring
  · intro c x v
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c v,field_ae hL x (c•v),field_ae hL x v,
      Lp.coeFn_smul c (fieldTerm hL x v)] with s hs h1 h2 h3
    rw [h1,h3,Pi.smul_apply,h2,hs,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring

theorem flux_ae {u v : H L ℝ} (h : ZeroEnds u v) (w : H L ℝ) :
    ⇑(flux hL v w) =ᵐ[interval L] fun s => -(u s * w s) := by
  refine (field_ae hL v w).trans ?_
  filter_upwards [h.1] with s hs
  rw [hs,zero_add]
  rfl

end Kdv.Proof
