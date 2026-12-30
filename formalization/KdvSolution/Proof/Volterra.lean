module

public import KdvSolution.Proof.TimeL2
public import KdvSolution.Proof.Variation

/-!
# The Volterra integral as a continuous bilinear map on L² and continuous data
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.SturmTheory


variable {L a b s t x : ℝ} {u p v : H L ℝ} {f g r w : ℝ → ℝ}

abbrev Path (L : ℝ) := C(Icc (0:ℝ) L, ℝ)
abbrev PairPath (L : ℝ) := Path L × Path L

def bundle (h : ContinuousOn f (Icc 0 L)) : Path L := ⟨_,h.domRestrict⟩
def read (y : Path L) (t : ℝ) := if h : t ∈ Icc 0 L then y ⟨t,h⟩ else 0

theorem read_apply (y : Path L) (ht : t ∈ Icc 0 L) : read y t = y ⟨t,ht⟩ :=
  dite_eq_left ht
theorem read_cont (y : Path L) : ContinuousOn (read y) (Icc 0 L) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact y.continuous.congr (fun t => (read_apply y t.2).symm)
theorem read_bundle (h : ContinuousOn f (Icc 0 L)) : EqOn (read (bundle h)) f (Icc 0 L) :=
  fun _ ht => read_apply _ ht
theorem read_ae (h : ContinuousOn f (Icc 0 L)) : read (bundle h) =ᵐ[interval L] f :=
  (ae_closed L).mono fun _ ht => read_bundle h ht

theorem coeff_int (u : H L ℝ) (h : ContinuousOn f (Icc 0 L)) :
    Integrable (fun x => u x * f x) (interval L) :=
  product_int (ContinuousLinearMap.mul ℝ ℝ) (int2 u) h

theorem wave_int (u : H L ℝ) (y : Path L) :
    Integrable (fun x => u x * read y x) (interval L) := coeff_int u (read_cont y)

variable (hL : 0 < L)

def applyV (hL : 0 < L) (u : H L ℝ) (y : Path L) : Path L :=
  bundle (primitive_cont (wave_int u y) hL.le)

theorem V_bound (u : H L ℝ) (y : Path L) :
    ‖applyV hL u y‖ ≤ Real.sqrt L*‖u‖*‖y‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖∫ s, u s * read y s ∂interval t‖ ≤ _
  apply (norm_integral_le_integral_norm _).trans
  have hu := (int2 u).mono_measure (small_interval t.2.2)
  apply (integral_mono_ae ((wave_int u y).mono_measure (small_interval t.2.2)).norm
    (hu.norm.mul_const ‖y‖) ?_).trans
  · rw [integral_mul_const]
    have hh := short_l1_l2 (Lp.memLp u) t.2
    rw [Lp.toLp_coeFn] at hh
    exact mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt t.2.2) (norm_nonneg _))) (norm_nonneg _)
  filter_upwards [ae_closed (t:ℝ)] with s hs
  rw [norm_mul,read_apply y (show s ∈ Icc 0 L from ⟨hs.1,hs.2.trans t.2.2⟩)]
  exact mul_le_mul_of_nonneg_left (y.norm_coe_le_norm _) (norm_nonneg _)

def rawV (hL : 0 < L) : H L ℝ →ₗ[ℝ] Path L →ₗ[ℝ] Path L := by
  apply LinearMap.mk₂ ℝ (applyV hL)
  · intro u v y
    ext t
    change (∫ s, (u+v) s * read y s ∂interval t) =
      (∫ s, u s * read y s ∂interval t) + ∫ s, v s * read y s ∂interval t
    rw [← integral_add ((wave_int u y).mono_measure (small_interval t.2.2))
      ((wave_int v y).mono_measure (small_interval t.2.2))]
    apply integral_congr_ae
    filter_upwards [(Lp.coeFn_add u v).filter_mono (ae_mono (small_interval t.2.2))] with s hs
    rw [hs,Pi.add_apply,add_mul]
  · intro c u y
    ext t
    change (∫ s, (c • u) s * read y s ∂interval t) =
      c * ∫ s, u s * read y s ∂interval t
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [(Lp.coeFn_smul c u).filter_mono (ae_mono (small_interval t.2.2))] with s hs
    rw [hs,Pi.smul_apply,smul_eq_mul,mul_assoc]
  · intro u y z
    ext t
    change (∫ s, u s * read (y+z) s ∂interval t) =
      (∫ s, u s * read y s ∂interval t) + ∫ s, u s * read z s ∂interval t
    rw [← integral_add ((wave_int u y).mono_measure (small_interval t.2.2))
      ((wave_int u z).mono_measure (small_interval t.2.2))]
    apply integral_congr_ae
    filter_upwards [ae_closed (t:ℝ)] with s hs
    have h : s ∈ Icc 0 L := ⟨hs.1,hs.2.trans t.2.2⟩
    rw [read_apply _ h,read_apply _ h,read_apply _ h,ContinuousMap.add_apply,mul_add]
  · intro c u y
    ext t
    change (∫ s, u s * read (c • y) s ∂interval t) =
      c * ∫ s, u s * read y s ∂interval t
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_closed (t:ℝ)] with s hs
    have h : s ∈ Icc 0 L := ⟨hs.1,hs.2.trans t.2.2⟩
    rw [read_apply _ h,read_apply _ h,ContinuousMap.smul_apply,smul_eq_mul,mul_left_comm]

def V (hL : 0 < L) : H L ℝ →L[ℝ] Path L →L[ℝ] Path L :=
  (rawV hL).mkContinuous₂ (Real.sqrt L) (V_bound hL)

theorem V_apply (u : H L ℝ) (y : Path L) (t : Icc (0:ℝ) L) :
    V hL u y t = ∫ s, u s * read y s ∂interval t := rfl

end Kdv.Proof.SturmTheory
