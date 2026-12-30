module

public import KdvSolution.Proof.RegularizedForcing
public import KdvSolution.Proof.PrimitiveChain
public import KdvSolution.Proof.LaxDerivative

/-!
# The endpoint chain rule along resolvent-regularized energy solutions
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.SturmTheory


variable {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (x : H L ℝ)

local notation "U" => maximal hL ℝ
local notation "p₀" => input hL hT x
local notation "hf" => L1.integrable_coeFn (p₀).2

open Approx
variable (n : ℕ) {K : ℝ}
local notation "ℓ" => ell hL n
local notation "Y" => state hL x (p₀).2
local notation "g₀" => observed hL x

theorem ell_smooth : ContDiff ℝ 1 ℓ :=
  contDiff_iff_contDiffAt.mpr fun u => (ell_analytic hL n u).contDiffAt

theorem ell_local :
    ∃ ε > 0, ∃ C > 0, ∀ u, ‖u‖ ≤ ε → ‖ℓ u‖ ≤ C ∧ ‖fderiv ℝ ℓ u‖ ≤ C := by
  have ha := ell_analytic hL n 0
  let C := ‖ℓ 0‖ + ‖fderiv ℝ ℓ 0‖ + 1
  have hb : ∀ᶠ u in 𝓝 (0:H L ℝ), ‖ℓ u‖ + ‖fderiv ℝ ℓ u‖ < C :=
    (ha.continuousAt.norm.add ha.fderiv.continuousAt.norm).eventually
      (gt_mem_nhds (lt_add_one _))
  obtain ⟨ε,he,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hb
  refine ⟨ε,he,C,by unfold C; positivity,fun u hu => ?_⟩
  have hm : ‖ℓ u‖ + ‖fderiv ℝ ℓ u‖ < C :=
    h (by rw [Metric.mem_closedBall,dist_zero_right]; exact hu)
  constructor <;> linarith [norm_nonneg (ℓ u),norm_nonneg (fderiv ℝ ℓ u)]

theorem state_bound (i : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) : ‖Y i s‖ ≤ ‖x‖ := by
  refine ((U).J_norm _ _).trans ?_
  change ‖evolved hL p₀ s‖ ≤ _
  rw [(selected hL hT x).eq_flow hT hs]
  exact flow_noninc hL x hs.1

theorem ell_lim (s : ℝ) (hs : s ∈ Icc 0 T) :
    Tendsto (fun i => ℓ (Y i s)) atTop (𝓝 (ℓ (flow hL x s))) := by
  rw [← (selected hL hT x).eq_flow hT hs]
  exact (ell_analytic hL n _).continuousAt.tendsto.comp ((U).J_lim _)

include hT in
theorem observed_int : Integrable g₀ (interval T) :=
  (trace_global hL hT x).1.integrable (by norm_num)

include hT in
theorem product (u : ℝ → H L ℝ) (hu : ContinuousOn u (Icc 0 T)) :
    Integrable (fun s => g₀ s * ℓ (u s) / 6) (interval T) := by
  have h : Integrable (fun s => g₀ s * ℓ (u s)) (interval T) :=
    product_int (ContinuousLinearMap.mul ℝ ℝ) (observed_int hL hT x)
      ((ell_smooth hL n).continuous.comp_continuousOn hu)
  exact h.div_const _

variable (hb : ∀ u : H L ℝ, ‖u‖ ≤ ‖x‖ → ‖ell hL n u‖ ≤ K ∧ ‖fderiv ℝ (ell hL n) u‖ ≤ K)

include hb in
theorem product_lim :
    Tendsto (fun i => ∫ s, g₀ s * ℓ (Y i s) / 6 ∂interval T)
      atTop (𝓝 (∫ s, g₀ s * ℓ (flow hL x s) / 6 ∂interval T)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun s => ‖g₀ s‖ * K / 6)
  · exact .of_forall fun i =>
      (product hL hT x n _ (path hL x hf i).primitive.cont).aestronglyMeasurable
  · refine .of_forall fun i => ?_
    filter_upwards [ae_closed T] with s hs
    rw [norm_div,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hb _ (state_bound hL hT x i s hs)).1 (norm_nonneg _)) (by norm_num)
  · exact ((observed_int hL hT x).norm.mul_const _).div_const _
  · exact (ae_closed T).mono fun s hs => ((ell_lim hL hT x n s hs).const_mul _).div_const _

include hb in
theorem window_error (i : ℕ) :
    dist (ℓ (Y i T) - ℓ (Y i 0)) (∫ s, g₀ s * ℓ (Y i s) / 6 ∂interval T) ≤
      (∫ s, ‖obs hL x (p₀).2 i s - g₀ s‖ ∂interval T) * K / 6 +
      K * ∫ s, ‖residual hL hT x i s‖ ∂interval T := by
  have hh := path hL x hf i
  have ha := hh.primitive.chain hT.le (ell_smooth hL n)
  have hi := product hL hT x n _ hh.primitive.cont
  have ho := (((integral_closed hh.trace).sub' (observed_int hL hT x)).norm.mul_const K).div_const 6
  have hr := (residual_int hL hT x i).norm.const_mul K
  have he := ha.integral (right_mem_Icc.mpr hT.le)
  simp only [Function.comp_apply] at he
  rw [← he,dist_eq_norm,← integral_sub ha.int hi,← integral_mul_const,← integral_div,
    ← integral_const_mul,← integral_add ho hr]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (ha.int.sub' hi).norm (ho.add hr) ?_)
  filter_upwards [ae_closed T] with s hs
  obtain ⟨h1,h2⟩ := hb _ (state_bound hL hT x i s hs)
  have hl := lax hL n (hh.jet s hs)
  let a := active hL x (p₀).2 i s
  let b := flux hL (dx hL x (p₀).2 i s) (dx hL x (p₀).2 i s)
  let c := (U).J i ((p₀).2 s)
  let A := fderiv ℝ ℓ (Y i s)
  let τ := obs hL x (p₀).2 i s
  have hla : A (a + b) = τ / 6 * ℓ (Y i s) := hl
  change ‖A (a + c) - g₀ s * ℓ (Y i s) / 6‖ ≤ ‖τ - g₀ s‖ * K / 6 + K * ‖c - b‖
  rw [show A (a+c) - g₀ s * ℓ (Y i s) / 6 =
    (τ-g₀ s) * ℓ (Y i s) / 6 + A (c-b) by
      rw [show a+c = a+b+(c-b) by abel,map_add,hla]; ring]
  refine (norm_add_le _ _).trans (add_le_add ?_
    ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))))
  rw [norm_div,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (by norm_num)

include hT hb in
theorem window_eq :
    ℓ (flow hL x T) - ℓ (flow hL x 0) =
      ∫ s, g₀ s * ℓ (flow hL x s) / 6 ∂interval T := by
  have h1 := (ell_lim hL hT x n T (right_mem_Icc.mpr hT.le)).sub
    (ell_lim hL hT x n 0 (left_mem_Icc.mpr hT.le))
  have h2 := (((obs_lim hL hT x).mul_const K).div_const 6).add
    ((residual_lim hL hT x).const_mul K)
  simp only [mul_zero,zero_mul,zero_div,add_zero] at h2
  exact dist_le_zero.mp (le_of_tendsto_of_tendsto'
    (h1.dist (product_lim hL hT x n hb)) h2 (window_error hL hT x n hb))

end Kdv.Proof.SturmTheory
