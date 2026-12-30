module

public import KdvSolution.Proof.WindowSizes
public import KdvSolution.Proof.Balance

/-!
# Strong convergence of the nonlinear forcing and the boundary observation
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Approx


variable {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (x : H L ℝ)

local notation "U" => maximal hL ℝ
local notation "p₀" => input hL hT x
local notation "hf" => L1.integrable_coeFn (p₀).2

theorem convergence :
    Tendsto (D hL x hf) atTop (𝓝 (velocity hL hT p₀)) ∧
    Tendsto (G hL x hf) atTop (𝓝 (windows hL hT x).2.2) := by
  have h := both_cauchy hL hT.le x hf
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete h.1
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete h.2
  have hh : LinearOn hL T (p₀).1 (evolved hL p₀) v (p₀).2 g :=
    ⟨mild_duhamel hL x hf,derivative hL hf hv,trace hL hf hv hg⟩
  have he := (hh.unique hT (run_spec hL hT p₀) .rfl).2
  exact ⟨(Lp.ext he.1 : v = velocity hL hT p₀) ▸ hv,
    (Lp.ext he.2 : g = (windows hL hT x).2.2) ▸ hg⟩

def residual (n : ℕ) (s : ℝ) :=
  (U).J n ((p₀).2 s) - flux hL (dx hL x (p₀).2 n s) (dx hL x (p₀).2 n s)

theorem residual_int (n : ℕ) : Integrable (residual hL hT x n) (interval T) := by
  have hc := (path hL x hf n).deriv
  exact ((path hL x hf n).forcing).sub'
    (integral_closed (((flux hL).continuous.comp_continuousOn hc).clm_apply hc))

theorem J_error {f : ℝ → H L ℝ} (hi : Integrable f (interval T)) :
    Tendsto (fun n => ∫ s, ‖(U).J n (f s) - f s‖ ∂interval T) atTop (𝓝 0) := by
  rw [← integral_zero (μ:=interval T) (G:=ℝ)]
  apply tendsto_integral_filter_of_dominated_convergence (fun s => ‖f s‖ + ‖f s‖)
  · exact .of_forall fun n => ((((U).J n).integrable_comp hi).sub' hi).norm.aestronglyMeasurable
  · refine .of_forall fun n => .of_forall fun s => ?_
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add ((U).J_norm _ _) le_rfl)
  · exact hi.norm.add hi.norm
  · exact .of_forall fun s => by simpa only [sub_self,norm_zero] using
      (((U).J_lim (f s)).sub_const (f s)).norm

theorem residual_lim :
    Tendsto (fun n => ∫ s, ‖residual hL hT x n s‖ ∂interval T) atTop (𝓝 0) := by
  let B := (flux hL).holderL (interval T) 2 2 1
  let v := velocity hL hT p₀
  let d := D hL x hf
  have hd : Tendsto d atTop (𝓝 v) := (convergence hL hT x).1
  have hm : Tendsto (fun n => B (d n) (d n)) atTop (𝓝 (p₀).2) := by
    have he : (p₀).2 = B v v := input_fixed hL hT x
    rw [he]
    exact ((B.continuous.clm_apply continuous_id).tendsto v).comp hd
  have h1 := (J_error hL hf).add (tendsto_iff_dist_tendsto_zero.mp hm)
  rw [add_zero] at h1
  refine squeeze_zero (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun n => ?_) h1
  change _ ≤ _ + dist (B (d n) (d n)) (p₀).2
  rw [dist_comm,dist_eq_norm,L1.norm_eq_integral_norm,← integral_add
    ((((U).J n).integrable_comp hf).sub' hf).norm (L1.integrable_coeFn _).norm]
  apply integral_mono_ae (residual_int hL hT x n).norm
    (((((U).J n).integrable_comp hf).sub' hf).norm.add (L1.integrable_coeFn _).norm)
  have he : ⇑(d n) =ᵐ[interval T] dx hL x (p₀).2 n :=
    (mem2_closed (path hL x hf n).deriv).coeFn_toLp
  have hb : ⇑(B (d n) (d n)) =ᵐ[interval T] fun s => flux hL (d n s) (d n s) :=
    (flux hL).coeFn_holder (r:=1) (d n) (d n)
  filter_upwards [he,hb,Lp.coeFn_sub (p₀).2 (B (d n) (d n))] with s hs ht hu
  simp only [Pi.add_apply,hu,Pi.sub_apply,ht,hs,residual]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem obs_lim :
    Tendsto (fun n => ∫ s, ‖obs hL x (p₀).2 n s - observed hL x s‖ ∂interval T)
      atTop (𝓝 0) := by
  have hg := (trace_global hL hT x).1
  have he : hg.toLp _ = (windows hL hT x).2.2 :=
    Lp.ext (hg.coeFn_toLp.trans (observed_ae hL hT x))
  have hh := (tendsto_iff_dist_tendsto_zero.mp (convergence hL hT x).2).const_mul (√T)
  rw [mul_zero,← he] at hh
  refine squeeze_zero (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun n => ?_) hh
  simp only [G,dist_eq_norm,← MemLp.toLp_sub]
  exact l1_l2 hT.le ((mem2_closed (path hL x hf n).trace).sub hg)

end Kdv.Proof.Approx
