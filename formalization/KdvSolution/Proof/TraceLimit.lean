module

public import KdvSolution.Proof.Regularization
public import KdvSolution.Proof.ClosedGraph

/-!
# Identification of both strong limits in the frozen spaces
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Approx

variable {L T t B : ℝ} {𝕜 : Type} [RCLike 𝕜] (hL : 0 < L)
  {f : ℝ → H L 𝕜} {x : H L 𝕜}

local notation "U" => maximal hL 𝕜

variable (hf : Integrable f (interval T))
  {v : Lp (H L 𝕜) 2 (interval T)} {g : Lp 𝕜 2 (interval T)}


theorem derivative (hd : Tendsto (D hL x hf) atTop (𝓝 v)) :
    InX T ((U).mild x f) v := by
  have hc := (U).mild_cont x hf
  refine ⟨hc,mem2_closed hc,Lp.memLp _,?_⟩
  obtain ⟨m,hm,he⟩ := pack_ae (fun n => mem2_closed (path hL x hf n).deriv) hd
  filter_upwards [he] with t ht
  apply zero_ends_limit hL (((U).J_lim ((U).mild x f t)).comp hm.tendsto_atTop) ht
  exact fun n => (zero_iff_edge hL.le).mpr (jet hL x f (m n) t).1

theorem trace (hd : Tendsto (D hL x hf) atTop (𝓝 v)) (hg : Tendsto (G hL x hf) atTop (𝓝 g)) :
    TraceOn T x ((U).mild x f) f g := by
  refine ⟨Lp.memLp _,fun t ht => ?_⟩
  have h1 := integral_lim_class (fun n => mem2_closed (path hL x hf n).deriv) hd ht
  have h2 := integral_lim_class (fun n => mem2_closed (path hL x hf n).trace) hg ht
  apply KJet.graph hL.le (v := ∫ s, v s ∂interval t)
  apply jet_limit hL ((U).J_lim _) ((U).J_lim _) h1 h2
  intro n
  have hh := ((path hL x hf n).mono ht.2).integrated hL ht.1
  have hi := (integral_closed ((U).mild_cont x hf)).mono_measure (small_interval ht.2)
  simp only [state,(U).mild_zero,((U).J n).integral_comp_comm hi,
    ((U).J n).integral_comp_comm (hf.mono_measure (small_interval ht.2))] at hh
  rw [map_sub,map_sub]
  exact hh

include hf in
theorem pairing (x : H L 𝕜) (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => ∫ s, inner ℝ (state hL x f n s) ((U).J n (f s)) ∂interval t)
      atTop (𝓝 (∫ s, inner ℝ ((U).mild x f s) (f s) ∂interval t)) := by
  have hm := hf.mono_measure (small_interval ht.2)
  have hc := (U).mild_cont x hm
  apply tendsto_integral_filter_of_dominated_convergence
    (fun s => ‖(U).mild x f s‖ * ‖f s‖)
  · exact .of_forall fun n => (pair_int (path hL x hm n).primitive.cont
      (((U).J n).integrable_comp hm)).aestronglyMeasurable
  · refine .of_forall fun n => .of_forall fun s => ?_
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul ((U).J_norm _ _)
      ((U).J_norm _ _) (norm_nonneg _) (norm_nonneg _))
  · exact product_int (ContinuousLinearMap.mul ℝ ℝ).flip hm.norm hc.norm
  · exact .of_forall fun s => ((U).J_lim _).inner ((U).J_lim _)

theorem energy (hg : Tendsto (G hL x hf) atTop (𝓝 g)) (ht : t ∈ Icc 0 T) :
    ‖(U).mild x f t‖ ^ 2 + (∫ s, ‖g s‖ ^ 2 ∂interval t) =
    ‖x‖ ^ 2 + 2 * ∫ s, RCLike.re (inner 𝕜 ((U).mild x f s) (f s)) ∂interval t := by
  have h1 := square_lim (fun n => mem2_closed (path hL x hf n).trace) hg ht.2
  have h2 := pairing hL hf x ht
  have h3 := (((U).J_lim ((U).mild x f t)).norm.pow 2).add h1
  have h4 := (((U).J_lim x).norm.pow 2).add (h2.const_mul 2)
  simp only [← hilbert_re]
  apply tendsto_nhds_unique h3
  refine h4.congr fun n => ?_
  have he := ((path hL x hf n).mono ht.2).energy hL.le ht.1
  simp only [state,(U).mild_zero] at he
  exact he.symm

end Kdv.Proof.Approx
