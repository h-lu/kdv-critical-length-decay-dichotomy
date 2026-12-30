module

public import KdvSolution.Proof.Integrated

/-!
# Resolvent regularization in the state and forcing norms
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
  {T t : ℝ} {f : ℝ → E}


def cost {F : Type} [NormedAddCommGroup F] (x : F) (f : ℝ → F) (T : ℝ) := ‖x‖ + ∫ s, ‖f s‖ ∂interval T

theorem mild_sub (x y : E) {g : ℝ → E} (hf : Integrable f (interval T))
    (hg : Integrable g (interval T)) (ht : t ≤ T) :
    H.mild x f t - H.mild y g t = H.mild (x-y) (f-g) t := by
  simp only [mild,conv,Pi.sub_apply,map_sub]
  rw [integral_sub (H.conv_int hf ht) (H.conv_int hg ht)]
  abel

theorem mild_J (n : ℕ) (x : E) (hf : Integrable f (interval T)) (ht : t ∈ Icc 0 T) :
    H.J n (H.mild x f t) = H.mild (H.J n x) (fun s => H.J n (f s)) t := by
  rw [mild,mild,map_add,← H.S_J n ht.1,conv,conv,← (H.J n).integral_comp_comm (H.conv_int hf ht.2)]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_closed t] with s hs
  exact (H.S_J n (sub_nonneg.mpr hs.2) _).symm

theorem reg_diff_bound (m n : ℕ) (x : E) (hf : Integrable f (interval T)) (ht : t ∈ Icc 0 T) :
    ‖H.J m (H.mild x f t) - H.J n (H.mild x f t)‖ ≤
      cost (H.J m x - H.J n x) (fun s => H.J m (f s) - H.J n (f s)) T := by
  have h1 := (H.J m).integrable_comp hf
  have h2 := (H.J n).integrable_comp hf
  rw [H.mild_J m x hf ht,H.mild_J n x hf ht,H.mild_sub _ _ h1 h2 ht.2]
  exact H.mild_bound _ (h1.sub h2) ht.2

theorem J_diff_lim (x : E) :
    Tendsto (fun p : ℕ × ℕ => ‖H.J p.1 x - H.J p.2 x‖) atTop (𝓝 0) := by
  simpa only [dist_eq_norm] using cauchySeq_iff_tendsto_dist_atTop_0.mp
    (H.J_lim x).cauchySeq

theorem cost_lim (x : E) (hf : Integrable f (interval T)) :
    Tendsto (fun p : ℕ × ℕ => cost (H.J p.1 x - H.J p.2 x)
      (fun s => H.J p.1 (f s) - H.J p.2 (f s)) T) atTop (𝓝 0) := by
  have h : Tendsto (fun p : ℕ × ℕ => ∫ s, ‖H.J p.1 (f s) - H.J p.2 (f s)‖ ∂interval T)
      atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂interval T)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun s => ‖f s‖ + ‖f s‖)
    · refine .of_forall fun p => ?_
      exact (((H.J p.1).integrable_comp hf).sub' ((H.J p.2).integrable_comp hf)).norm.aestronglyMeasurable
    · refine .of_forall fun p => .of_forall fun s => ?_
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (H.J_norm _ _) (H.J_norm _ _))
    · exact hf.norm.add hf.norm
    · exact .of_forall fun s => H.J_diff_lim (f s)
  rw [integral_zero] at h
  simpa only [zero_add,cost] using (H.J_diff_lim x).add h

end Kdv.Proof.MD
