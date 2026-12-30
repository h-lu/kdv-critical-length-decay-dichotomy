module

public import KdvSolution.Proof.Convolution

/-!
# Integrated generator equation and differentiable-in-space approximants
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


theorem S_B (n : ℕ) (ht : 0 ≤ t) (x : E) :
    H.S t (H.B n x) = H.B n (H.S t x) := by
  rw [H.B_apply,ContinuousLinearMap.map_smul_of_tower,map_sub,H.S_J n ht,H.B_apply]

theorem homogeneous (n : ℕ) (ht : 0 ≤ t) (x : E) :
    (∫ s, H.B n (H.S s x) ∂interval t) = H.J n (H.S t x - x) := by
  rw [map_sub,← H.S_J n ht,← H.S_primitive (H.J_graph n x) ht,← as_intervalIntegral ht]
  exact integral_congr_ae ((ae_closed t).mono fun s hs => (H.S_B n hs.1 x).symm)

theorem forced_integral (n : ℕ) (hf : Integrable f (interval T)) :
    (∫ s, H.B n (H.conv f s) ∂interval T) = H.J n (H.conv f T - ∫ s, f s ∂interval T) := by
  have hi : Integrable (fun p : ℝ × ℝ => H.B n (H.S (p.1-p.2) (f p.2)))
      ((interval T).prod (interval T)) :=
    (H.B n).integrable_comp (H.S_int
      (continuous_fst.sub continuous_snd).aestronglyMeasurable (hf.comp_snd _))
  refine Eq.trans ?_ ((triangle (f:=fun x y => H.B n (H.S (x-y) (f y))) hi).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_closed T] with x hx
    exact ((H.B n).integral_comp_comm (H.conv_int hf hx.2)).symm
  · rw [conv,← integral_sub (H.conv_int hf le_rfl) hf,
      ← (H.J n).integral_comp_comm ((H.conv_int hf le_rfl).sub' hf)]
    apply integral_congr_ae
    filter_upwards [ae_closed T] with y hy
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hy.2,
      intervalIntegral.integral_comp_sub_right (fun r => H.B n (H.S r (f y))) y,sub_self,
      ← as_intervalIntegral (sub_nonneg.mpr hy.2),H.homogeneous n (sub_nonneg.mpr hy.2)]

theorem mild_integral (n : ℕ) (x : E) (ht : 0 ≤ t) (hf : Integrable f (interval t)) :
    (∫ s, H.B n (H.mild x f s) ∂interval t) =
      H.J n (H.mild x f t - x - ∫ s, f s ∂interval t) := by
  simp only [mild,map_add]
  rw [integral_add ((H.B n).integrable_comp (integral_closed (H.S_cont x).continuousOn))
    ((H.B n).integrable_comp (integral_closed (H.conv_cont hf))),
    H.homogeneous n ht,H.forced_integral n hf,← map_add]
  congr 1
  abel

theorem integrated (x : E) (ht : 0 ≤ t) (hf : Integrable f (interval t)) :
    A (∫ s, H.mild x f s ∂interval t) (H.mild x f t - x - ∫ s, f s ∂interval t) := by
  apply H.graph_of_J 0
  rw [← (H.B 0).integral_comp_comm (integral_closed (H.mild_cont x hf)),H.mild_integral 0 x ht hf]

theorem regular (n : ℕ) (x : E) (hf : Integrable f (interval T)) :
    PrimitiveOn T (fun s => H.J n (H.mild x f s))
      (fun s => H.B n (H.mild x f s) + H.J n (f s)) := by
  have h1 := (H.B n).integrable_comp (integral_closed (H.mild_cont x hf))
  have h2 := (H.J n).integrable_comp hf
  refine ⟨h1.add h2,fun t ht => ?_⟩
  have h := hf.mono_measure (small_interval ht.2)
  rw [H.mild_zero,integral_add (h1.mono_measure (small_interval ht.2))
    (h2.mono_measure (small_interval ht.2)),H.mild_integral n x ht.1 h,
    (H.J n).integral_comp_comm h,map_sub,map_sub]
  abel

end Kdv.Proof.MD
