module

public import KdvSolution.Proof.WeakKdv

/-!
# The spatial multiplier x and the Kato identity
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {L : ℝ} {𝕜 : Type} [RCLike 𝕜]
  {u v w z g p q : H L 𝕜} {a b c d τ σ : 𝕜}


theorem weight_le (u : H L 𝕜) :
    ∀ᵐ x ∂interval L, ‖x • u x‖ ≤ L * ‖u x‖ := by
  filter_upwards [ae_closed L] with x hx
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hx.1]
  exact mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _)

def timesX (u : H L 𝕜) : H L 𝕜 :=
  ((Lp.memLp u).of_le_mul (continuous_id.aestronglyMeasurable.smul
    (Lp.memLp u).aestronglyMeasurable) (weight_le u)).toLp _

theorem timesX_ae (u : H L 𝕜) : ⇑(timesX u) =ᵐ[interval L] fun x => x • u x :=
  MemLp.coeFn_toLp _

theorem timesX_bound (u : H L 𝕜) : ‖timesX u‖ ≤ L * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [timesX_ae u,weight_le u] with x hx hl
  rwa [hx]

def W (L : ℝ) (𝕜 : Type) [RCLike 𝕜] : H L 𝕜 →L[ℝ] H L 𝕜 :=
  LinearMap.mkContinuous
    (show H L 𝕜 →ₗ[ℝ] H L 𝕜 from
      { toFun := timesX
        map_add' := by
          intro f g
          apply Lp.ext
          filter_upwards [timesX_ae (f+g),Lp.coeFn_add f g,Lp.coeFn_add (timesX f) (timesX g),
            timesX_ae f,timesX_ae g] with x h1 h2 h3 h4 h5
          simp only [h1,h2,h3,Pi.add_apply,h4,h5,smul_add]
        map_smul' := by
          intro r f
          change timesX (r • f) = r • timesX f
          apply Lp.ext
          filter_upwards [timesX_ae (r•f),Lp.coeFn_smul r f,Lp.coeFn_smul r (timesX f),
            timesX_ae f] with x h1 h2 h3 h4
          simp only [h1,h2,h3,Pi.smul_apply,h4]
          exact smul_comm _ _ _ })
    L timesX_bound

theorem W_bound (u : H L 𝕜) : ‖W L 𝕜 u‖ ≤ L * ‖u‖ := timesX_bound u

theorem W_symm (u v : H L 𝕜) : inner ℝ (W L 𝕜 u) v = inner ℝ u (W L 𝕜 v) := by
  change inner ℝ (timesX u) v = inner ℝ u (timesX v)
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [timesX_ae u,timesX_ae v] with x h1 h2
  rw [h1,h2,real_inner_smul_left,real_inner_smul_right]

theorem identity_primitive (L : ℝ) :
    PrimitiveOn L (fun x => x) (fun _ => (1:ℝ)) := by
  refine ⟨integrable_const _,fun t ht => ?_⟩
  rw [as_intervalIntegral ht.1,intervalIntegral.integral_const]
  simp

theorem Edge.x (h : Edge u v a b) : Edge (W L 𝕜 u) (u+W L 𝕜 v) 0 (L • b) := by
  obtain ⟨r,h,e,rfl,rfl⟩ := h
  have hx := (identity_primitive L).bilin h (ContinuousLinearMap.lsmul ℝ (E:=𝕜) ℝ)
  change Edge (timesX u) (u + timesX v) _ _
  refine ⟨_,hx.congr ?_,?_,zero_smul ℝ _,rfl⟩
  · filter_upwards [e,timesX_ae v,Lp.coeFn_add u (timesX v)] with t ht hv hh
    change (1:ℝ) • r t + t • v t = _
    rw [one_smul,hh,Pi.add_apply,ht,hv]
  · filter_upwards [e,timesX_ae u] with t ht hu
    change _ = t • r t
    rw [hu,ht]

theorem Edge.x_energy (hL : 0 ≤ L) (h : Edge u v a 0) :
    2 * inner ℝ (W L 𝕜 u) v = -‖u‖ ^ 2 := by
  have he := h.x.parts hL h
  rw [inner_add_left,real_inner_self_eq_norm_sq,W_symm,real_inner_comm (W L 𝕜 u) v,
    inner_zero_right,inner_zero_left] at he
  linarith

theorem KJet.kato (hL : 0 ≤ L) (h : KJet u g v τ) :
    2 * inner ℝ (W L 𝕜 u) g = ‖u‖ ^ 2 - 3 * ‖v‖ ^ 2 := by
  obtain ⟨hu,w,a,b,hv,hw⟩ := h
  have hp := hu.x.parts hL hw
  have hq := hu.parts hL hv
  simp only [inner_sub_right,inner_neg_right,inner_add_left,real_inner_self_eq_norm_sq,smul_zero,
    inner_zero_left] at hp hq
  linarith [hu.x_energy hL,hv.x_energy hL]

end Kdv.Proof
