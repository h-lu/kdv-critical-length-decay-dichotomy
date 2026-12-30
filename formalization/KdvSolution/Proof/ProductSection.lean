module

public import KdvSolution.Proof.Intervals
public import KdvSolution.Brouwer.SectionFixedPoint

/-!
# Compact fixed point problem for countably many finite complex boxes
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.ProfileLift

variable {ι : Type} [Fintype ι]


def box (ι : Type) [Fintype ι] : Set (ℕ → ι → ℂ) :=
  univ.pi (fun _ => Metric.closedBall 0 1)

theorem mem_box {v : ℕ → ι → ℂ} : v ∈ box ι ↔ ∀ j, ‖v j‖ ≤ 1 := by
  simp [box, Set.mem_pi, Metric.mem_closedBall]

theorem box_fixed {f : (ℕ → ι → ℂ) → ℕ → ι → ℂ}
    (hc : ContinuousOn f (box ι)) (hf : MapsTo f (box ι) (box ι)) :
    ∃ v ∈ box ι, f v = v := by
  let _ := TopologicalSpace.metrizableSpaceMetric (ℕ → ι → ℂ)
  let g : (ℕ → ι → ℂ) → (ℕ × ι × (ℂ →L[ℝ] ℝ)) → ℝ :=
    fun v i => i.2.2 (v i.1 i.2.1)
  have hk : IsCompact (box ι) := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have he : (box ι).Nonempty := ⟨0, mem_box.mpr (by simp)⟩
  have h : PeriodicFronts.SectionCoordinates (box ι) g := by
    constructor
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
      have cv : Convex ℝ (box ι) := convex_pi fun _ _ => convex_closedBall _ _
      refine ⟨a • x + b • y, cv hx hy ha hb hab, ?_⟩
      ext i
      simp only [g, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    · exact fun i => (i.2.2.continuous.comp
        ((continuous_apply i.2.1).comp (continuous_apply i.1))).continuousOn
    · intro p _ u _ ht
      refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun i => ?_
      have hr : Tendsto (fun n => (u n j i).re) atTop (𝓝 (p j i).re) :=
        ht (j,i,Complex.reCLM)
      have hi : Tendsto (fun n => (u n j i).im) atTop (𝓝 (p j i).im) :=
        ht (j,i,Complex.imCLM)
      simpa only [Function.comp_apply, Complex.re_add_im] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).add
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp hi).mul_const Complex.I)
  exact h.fixed_point hk he (Subset.refl _) hc hf

end Kdv.Proof.ProfileLift
