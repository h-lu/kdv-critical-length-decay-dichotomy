module

public import KdvSolution.Proof.ChainBasis

/-!
# A real quotient of complex diagonal coordinates with a small shift
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.ProfileLift

open Module
open scoped TensorProduct
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι]
  {D : E →L[ℝ] E}

theorem gap (μ : ι → ℂ) :
    ∃ ν ∈ Ioo (0:ℝ) (1/2), ∃ α > 0, ∀ i, 4 * α ≤ |(μ i).re + ν| := by
  obtain ⟨ν,hν,h⟩ := (Ioo_infinite (by norm_num : (0:ℝ) < 1/2)).exists_notMem_finite
    (finite_range fun i => -(μ i).re)
  have e : ∀ᶠ α : ℝ in 𝓝[>] 0, ∀ i, 4 * α ≤ |(μ i).re + ν| := by
    apply eventually_all.mpr
    intro i
    have hi : (μ i).re + ν ≠ 0 := fun hi => h ⟨i, by linarith⟩
    have ht : Tendsto (fun α : ℝ => 4 * α) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun α : ℝ => α) (𝓝[>] 0) (𝓝 0) from
        continuous_id.continuousWithinAt).const_mul 4
    exact ht.eventually_le_const (abs_pos.mpr hi)
  obtain ⟨α,hα,hg⟩ := (eventually_mem_nhdsWithin.and e).exists
  exact ⟨ν,hν,α,hα,hg⟩

def realPart (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ℂ ⊗[ℝ] E →ₗ[ℝ] E :=
  (TensorProduct.lid ℝ E).toLinearMap.comp
    (TensorProduct.map Complex.reCLM.toLinearMap LinearMap.id)

theorem realPart_surj : Function.Surjective (realPart E) := by
  intro x
  exact ⟨1 ⊗ₜ[ℝ] x, by simp [realPart]⟩

theorem realPart_step (D : E →L[ℝ] E) (x : ℂ ⊗[ℝ] E) :
    D (realPart E x) = realPart E (D.toLinearMap.baseChange ℂ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c x => simp [realPart]
  | add x y hx hy => simp only [map_add, hx, hy]

structure Frame (D : E →L[ℝ] E) (ι : Type) [Fintype ι] where
  ν : ℝ
  νmem : ν ∈ Ioo (0 : ℝ) (1/2)
  α : ℝ
  pos : 0 < α
  μ : ι → ℂ
  gap : ∀ i, 4 * α ≤ |(μ i).re|
  proj : (ι → ℂ) →L[ℝ] E
  lift : E →L[ℝ] (ι → ℂ)
  section_eq : ∀ x, proj (lift x) = x
  B : (ι → ℂ) → ι → ℂ
  cont : Continuous B
  small : ∀ v, ‖B v‖ ≤ α * ‖v‖
  step : ∀ v, ν • proj v + D (proj v) = proj ((fun i => μ i * v i) + B v)

theorem frame_exists [FiniteDimensional ℝ E] (D : E →L[ℝ] E) :
    ∃ ι : Type, ∃ _ : Fintype ι, Nonempty (Frame D ι) := by
  let V := ℂ ⊗[ℝ] E
  let P := D.toLinearMap.baseChange ℂ
  obtain ⟨S,hS,h⟩ := spanning P
  choose μ hμ using h
  obtain ⟨ν,hν,α,hα,hgap⟩ := gap μ
  let v : S → V := Subtype.val
  let k := finrank ℂ V
  let L := synth P μ α v k
  have hs : Submodule.span ℂ (range v) = ⊤ := by simpa [v] using hS
  have hl : Function.Surjective L := synth_surj P μ α v k hs
  let R := (realPart E).comp (L.restrictScalars ℝ)
  have hr : Function.Surjective R := realPart_surj.comp hl
  obtain ⟨J,hJ⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hr)
  refine ⟨S × Fin (k+1), inferInstance,
    ⟨⟨ν,hν,α,hα,fun i => μ i.1 + ν,fun i => ?_,R.toContinuousLinearMap,
      J.toContinuousLinearMap,fun x => ?_,shift α,shift_cont _,shift_norm hα,fun x => ?_⟩⟩⟩
  · simpa using hgap i.1
  · exact DFunLike.congr_fun hJ x
  · change ν • realPart E (L x) + D (realPart E (L x)) = realPart E (L _)
    rw [realPart_step, ← map_smul, ← map_add]
    apply congrArg (realPart E)
    change ν • L x + P (L x) = L _
    rw [show P (L x) = L ((fun i => μ i.1 * x i) + shift α x) from
      synth_step P μ hα v hμ x, show ν • L x = L (ν • x) from (map_smul (L.restrictScalars ℝ) ν x).symm, ← map_add]
    apply congrArg L
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, add_mul]
    abel

end Kdv.Proof.ProfileLift
