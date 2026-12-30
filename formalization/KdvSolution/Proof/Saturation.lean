module

public import KdvSolution.Proof.Generation

/-!
# Equality in a Hilbert-space contraction and the maximal isometric subspace
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


open ContinuousLinearMap

section
variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

theorem saturation {A : E →L[𝕜] E} (hc : ∀ u, ‖A u‖ ≤ ‖u‖) (x : E) :
    ‖A x‖ = ‖x‖ ↔ adjoint A (A x) = x := by
  have ha : ‖A‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun u => by rw [one_mul]; exact hc u)
  have h (u : E) : ‖adjoint A u‖ ≤ ‖u‖ := by
    refine ((adjoint A).le_opNorm u).trans ?_
    rw [adjoint.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) ha
  constructor
  · intro he
    have hb := (h (A x)).trans_eq he
    have hd := norm_sub_sq (𝕜:=𝕜) (adjoint A (A x)) x
    rw [adjoint_inner_left,inner_self_eq_norm_sq,he] at hd
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hb 2]
  intro he
  exact (hc x).antisymm ((congrArg norm he.symm).trans_le (h (A x)))

theorem contraction_inner {A : E →L[𝕜] E} (hc : ∀ u, ‖A u‖ ≤ ‖u‖) {x : E}
    (he : ‖A x‖ = ‖x‖) (y : E) : ⟪A x,A y⟫_𝕜 = ⟪x,y⟫_𝕜 := by
  rw [← adjoint_inner_left,(saturation hc x).mp he]

end

namespace MD
variable {𝕜 : Type} {E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
  {A : E → E → Prop} (H : MD 𝕜 A)
  {T t : ℝ} {f : ℝ → E}


def isometricPart (W : Submodule 𝕜 E) : Submodule 𝕜 E where
  carrier := {x | x ∈ W ∧ ∀ t ≥ 0, ‖H.S t x‖ = ‖x‖}
  zero_mem' := ⟨W.zero_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨hx,px⟩ ⟨hy,py⟩
    refine ⟨W.add_mem hx hy,fun t ht => ?_⟩
    apply (saturation (H.S_contract t) _).mpr
    rw [map_add,map_add,(saturation (H.S_contract t) _).mp (px t ht),
      (saturation (H.S_contract t) _).mp (py t ht)]
  smul_mem' := by
    rintro c x ⟨hx,px⟩
    exact ⟨W.smul_mem c hx,fun t ht => by rw [map_smul,norm_smul,norm_smul,px t ht]⟩

def Invariant (W : Submodule 𝕜 E) :=
  ∀ t ≥ 0, ∀ x ∈ W, H.S t x ∈ W

theorem isometric_invariant {W : Submodule 𝕜 E} (hi : H.Invariant W) :
    H.Invariant (H.isometricPart W) := by
  rintro t ht x ⟨hx,h⟩
  exact ⟨hi t ht x hx,fun s hs => by rw [← H.S_add hs ht,h _ (add_nonneg hs ht),h _ ht]⟩

end MD
end Kdv.Proof
