module

public import KdvSolution.Proof.OrthogonalSpin

/-!
# A differentiable divided difference of the weighted step in the rotating frame
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.ProfileLift

open Variation
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E →L[ℝ] E} {h : E} {f : E → E} {ν r : ℝ}

/-- Dividing the weighted increment by the step, including the removable value at zero. -/
def inc (A : E →L[ℝ] E) (f : E → E) (h : E) (ν : ℝ) (z : ℝ × E) : E :=
  dslope (weight ν) 0 z.1 • z.2 + weight ν z.1 •
    (dslope (spin A) 0 z.1 (h+z.2) + spin A z.1 (f (h+z.2)))

omit [CompleteSpace E] in
theorem inc_identity (A : E →L[ℝ] E) (f : E → E) (h : E) (ν r : ℝ) (y : E) :
    weight ν r • (spin A r (h+y+r • f (h+y)) - h) = y + r • inc A f h ν (r,y) := by
  have hw := sub_smul_dslope (weight ν) 0 r
  have ha := sub_smul_dslope (spin A) 0 r
  rw [sub_zero,weight_zero] at hw
  rw [sub_zero,spin_zero] at ha
  have e : r • dslope (spin A) 0 r (h+y) = spin A r (h+y) - (h+y) :=
    DFunLike.congr_fun ha (h+y)
  have e' : r • dslope (weight ν) 0 r • y = weight ν r • y - y := by
    rw [← smul_assoc,hw,sub_smul,one_smul]
  unfold inc
  simp only [map_add (spin A r) (h+y),map_smul,smul_add r, e', smul_comm r (weight ν r), e]
  module

theorem inc_slice (A : E →L[ℝ] E) (f : E → E) (h : E) (ν : ℝ) (y : E) :
    inc A f h ν (0,y) = ν • y + (f (h+y) - A (h+y)) := by
  simp only [inc, dslope_same, (spin_deriv A).deriv, (weight_deriv ν).deriv, weight_zero,
    spin_zero, one_smul, one_apply_eq_self, neg_apply]
  abel

theorem inc_zero (hh : f h = A h) (ν : ℝ) : inc A f h ν 0 = 0 := by
  change inc A f h ν (0,0) = 0
  simp [inc_slice,hh]

theorem inc_diff (hf : DifferentiableAt ℝ f h) (A : E →L[ℝ] E) (ν : ℝ) :
    DifferentiableAt ℝ (inc A f h ν) 0 := by
  have h1 : DifferentiableAt ℝ (@Prod.fst ℝ E) 0 := differentiableAt_fst
  have h2 : DifferentiableAt ℝ (@Prod.snd ℝ E) 0 := differentiableAt_snd
  have h3 := h2.const_add h
  have dh : DifferentiableAt ℝ f (h+(0 : ℝ × E).2) := by simpa using hf
  exact (((weight_an ν).dslope 0).differentiableAt.comp 0 h1).smul h2 |>.add
    (((weight_an ν).differentiableAt.comp 0 h1).smul
      (((((spin_an A).dslope 0).differentiableAt.comp 0 h1).clm_apply h3).add
        (((spin_an A).differentiableAt.comp 0 h1).clm_apply (dh.comp (f := fun z : ℝ × E => h + z.2) 0 h3))))

theorem inc_space (hf : DifferentiableAt ℝ f h) (A : E →L[ℝ] E) (ν : ℝ) (x : E) :
    fderiv ℝ (inc A f h ν) 0 (0,x) = ν • x + (fderiv ℝ f h - A) x := by
  let L := fderiv ℝ (inc A f h ν) 0
  let J := ContinuousLinearMap.inr ℝ ℝ E
  have h1 : HasFDerivAt (fun y => inc A f h ν (0,y)) (L.comp J) 0 :=
    (inc_diff hf A ν).hasFDerivAt.comp 0 J.hasFDerivAt
  have h0 := (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).const_add h
  have h2 : HasFDerivAt (fun y => inc A f h ν (0,y))
      (ν • ContinuousLinearMap.id ℝ E + (fderiv ℝ f h - A)) 0 := by
    simp only [inc_slice]
    have hf' : HasFDerivAt f (fderiv ℝ f h) (h + id (0:E)) := by simpa using hf.hasFDerivAt
    simpa only [ContinuousLinearMap.comp_id] using! ((hasFDerivAt_id (𝕜 := ℝ) (0:E)).const_smul ν).add
      ((hf'.comp 0 h0).sub (A.hasFDerivAt.comp 0 h0))
  exact DFunLike.congr_fun (h1.unique h2) x

end Kdv.Proof.ProfileLift
