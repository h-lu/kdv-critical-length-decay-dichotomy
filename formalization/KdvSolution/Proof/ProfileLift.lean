module

public import KdvSolution.Proof.DiagonalOrbit

/-!
# Weighted recurrence with a small continuous error and no spectral restrictions
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.ProfileLift.Frame

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι]
  {D : E →L[ℝ] E}
variable (p : Frame D ι)

def tolerance := p.α / (‖p.lift‖ + 1)

theorem tol_pos : 0 < p.tolerance := by
  have := p.pos
  unfold tolerance
  positivity

theorem lifted_bound {r : ℝ} (hr : 0 < r) {v : ι → ℂ} (hv : ‖v‖ ≤ 1)
    {e : E} (he : ‖e‖ ≤ p.tolerance * r) :
    ‖r • p.B v + p.lift e‖ ≤ 2 * p.α * r := by
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_of_nonneg hr.le]
  have hb := (p.small v).trans (mul_le_of_le_one_right p.pos.le hv)
  have hl : ‖p.lift e‖ ≤ p.α * r := by
    apply (p.lift.le_opNorm e).trans
    calc
      _ ≤ (‖p.lift‖ + 1) * (p.tolerance * r) := by gcongr; linarith
      _ = p.α * r := by unfold tolerance; field_simp
  linarith [mul_le_mul_of_nonneg_left hb hr.le]

def euler (r : ℝ) (x : E) := x + r • (p.ν • x + D x)

theorem update (r : ℝ) (v : ι → ℂ) (e : E) :
    p.proj ((fun i => gain (p.μ i) r * v i) + (r • p.B v + p.lift e)) =
      p.euler r (p.proj v) + e := by
  have hid : (fun i => gain (p.μ i) r * v i) = v + r • (fun i => p.μ i * v i) := by
    funext i
    simp only [gain, Pi.add_apply, Pi.smul_apply, add_mul, one_mul, smul_mul_assoc]
  rw [hid, euler, p.step, ← add_assoc, add_assoc v, ← smul_add, map_add, map_add, map_smul,
    p.section_eq]

theorem solve {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hs : ∀ j i, Split (p.μ i) p.α (r j))
    (Y : ℕ → (ℕ → ι → ℂ) → E) (hc : ∀ j, ContinuousOn (Y j) (box ι))
    (he : ∀ j, ∀ v ∈ box ι,
      ‖Y j v - p.euler (r j) (p.proj (v j))‖ ≤ p.tolerance * r j) :
    ∃ v ∈ box ι, ∀ j, p.proj (v (j+1)) = Y j v := by
  let e (j : ℕ) (v : ℕ → ι → ℂ) := Y j v - p.euler (r j) (p.proj (v j))
  let d (j : ℕ) (v : ℕ → ι → ℂ) := r j • p.B (v j) + p.lift (e j v)
  have cd (j : ℕ) : ContinuousOn (d j) (box ι) := by
    have ce : ContinuousOn (e j) (box ι) := by
      apply (hc j).sub
      unfold euler
      fun_prop
    exact (((p.cont.comp (continuous_apply j)).const_smul (r j)).continuousOn).add
      (p.lift.continuous.comp_continuousOn ce)
  have hd (j : ℕ) (v) (hv : v ∈ box ι) : ‖d j v‖ ≤ 2 * p.α * r j :=
    p.lifted_bound (hr j) (mem_box.mp hv j) (he j v hv)
  obtain ⟨v,hv,h⟩ := diagonal p.pos hr hs d cd hd
  refine ⟨v,hv,fun j => ?_⟩
  rw [h]
  unfold d
  rw [p.update]
  unfold e
  abel

end Kdv.Proof.ProfileLift.Frame
