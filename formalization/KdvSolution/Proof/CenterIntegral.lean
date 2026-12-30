module

public import KdvSolution.Proof.Transport

/-!
# Periodic primitive in the rotating center coordinates
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {t s T : ℝ}
variable {F G : Z N → State N} {k : ℕ}

def centerIntegral (F : Z N → State N) (z : Z N) :=
  -((period N)⁻¹) • ∫ t in (0:ℝ)..period N, t • conjugated F z t

theorem centerIntegral_hom (h : Critical N) (hF : Homogeneous k F) :
    Homogeneous k (centerIntegral F) := by
  have hr : Continuous (fun p : ℝ × Z N => R (-p.1) p.2) :=
    R_comp_cont continuous_fst.neg continuous_snd
  have hl : Continuous (fun p : ℝ × State N => p.1 • R p.1 (P N p.2)) :=
    continuous_fst.smul (R_comp_cont continuous_fst ((P N).continuous.comp continuous_snd))
  exact (hF.integrated 0 (period N) (fun s => rotation h (-s))
    (fun s => s • (rotation h s).comp (P N)) hr hl).smul _

theorem centerIntegral_move (h : Critical N) (hF : Continuous F) (z : Z N) (s : ℝ) :
    R s (centerIntegral F (R (-s) z)) =
      -((period N)⁻¹) • ∫ t in (0:ℝ)..period N, t • conjugated F z (t+s) := by
  have hc : Continuous (fun t : ℝ => t • conjugated F (R (-s) z) t) :=
    continuous_id'.smul (conj_cont hF _)
  rw [centerIntegral,R_smul h]
  congr 1
  change rotation h s _ = _
  rw [← (rotation h s).intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  change R s (t • conjugated F (R (-s) z) t) = t • conjugated F z (t+s)
  rw [R_smul h,conj_rotate h,← rotate_add h,add_neg_cancel,rotate_zero h,neg_neg]

theorem centerIntegral_deriv (h : Critical N) (hF : Continuous F) (z : Z N) :
    HasDerivWithinAt (fun s => semi h s (centerIntegral F (R (-s) z) : State N))
      (-(P N (F z) : State N) + (meanProjection F z : State N)) (Ici 0) 0 := by
  have hd := slide_weight (period_pos h) (conj_cont hF z) (conj_periodic h F z)
  rw [show conjugated F z 0 = P N (F z) by simp [conjugated,rotate_zero h],
    ← mean_eq h] at hd
  have he := (M N).subtypeL.hasFDerivAt.comp_hasDerivAt 0 hd
  rw [map_add,map_neg] at he
  apply he.hasDerivWithinAt.congr
  · intro s hs
    rw [S_mode h hs,centerIntegral_move h hF]
    rfl
  rw [S_mode h le_rfl,centerIntegral_move h hF]
  rfl

end Kdv.Proof
