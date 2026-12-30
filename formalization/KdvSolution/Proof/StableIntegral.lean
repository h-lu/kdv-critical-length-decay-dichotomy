module

public import KdvSolution.Proof.Transport

/-!
# The stable part of the homological inverse
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {t s T : ℝ}
variable {F G : Z N → State N} {k : ℕ}

def orbitForce (h : Critical N) (T : ℝ) (F : Z N → State N) (z : Z N) (s : ℝ) : State N :=
  semi h s (periodInv h T (F (R (-s) z)))

def stableIntegral (h : Critical N) (T : ℝ) (F : Z N → State N) (z : Z N) :=
  ∫ t in (0:ℝ)..T, orbitForce h T F z t

theorem orbitForce_cont (h : Critical N) (T : ℝ) (hF : Continuous F) (z : Z N) :
    Continuous (orbitForce h T F z) := by
  have hc : Continuous (fun t : ℝ => periodInv h T (F (R (-t) z))) :=
    (periodInv h T).continuous.comp (hF.comp ((R_smooth z).continuous.comp continuous_neg))
  have hh := (maximal (len_pos h) ℝ).S_joint.comp (continuous_id'.prodMk hc)
  simp only [Function.comp_def] at hh
  exact hh

theorem stableIntegral_hom (h : Critical N) (T : ℝ) (hF : Homogeneous k F) :
    Homogeneous k (stableIntegral h T F) := by
  have hr : Continuous (fun p : ℝ × Z N => R (-p.1) p.2) :=
    R_comp_cont continuous_fst.neg continuous_snd
  exact (hF.post (periodInv h T)).integrated 0 T (fun s => rotation h (-s)) (semi h)
    hr (maximal (len_pos h) ℝ).S_joint

theorem stableIntegral_move (h : Critical N) (hT : 0 ≤ T) (hF : Continuous F)
    (z : Z N) (hs : 0 ≤ s) :
    semi h s (stableIntegral h T F (R (-s) z)) =
      ∫ t in (0:ℝ)..T, orbitForce h T F z (t+s) := by
  rw [stableIntegral,← (semi h s).intervalIntegral_comp_comm
    ((orbitForce_cont h T hF _).intervalIntegrable _ _)]
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT]
    intro t ht
    simp only [orbitForce]
    rw [← rotate_add h,← (maximal (len_pos h) ℝ).S_add hs ht.1,
      show -(t+s) = -t + -s by ring,add_comm s t]

theorem stableIntegral_deriv (h : Critical N) (hg : GoodPeriod N T) (hF : Continuous F)
    (z : Z N) :
    HasDerivWithinAt (fun s => semi h s (stableIntegral h T F (R (-s) z)))
      (-(Q N (F z) : State N)) (Ici 0) 0 := by
  have he : R (-T) z = z := by
    calc
      _ = R (-T) (R T z) := by rw [good_return h hg]
      _ = _ := by rw [← rotate_add h,neg_add_cancel,rotate_zero h]
  have hd := slide (orbitForce_cont h T hF z) T
  have he' : orbitForce h T F z T - orbitForce h T F z 0 = -(Q N (F z) : State N) := by
    rw [orbitForce,orbitForce,he,neg_zero,rotate_zero h,(maximal (len_pos h) ℝ).S_zero,
      ← periodInv_solve h hg,neg_sub]
  rw [he'] at hd
  exact hd.hasDerivWithinAt.congr (fun _ hs => stableIntegral_move h (good_pos h hg).le hF z hs)
    (stableIntegral_move h (good_pos h hg).le hF z le_rfl)

end Kdv.Proof
