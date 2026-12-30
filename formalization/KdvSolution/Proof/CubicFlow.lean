module

public import KdvSolution.Proof.RadialIdentity
public import KdvSolution.Proof.CompleteIVP

/-!
# Canonical cubic semiflow, rotation equivariance and signed scaling
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm

variable {N : ℕ} (q : NormalForm N)

variable {t s T lo hi : ℝ} {z a : Z N}

theorem k₃_smooth : ContDiff ℝ 1 q.m.K₃ :=
  contDiff_iff_contDiffAt.mpr fun x => (q.k₃.analytic x).contDiffAt
theorem k₃_inward : RadialDecrease q.m.K₃ := by
  intro x
  linarith [q.radial x,q.D_nonneg x]

def Φ (s : ℝ) (a : Z N) := (complete_ivp q.k₃_smooth q.k₃_inward a).choose s

theorem Φ_zero (a : Z N) : q.Φ 0 a = a :=
  (complete_ivp q.k₃_smooth q.k₃_inward a).choose_spec.1

theorem Φ_path (a : Z N) : Tracks q.m.K₃ (fun t => q.Φ t a) (Ici 0) :=
  (complete_ivp q.k₃_smooth q.k₃_inward a).choose_spec.2

theorem cubic : Cubic q.m q.Φ := fun a =>
  ⟨q.Φ_zero a,q.Φ_path a,fun _ hy hd =>
    Tracks.forward hd (q.Φ_path a) q.k₃_smooth (hy.trans (q.Φ_zero a).symm)⟩

theorem Φ_norm (hs : 0 ≤ s) (a : Z N) : ‖q.Φ s a‖ ≤ ‖a‖ := by
  calc
    _ ≤ ‖q.Φ 0 a‖ := (q.Φ_path a).nonincreasing (convex_Ici _) q.k₃_inward (mem_Ici.mpr le_rfl) hs hs
    _ = _ := by rw [q.Φ_zero]

theorem Φ_origin (hs : 0 ≤ s) : q.Φ s 0 = 0 :=
  norm_le_zero_iff.mp (by simpa using q.Φ_norm hs 0)

theorem Φ_inj (hs : 0 ≤ s) : Function.Injective (q.Φ s) := by
  intro a b he
  have h := ((q.Φ_path a).mono Icc_subset_Ici_self).backward
    ((q.Φ_path b).mono Icc_subset_Ici_self) q.k₃_smooth he (left_mem_Icc.mpr hs)
  simpa only [q.Φ_zero] using h

theorem Φ_ne (ha : a ≠ 0) (hs : 0 ≤ s) : q.Φ s a ≠ 0 :=
  fun he => ha (q.Φ_inj hs (he.trans (q.Φ_origin hs).symm))

theorem Φ_add (hs : 0 ≤ s) (ht : 0 ≤ t) (a : Z N) :
    q.Φ (s+t) a = q.Φ s (q.Φ t a) := by
  apply (q.cubic _).2.2 (fun u => q.Φ (u+t) a) (by rw [zero_add]) _ hs
  intro u hu
  have h := (q.Φ_path a (u+t) (add_nonneg hu ht)).scomp u
    ((hasDerivAt_id' u).add_const t).hasDerivWithinAt
    (show MapsTo (fun v => v+t) (Ici 0) (Ici 0) from fun _ hv => add_nonneg hv ht)
  rw [one_smul] at h
  exact h

theorem Φ_rotate (t : ℝ) (hs : 0 ≤ s) (a : Z N) :
    q.Φ s (R t a) = R t (q.Φ s a) := by
  symm
  apply (q.cubic _).2.2 (fun u => R t (q.Φ u a)) (by rw [q.Φ_zero]) _ hs
  intro u hu
  rw [q.k₃_rotate]
  exact (rotation q.crit t).hasFDerivAt.comp_hasDerivWithinAt _ (q.Φ_path a u hu)

theorem Φ_scale (hs : 0 ≤ s) (r : ℝ) (a : Z N) :
    q.Φ s (r • a) = r • q.Φ (r^2*s) a := by
  symm
  apply (q.cubic _).2.2 (fun u => r • q.Φ (r^2*u) a) (by rw [mul_zero,q.Φ_zero]) _ hs
  intro u hu
  have hm : MapsTo (fun v => r^2*v) (Ici 0) (Ici 0) :=
    fun _ hv => mul_nonneg (sq_nonneg _) hv
  have h := ((q.Φ_path a _ (hm hu)).scomp u
    ((hasDerivAt_id' u).const_mul (r^2)).hasDerivWithinAt hm).const_smul r
  rw [smul_smul,mul_one,show r*r^2=r^3 by ring] at h
  rw [q.k₃.scale]
  exact h

end Kdv.Proof.NormalForm
