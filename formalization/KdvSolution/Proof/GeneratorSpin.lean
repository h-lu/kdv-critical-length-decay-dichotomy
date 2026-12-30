module

public import KdvSolution.Proof.ContinuousProfile
public import KdvSolution.Proof.ModalSeeds

/-!
# The modal generator as a symmetry of the rescaled field
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

open Variation ProfileLift
variable {N : ℕ} {a i : Pair} {z v : Z N} {t s x y : ℝ} {q : NormalForm N}

def spinGen (hN : Critical N) (s : ℝ) := s • generatorM hN

theorem spin_skew (hN : Critical N) (s : ℝ) : Skew (spinGen hN s) := by
  have he (x : Z N) : inner ℝ x (spinGen hN s x) = 0 := by
    change inner ℝ x (s • AM x) = 0
    erw [real_inner_smul_right x,AM_inner hN, mul_zero]
  intro x y
  have h := he (x+y)
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,he,he] at h
  rw [real_inner_comm y]
  linarith

theorem exp_spin (hN : Critical N) (s t : ℝ) (z : Z N) :
    expOp (spinGen hN s) t z = R (s*t) z := by
  let A := spinGen hN s
  let f (t : ℝ) := expOp A t z - R (s*t) z
  have hr (u : ℝ) : HasDerivAt (fun t => R (s*t) z) (A (R (s*u) z)) u := by
    simpa only [Function.comp_def,mul_one] using!
      (R_deriv hN z (s*u)).scomp u ((hasDerivAt_id' u).const_mul s)
  have hd (u : ℝ) : HasDerivAt f (A (f u)) u := by
    unfold f
    rw [map_sub]
    exact (exp_apply_deriv A z u).sub (hr u)
  have hn (u : ℝ) : HasDerivAt (fun t => ‖f t‖^2) 0 u := by
    apply (hd u).norm_sq.congr_deriv
    change 2 * inner ℝ (f u) (s • AM (f u)) = _
    erw [real_inner_smul_right (f u),AM_inner hN,mul_zero,mul_zero]
  have h := is_const_of_deriv_eq_zero (fun u => (hn u).differentiableAt)
    (fun u => (hn u).deriv) t 0
  have h0 : f 0 = 0 := by simp [f,exp_zero,rotate_zero hN]
  rw [h0,norm_zero,zero_pow (by decide)] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

namespace NormalForm

theorem F_rotate (q : NormalForm N) (t : ℝ) (z : Z N) :
    F q.m (R t z) = R t (F q.m z) := by
  rw [F,F,Kdv.dilate,Kdv.dilate,q.k₃_rotate,R_add q.crit,R_smul q.crit]

theorem spin_symmetry (q : NormalForm N) (s : ℝ) : Symmetry q.m (spinGen q.crit s) := by
  refine ⟨spin_skew _ _,fun t x => ?_⟩
  change F q.m (expOp _ t x) = expOp _ t _
  rw [exp_spin,exp_spin,q.F_rotate]

end NormalForm

end Kdv.Proof
