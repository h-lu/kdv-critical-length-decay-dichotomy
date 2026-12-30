module

public import KdvSolution.Proof.RadiusLaw
public import KdvSolution.Proof.ChangeTime

/-!
# The cubic solution in the backward angular coordinate
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm

variable {N : ℕ} (q : NormalForm N)

variable {t s T lo hi : ℝ} {z a : Z N}
variable {x y : Z N}

variable {r u v : ℝ}

def magnitude (x : Z N) (r t : ℝ) := r / Real.sqrt (q.growth x t)
def polar (x : Z N) (r t : ℝ) := q.magnitude x r t • q.Ψ t x
def elapsed (x : Z N) (r u t : ℝ) := (q.clock x t - q.clock x u) / r^2

theorem magnitude_sq (x : Z N) (r s : ℝ) :
    (q.magnitude x r s)^2 = r^2 / q.growth x s := by
  rw [magnitude,div_pow,Real.sq_sqrt (q.growth_pos _ _).le]

theorem magnitude_deriv (x : Z N) (r t : ℝ) :
    HasDerivAt (q.magnitude x r)
      (-(q.magnitude x r t * (D q.m (q.Ψ t x)/2))) t := by
  have hp := q.growth_pos x t
  have hs := Real.sqrt_pos.mpr hp
  refine ((hasDerivAt_const t r).fun_div ((q.growth_deriv x t).sqrt hp.ne') hs.ne').congr_deriv ?_
  rw [Real.sq_sqrt hp.le,magnitude]
  field_simp
  ring

theorem elapsed_deriv (x : Z N) (r u t : ℝ) :
    HasDerivAt (q.elapsed x r u) (q.growth x t / r^2) t :=
  ((q.clock_deriv x t).sub_const _).div_const _

theorem polar_deriv (hx : x ∈ sphereM N) (hr : 0 < r) (t : ℝ) :
    HasDerivAt (q.polar x r) ((q.growth x t / r^2) • q.m.K₃ (q.polar x r t)) t := by
  have hm : q.growth x t / r^2 * (q.magnitude x r t)^3 = q.magnitude x r t := by
    rw [pow_succ (q.magnitude x r t) 2,q.magnitude_sq,← mul_assoc]
    have hp := q.growth_pos x t
    field_simp
  refine ((q.magnitude_deriv x r t).fun_smul ((q.angular x hx).2 t).2).congr_deriv ?_
  rw [polar,q.k₃.scale,smul_smul,hm,angularField,smul_add,smul_smul,neg_smul]
  abel

theorem polar_value (hx : x ∈ sphereM N) (hr : 0 < r) (huv : u ≤ v) :
    q.Φ (q.elapsed x r u v) (q.polar x r u) = q.polar x r v := by
  let z := q.polar x r u
  let X := fun t => q.Φ (q.elapsed x r u t) z
  have ht : MapsTo (q.elapsed x r u) (Icc u v) (Ici 0) :=
    fun _ h => div_nonneg (sub_nonneg.mpr ((q.clock_strict x).monotone h.1)) (sq_nonneg _)
  have hX (t : ℝ) (h : t ∈ Icc u v) :
      HasDerivWithinAt X ((q.growth x t / r^2) • q.m.K₃ (X t)) (Icc u v) t :=
    (q.Φ_path z _ (ht h)).scomp t (q.elapsed_deriv x r u t).hasDerivWithinAt ht
  have hc : Continuous (fun t => q.growth x t / r^2) := (q.growth_cont x).div_const _
  have he : X u = q.polar x r u := by simp [X,elapsed,q.Φ_zero,z]
  exact variable_speed_unique q.k₃_smooth hc.continuousOn hX
    (fun t _ => (q.polar_deriv hx hr t).hasDerivWithinAt) he (right_mem_Icc.mpr huv)

theorem polar_zero (x : Z N) (r : ℝ) : q.polar x r 0 = r • x := by
  simp [polar,magnitude,q.growth_zero,q.Ψ_zero]

end Kdv.Proof.NormalForm
