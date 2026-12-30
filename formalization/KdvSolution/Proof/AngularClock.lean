module

public import KdvSolution.Proof.OrbitContinuity

/-!
# Angular integrating factor on both half-lines and its primitive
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

def exponent (x : Z N) (t : ℝ) := ∫ s in (0:ℝ)..t, D q.m (q.Ψ s x)
def growth (x : Z N) (t : ℝ) := Real.exp (q.exponent x t)
def clock (x : Z N) (t : ℝ) := ∫ s in (0:ℝ)..t, q.growth x s

theorem exponent_zero (x : Z N) : q.exponent x 0 = 0 := by simp [exponent]
theorem growth_zero (x : Z N) : q.growth x 0 = 1 := by simp [growth,q.exponent_zero]
theorem clock_zero (x : Z N) : q.clock x 0 = 0 := by simp [clock]
theorem growth_pos (x : Z N) (t : ℝ) : 0 < q.growth x t := Real.exp_pos _

theorem d_along (x : Z N) : Continuous (fun s => D q.m (q.Ψ s x)) :=
  q.D_hom.cont.comp (q.Ψ_cont x)

omit q in
theorem integral_origin_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in (0:ℝ)..u, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem exponent_deriv (x : Z N) (t : ℝ) :
    HasDerivAt (q.exponent x) (D q.m (q.Ψ t x)) t := integral_origin_deriv (q.d_along x) t

theorem growth_deriv (x : Z N) (t : ℝ) :
    HasDerivAt (q.growth x) (q.growth x t * D q.m (q.Ψ t x)) t :=
  (q.exponent_deriv x t).exp

theorem growth_cont (x : Z N) : Continuous (q.growth x) :=
  continuous_iff_continuousAt.mpr fun t => (q.growth_deriv x t).continuousAt

theorem clock_deriv (x : Z N) (t : ℝ) : HasDerivAt (q.clock x) (q.growth x t) t :=
  integral_origin_deriv (q.growth_cont x) t

theorem clock_cont (x : Z N) : Continuous (q.clock x) :=
  continuous_iff_continuousAt.mpr fun t => (q.clock_deriv x t).continuousAt

theorem clock_strict (x : Z N) : StrictMono (q.clock x) :=
  strictMono_of_deriv_pos fun t => (q.clock_deriv x t).deriv.symm ▸ q.growth_pos x t

theorem growth_weight (x : Z N) (ht : t ≤ 0) :
    q.growth x t = radialWeight q.m q.Ψ x t := by
  rw [growth,exponent,radialWeight,intervalIntegral.integral_symm,
    intervalIntegral.integral_of_le ht,integral_Icc_eq_integral_Ioc]

theorem exponent_add (x : Z N) (s t : ℝ) :
    q.exponent (q.Ψ t x) s = q.exponent x (s+t) - q.exponent x t := by
  simp only [exponent,← q.Ψ_add]
  rw [intervalIntegral.integral_comp_add_right (fun v => D q.m (q.Ψ v x)) t,zero_add]
  exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
    ((q.d_along x).intervalIntegrable _ _) ((q.d_along x).intervalIntegrable _ _))

theorem growth_add (x : Z N) (s t : ℝ) :
    q.growth (q.Ψ t x) s = q.growth x (s+t) / q.growth x t := by
  rw [growth,q.exponent_add,Real.exp_sub]
  rfl

theorem growth_rotate (x : Z N) (t : ℝ) : q.growth (R t x) = q.growth x := by
  funext s
  simp only [growth,exponent,q.Ψ_rotate,q.D_rotate]

end Kdv.Proof.NormalForm
