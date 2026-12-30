module

public import KdvSolution.Proof.CubicOptimum
public import KdvSolution.Proof.TangentComplete

/-!
# Complete angular orbits and their symmetries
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

/-- The extension is tangential on every sphere. On the unit sphere it is U. -/
def tangent (z : Z N) := ‖z‖^2 • q.m.K₃ z + (D q.m z / 2) • z

theorem tangent_smooth : ContDiff ℝ 1 q.tangent := by
  have hd : ContDiff ℝ 1 (D q.m) :=
    contDiff_iff_contDiffAt.mpr fun x => (q.D_hom.analytic x).contDiffAt
  exact ((contDiff_id.norm_sq ℝ).smul q.k₃_smooth).add
    ((hd.div_const _).smul contDiff_id)

theorem tangent_zero : Tangential q.tangent := by
  intro z
  rw [tangent,inner_add_right]
  erw [real_inner_smul_right z,real_inner_smul_right z,
    real_inner_self_eq_norm_sq]
  linear_combination ‖z‖^2/2 * q.radial z

def Ψ (t : ℝ) (x : Z N) := (tangent_complete q.tangent_smooth q.tangent_zero x).choose t

theorem Ψ_zero (x : Z N) : q.Ψ 0 x = x :=
  (tangent_complete q.tangent_smooth q.tangent_zero x).choose_spec.1

theorem Ψ_deriv (x : Z N) (s : ℝ) :
    HasDerivAt (fun t => q.Ψ t x) (q.tangent (q.Ψ s x)) s :=
  (tangent_complete q.tangent_smooth q.tangent_zero x).choose_spec.2 s

theorem Ψ_cont (x : Z N) : Continuous (fun t => q.Ψ t x) :=
  continuous_iff_continuousAt.mpr fun s => (q.Ψ_deriv x s).continuousAt

theorem Ψ_norm (s : ℝ) (x : Z N) : ‖q.Ψ s x‖ = ‖x‖ := by
  have ht : Tracks q.tangent (fun t => q.Ψ t x) univ :=
    fun t _ => (q.Ψ_deriv x t).hasDerivWithinAt
  exact (ht.preserve_norm convex_univ q.tangent_zero (mem_univ 0) (mem_univ s)).trans
    (congrArg norm (q.Ψ_zero x))

theorem angular : Angular q.m q.Ψ := by
  intro x hx
  refine ⟨q.Ψ_zero x,fun t => ?_⟩
  have he := (q.Ψ_norm t x).trans (sphere_norm.mp hx)
  refine ⟨sphere_norm.mpr he,?_⟩
  simpa only [tangent,he,one_pow,one_smul,angularField] using q.Ψ_deriv x t

theorem Ψ_add (s t : ℝ) (x : Z N) : q.Ψ (s+t) x = q.Ψ s (q.Ψ t x) := by
  apply entire_unique (x:=fun u => q.Ψ (u+t) x) (y:=fun u => q.Ψ u (q.Ψ t x))
    q.tangent_smooth _ (q.Ψ_deriv _) (by rw [zero_add,q.Ψ_zero])
  intro u
  exact (q.Ψ_deriv x (u+t)).comp_add_const u t

theorem Ψ_rotate (t s : ℝ) (x : Z N) : q.Ψ s (R t x) = R t (q.Ψ s x) := by
  apply entire_unique (x:=fun u => q.Ψ u (R t x)) (y:=fun u => R t (q.Ψ u x))
    q.tangent_smooth (q.Ψ_deriv _) _ (by rw [q.Ψ_zero,q.Ψ_zero])
  intro u
  have he : q.tangent (R t (q.Ψ u x)) = R t (q.tangent (q.Ψ u x)) := by
    rw [tangent,tangent,norm_rotate q.crit,q.D_rotate,q.k₃_rotate,R_add q.crit,
      R_smul q.crit,R_smul q.crit]
  rw [he]
  exact (rotation q.crit t).hasFDerivAt.comp_hasDerivAt _ (q.Ψ_deriv x u)

end Kdv.Proof.NormalForm
