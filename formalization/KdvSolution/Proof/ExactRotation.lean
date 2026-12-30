module

public import KdvSolution.Proof.CubicExpansion
public import KdvSolution.Proof.ModelIVP

/-!
# Time change and exact factorization of the reduced equation
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm

variable {N : ℕ} (q : NormalForm N)

variable {t s T lo hi : ℝ} {z a : Z N}

theorem field_smooth : ContDiff ℝ 1 q.field := by
  have h₂ : ContDiff ℝ 1 q.m.K₂ :=
    contDiff_iff_contDiffAt.mpr fun x => (q.k₂.analytic x).contDiffAt
  exact ((generatorM q.crit).contDiff.add h₂).add q.k₃_smooth

theorem approx_unique {x y : ℝ → Z N} (hx : Approximation q.m T z x)
    (hy : Approximation q.m T z y) : EqOn x y (Icc 0 T) :=
  Tracks.unique (f:=q.field) hx.2 hy.2 q.field_smooth (hx.1.trans hy.1.symm)

theorem shift_deriv (hs : s ∈ Icc 0 T) (z : Z N) :
    HasDerivWithinAt (fun t => Kdv.shift q.Φ t z) (1+3/2*c (q.Φ s z)) (Icc 0 T) s := by
  have hc : ContinuousOn (fun t => c (q.Φ t z)) (Icc 0 T) :=
    (standing N).continuous.comp_continuousOn ((q.Φ_path z).mono Icc_subset_Ici_self).cont
  have hi := (primitive_integral (integral_closed hc)).deriv hc hs
  exact (hasDerivAt_id' s).hasDerivWithinAt.add (hi.const_mul (3/2))

/-- The value of the shifted rotation along the actual cubic solution. -/
def path (s : ℝ) (z : Z N) := R (Kdv.shift q.Φ s z) (q.Φ s z)

theorem path_zero (z : Z N) : q.path 0 z = z := by
  simp [path,Kdv.shift,integral_0,q.Φ_zero,rotate_zero q.crit]

theorem path_norm (t : ℝ) (z : Z N) : ‖q.path t z‖ = ‖q.Φ t z‖ :=
  norm_rotate q.crit _ _

theorem path_solves (T : ℝ) (z : Z N) : Approximation q.m T z (fun s => q.path s z) := by
  refine ⟨q.path_zero z,fun s hs => ?_⟩
  let θ := fun t => Kdv.shift q.Φ t z
  let x := fun t => q.Φ t z
  let S := Icc (0:ℝ) T
  have dh := q.shift_deriv hs z
  have dx := (q.Φ_path z).mono Icc_subset_Ici_self s hs
  have he : HasDerivWithinAt (fun t => R (θ t) (x s))
      ((1+3/2*c (x s)) • AM (R (θ s) (x s))) S s :=
    (R_deriv q.crit (x s) (θ s)).scomp_hasDerivWithinAt _ dh
  have hg : HasDerivWithinAt (fun t => R (θ t) (x t))
      (R (θ s) (q.m.K₃ (x s)) + (1+3/2*c (x s)) • AM (R (θ s) (x s))) S s := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hi := (R_joint N).tendsto (θ s,q.m.K₃ (x s))
    have ht : Tendsto θ (𝓝[S \ {s}] s) (𝓝 (θ s)) :=
      dh.continuousWithinAt.mono sdiff_subset
    have ht' := hi.comp (ht.prodMk_nhds (hasDerivWithinAt_iff_tendsto_slope.mp dx))
    refine (ht'.add (hasDerivWithinAt_iff_tendsto_slope.mp he)).congr fun t => ?_
    change R (θ t) (slope x s t) + slope (fun v => R (θ v) (x s)) s t =
      slope (fun v => R (θ v) (x v)) s t
    change rotation q.crit (θ t) _ + _ = _
    simp only [slope_def_module,map_smul,map_sub]
    change _ • (R (θ t) (x t) - R (θ t) (x s)) + _ = _
    rw [← smul_add,sub_add_sub_cancel]
  change HasDerivWithinAt (fun t => R (θ t) (x t)) (q.field (R (θ s) (x s))) S s
  rw [field,(q.trace_formula _).1,rotationDrift,c_rotate q.crit,q.k₃_rotate]
  rw [add_smul,one_smul,add_comm] at hg
  exact hg

end Kdv.Proof.NormalForm
