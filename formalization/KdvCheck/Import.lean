module

public import Mathlib

/-! Environment test only. No KdV claim and no external proof are imported. -/
@[expose] public section
open MeasureTheory
namespace KdvCheck

/-- Real energy space used in the import test. -/
noncomputable abbrev Space (L : ℝ) := Lp ℝ 2 (volume.restrict (Set.Ioo 0 L))

/-- Small environment test involving the interval Hilbert norm. -/
theorem norm_sq (L : ℝ) (u : Space L) : inner ℝ u u = ‖u‖ ^ 2 := by
  exact real_inner_self_eq_norm_sq u

#print axioms norm_sq
#check LinearIndependent
#check Algebra.trdeg
#check IntermediateField.adjoin
#check AnalyticOnNhd
#check HasFDerivAt
#check Metric.hausdorffDist
#check Submodule.orthogonalProjectionOnto
#check HasDerivWithinAt
#check MeasureTheory.MemLp.toLp
#check NormedSpace.exp
end KdvCheck
