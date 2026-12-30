module

public import KdvSolution.Proof.Projections

/-!
# Removing the unit multiplier on the stable summand
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {t s T : ℝ}

def periodInv (h : Critical N) (T : ℝ) : State N →L[ℝ] State N :=
  (M N)ᗮ.subtypeL.comp ((Ring.inverse (1 - stableMap h T)).comp (Q N))

theorem period_unit (h : Critical N) (hg : GoodPeriod N T) :
    IsUnit (1 - stableMap h T) :=
  isUnit_one_sub_of_norm_lt_one (x:=stableMap h T) ((good_contraction h hg).trans (by norm_num))

theorem periodInv_solve (h : Critical N) (hg : GoodPeriod N T) (x : State N) :
    periodInv h T x - semi h T (periodInv h T x) = (Q N x:State N) := by
  let B := stableMap h T
  let w := Ring.inverse (1 - B) (Q N x)
  have he : w - B w = Q N x := by
    change ((1 - B) * Ring.inverse (1 - B)) (Q N x) = _
    rw [Ring.mul_inverse_cancel _ (period_unit h hg)]
    rfl
  change (w:State N) - semi h T (w:State N) = _
  rw [← stableMap_apply h (good_pos h hg).le]
  exact congrArg Subtype.val he

theorem fixed_center (h : Critical N) (hg : GoodPeriod N T) {x : State N}
    (hx : semi h T x = x) : (P N x:State N) = x := by
  have he : stableMap h T (Q N x) = Q N x := by rw [← Q_S h (good_pos h hg).le,hx]
  have hw : Q N x = 0 := by
    have he' : (1 - stableMap h T) (Q N x) = 0 := sub_eq_zero.mpr he.symm
    have hU := Ring.inverse_mul_cancel _ (period_unit h hg)
    simpa only [mul_apply_eq_comp,he',map_zero,one_apply_eq_self] using
      (DFunLike.congr_fun hU (Q N x)).symm
  simpa only [hw,Submodule.coe_zero,add_zero] using PQ x

end Kdv.Proof
