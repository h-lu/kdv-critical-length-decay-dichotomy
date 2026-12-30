module

public import KdvSolution.Proof.HomologicalEnergy

/-!
# Period average of the derivative of the fourth-order energy correction
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm

variable {N : ℕ} (q : NormalForm N)

def energy4 (z : Z N) : ℝ := 2 * inner ℝ (z:State N) (q.m.H₃ z) + ‖q.m.H₂ z‖^2

theorem orbit_energy4 (z : Z N) (s : ℝ) :
    HasDerivAt (fun t => q.energy4 (R t z))
      (-(G q.m z s)^2 - 2 * inner ℝ z (q.m.K₃ z)) s := by
  have hd := R_deriv q.crit z s
  have hx : HasDerivAt (fun t => (R t z:State N)) (AM (R s z):State N) s :=
    (M N).subtypeL.hasFDerivAt.comp_hasDerivAt _ hd
  have h₃ := (q.h₃.diff _).hasFDerivAt.comp_hasDerivAt _ hd
  have h₂ := (q.h₂.diff _).hasFDerivAt.comp_hasDerivAt _ hd
  refine (((hx.inner ℝ h₃).const_mul 2).add h₂.norm_sq).congr_deriv ?_
  have he := q.quartic_balance (R s z)
  rw [q.k₃_rotate,inner_rotate q.crit] at he
  unfold G
  rw [← he]
  dsimp only [Function.comp_apply]
  ring

theorem radial (z : Z N) : 2 * inner ℝ z (q.m.K₃ z) = -D q.m z := by
  have hp := period_pos q.crit
  have hc := q.G_cont z
  have he := int_eq_sub hp.le (q.orbit_energy4 z) (by fun_prop)
  have he' : R (period N) z = R 0 z := by simpa only [zero_add] using rotate_period q.crit 0 z
  rw [he',sub_self,integral_sub (cont_int (by fun_prop) _) (cont_int continuous_const _),
    integral_neg,int_const hp.le,smul_eq_mul] at he
  rw [D,← neg_div,eq_div_iff hp.ne']
  linarith

end Kdv.Proof.NormalForm
