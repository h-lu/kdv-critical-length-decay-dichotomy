module

public import KdvSolution.Proof.DegreeBounds

/-!
# Rotating a differentiable path in the neutral space
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm

variable {N : ℕ} (q : NormalForm N)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : ℝ → E} {v : E} {s : Set ℝ} {t : ℝ}

omit q in
theorem moving_linear {B : ℝ → E →L[ℝ] E} (hc : Continuous (fun p : ℝ × E => B p.1 p.2))
    (hd : HasDerivWithinAt x v s t) {w : E}
    (hb : HasDerivAt (fun r => B r (x t)) w t) :
    HasDerivWithinAt (fun r => B r (x r)) (B t v + w) s t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd ⊢
  have ht : Tendsto (fun r : ℝ => r) (𝓝[s \ {t}] t) (𝓝 t) := nhdsWithin_le_nhds
  have hi := (hc.tendsto (t,v)).comp (ht.prodMk_nhds hd)
  have hj := hasDerivWithinAt_iff_tendsto_slope.mp (hb.hasDerivWithinAt (s:=s))
  refine (hi.add hj).congr fun r => ?_
  simp only [slope_def_module,Function.comp_def,map_smul,map_sub,← smul_add,sub_add_sub_cancel]

theorem rotate_path {u : ℝ → Z N} (hd : HasDerivWithinAt u (q.slowField (u t)) s t) :
    HasDerivWithinAt (fun r => R r (u r)) (q.field (R t (u t))) s t := by
  have he := moving_linear (B:=rotation q.crit) (R_joint N) hd (R_deriv q.crit (u t) t)
  change HasDerivWithinAt (fun r => R r (u r)) (R t (q.slowField (u t)) + AM (R t (u t))) s t at he
  rw [slowField,R_add q.crit,← q.k₂_rotate,← q.k₃_rotate,add_comm,← add_assoc] at he
  exact he

end Kdv.Proof.NormalForm
