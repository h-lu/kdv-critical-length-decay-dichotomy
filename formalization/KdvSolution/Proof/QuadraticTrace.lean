module

public import KdvSolution.Proof.PeriodicDefect
public import KdvSolution.Proof.TotalForce

/-!
# Identification of the quadratic rotation and full boundary trace
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm

variable {N : ℕ} (q : NormalForm N)

theorem real_force (z : Z N) (b : H (len N) ℂ)
    (hb : ⇑b =ᵐ[interval (len N)] fullForce z) :
    realPart (len N) b = q.F₂ z - (rotationDrift z:State N) := by
  apply Lp.ext
  filter_upwards [realPart_ae b,hb,fullForce_ae q z] with x hr hf he
  rw [hr,hf,← he,Complex.ofReal_re]

theorem trace_formula (z : Z N) :
    q.m.K₂ z = rotationDrift z ∧ q.m.τ₂ z = (fullTerm z).re := by
  obtain ⟨u,hu,hs⟩ := periodic_total q.crit z
  let F := realPart (len N)
  let y := fun t => q.m.H₂ (R t z) - F (u t)
  let d := rotationDrift z - q.m.K₂ z
  let g := fun t => q.m.τ₂ (R t z) - (fullTerm (R t z)).re
  have hy : Function.Periodic y (period N) := by
    intro t
    simp only [y,hu t,rotate_period q.crit]
  suffices d = 0 ∧ g 0 = 0 by
    simp only [d,g,rotate_zero q.crit,sub_eq_zero] at this
    exact ⟨this.1.symm,this.2⟩
  apply periodic_defect q.crit y d g hy
  intro t
  obtain ⟨v,b,du,hb,hg⟩ := hs t
  refine ⟨fderiv ℝ q.m.H₂ (R t z) (AM (R t z)) - F v,?_,?_⟩
  · exact ((q.h₂.diff _).hasFDerivAt.comp_hasDerivAt _ (R_deriv q.crit z t)).fun_sub
      (F.hasFDerivAt.comp_hasDerivAt _ du)
  have hh : Graph (F (u t)) (F (v-b)) (fullTerm (R t z)).re :=
    graph_post q.length Complex.reCLM hg
  have he := ((q.j₂ (R t z)).graph q.length.le).sub q.length.le hh
  have hd : R t d = rotationDrift (R t z) - q.m.K₂ (R t z) := by
    rw [drift_rotation q.crit,q.k₂_rotate]
    exact map_sub (rotation q.crit t) _ _
  have hf : F b = q.F₂ (R t z) - (rotationDrift (R t z):State N) := q.real_force _ _ hb
  rw [rhs,← q.k₂_eq,map_sub,hf] at he
  rw [hd,Submodule.coe_sub]
  convert he using 1
  abel

end Kdv.Proof.NormalForm
