module

public import KdvSolution.Proof.QuarticBounds
public import KdvSolution.Proof.CubicCancellation

/-!
# Polarized energy identities for the graph and the symmetric spatial force
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {L : ℝ} {x y u v a b : H L ℝ} {τ : ℝ}

theorem graph_cross (hL : 0 ≤ L) (hx : KJet x a u 0) (hy : KJet y b v τ) :
    inner ℝ a y + inner ℝ x b = 0 := by
  have hh := (hx.add hy).energy hL
  simp only [zero_add,inner_add_left,inner_add_right] at hh
  rw [real_inner_comm y a]
  have he := hx.energy hL
  rw [norm_zero] at he
  linarith [hy.energy hL]

theorem jet_no_work (hL : 0 < L) (hx : KJet x a u τ) :
    inner ℝ x (symFlux hL u u) = 0 := by
  have he := (zero_iff_edge hL.le).mpr hx.1
  rw [symFlux_self]
  exact cubic_zero hL he (flux_ae hL he _)

theorem flux_cross (hL : 0 < L) (hx : KJet x a u 0) (hy : KJet y b v τ) :
    2 * inner ℝ x (symFlux hL u v) + inner ℝ y (symFlux hL u u) = 0 := by
  have hp := jet_no_work hL (hx.add hy)
  have hm := jet_no_work hL (hx.sub hy)
  simp only [map_add,map_sub,add_apply,sub_apply,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,symFlux_comm hL v u] at hp hm
  linarith only [hp,hm,jet_no_work hL hy]

theorem inner_rotate (h : Critical N) (s : ℝ) (z w : Z N) :
    inner ℝ (R s z) (R s w) = inner ℝ z w := by
  have he := norm_add_sq_real (R s z) (R s w)
  rw [← R_add h,norm_rotate h,norm_rotate h,norm_rotate h] at he
  linarith [norm_add_sq_real z w]

namespace NormalForm
variable (q : NormalForm N)
local notation "⟬" a ", " b "⟭" => inner ℝ (a:State N) (b:State N)

theorem second_tangency (z : Z N) :
    ⟬q.m.K₂ z, q.m.H₂ z⟭ + ⟬z, fderiv ℝ q.m.H₂ z (q.m.K₂ z)⟭ = 0 := by
  have hg := graph_cross q.length.le (q.j₁ z) (q.j₂ z)
  have hn : ⟬z, q.m.K₂ z⟭ = 0 := by
    have ham : inner ℝ (z:State N) (AM z:State N) = 0 := AM_inner q.crit z
    rw [(q.trace_formula z).1,rotationDrift,Submodule.coe_smul_of_tower,real_inner_smul_right,ham,mul_zero]
  have hf : ⟬z, q.F₂ z⟭ = 0 := q.eq₂ z ▸ jet_no_work q.length (q.j₁ z)
  rw [rhs,← q.k₂_eq,inner_add_right,inner_sub_right,hf,hn,sub_zero,add_zero] at hg
  rw [(q.trace_formula z).1,rotationDrift,Submodule.coe_smul_of_tower,map_smul,
    real_inner_smul_left,real_inner_smul_right,← mul_add,hg,mul_zero]

theorem quartic_balance (z : Z N) :
    2 * (⟬AM z, q.m.H₃ z⟭ + ⟬z, fderiv ℝ q.m.H₃ z (AM z)⟭) +
    2 * ⟬q.m.H₂ z, fderiv ℝ q.m.H₂ z (AM z)⟭ =
      -(q.m.τ₂ z)^2 - 2 * inner ℝ z (q.m.K₃ z) := by
  have h2 := (q.j₂ z).energy q.length.le
  have h3 := graph_cross q.length.le (q.j₁ z) (q.j₃ z)
  rw [rhs,← q.k₂_eq,inner_add_right,inner_sub_right,q.eq₂,Real.norm_eq_abs,sq_abs,
    real_inner_comm (q.m.K₂ z:State N) (q.m.H₂ z)] at h2
  rw [rhs,← q.k₃_eq,inner_add_right,inner_sub_right,q.eq₃,inner_sub_right,
    real_inner_smul_right] at h3
  change _ = _ - 2 * ⟬z, q.m.K₃ z⟭
  linarith only [h2,h3,flux_cross q.length (q.j₁ z) (q.j₂ z),q.second_tangency z]
end NormalForm

end Kdv.Proof
