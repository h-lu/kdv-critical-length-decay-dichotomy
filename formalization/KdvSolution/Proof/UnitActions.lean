module

public import KdvSolution.Proof.ActionFlow

/-!
# Time-one energy as a function of the two initial modal energies
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.ActionFlow


variable {N : ℕ} {a : Pair} {z : Z N} {p x y t : ℝ}

open SingleObjective

theorem Y_identity (m : NormalForm N) (ha : a ∈ positive N)
    (hs : separated N a) (hd : 0 < δ N a) (hz : OnPlane a z)
    (hx : X z = 9*x) (hy : Y z a = y) (ht : 0 ≤ t) :
    Y (m.Φ t z) a * weight (power N a) (δ N a) x y t = y := by
  have hx0 : 0 ≤ x := by linarith [X_nn m.crit z]
  let W := weight (power N a) (δ N a) x y
  let V (s : ℝ) := Y (m.Φ s z) a
  apply sub_eq_zero.mp
  apply linear_zero (f:=fun s => V s * W s - y) (g:=fun s => δ N a * V s) _ _ _ ht
  · rw [show W 0 = 1 from weight_zero _ _ _ _,mul_one]
    simp [V,m.Φ_zero,hy]
  · exact fun s _ => mul_nonneg hd.le (Y_nn m.crit _ _)
  intro s h
  apply (((m.Φ_Y ha hs hz h).fun_mul
    (weight_deriv (power_range ha).1 hx0 h _ _).hasDerivWithinAt).sub_const y).congr_deriv
  rw [X_value m hx h,stationaryPart]
  unfold V W power
  ring

def fraction (x : ℝ) := x/(1+x)

theorem fraction_mem (hx : 0 ≤ x) : fraction x ∈ Ico (0:ℝ) 1 := by
  have hp : 0 < 1+x := by positivity
  exact ⟨div_nonneg hx hp.le,(div_lt_iff₀ hp).mpr (by linarith)⟩

theorem fraction_inv (ht : t ∈ Ico (0:ℝ) 1) :
    0 ≤ t/(1-t) ∧ fraction (t/(1-t)) = t := by
  have hp := sub_pos.mpr ht.2
  have hx := div_nonneg ht.1 hp.le
  refine ⟨hx,?_⟩
  unfold fraction
  rw [div_eq_iff (by positivity)]
  field_simp
  ring

def axis (p q : ℝ) := if q=0 then 1 else den p q / (p*q)

theorem axis_pos (hp : 0 < p) (ht : t ∈ Icc (0:ℝ) 1) : 0 < axis p t := by
  rw [axis]
  split
  · exact zero_lt_one
  rename_i hn
  have ht' := lt_of_le_of_ne ht.1 (Ne.symm hn)
  exact div_pos (den_pos hp ⟨ht',ht.2⟩) (mul_pos hp ht')

theorem source_at_one (p : ℝ) (hx : 0 ≤ x) :
    sourceFactor p x 1 = axis p (fraction x) := by
  by_cases h : x=0
  · simp [h,sourceFactor,axis,fraction]
  have h1 : 0 < 1+x := by positivity
  have hf : fraction x ≠ 0 := div_ne_zero h h1.ne'
  have he : 1-fraction x = (1+x)⁻¹ := by
    unfold fraction
    field_simp
    ring
  rw [sourceFactor,ite_eq_right h,powerFactor,base,mul_one,axis,ite_eq_right hf,den,he,
    Real.inv_rpow h1.le,Real.rpow_sub h1,Real.rpow_one,fraction]
  rw [show (1+x) - (1+x)/(1+x)^p = (1+x)*(1-((1+x)^p)⁻¹) by ring,
    show p*(x/(1+x)) = p*x/(1+x) by ring,div_div_eq_mul_div,mul_comm (1+x)]

theorem objective_axis (N : ℕ) (a : Pair) (t : ℝ) :
    objective N a t = 9*t+1/(δ N a * axis (power N a) t) := by
  rw [objective,axis,den,power]
  split
  · subst t; simp
  rw [← mul_div_assoc,div_div_eq_mul_div]
  ring

theorem unit_identity (m : NormalForm N) (ha : a ∈ positive N) (hs : separated N a)
    (hd : 0 < δ N a) (hz : OnPlane a z) (hx : X z = 9*x) (hy : Y z a = y) :
    ‖m.Φ 1 z‖^2 = 9*fraction x +
      y/(powerFactor (power N a) x 1 + δ N a*y*axis (power N a) (fraction x)) := by
  have hx0 : 0 ≤ x := by linarith [X_nn m.crit z]
  have hy0 : 0 ≤ y := hy ▸ Y_nn m.crit z a
  have hf := axis_pos (power_range ha).1 (Ico_subset_Icc_self (fraction_mem hx0))
  have hp : 0 < powerFactor (power N a) x 1 := Real.rpow_pos_of_pos (base_pos hx0 zero_le_one) _
  have he := Y_identity m ha hs hd hz hx hy zero_le_one
  rw [weight,source_at_one _ hx0] at he
  rw [plane_energy ha (m.Φ_plane ha hs hz zero_le_one),X_value m hx zero_le_one,
    stationaryPart,base,mul_one,fraction,mul_div_assoc]
  congr 1
  exact (eq_div_iff (by unfold fraction at hf; positivity)).mpr he

end Kdv.Proof.ActionFlow
