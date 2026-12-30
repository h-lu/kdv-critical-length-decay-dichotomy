module

public import KdvSolution.Proof.UnitActions
public import KdvSolution.Proof.ModalSeeds
public import KdvSolution.Proof.CubicOptimum

/-!
# The time-one image supremum and the compact interval maximum
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.ActionFlow


variable {N : ℕ} {a : Pair} {z : Z N} {p x y t : ℝ}

open SingleObjective

theorem fraction_upper {A d B : ℝ} (hA : 0 < A) (hd : 0 < d) (hB : 0 < B) (hy : 0 ≤ y) :
    y/(A+d*y*B) ≤ 1/(d*B) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem fraction_lower {A d B R : ℝ} (hA : 0 < A) (hd : 0 < d) (hB : 0 < B)
    (hu : ∀ y ≥ 0, y/(A+d*y*B) ≤ R) : 1/(d*B) ≤ R := by
  rw [div_le_iff₀ (by positivity)]
  by_contra! hc
  obtain ⟨y,hy,hh⟩ := exists_gt (max 0 (R*A/(1-R*(d*B)))) |>.imp
    (fun y hy => max_lt_iff.mp hy)
  have hh' := (div_lt_iff₀ (sub_pos.mpr hc)).mp hh
  have hv := (div_le_iff₀ (by positivity)).mp (hu y hy.le)
  linarith

variable (m : NormalForm N) (test : DoubleTest N) (h : positive N = {a})
include test h

theorem unit_le (z : Z N) :
    ‖m.Φ 1 z‖^2 ≤ objective N a (fraction (X z/9)) := by
  have ha := only_mode h
  have hd := delta_pos m.crit test ha
  have hx : 0 ≤ X z/9 := div_nonneg (X_nn m.crit _) (by norm_num)
  have hf := axis_pos (power_range ha).1 (Ico_subset_Icc_self (fraction_mem hx))
  rw [unit_identity m ha (separated_singleton h) hd (only_support h z)
    (show X z = 9*(X z/9) by ring) rfl,objective_axis]
  exact add_le_add le_rfl (fraction_upper (Real.rpow_pos_of_pos (base_pos hx zero_le_one) _)
    hd hf (Y_nn m.crit z a))

theorem unit_ge (hs : Stationary N) (ht : t ∈ Ico (0:ℝ) 1) :
    objective N a t ≤ m.radius^2 := by
  have ha := only_mode h
  have hd := delta_pos m.crit test ha
  have hf := axis_pos (power_range ha).1 (Ico_subset_Icc_self ht)
  obtain ⟨hx,he⟩ := fraction_inv ht
  let x := t/(1-t)
  have hp : 0 < powerFactor (power N a) x 1 :=
    Real.rpow_pos_of_pos (base_pos hx zero_le_one) _
  rw [objective_axis,add_comm,← le_sub_iff_add_le]
  apply fraction_lower hp hd hf
  intro y hy
  obtain ⟨z,hz,hX,hY⟩ := modal_seed ha (show 0 ≤ 9*x by unfold x; positivity) (.inr hs) hy
  have hb := pow_le_pow_left₀ (norm_nonneg _) ((m.optimal test).2.1 (mem_range_self z)) 2
  change ‖m.Φ 1 z‖^2 ≤ _ at hb
  have he' : fraction x = t := he
  rw [unit_identity m ha (separated_singleton h) hd hz hX hY,he',add_comm] at hb
  exact le_sub_iff_add_le.mpr hb

theorem objective_max (hs : Stationary N) :
    IsGreatest (objective N a '' Icc 0 1) (m.radius^2) := by
  have ha := only_mode h
  have hc := SingleObjective.continuous ha (delta_pos m.crit test ha)
  have hu (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : objective N a t ≤ m.radius^2 := by
    apply ContinuousWithinAt.closure_le (s:=Ico 0 1) _ ((hc t ht).mono Ico_subset_Icc_self)
      continuousWithinAt_const (fun _ hx => unit_ge m test h hs hx)
    rwa [closure_Ico zero_ne_one]
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  have hb (z : Z N) : ‖m.Φ 1 z‖^2 ≤ objective N a t :=
    (unit_le m test h z).trans (hmax (Ico_subset_Icc_self
      (fraction_mem (div_nonneg (X_nn m.crit z) (by norm_num)))))
  have hr : 0 ≤ objective N a t := (sq_nonneg _).trans (hb 0)
  have h1 : m.radius ≤ Real.sqrt (objective N a t) := by
    apply (m.optimal test).2.2
    rintro _ ⟨z,rfl⟩
    exact (Real.le_sqrt (norm_nonneg _) hr).mpr (hb z)
  have h2 := pow_le_pow_left₀ (m.optimal test).1.le h1 2
  rw [Real.sq_sqrt hr] at h2
  refine ⟨⟨t,ht,(hu t ht).antisymm h2⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact hu z hz

theorem three (hs : Stationary N) : ThreeOptimum N a m.radius :=
  optimizer (only_mode h) (delta_pos m.crit test (only_mode h)) (m.optimal test).1
    (objective_max m test h hs)

end Kdv.Proof.ActionFlow
