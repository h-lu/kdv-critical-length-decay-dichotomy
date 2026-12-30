module

public import KdvSolution.Proof.IndividualActions

/-!
# The exact lists of positive individual limits and the stationary branch
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N n : ℕ} {a : Pair} {T ε r x y s : ℝ} {u : State N} {q : NormalForm N}
  {g : q.Regime T}

theorem root_osc (N : ℕ) (a : Pair) :
    Real.sqrt (0 + 1 / δ N a) = oscillatory N a := by
  rw [oscillatory,zero_add,one_div,Real.sqrt_inv]

theorem list_two (hd : dim N = 2) (ha : positive N = {a}) :
    s ∈ listed N ↔ ∃ v ∈ levels N a, s = Real.sqrt (v.1 + v.2) := by
  have hs := (dim_two hd).1
  simp [listed,hd,ha,levels,hs,oscillatory,Real.sqrt_inv]

theorem list_three (hd : dim N = 3) (ha : positive N = {a}) :
    s ∈ listed N ↔ ∃ v ∈ levels N a, s = Real.sqrt (v.1 + v.2) := by
  have hs := (dim_three hd).1
  simp [listed,hd,ha,levels,hs,oscillatory,Real.sqrt_inv,mixedLimit,
    Set.mem_insert_iff,or_and_right,exists_or]
  norm_num
  tauto

theorem level_pos (ha : a ∈ positive N) (hd : 0 < δ N a) {v : ℝ × ℝ}
    (hv : v ∈ levels N a) : 0 < Real.sqrt (v.1 + v.2) :=
  Real.sqrt_pos.mpr (equilibrium_of_levels ha hd hv).active

namespace NormalForm.Regime

theorem choose_stationary (g : q.Regime T) :
    ∃ ε > 0, ∀ u : State N, ‖u‖ ≤ ε →
      ∃ x : ℝ, (x = 0 ∨ x = 9) ∧ (x = 0 ∨ Stationary N) ∧
      Tendsto (fun t => t * X (P N (q.U u t))) atTop (𝓝 x) := by
  by_cases hs : Stationary N
  · obtain ⟨n,hn,he⟩ := stationary_iff.mp hs
    obtain ⟨l⟩ := g.level hs (diagonal_len (diagonal_mem.mpr ⟨hn,he⟩))
    refine ⟨l.ε,l.pos,fun u hu => ⟨_,?_,.inr hs,(l.result hu).2.2⟩⟩
    unfold Kdv.selected
    split <;> norm_num
  refine ⟨g.ε,g.pos,fun u _ => ⟨0,.inl rfl,.inl rfl,?_⟩⟩
  simp [X_absent hs]

namespace Tracking
variable (d : g.Tracking)

theorem small_slow (hε : 0 < ε) :
    ∃ u : State N, 0 < ‖u‖ ∧ ‖u‖ < ε ∧ ‖u‖ ≤ d.radius ∧ ¬Fast (q.U u) := by
  obtain ⟨z,hz⟩ := sphere_exists q.crit
  let b := min ε d.radius / 2
  have hb : 0 < b := half_pos (lt_min hε d.radius_pos)
  have he : ‖(b • z : Z N)‖ = b := by rw [norm_smul,Real.norm_of_nonneg hb.le,sphere_norm.mp hz,mul_one]
  have hs : b < min ε d.radius := half_lt_self (lt_min hε d.radius_pos)
  let v := b • z
  have hn : 0 < ‖(v:State N)‖ := he.symm ▸ hb
  have hm : ‖(v:State N)‖ ≤ d.radius := he.le.trans (hs.le.trans (min_le_right _ _))
  exact ⟨v,hn,he.le.trans_lt (hs.trans_le (min_le_left _ _)),hm,fun hf =>
    d.transverse v.property (norm_pos_iff.mp hn) ((d.iff_fast hm).mpr hf)⟩

end Tracking
end NormalForm.Regime

end Kdv.Proof
