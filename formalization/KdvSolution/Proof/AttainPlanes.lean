module

public import KdvSolution.Proof.ModalTransfer

/-!
# Realizing the three classes of nonzero modal equilibria
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {u : ℝ → State N} {v : ℝ → Z N} {a : Pair} {x y : ℝ}

structure Equilibrium (N : ℕ) (a : Pair) (x y : ℝ) : Prop where
  stationary : x = 0 ∨ x = 9
  exists_axis : x = 0 ∨ Stationary N
  plane : y * (1-b N a*x-δ N a*y) = 0
  nonneg : 0 ≤ y
  active : 0 < x+y

theorem equilibrium_of_levels (ha : a ∈ Kdv.positive N) (hd : 0 < δ N a) {v : ℝ × ℝ}
    (hv : v ∈ levels N a) : Equilibrium N a v.1 v.2 := by
  unfold levels at hv
  rcases hv with h | h
  · obtain rfl := mem_singleton_iff.mp h
    dsimp
    refine ⟨.inl rfl,.inl rfl,?_,by positivity,by positivity⟩
    rw [mul_zero,sub_zero,mul_div_cancel₀ _ hd.ne',sub_self,mul_zero]
  split at h
  next hs =>
    rcases h with h | h
    · obtain rfl := h
      exact ⟨.inr rfl,.inr hs,by simp,le_rfl,by norm_num⟩
    obtain rfl := mem_singleton_iff.mp h
    have hp : 0 < 1-9*b N a := by linarith [(b_range ha).2]
    dsimp
    refine ⟨.inr rfl,.inr hs,?_,by positivity,by positivity⟩
    rw [mul_div_cancel₀ _ hd.ne']
    ring
  next => exact (notMem_empty _ h).elim

namespace NormalForm.Regime

variable {q : NormalForm N} {T r : ℝ} (g : q.Regime T)

include g in
theorem attain_pair (ha : a ∈ Kdv.positive N) (hs : separated N a)
    (he : Equilibrium N a x y) (hr : 0 < r) :
    ∃ u : State N, 0 < ‖u‖ ∧ ‖u‖ < r ∧ ModalLimit (q.U u) a x y := by
  have hx : 0 ≤ x := by rcases he.stationary with rfl|rfl <;> norm_num
  obtain ⟨z,hz,hX,hY⟩ := modal_seed ha hx he.exists_axis he.nonneg
  obtain ⟨s,hs'⟩ := q.tangent_F ha hs hz (hX.symm ▸ he.stationary) (by rw [hX,hY]; exact he.plane)
  have hn : z ≠ 0 := by
    have h : 0 < ‖z‖^2 := by rw [plane_energy ha hz,hX,hY]; exact he.active
    intro h0
    simp [h0] at h
  obtain ⟨u,hu,hu',ho⟩ := g.rotating (q.spin_symmetry s) hn hs' hr
  exact ⟨u,hu,hu',(Shadow.constant q.crit ho).limits ha (fun _ => hz)
    (by rw [← hX]; exact tendsto_const_nhds) (by rw [← hY]; exact tendsto_const_nhds)⟩

include g in
theorem attain_levels (ha : a ∈ Kdv.positive N) (hs : separated N a)
    {v : ℝ × ℝ} (hv : v ∈ levels N a) (hr : 0 < r) :
    ∃ u : State N, 0 < ‖u‖ ∧ ‖u‖ < r ∧ ModalLimit (q.U u) a v.1 v.2 :=
  g.attain_pair ha hs (equilibrium_of_levels ha (delta_pos q.crit g.test ha) hv) hr

end NormalForm.Regime

end Kdv.Proof
