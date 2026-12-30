module

public import KdvSolution.Proof.LowLimits

/-!
# Identifying the endpoint branch of every measured limit at a mixed length
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N n : ℕ} {a : Pair} {T ε r x y s : ℝ} {u : State N} {q : NormalForm N}
  {g : q.Regime T}

def branchValues (N : ℕ) (a : Pair) : Set ℝ := {3,mixedLimit N a,oscillatory N a}

theorem branches (hs : Stationary N) :
    s ∈ branchValues N a ↔ ∃ v ∈ levels N a, s = Real.sqrt (v.1+v.2) := by
  simp [branchValues,levels,hs,mixedLimit,oscillatory,Real.sqrt_inv,
    Set.mem_insert_iff,or_and_right,exists_or]
  norm_num

theorem identify (hs : Stationary N) (ha : a ∈ positive N) (hd : 0 < δ N a)
    {ℓ : State N → ℝ} {f : ℝ → State N} (hl : SelectedEnergy ℓ f)
    {v : ℝ × ℝ} (hv : v ∈ levels N a) (hm : ModalLimit f a v.1 v.2)
    (he : s = Real.sqrt (v.1+v.2)) :
    ¬Fast f ∧ NormLimit f s ∧
      ((s = 3 ∧ ℓ (f 0) ≠ 0 ∧ ModalLimit f a 9 0) ∨
       (s = oscillatory N a ∧ ℓ (f 0) = 0 ∧ ModalLimit f a 0 (1 / δ N a)) ∨
       (s = mixedLimit N a ∧ ℓ (f 0) ≠ 0 ∧
         ModalLimit f a 9 ((1 - 9 * b N a) / δ N a))) := by
  subst s
  refine ⟨not_fast_of_pos (level_pos ha hd hv) hm.2.2.2,hm.2.2.2,?_⟩
  have h := tendsto_nhds_unique hl.2.2 hm.1
  rw [levels,ite_eq_left hs] at hv
  rcases hv with h0|h1|h2
  · obtain rfl := mem_singleton_iff.mp h0
    refine .inr (.inl ⟨root_osc _ _,?_,hm⟩)
    by_contra hz
    norm_num [Kdv.selected,hz] at h
  · obtain rfl := h1
    refine .inl ⟨by norm_num,fun hz => ?_,hm⟩
    norm_num [Kdv.selected,hz] at h
  obtain rfl := mem_singleton_iff.mp h2
  refine .inr (.inr ⟨rfl,fun hz => ?_,hm⟩)
  norm_num [Kdv.selected,hz] at h

namespace NormalForm.Regime
open SturmTheory

theorem mixed_slow (l : g.Level n) (ha : Kdv.positive N = {a})
    (hu : ‖u‖ ≤ l.ε) (hf : SlowRates (q.U u)) :
    ∃ v ∈ levels N a, ModalLimit (q.U u) a v.1 v.2 := by
  have hs : Kdv.selected (ell q.length n) (q.U u 0) = 0 ∨ Kdv.selected (ell q.length n) (q.U u 0) = 9 := by
    unfold Kdv.selected
    split <;> norm_num
  obtain ⟨y,hy,hm⟩ := g.single_orbit ha (hu.trans l.small) hf hs (.inr l.stat) (l.result hu).2.2
  exact ⟨(_,y),hy,hm⟩

theorem mixed_attain (l : g.Level n) (ha : Kdv.positive N = {a})
    {v : ℝ × ℝ} (hv : v ∈ levels N a) (hr : 0 < r) :
    ∃ u, 0 < ‖u‖ ∧ ‖u‖ < r ∧ SelectedEnergy (ell q.length n) (q.U u) ∧
      ModalLimit (q.U u) a v.1 v.2 := by
  obtain ⟨u,h0,h1,h2⟩ := g.attain_levels (only_mode ha) (separated_singleton ha) hv
    (lt_min hr l.pos)
  exact ⟨u,h0,(lt_min_iff.mp h1).1,l.result (lt_min_iff.mp h1).2.le,h2⟩

end NormalForm.Regime

end Kdv.Proof
