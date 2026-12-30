module

public import KdvSolution.Proof.MixedBranches

/-!
# Linking the exact endpoint functional to the three profiles at length fourteen pi
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm.Regime

open SturmTheory

def measured {N : ℕ} (a : Pair) (ℓ : State N → ℝ) (f : ℝ → State N) (s : ℝ) : Prop :=
  ¬Fast f ∧ NormLimit f s ∧
    ((s = 3 ∧ ℓ (f 0) ≠ 0 ∧ ModalLimit f a 9 0) ∨
     (s = oscillatory N a ∧ ℓ (f 0) = 0 ∧ ModalLimit f a 0 (1 / δ N a)) ∨
     (s = mixedLimit N a ∧ ℓ (f 0) ≠ 0 ∧
       ModalLimit f a 9 ((1 - 9 * b N a) / δ N a)))

theorem mixed_classification {N n : ℕ} {a : Pair} {T : ℝ} {q : NormalForm N} {g : q.Regime T}
    (d : g.Tracking) (l : g.Level n) (ha : Kdv.positive N = {a}) :
    (∃ ε > 0, ∀ u : State N, ‖u‖ ≤ ε →
      (NormLimit (q.U u) 0 ↔ Fast (q.U u)) ∧ (Fast (q.U u) → ell q.length n u = 0) ∧
      (¬Fast (q.U u) → ∃ s ∈ branchValues N a, measured a (ell q.length n) (q.U u) s)) ∧
    ∀ s ∈ branchValues N a, ∀ r > 0, ∃ u, 0 < ‖u‖ ∧ ‖u‖ < r ∧
      measured a (ell q.length n) (q.U u) s := by
  have hp := only_mode ha
  have hd := delta_pos q.crit g.test hp
  have he (s) : s ∈ branchValues N a ↔ ∃ v ∈ levels N a, s = Real.sqrt (v.1 + v.2) :=
    branches l.stat
  constructor
  · refine ⟨min d.radius l.ε,lt_min d.radius_pos l.pos,fun u hu => ?_⟩
    obtain ⟨h1,h2⟩ := le_min_iff.mp hu
    have hl := l.result h2
    refine ⟨d.zero_iff h1,fun hf => ?_,fun hf => ?_⟩
    · simpa only [U_zero] using hl.1 hf
    have hs := d.slow h1 (mt (d.iff_fast h1).mp hf)
    obtain ⟨v,hv,hm⟩ := mixed_slow l ha h2 hs
    exact ⟨_,(he _).mpr ⟨v,hv,rfl⟩,identify l.stat hp hd hl hv hm rfl⟩
  intro s hs r hr
  obtain ⟨v,hv,hs⟩ := (he s).mp hs
  obtain ⟨u,h0,h1,hl,hm⟩ := mixed_attain l ha hv hr
  exact ⟨u,h0,h1,identify l.stat hp hd hl hv hm hs⟩

end Kdv.Proof.NormalForm.Regime
