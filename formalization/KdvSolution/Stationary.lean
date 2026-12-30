module

public import KdvSpec
public import KdvSolution.Proof.SelectionLimit

/-!
# Spectral endpoint evolution and stationary energy selection
Haibo Lu, A sharp decay dichotomy for the Korteweg–de Vries equation at critical lengths.
Source revision 59d85fd7f6fe5fdc0cce71a5ebc0c2f0d336cfde.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv

/-- (8.1)–(8.3) and Lemma 8.1. The cubic part is in stationary_cubic. -/
theorem endpoint_law (N n : ℕ) (hn : 1 ≤ n) (hN : N = 3*n^2) (test : DoubleTest N) :
    len N = 2 * π * n ∧
    ∃ ℓ : State N → ℝ, Endpoint n ℓ ∧ ℓ 0 = 0 ∧ AnalyticAt ℝ ℓ 0 ∧
      (∀ u, ℓ u = 0 ↔ QuarterLevel u) ∧
      (∃ l : State N →L[ℝ] ℝ, HasFDerivAt ℓ l 0 ∧
        ∀ u, l u = c (P N u) ∧ l u = 2 / (3 * len N) *
          ∫ x in Ioo 0 (len N), u x * (1 - Real.cos x)) ∧
      ∃ U : Flow (len N), Evolution U ∧
        ∃ ε > 0, ∀ u₀, ‖u₀‖ ≤ ε → EndpointLaw ℓ (U u₀) := by
  have hd : (n,n) ∈ pairs N := Proof.diagonal_mem.mpr ⟨hn,hN⟩
  have hs : Stationary N := Proof.stationary_iff.mpr ⟨n,hn,hN⟩
  have hl := Proof.len_pos (N:=N) ⟨_,hd⟩
  have he := Proof.diagonal_len hd
  let ℓ := Proof.SturmTheory.ell hl n
  have ha : AnalyticAt ℝ ℓ 0 := Proof.SturmTheory.ell_analytic hl n 0
  refine ⟨he,ℓ,Proof.SturmTheory.endpoint hl n,Proof.SturmTheory.ell_zero hl he,ha,
    Proof.SturmTheory.quarter hl n,⟨_,ha.differentiableAt.hasFDerivAt,?_⟩,
    Proof.flow hl,Proof.evolves hl,Proof.SturmTheory.law n hl⟩
  intro u
  have hu := Proof.SturmTheory.zero_formula hl he u
  exact ⟨hu.trans (Proof.SturmTheory.projection_formula hs u).symm,hu⟩

/-- Proposition 8.2. The same endpoint controls all small data, with constants per orbit. -/
theorem stationary_selection (N n : ℕ) (hn : 1 ≤ n) (hN : N = 3*n^2) (test : DoubleTest N) :
    ∃ ℓ : State N → ℝ, Endpoint n ℓ ∧
      ∃ U : Flow (len N), Evolution U ∧
        ∃ ε > 0, ∀ u₀, ‖u₀‖ ≤ ε → SelectedEnergy ℓ (U u₀) := by
  have hd : (n,n) ∈ pairs N := Proof.diagonal_mem.mpr ⟨hn,hN⟩
  have hs : Stationary N := Proof.stationary_iff.mpr ⟨n,hn,hN⟩
  have hc : Critical N := ⟨_,hd⟩
  obtain ⟨q⟩ := Proof.normal_exists hc
  obtain ⟨T,hT⟩ := Proof.good hc
  obtain ⟨g⟩ := q.regime test hT
  obtain ⟨l⟩ := g.level hs (Proof.diagonal_len hd)
  exact ⟨_,Proof.SturmTheory.endpoint q.length n,q.U,Proof.evolves q.length,
    l.ε,l.pos,fun _ hu => l.result hu⟩

end Kdv
