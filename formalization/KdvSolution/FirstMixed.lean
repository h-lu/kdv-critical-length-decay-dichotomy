module

public import KdvSolution.Proof.FirstBounds
public import KdvSolution.Proof.Counts
public import KdvSolution.Proof.AllRows
public import KdvSolution.Proof.FirstLimits

/-!
# The first mixed length and its individual limits
The signatures are frozen. See the per-declaration proof inventory for verification status.
Haibo Lu, A sharp decay dichotomy for the Korteweg–de Vries equation at critical lengths.
Source revision 59d85fd7f6fe5fdc0cce71a5ebc0c2f0d336cfde.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv

/-- §8.4. Exhaustion, minimality, exact frequency and direct response test. -/
theorem first_mixed :
    len 147 = 14 * π ∧ pairs 147 = {(7,7), (11,2), (2,11)} ∧
    Mixed 147 ∧ dim 147 = 3 ∧ freq 147 firstPair = 120 / 343 ∧ DoubleTest 147 ∧
    ∀ N, Critical N → (Mixed N ∨ (Odd (dim N) ∧ 1 < dim N)) → len 147 ≤ len N := by
  have h := Proof.one_plane_mixed (n:=7) (N:=147) (a:=firstPair)
    (by decide) (by decide) Proof.Ball.first_positive
  refine ⟨Proof.len_first,h.1,h.2.1,h.2.2,
    Proof.freq_first,Proof.Ball.row_147.2.2.1,?_⟩
  intro N _ h
  apply Proof.len_strict.monotone
  rcases h with h | ⟨ho,hl⟩
  · exact Proof.minimum_mixed h.2 h.1.2
  · obtain ⟨h1,h2⟩ := Proof.station_pos_of_odd ho hl
    exact Proof.minimum_mixed h1 h2

/-- Strict bounds in (8.11), and the two 10⁻¹² enclosures in §9. -/
theorem first_enclosures :
    b 147 firstPair ∈ Ioo 0.01931262 0.01931263 ∧
    δ 147 firstPair ∈ Ioo 0.00001225302 0.00001225303 ∧
    2 * δ 147 firstPair < b 147 firstPair ∧
    3 < mixedLimit 147 firstPair ∧ mixedLimit 147 firstPair < oscillatory 147 firstPair ∧
    |oscillatory 147 firstPair - 285.678992823588| < 1 / 10^12 ∧
    |mixedLimit 147 firstPair - 259.684662933446| < 1 / 10^12 := by
  obtain ⟨hl,hu⟩ := Proof.Ball.delta147
  obtain ⟨ha,hb⟩ := Proof.first_osc
  obtain ⟨hc,hd⟩ := Proof.first_mix
  have he := Proof.first_b
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,abs_lt.mpr ⟨?_,?_⟩,abs_lt.mpr ⟨?_,?_⟩⟩ <;> linarith

/-- Individual limits at the first mixed length with no transcendence premise. -/
theorem first_individual :
    ∃ ℓ : State 147 → ℝ, Endpoint 7 ℓ ∧
      ∃ U : Flow (len 147), Evolution U ∧ FirstClassification ℓ U := by
  have hs : Stationary 147 := first_mixed.2.2.1.2
  have hcrit {N : ℕ} (h : Stationary N) : Critical N := h.elim fun i hi => ⟨i,hi.1⟩
  have hN := hcrit hs
  have he : len 147 = 2 * π * (7:ℕ) := by rw [first_mixed.1]; push_cast; ring
  obtain ⟨q⟩ := Proof.normal_exists hN
  obtain ⟨T,hT⟩ := Proof.good hN
  obtain ⟨g⟩ := q.regime first_mixed.2.2.2.2.2.1 hT
  obtain ⟨d⟩ := g.tracking
  obtain ⟨l⟩ := g.level hs he
  refine ⟨_,Proof.SturmTheory.endpoint q.length 7,q.U,Proof.evolves q.length,?_⟩
  exact Proof.NormalForm.Regime.mixed_classification d l Proof.Ball.first_positive

end Kdv
