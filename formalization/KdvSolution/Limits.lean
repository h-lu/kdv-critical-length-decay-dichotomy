module

public import KdvSpec
public import KdvSolution.Proof.LowLimits
public import KdvSolution.Proof.AttainPlanes
public import KdvSolution.Response

/-!
# Attainable plane energies and individual limits
Haibo Lu, A sharp decay dichotomy for the Korteweg–de Vries equation at critical lengths.
Source revision 59d85fd7f6fe5fdc0cce71a5ebc0c2f0d336cfde.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv

/-- Realization in (8.8) for every positive mode, including at higher dimensions. -/
theorem attainable_energies (N : ℕ) (hN : Critical N) (test : DoubleTest N) :
    ∃ U : Flow (len N), Evolution U ∧
      ∀ a ∈ positive N, 0 < δ N a ∧ b N a ∈ Ioo 0 (1 / 9) ∧
        ∀ v ∈ levels N a, ∀ r > 0, ∃ u₀, 0 < ‖u₀‖ ∧ ‖u₀‖ < r ∧
          ModalLimit (N := N) (U u₀) a v.1 v.2 := by
  obtain ⟨q⟩ := Proof.normal_exists hN
  obtain ⟨T,hT⟩ := Proof.good hN
  obtain ⟨g⟩ := q.regime test hT
  refine ⟨q.U,Proof.evolves q.length,fun a ha => ⟨Proof.delta_pos hN test ha,Proof.b_range ha,?_⟩⟩
  have hp : freq N a ∈ Ω N := Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).1
  obtain ⟨_,_,hd,ht⟩ := harmonic_exclusion N hN _ hp (Proof.frequency_pos ha).ne'
  exact fun _ hv _ hr => g.attain_levels ha (Proof.separated_of_exclusion ha hd ht) hv hr

/-- Theorem 8.3, individual part. The uniform part is in low_dimensional_optimum. -/
theorem low_dimensional_limits (N : ℕ) (hN : Critical N) (test : DoubleTest N)
    (hd : dim N ≤ 3) :
    1 ≤ dim N ∧ (dim N = 1 → Stationary N ∧ positive N = ∅) ∧
    (dim N = 2 → ¬Stationary N ∧ (positive N).card = 1) ∧
    (dim N = 3 → Stationary N ∧ (positive N).card = 1) ∧
    ∃ U : Flow (len N), Evolution U ∧ Classification N U := by
  obtain ⟨q⟩ := Proof.normal_exists hN
  obtain ⟨T,hT⟩ := Proof.good hN
  obtain ⟨g⟩ := q.regime test hT
  obtain ⟨d⟩ := g.tracking
  exact ⟨Proof.dim_pos hN,Proof.dim_one,Proof.dim_two,Proof.dim_three,
    q.U,Proof.evolves q.length,d.classify hd⟩

end Kdv
