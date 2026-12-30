module

public import KdvSpec
public import KdvSolution.Proof.PlaneActions
public import KdvSolution.Response

/-!
# Stationary and single-plane cubic dynamics
Haibo Lu, A sharp decay dichotomy for the Korteweg–de Vries equation at critical lengths.
Source revision 59d85fd7f6fe5fdc0cce71a5ebc0c2f0d336cfde.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv

/-- Lemma 8.1, (8.4). The scalar projection of the cubic field is exact on all of M. -/
theorem stationary_cubic (N : ℕ) (hN : Critical N) (hs : Stationary N)
    (test : DoubleTest N) :
    WithModel N fun m => ∀ z : Z N, c (m.K₃ z) = -(len N / 12) * c z ^ 3 := by
  exact Proof.with_normal hN fun q => q.stationary_cubic hs

/-- §8.2. Invariance, (8.7) along the flow, and (8.7a) as directional derivatives. -/
theorem plane_equations (N : ℕ) (hN : Critical N) (test : DoubleTest N) :
    WithModel N fun m => ∃ Φ, Cubic m Φ ∧
      ∀ a ∈ positive N, b N a ∈ Ioo 0 (1/9) ∧ 0 < δ N a ∧
      ∀ z : Z N, OnPlane a z →
        (∀ t ≥ 0, OnPlane a (Φ t z) ∧
          HasDerivWithinAt (fun s => X (Φ s z)) (-(X (Φ t z) ^ 2) / 9) (Ici 0) t ∧
          HasDerivWithinAt (fun s => Y (Φ s z) a)
            (-(b N a * X (Φ t z) * Y (Φ t z) a) - δ N a * Y (Φ t z) a ^ 2) (Ici 0) t) ∧
        HasDerivAt (fun s : ℝ => X (z + s • F m z)) (X z * (1 - X z / 9)) 0 ∧
        HasDerivAt (fun s : ℝ => Y (z + s • F m z) a)
          (Y z a * (1 - b N a * X z - δ N a * Y z a)) 0 := by
  apply Proof.with_normal hN
  intro q
  refine ⟨q.Φ,q.cubic,fun a ha => ⟨Proof.b_range ha,Proof.delta_pos hN test ha,?_⟩⟩
  have hp : freq N a ∈ Ω N := Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).1
  obtain ⟨_,_,hd,ht⟩ := harmonic_exclusion N hN _ hp (Proof.frequency_pos ha).ne'
  have he := Proof.separated_of_exclusion ha hd ht
  intro z hz
  exact ⟨fun _ hs => ⟨q.Φ_plane ha he hz hs,q.Φ_X z hs,q.Φ_Y ha he hz hs⟩,
    q.F_X z,q.F_Y ha he hz⟩

end Kdv
