module

public import KdvSpec
public import KdvSolution.Proof.StableDecay

/-!
# Imaginary spectrum and real reducing subspaces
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

/-- Lemma 2.3 and (2.8)–(2.9). The dimension is an actual finrank. -/
theorem undamped_modes (N : ℕ) (hN : Critical N) :
    Spectrum N ∧ Set.InjOn (freq N) (pairs N : Set Pair) ∧
    dim N = (pairs N).card ∧
    (∀ z : Z N, synthesize 0 z = (z : State N) ∧
      ‖z‖ ^ 2 = X z + ∑ a ∈ positive N, Y z a) ∧
    (∃ S, Generates S ∧ LinearSplit N S) ∧ ∃ T, GoodPeriod N T := by
  exact ⟨Proof.spectrum hN, Proof.freq_inj N, Proof.dim_eq N,
    fun z => ⟨Proof.synth_zero hN z, Proof.modal_energy hN z⟩,
    ⟨Proof.semi hN, Proof.generation (Proof.len_pos hN) ℝ, Proof.split hN⟩, Proof.good hN⟩

end Kdv
