module

public import KdvSpec
public import KdvSolution.Proof.AngularMaximum

/-!
# Cubic dissipation and the time-one image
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

/-- Lemma 6.1 and (6.7)–(6.8), on the whole subspace and for arbitrarily large inputs. -/
theorem cubic_dissipation (N : ℕ) (hN : Critical N) (test : DoubleTest N) :
    WithCubic N fun m Φ C =>
      ∃ lo hi, Extrema m lo hi ∧ C ∈ Icc (Real.sqrt hi)⁻¹ (Real.sqrt lo)⁻¹ ∧
        (∀ z : Z N, 2 * inner ℝ z (m.K₃ z) = -D m z) ∧
        (∀ a : Z N, a ≠ 0 → ∀ s ≥ 0,
          1 / ((‖a‖ ^ 2)⁻¹ + hi * s) ≤ ‖Φ s a‖ ^ 2 ∧
          ‖Φ s a‖ ^ 2 ≤ 1 / ((‖a‖ ^ 2)⁻¹ + lo * s)) ∧
        (∀ s ≥ 0, ∀ α : ℝ, ∀ a, Φ s (α • a) = α • Φ (α ^ 2 * s) a) ∧
        ∀ s > 0, IsLUB (Set.range (fun a => ‖Φ s a‖)) (C / Real.sqrt s) := by
  apply Proof.with_normal hN
  intro q
  obtain ⟨lo,hi,he,_⟩ := q.extrema test
  exact ⟨q.Φ,q.radius,q.cubic,q.optimal test,lo,hi,he,q.radius_bounds he,q.radial,
    fun _ ha _ hs => q.Φ_bounds he ha hs,fun _ hs => q.Φ_scale hs,
    fun _ hs => q.Φ_sup test hs⟩

/-- Lemma 6.2. The maximum is on the relative boundary, with the input cut-off (6.13). -/
theorem angular_maximum (N : ℕ) (hN : Critical N) (test : DoubleTest N) :
    WithCubic N fun m Φ C =>
      ∃ lo hi Ψ, Extrema m lo hi ∧ Angular m Ψ ∧
        RadiusLaw m Ψ lo hi ∧ ImageLaw m Φ Ψ C lo := by
  apply Proof.with_normal hN
  intro q
  obtain ⟨lo,hi,he,_⟩ := q.extrema test
  exact ⟨q.Φ,q.radius,q.cubic,q.optimal test,lo,hi,q.Ψ,he,q.angular,q.radius_law he,
    q.image_law he⟩

end Kdv
