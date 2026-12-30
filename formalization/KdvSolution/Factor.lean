module

public import KdvSpec
public import KdvSolution.Proof.ExactRotation

/-!
# Exact removal of the common rotation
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

/-- §6.1, (6.1)–(6.3), for the field specified by the two homological equations. -/
theorem rotation_factor (N : ℕ) (hN : Critical N) (test : DoubleTest N) :
    WithModel N fun m => ∃ Φ, Cubic m Φ ∧ Factorization m Φ := by
  apply Proof.with_normal hN
  intro q
  refine ⟨q.Φ,q.cubic,fun t _ hs => q.Φ_rotate t hs,fun T ht => ?_⟩
  obtain ⟨r,hr,A,hA,ha⟩ := q.center_exists ht
  obtain ⟨B,hB,hb⟩ := q.Φ_expansion ht
  refine ⟨r,hr,max A B,by positivity,fun z hz => ?_⟩
  have hp := q.path_solves T z
  obtain ⟨x,hx⟩ := ha z hz
  refine ⟨hp,fun _ hy => q.approx_unique hy hp,fun s hs => ?_,(hb _).trans ?_⟩
  · have he : q.path s z = x s := q.approx_unique hp hx.solves hs
    change ‖q.path s z - R s z‖ ≤ _
    rw [he]
    exact (hx.near s hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end Kdv
