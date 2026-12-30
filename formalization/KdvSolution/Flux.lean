module

public import KdvSpec
public import KdvSolution.Proof.QuarticBounds

/-!
# Quadratic boundary trace and the quartic loss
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

/-- Proposition 3.2. This computation of the common rotation and the mean precedes (1.5). -/
theorem quadratic_rotation (N : ℕ) (hN : Critical N) :
    WithModel N fun m => ∀ z : Z N,
      m.K₂ z = (3 / 2 * c z) • AM z ∧
      (∫ s, G m z s ∂interval (period N)) / period N = -(len N * c z ^ 2) / 2 := by
  exact Proof.with_normal hN fun q z => ⟨(q.trace_formula z).1,q.average z⟩

/-- (3.11), (4.5) and the observation before squaring, including equal sums. -/
theorem boundary_harmonics (N : ℕ) (hN : Critical N) :
    (∀ a ∈ signed N, d N a ≠ 0 ∧ d N a ^ 2 = (4 - 27 * freq N a ^ 2) / freq N a ^ 2) ∧
    WithModel N fun m => ∀ z : Z N, ∀ s, G m z s = harmonics z s := by
  exact ⟨fun _ ha => ⟨Proof.d_ne ha,Proof.d_sq ha⟩,
    Proof.with_normal hN (fun q => q.harmonics_eq)⟩

/-- Theorem 4.3. Mean square, exact positive extrema and the single-pair reduction. -/
theorem quartic_loss (N : ℕ) (hN : Critical N) (test : DoubleTest N) :
    WithModel N fun m =>
      (∀ z : Z N, D m z = quartic z) ∧
      (∃ lo hi, Extrema m lo hi ∧ ∀ z : Z N,
        lo * ‖z‖ ^ 4 ≤ D m z ∧ D m z ≤ hi * ‖z‖ ^ 4) ∧
      ∀ a ∈ positive N, 0 < δ N a ∧ ∀ z : Z N, OnPlane a z →
        D m z = X z ^ 2 / 9 + b N a * X z * Y z a + δ N a * Y z a ^ 2 := by
  apply Proof.with_normal hN
  intro q
  exact ⟨q.parseval,q.extrema test,fun _ ha => ⟨Proof.delta_pos hN test ha,
    fun z hz => (q.parseval z).trans (Proof.plane_quartic hN ha hz)⟩⟩

end Kdv
