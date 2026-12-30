module

public import KdvSpec

/-!
# Bounded sequences and the rescaled quadratic window interaction
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

open ContinuousLinearMap


variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev SeqB (E : Type) [NormedAddCommGroup E] := BoundedContinuousFunction ℕ E

/-- Weight of the nth time window. -/
def η (n : ℕ) : ℝ := (1/2:ℝ)^n

theorem eta_pos (n : ℕ) : 0 < η n := by unfold η; positivity
theorem eta_le (n : ℕ) : η n ≤ 1 :=
  pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
theorem eta_zero : η 0 = 1 := pow_zero _
theorem eta_succ (n : ℕ) : η (n+1) = η n * (1/2) := pow_succ _ _

def seqPack (f : E → ℕ → F) (B : ℝ) (hb : 0 ≤ B)
    (add : ∀ x y n, f (x+y) n = f x n + f y n)
    (mul : ∀ (r : ℝ) x n, f (r • x) n = r • f x n)
    (bound : ∀ x n, ‖f x n‖ ≤ B*‖x‖) : E →L[ℝ] SeqB F := by
  let A : E →ₗ[ℝ] SeqB F :=
    { toFun := fun x => BoundedContinuousFunction.ofNormedAddCommGroup (f x)
        continuous_of_discreteTopology (B*‖x‖) (bound x)
      map_add' := fun x y => BoundedContinuousFunction.ext (add x y)
      map_smul' := fun r x => BoundedContinuousFunction.ext (mul r x) }
  exact A.mkContinuous B (fun x => (BoundedContinuousFunction.norm_le (by positivity)).mpr (bound x))

def seqEval (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    SeqB E →L[ℝ] E := BoundedContinuousFunction.evalCLM ℝ n

omit [NormedSpace ℝ E] in
theorem seqBound (p : SeqB E) (n : ℕ) : ‖p n‖ ≤ ‖p‖ := p.norm_coe_le_norm n

theorem seqQuad_bound (A : E →L[ℝ] E →L[ℝ] F) (x y : SeqB E) (n : ℕ) :
    ‖η n • A (x n) (y n)‖ ≤ ‖A‖*‖x‖*‖y‖ := by
  rw [norm_smul,Real.norm_of_nonneg (eta_pos n).le]
  apply (mul_le_of_le_one_left (norm_nonneg _) (eta_le n)).trans
  exact (A.le_opNorm₂ _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (seqBound x n) (norm_nonneg A))
      (seqBound y n) (norm_nonneg _) (by positivity))

def seqQuad (A : E →L[ℝ] E →L[ℝ] F) : SeqB E →L[ℝ] SeqB E →L[ℝ] SeqB F := by
  let B (x y : SeqB E) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun n => η n • A (x n) (y n)) continuous_of_discreteTopology _ (seqQuad_bound A x y)
  let L : SeqB E →ₗ[ℝ] SeqB E →ₗ[ℝ] SeqB F :=
    LinearMap.mk₂ ℝ B
      (fun x y z => BoundedContinuousFunction.ext fun n => by
        change η n • A (x n + y n) (z n) = _ + _
        rw [map_add,add_apply,smul_add]
        rfl)
      (fun r x y => BoundedContinuousFunction.ext fun n => by
        change η n • A (r • x n) (y n) = r • _
        rw [map_smul,smul_apply,smul_comm]
        rfl)
      (fun x y z => BoundedContinuousFunction.ext fun n => by
        change η n • A (x n) (y n + z n) = _ + _
        rw [map_add,smul_add]
        rfl)
      (fun r x y => BoundedContinuousFunction.ext fun n => by
        change η n • A (x n) (r • y n) = r • _
        rw [map_smul,smul_comm]
        rfl)
  exact L.mkContinuous₂ ‖A‖ fun x y =>
    (BoundedContinuousFunction.norm_le (by positivity)).mpr (seqQuad_bound A x y)

theorem seqQuad_at (A : E →L[ℝ] E →L[ℝ] F) (x y : SeqB E) (n : ℕ) :
    seqQuad A x y n = η n • A (x n) (y n) := rfl

end Kdv.Proof
