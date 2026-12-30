module

public import KdvSolution.Proof.SequenceSpace

/-!
# Diagonal maps, delay, advance and injection at the first time
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def diagonal (A : E →L[ℝ] F) : SeqB E →L[ℝ] SeqB F :=
  seqPack (fun p n => A (p n)) ‖A‖ (norm_nonneg A) (fun _ _ _ => map_add A _ _)
    (fun _ _ _ => map_smul A _ _) fun p n =>
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (seqBound p n) (norm_nonneg A))

def advance (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : SeqB E →L[ℝ] SeqB E :=
  seqPack (fun p n => p (n+1)) 1 zero_le_one (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun p n => by rw [one_mul]; exact seqBound _ _)

def delayFn (p : SeqB E) : ℕ → E
  | 0 => 0
  | n+1 => p n

def delay (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : SeqB E →L[ℝ] SeqB E :=
  seqPack delayFn 1 zero_le_one
    (fun p q n => by cases n with
      | zero => simp [delayFn]
      | succ n => rfl)
    (fun r p n => by cases n with
      | zero => simp [delayFn]
      | succ n => rfl)
    (fun p n => by rw [one_mul]; cases n with
      | zero => simp [delayFn]
      | succ n => exact seqBound p n)

def startFn (v : E) : ℕ → E
  | 0 => v
  | _+1 => 0

def startSeq (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : E →L[ℝ] SeqB E :=
  seqPack startFn 1 zero_le_one
    (fun x y n => by cases n <;> simp [startFn])
    (fun r x n => by cases n <;> simp [startFn])
    (fun x n => by cases n <;> simp [startFn])

theorem diagonal_at (A : E →L[ℝ] F) (p : SeqB E) (n : ℕ) : diagonal A p n = A (p n) := rfl

theorem delay_start (p : SeqB E) : delay E p 0 = 0 := rfl
theorem delay_next (p : SeqB E) (n : ℕ) : delay E p (n+1) = p n := rfl
theorem advance_at (p : SeqB E) (n : ℕ) : advance E p n = p (n+1) := rfl
theorem start_at_zero (v : E) : startSeq E v 0 = v := rfl
theorem start_at_next (v : E) (n : ℕ) : startSeq E v (n+1) = 0 := rfl

end Kdv.Proof
