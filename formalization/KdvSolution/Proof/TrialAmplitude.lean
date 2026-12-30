module

public import KdvSolution.Proof.ScaledDifferential

/-!
# A trial amplitude and its recovery at the next logarithmic time
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.ProfileLift

open Variation
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E →L[ℝ] E} {h : E} {f : E → E} {ν r : ℝ}
variable {T M C ε : ℝ} {n : ℕ}

def trial (A : E →L[ℝ] E) (h : E) (ν T : ℝ) (n : ℕ) (x : E) :=
  expOp A (Real.log (n*T)) (h + decay ν n • x)

def readout (A : E →L[ℝ] E) (h : E) (ν T : ℝ) (n : ℕ) (x : E) :=
  (decay ν n)⁻¹ • (expOp A (-Real.log (n*T)) x - h)

omit [CompleteSpace E] in
theorem trial_cont (A : E →L[ℝ] E) (h : E) (ν T : ℝ) (n : ℕ) :
    Continuous (trial A h ν T n) := by unfold trial; fun_prop

omit [CompleteSpace E] in
theorem readout_cont (A : E →L[ℝ] E) (h : E) (ν T : ℝ) (n : ℕ) :
    Continuous (readout A h ν T n) := by unfold readout; fun_prop

theorem trial_read (A : E →L[ℝ] E) (h : E) (ν T : ℝ) (hn : 1 ≤ n) (x : E) :
    trial A h ν T n (readout A h ν T n x) = x := by
  rw [trial,readout,smul_inv_smul₀ (decay_pos ν hn).ne', add_comm h, sub_add_cancel,exp_inv]

theorem trial_bound (ha : Skew A) (hν : 0 < ν) (h : E) (T M : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : E, ‖x‖ ≤ M → ‖trial A h ν T n x‖ ≤ ‖h‖ + M := by
  filter_upwards [(decay_zero hν).eventually_le_const zero_lt_one,eventually_ge_atTop 1]
    with n hd hn
  intro x hx
  rw [trial,ha.norm]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul,Real.norm_of_nonneg (decay_pos ν hn).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans hx

theorem step_log (ht : 0 < T) (hn : 1 ≤ n) :
    Real.log ((n+1:ℕ)*T) = Real.log (n*T) + Real.log (1+(n:ℝ)⁻¹) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← Real.log_mul (by positivity) (by positivity),Nat.cast_succ]
  congr 1
  field_simp

theorem unspin (A : E →L[ℝ] E) (ht : 0 < T) (hn : 1 ≤ n) (x : E) :
    expOp A (-Real.log ((n+1:ℕ)*T)) (expOp A (Real.log (n*T)) x) =
      spin A (n:ℝ)⁻¹ x := by
  rw [← exp_add,step_log ht hn,spin]
  congr 2
  ring

theorem read_exact (hF : ∀ s x, f (expOp A s x) = expOp A s (f x))
    (ht : 0 < T) (hn : 1 ≤ n) (h : E) (ν : ℝ) (x : E) :
    decay ν n • readout A h ν T (n+1)
      (trial A h ν T n x + (n:ℝ)⁻¹ • f (trial A h ν T n x)) =
      decay ν n • x + (n:ℝ)⁻¹ • inc A f h ν ((n:ℝ)⁻¹,decay ν n • x) := by
  rw [readout,trial,hF,← map_smul,← map_add,unspin A ht hn,← inc_identity,
    smul_smul, show decay ν n * (decay ν (n+1))⁻¹ = weight ν (n:ℝ)⁻¹ by
      rw [← decay_shift ν hn, mul_comm (decay ν (n+1)), mul_assoc,
        mul_inv_cancel₀ (decay_pos ν (Nat.succ_pos n)).ne',mul_one]]

theorem read_diff (ha : Skew A) (hn : 1 ≤ n) (h : E) (ν T : ℝ) (x y : E) :
    ‖readout A h ν T n x - readout A h ν T n y‖ = (decay ν n)⁻¹ * ‖x-y‖ := by
  have := decay_pos ν hn
  rw [readout, readout, ← smul_sub, sub_sub_sub_cancel_right, ← map_sub, norm_smul,
    ha.norm, Real.norm_of_nonneg (by positivity)]

end Kdv.Proof.ProfileLift
