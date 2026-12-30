module

public import KdvSolution.Proof.LogMesh

/-!
# Quantitative comparison of the interpolation slope with its nodal field
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.LogMesh


variable {N n : ℕ} {s t x C B L H : ℝ} {v : ℕ → Z N}

theorem root_le (hx : 1 ≤ x) : Real.sqrt x ≤ x :=
  Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩

theorem decay_convert (hn : 1 ≤ n) (hs : s ≤ Real.log (n+1)) :
    (Real.sqrt n)⁻¹ ≤ 2 * Real.exp (-s/2) := by
  have hh : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  rw [neg_div,Real.exp_neg,Real.exp_half,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  have he := Real.sqrt_le_sqrt ((Real.le_log_iff_exp_le (by positivity)).mp hs)
  linarith [RecordMean.sqrt_next _ hh]

variable {f : Z N → Z N}

structure EulerData (v : ℕ → Z N) (f : Z N → Z N) (C B H : ℝ) : Prop where
  pos : 0 < C
  field : 0 < B
  size : 0 < H
  nodes : ∀ n : ℕ, ‖v n‖ ≤ H
  values : ∀ n : ℕ, ‖f (v n)‖ ≤ B
  diff : ∀ n : ℕ, 1 ≤ n →
    ‖v (n+1) - v n - (n:ℝ)⁻¹ • f (v n)‖ ≤ C/(n*Real.sqrt n)

namespace EulerData
variable (p : EulerData v f C B H)
include p

theorem slope_error (hn : 1 ≤ n) : ‖slope v n - f (v n)‖ ≤ (2*C+B)/Real.sqrt n := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hc := p.pos
  have hb := p.field
  obtain ⟨hl,hu⟩ := inverse_step hp
  have ht := step_pos hp
  have ha : |(step n)⁻¹*(n:ℝ)⁻¹-1| ≤ (n:ℝ)⁻¹ := by
    rw [abs_le]
    constructor
    · linarith [mul_le_mul_of_nonneg_right hl (inv_nonneg.mpr hp.le),
        mul_inv_cancel₀ hp.ne',inv_pos.mpr hp]
    · linarith [mul_le_mul_of_nonneg_right hu (inv_nonneg.mpr hp.le),mul_inv_cancel₀ hp.ne']
  have he : slope v n - f (v n) =
      (step n)⁻¹ • (v (n+1)-v n-(n:ℝ)⁻¹ • f (v n)) +
      ((step n)⁻¹*(n:ℝ)⁻¹-1) • f (v n) := by
    unfold slope
    module
  rw [he,add_div]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),Real.norm_eq_abs]
  apply add_le_add
  · apply (mul_le_mul (show (step n)⁻¹ ≤ 2*n by linarith)
      (p.diff n hn) (norm_nonneg _) (by positivity)).trans_eq
    field_simp
  apply (mul_le_mul ha (p.values n) (norm_nonneg _) (by positivity)).trans
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_left hb.le (by positivity) (root_le h)

theorem slope_bound (hn : 1 ≤ n) : ‖slope v n‖ ≤ 2*(C+B) := by
  have hc := p.pos
  have hb := p.field
  have h : 1 ≤ Real.sqrt n := (Real.le_sqrt zero_le_one (by positivity)).mpr (by simpa using hn)
  linarith [norm_le_norm_sub_add (slope v n) (f (v n)),p.values n,
    (p.slope_error hn).trans (div_le_self (by positivity) h)]

theorem near (hn : 1 ≤ n) (hs : s ∈ Icc (Real.log n) (Real.log (n+1))) :
    ‖interp v s - v n‖ ≤ 2*(C+B)/Real.sqrt n := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hc := p.pos
  have hb := p.field
  have ht := step_pos hp
  have hl : s - Real.log n ≤ (n:ℝ)⁻¹ :=
    (sub_le_sub hs.2 (le_refl (Real.log n))).trans ((le_inv_comm₀ ht hp).mpr (inverse_step hp).1)
  rw [eval v hn hs,segment,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hs.1)]
  apply (mul_le_mul hl (p.slope_bound hn) (norm_nonneg _) (by positivity)).trans
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (root_le h)

theorem segment_bound (hn : 1 ≤ n) (hs : s ∈ Icc (Real.log n) (Real.log (n+1))) :
    ‖interp v s‖ ≤ H + 2*(C+B) := by
  have hc := p.pos
  have hb := p.field
  have h : 1 ≤ Real.sqrt n := (Real.le_sqrt zero_le_one (by positivity)).mpr (by simpa using hn)
  linarith [norm_le_norm_sub_add (interp v s) (v n),p.nodes n,
    (p.near hn hs).trans (div_le_self (by positivity) h)]
end EulerData

end Kdv.Proof.LogMesh
