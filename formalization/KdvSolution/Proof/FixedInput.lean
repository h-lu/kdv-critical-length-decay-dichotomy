module

public import KdvSolution.Proof.SharpUniform

/-!
# The fixed-input limit along every admissible period
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm.Regime


variable {N : ℕ} {T s t a b ε r C : ℝ} {u v : State N} {z : Z N} {w : Stable N}
  {q : NormalForm N}
variable (g : q.Regime T)
variable {n j m : ℕ} {X M : ℝ}

open Kdv.Proof.Envelope
variable {g} {P : ℕ} {Y lo hi : ℝ}

theorem fixed_error (g : q.Regime T) (z : Z N) :
    ∃ P : ℕ, ∃ C > 0, ∀ᶠ m : ℕ in atTop,
      let t := m*T
      |Real.sqrt t * ‖q.U (Kdv.W q.m ((Real.sqrt t)⁻¹ • z)) t‖ - ‖q.Φ 1 z‖| ≤
        C/(m:ℝ)^Kdv.Proof.Envelope.exponent P := by
  have ht := g.hT
  let M := 1+4*‖z‖^2/T
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨P,h⟩ := g.propagation hM
  refine ⟨P,g.factorK M P,g.factorK_pos hM P,?_⟩
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hp := (tendsto_rpow_atTop (exponent_pos P)).comp hn
  filter_upwards [hn.eventually (eventually_ge_atTop 8),
    hn.eventually (eventually_ge_atTop (M/g.ε^2)),hp.eventually (eventually_ge_atTop 1)]
    with m hm he hy
  let Y := (m:ℝ)^Kdv.Proof.Envelope.exponent P
  change 1 ≤ Y at hy
  have h₀ : 1 ≤ (m:ℝ) := by linarith
  have hm' : 0 < (m:ℝ) := by linarith
  have h₁ : Y^(P+3) ≤ Real.sqrt m := scale_power hm' (by nlinarith) P
  have ha : 4*(m:ℝ)*‖(Real.sqrt (m*T))⁻¹ • z‖^2 ≤ M := by
    rw [seed_norm ht hm',show 4*(m:ℝ)*(‖z‖^2/(m*T)) = 4*‖z‖^2/T by field_simp]
    exact le_add_of_nonneg_left zero_le_one
  have hh := (h.from_seed (r:=g.ε) ⟨g.pos,le_rfl⟩ hM (by exact_mod_cast h₀) hm le_rfl he hy
    (le_mul_of_one_le_right hm'.le hy) h₁ (left_mem_Icc.mpr ht.le) _ ha).2
  rw [add_zero,smul_inv_smul₀ (by positivity)] at hh
  have hd := (abs_norm_sub_norm_le _ _).trans hh
  rw [norm_smul,Real.norm_of_nonneg (by positivity)] at hd
  change |_*_ - ‖R _ (q.Φ 1 z)‖| ≤ _ at hd
  rwa [norm_rotate q.crit] at hd

theorem fixed_input (q : NormalForm N) (test : DoubleTest N) :
    FixedInput q.m q.U q.Φ := by
  refine ⟨Kdv.Proof.good q.crit,fun T hT a => ?_⟩
  obtain ⟨g⟩ := q.regime test hT
  obtain ⟨P,C,_,h⟩ := g.fixed_error a
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact squeeze_zero' (.of_forall fun _ => abs_nonneg _) h
    (((tendsto_rpow_atTop (exponent_pos P)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop C)

end Kdv.Proof.NormalForm.Regime
