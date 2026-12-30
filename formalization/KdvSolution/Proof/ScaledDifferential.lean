module

public import KdvSolution.Proof.RotatingIncrement
public import KdvSolution.Proof.ShootingWeights

/-!
# Uniform first-order approximation after weighting by a nonresonant exponent
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.ProfileLift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν M ε : ℝ}

theorem scaled_diff {G : (ℝ × E) → E} {L : (ℝ × E) →L[ℝ] E}
    (hν : ν ∈ Ioo (0:ℝ) (1/2)) (hm : 0 ≤ M) (hε : 0 < ε)
    (hd : HasFDerivAt G L 0) (hg : G 0 = 0) :
    ∀ᶠ n : ℕ in atTop, ∀ x : E, ‖x‖ ≤ M →
      ‖G ((n:ℝ)⁻¹,decay ν n • x) - decay ν n • L (0,x)‖ ≤ ε * decay ν n := by
  let δ := ε / 2 / (M+1)
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨b,hb,hb'⟩ := Metric.eventually_nhds_iff.mp (hd.isLittleO.def hp)
  have hs : Tendsto (fun n => (M+1)*decay ν n) atTop (𝓝 0) := by
    simpa using (decay_zero hν.1).const_mul (M+1)
  have hr := step_decay hν.2
  have ht : Tendsto (fun n : ℕ => ‖L‖*((n:ℝ)⁻¹ / decay ν n)) atTop (𝓝 0) := by
    simpa using hr.const_mul ‖L‖
  filter_upwards [eventually_ge_atTop 1,hs.eventually_lt_const hb,
    hr.eventually_le_const zero_lt_one, ht.eventually_le_const (half_pos hε)] with n hn hs hr ht
  intro x hx
  have hd := decay_pos ν hn
  let z : ℝ × E := ((n:ℝ)⁻¹,decay ν n • x)
  have hz : ‖z‖ ≤ (M+1)*decay ν n := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [div_le_iff₀ hd,one_mul] at hr
      change ‖(n:ℝ)⁻¹‖ ≤ _
      rw [Real.norm_of_nonneg (by positivity)]
      exact hr.trans (le_mul_of_one_le_left hd.le (by linarith))
    · change ‖decay ν n • x‖ ≤ _
      rw [norm_smul,Real.norm_of_nonneg hd.le,mul_comm]
      gcongr
      linarith
  have he := hb' (y := z) (by rw [dist_zero_right]; exact hz.trans_lt hs)
  simp only [hg,sub_zero] at he
  apply (norm_sub_le_norm_sub_add_norm_sub _ (L z) _).trans
  rw [show ε * decay ν n = ε / 2 * decay ν n + ε / 2 * decay ν n by ring]
  refine add_le_add (he.trans ((mul_le_mul_of_nonneg_left hz hp.le).trans ?_)) ?_
  · unfold δ
    exact le_of_eq (by field_simp)
  · rw [← map_smul, ← map_sub, show z - decay ν n • ((0,x) : ℝ × E) =
        ((n:ℝ)⁻¹,0) by ext <;> simp [z]]
    apply (L.le_opNorm _).trans
    rw [Prod.norm_def]
    simp only [norm_zero, Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹),
      max_eq_left (by positivity : 0 ≤ (n:ℝ)⁻¹)]
    rw [← mul_div_assoc,div_le_iff₀ hd] at ht
    exact ht

end Kdv.Proof.ProfileLift
