module

public import KdvSolution.Proof.Corrector

/-!
# Uniqueness under the exact mean condition, without a polynomial hypothesis
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {t s T : ℝ}
variable {F G : Z N → State N} {k : ℕ}

theorem homogeneous_orbit (h : Critical N) (hG : Differentiable ℝ G)
    (ha : ∀ z, Forward (G z) (fderiv ℝ G z (AM z))) (z : Z N) (ht : 0 ≤ t) :
    G (R t z) = semi h t (G z) := by
  apply (maximal (len_pos h) ℝ).unique_solution (f:=fun s => G (R s z))
    (g:=fun s => fderiv ℝ G (R s z) (AM (R s z))) (ha z) (by rw [rotate_zero h]) ht
    (hG.continuous.comp (R_smooth z).continuous).continuousOn
  · intro s _
    exact ((hG _).hasFDerivAt.comp_hasDerivAt s (R_deriv h z s)).hasDerivWithinAt
  exact fun s _ => ha _

theorem homogeneous_zero (h : Critical N) (hG : Differentiable ℝ G)
    (ha : ∀ z, Forward (G z) (fderiv ℝ G z (AM z)))
    (hz : ∀ z, meanProjection G z = 0) (z : Z N) : G z = 0 := by
  obtain ⟨T,hg⟩ := good h
  have he := homogeneous_orbit h hG ha z (good_pos h hg).le
  rw [good_return h hg] at he
  have hm : meanProjection G z = P N (G z) := by
    rw [meanProjection,dilate,as_intervalIntegral (period_pos h).le]
    have hi : EqOn (fun s => R (-s) (P N (G (R s z)))) (fun _ => P N (G z))
        (uIcc (0:ℝ) (period N)) := by
      rw [uIcc_of_le (period_pos h).le]
      intro s hs
      simp only [homogeneous_orbit h hG ha z hs.1,P_S h hs.1,← rotate_add h,
        neg_add_cancel,rotate_zero h]
    rw [intervalIntegral.integral_congr hi,intervalIntegral.integral_const,sub_zero,
      inv_smul_smul₀ (period_pos h).ne']
  rw [← fixed_center h hg he.symm,← hm,hz]
  rfl

theorem hom_unique (h : Critical N) {K K' : Z N → Z N} {H H' : Z N → State N} {τ τ' : Z N → ℝ}
    (ha : Homological F K H τ) (hb : Homological F K' H' τ') :
    K = K' ∧ H = H' ∧ τ = τ' := by
  obtain ⟨_,_,hd,_,h₁⟩ := ha
  obtain ⟨_,_,hd',_,h₂⟩ := hb
  have he : K = K' := funext fun z => (h₁ z).1.trans (h₂ z).1.symm
  subst K'
  have hh : H = H' := by
    have hs : Differentiable ℝ (fun z => H z - H' z) := hd.sub hd'
    have hu (z : Z N) : Forward (H z - H' z)
        (fderiv ℝ (fun y => H y - H' y) z (AM z)) := by
      rw [fderiv_fun_sub (hd _) (hd' _),sub_apply]
      have hf := (maximal (len_pos h) ℝ).sub
        (show Forward (H z) _ from ⟨_,(h₁ z).2.2⟩)
        (show Forward (H' z) _ from ⟨_,(h₂ z).2.2⟩)
      rwa [add_sub_add_right_eq_sub,sub_sub_sub_cancel_right] at hf
    have hz (z : Z N) : meanProjection (fun y => H y - H' y) z = 0 := by
      rw [mean_sub h hd.continuous hd'.continuous,(h₁ z).2.1,(h₂ z).2.1,sub_zero]
    exact funext fun z => sub_eq_zero.mp (homogeneous_zero h hs hu hz z)
  subst H'
  exact ⟨rfl,rfl,funext fun z => graph_trace (len_pos h) (h₁ z).2.2 (h₂ z).2.2⟩

end Kdv.Proof
