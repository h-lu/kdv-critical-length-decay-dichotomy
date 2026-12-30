module

public import KdvSolution.Proof.ModeJet

/-!
# Complex Gram matrix of the ordered modes on the physical interval
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {a b : Pair} {L : ℝ}

theorem cont_int {E : Type} [NormedAddCommGroup E] {f : ℝ → E} (h : Continuous f) (L : ℝ) :
    Integrable f (interval L) :=
  h.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self

theorem int_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hL : 0 ≤ L) (c : E) : (∫ _x, c ∂interval L) = L • c := by
  rw [interval,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hL,
    intervalIntegral.integral_const,sub_zero]

theorem exp_mean_zero (hL : 0 ≤ L) {z : ℂ} (hz : z ≠ 0) (he : Complex.exp (z*L) = 1) :
    (∫ x, Complex.exp (z*x) ∂interval L) = 0 := by
  have h := int_eq_sub hL (fun x => hasDerivWithinAt_univ.mp (exp_deriv z x univ))
    (by fun_prop)
  rw [integral_const_mul,he,Complex.ofReal_zero,mul_zero,Complex.exp_zero,sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left hz

theorem gram_exp (ha : a ∈ pairs N) (i j : Fin 3) :
    (∫ x, Complex.exp ((rate N a i - rate N a j)*x) ∂interval (len N)) =
      if j = i then (len N:ℂ) else 0 := by
  have hl := (len_pos (N:=N) ⟨a,ha⟩).le
  split
  · rename_i h; subst j
    simp [int_const hl,Complex.real_smul]
  · rename_i h
    apply exp_mean_zero hl
    · intro he
      have hi := mul_left_cancel₀ Complex.I_ne_zero (show
        Complex.I*(wave N a i:ℂ) = Complex.I*(wave N a j:ℂ) from sub_eq_zero.mp he)
      exact h ((wave_inj ha (Complex.ofReal_injective hi)).symm)
    · rw [sub_mul,Complex.exp_sub,rate_end ha,rate_end ha,div_self (phase_ne _ _)]

theorem psi_swap (N : ℕ) (a : Pair) (x : ℝ) : ψ N a.swap x = conj (ψ N a x) := by
  simp only [ψ,Fin.sum_univ_three,map_add,map_mul,Complex.conj_ofReal,← Complex.exp_conj,
    Complex.conj_I]
  simp [weight,wave]
  ring_nf

theorem psi_product (N : ℕ) (a : Pair) (x : ℝ) :
    ψ N a x * conj (ψ N a x) =
    ∑ i, ∑ j, ((weight N a i:ℂ)*weight N a j) *
      Complex.exp ((rate N a i - rate N a j)*x) := by
  simp only [ψ,map_sum,map_mul,Complex.conj_ofReal,← Complex.exp_conj,Complex.conj_I,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show (rate N a i - rate N a j) * x =
    Complex.I * wave N a i * x + -Complex.I * wave N a j * x by unfold rate; ring,
    Complex.exp_add]
  ring

theorem gram_self (ha : a ∈ pairs N) :
    (∫ x, ψ N a x * conj (ψ N a x) ∂interval (len N)) = 6 * (len N:ℂ) := by
  simp_rw [psi_product]
  rw [integral_finsetSum _ (fun _ _ => cont_int (by fun_prop) _)]
  have h := congrArg Complex.ofReal (wave_weights ha)
  push_cast at h
  rw [← h,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun _ _ => cont_int (by fun_prop) _)]
  simp only [integral_const_mul,gram_exp ha,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,pow_two]

theorem complex_gram (ha : a ∈ pairs N) (hb : b ∈ pairs N) :
    (∫ x, ψ N a x * conj (ψ N b x) ∂interval (len N)) =
      if a = b then 6 * (len N:ℂ) else 0 := by
  split
  · rename_i h; subst b; exact gram_self ha
  · rename_i h
    simp_rw [← psi_swap]
    apply mode_pair_zero ha (swap_mem hb)
    rw [freq_swap,← sub_eq_add_neg]
    exact sub_ne_zero.mpr (fun he => h (freq_inj N ha hb he))

theorem product_gram (ha : a ∈ pairs N) (hb : b ∈ pairs N) :
    (∫ x, ψ N a x * ψ N b x ∂interval (len N)) =
      if a = b.swap then 6 * (len N:ℂ) else 0 := by
  simpa only [psi_swap,starRingEnd_self_apply] using complex_gram ha (swap_mem hb)

end Kdv.Proof
