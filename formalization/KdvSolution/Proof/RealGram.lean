module

public import KdvSolution.Proof.ComplexGram

/-!
# Real inner products of the sampled modes in L²
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {a b : Pair}

theorem sampled_ae {f : ℝ → ℝ} (hf : Continuous f) :
    (sampled N f hf : ℝ → ℝ) =ᵐ[interval (len N)] f :=
  by unfold sampled; apply MemLp.coeFn_toLp

theorem sampled_inner {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ⟪sampled N f hf, sampled N g hg⟫_ℝ =
      ∫ x, f x * g x ∂interval (len N) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sampled_ae (N:=N) hf,sampled_ae (N:=N) hg] with x hx hy
  rw [hx,hy,RCLike.inner_apply]
  simp [mul_comm]

theorem real_gram (ha : a ∈ pairs N) (hb : b ∈ pairs N) :
    ⟪cosMode N a, cosMode N b⟫_ℝ =
      (if a = b then 3 * len N else 0) + (if a = b.swap then 3 * len N else 0) ∧
    ⟪sinMode N a, sinMode N b⟫_ℝ =
      (if a = b then 3 * len N else 0) - (if a = b.swap then 3 * len N else 0) ∧
    ⟪cosMode N a, sinMode N b⟫_ℝ = 0 := by
  have f := psi_cont N a
  have g := psi_cont N b
  have h : Integrable (fun x => ψ N a x * ψ N b x) (interval (len N)) := cont_int (f.mul g) _
  have k : Integrable (fun x => ψ N a x * conj (ψ N b x)) (interval (len N)) :=
    cont_int (f.mul (g.star)) _
  have h1 := (Complex.reCLM.integral_comp_comm h).trans (congrArg _ (product_gram ha hb))
  have h2 := (Complex.imCLM.integral_comp_comm h).trans (congrArg _ (product_gram ha hb))
  have h3 := (Complex.reCLM.integral_comp_comm k).trans (congrArg _ (complex_gram ha hb))
  have h4 := (Complex.imCLM.integral_comp_comm k).trans (congrArg _ (complex_gram ha hb))
  have rr := cont_int ((Complex.continuous_re.comp f).mul (Complex.continuous_re.comp g)) (len N)
  have ii := cont_int ((Complex.continuous_im.comp f).mul (Complex.continuous_im.comp g)) (len N)
  have ri := cont_int ((Complex.continuous_re.comp f).mul (Complex.continuous_im.comp g)) (len N)
  have ir := cont_int ((Complex.continuous_im.comp f).mul (Complex.continuous_re.comp g)) (len N)
  simp only [Pi.mul_def,Function.comp_def] at rr ii ri ir
  simp only [Complex.reCLM_apply,Complex.imCLM_apply,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add,neg_add_eq_sub,
    integral_add rr ii,integral_sub rr ii,integral_add ri ir,integral_sub ir ri] at h1 h2 h3 h4
  simp only [sinMode,cosMode,sampled_inner]
  split_ifs at h1 h2 h3 h4 ⊢ <;> simp at h1 h2 h3 h4 <;>
    exact ⟨by linarith,by linarith,by linarith⟩

theorem pos_pair (h : a ∈ positive N) : a ∈ pairs N := (Finset.mem_filter.mp h).1

theorem pos_not_swap (ha : a ∈ positive N) (hb : b ∈ positive N) : a ≠ b.swap := by
  rintro rfl
  exact (Finset.mem_filter.mp hb).2.not_ge (Finset.mem_filter.mp ha).2.le

theorem cos_inner_cos (ha : a ∈ positive N) (hb : b ∈ positive N) :
    ⟪cosMode N a,cosMode N b⟫_ℝ = if a=b then 3*len N else 0 := by
  simpa only [ite_eq_right (pos_not_swap ha hb),add_zero] using
    (real_gram (pos_pair ha) (pos_pair hb)).1

theorem sin_inner_sin (ha : a ∈ positive N) (hb : b ∈ positive N) :
    ⟪sinMode N a,sinMode N b⟫_ℝ = if a=b then 3*len N else 0 := by
  simpa only [ite_eq_right (pos_not_swap ha hb),sub_zero] using
    (real_gram (pos_pair ha) (pos_pair hb)).2.1

theorem cos_inner_sin (ha : a ∈ positive N) (hb : b ∈ positive N) :
    ⟪cosMode N a,sinMode N b⟫_ℝ = 0 := (real_gram (pos_pair ha) (pos_pair hb)).2.2

theorem sin_inner_cos (ha : a ∈ positive N) (hb : b ∈ positive N) :
    ⟪sinMode N a,cosMode N b⟫_ℝ = 0 := (real_inner_comm _ _).trans (cos_inner_sin hb ha)

end Kdv.Proof
