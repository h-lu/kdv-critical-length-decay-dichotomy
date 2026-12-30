module

public import KdvSolution.Proof.Intervals

/-!
# Finite spanning chains in the complexification of the linearized equation
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.ProfileLift

open Module
variable {V : Type} [AddCommGroup V] [Module ℂ V] 
  {ι : Type} [Fintype ι] {α : ℝ} {k : ℕ}


theorem spanning [FiniteDimensional ℂ V] (P : End ℂ V) :
    ∃ S : Finset V, Submodule.span ℂ (S : Set V) = ⊤ ∧
      ∀ x : S, ∃ μ : ℂ, ((P - μ • 1) ^ finrank ℂ V) x.val = 0 := by
  let T := ⋃ μ : ℂ, (P.maxGenEigenspace μ : Set V)
  have ht : Submodule.span ℂ T = ⊤ := by
    simp only [T, Submodule.span_iUnion, Submodule.span_eq, End.iSup_maxGenEigenspace_eq_top]
  have fg : (Submodule.span ℂ T).FG := ht ▸ Module.Finite.fg_top
  obtain ⟨S,hS,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset T).mp fg
  refine ⟨S,he.symm.trans ht,fun x => ?_⟩
  obtain ⟨μ,hμ⟩ := mem_iUnion.mp (hS x.property)
  change x.val ∈ P.maxGenEigenspace μ at hμ
  rw [End.maxGenEigenspace_eq_genEigenspace_finrank, End.mem_genEigenspace_nat,
    LinearMap.mem_ker] at hμ
  exact ⟨μ,hμ⟩

def chain (P : End ℂ V) (μ : ℂ) (α : ℝ) (x : V) (j : ℕ) : V :=
  ((α : ℂ)⁻¹ ^ j) • ((P - μ • 1) ^ j) x

theorem chain_step (P : End ℂ V) (μ : ℂ) (ha : 0 < α) (x : V) (j : ℕ) :
    P (chain P μ α x j) = μ • chain P μ α x j + (α : ℂ) • chain P μ α x (j+1) := by
  have hn : (α : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e : (α : ℂ) * (α : ℂ)⁻¹ ^ (j+1) = (α : ℂ)⁻¹ ^ j := by
    rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  rw [chain, chain, smul_smul (α : ℂ), e, pow_succ' (P - μ • 1), mul_apply_eq_comp,
    LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_smul,
    smul_sub, smul_comm μ, add_comm, sub_add_cancel]

def shift (α : ℝ) (x : ι × Fin (k+1) → ℂ) (i : ι × Fin (k+1)) : ℂ :=
  Fin.cons (α := fun _ => ℂ) 0 (fun j => (α : ℂ) * x (i.1, j.castSucc)) i.2

theorem shift_norm (ha : 0 < α) (x : ι × Fin (k+1) → ℂ) : ‖shift α x‖ ≤ α * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ α * ‖x‖)).mpr ?_
  rintro ⟨i,j⟩
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa [shift] using mul_nonneg ha.le (norm_nonneg x)
  · simp only [shift, Fin.cons_succ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) ha.le

omit [Fintype ι] in
theorem shift_cont (α : ℝ) : Continuous (shift (k := k) (ι := ι) α) := by
  refine continuous_pi fun ⟨i,j⟩ => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [shift, continuous_const]
  · simp only [shift, Fin.cons_succ]
    fun_prop

/-- Redundant chains allow an arbitrarily small shift without choosing a Jordan basis. -/
def synth (P : End ℂ V) (μ : ι → ℂ) (α : ℝ) (v : ι → V) (k : ℕ) :
    (ι × Fin (k+1) → ℂ) →ₗ[ℂ] V :=
  Fintype.linearCombination ℂ fun i => chain P (μ i.1) α (v i.1) i.2.val

theorem synth_surj (P : End ℂ V) (μ : ι → ℂ) (α : ℝ) (v : ι → V) (k : ℕ)
    (hv : Submodule.span ℂ (range v) = ⊤) :
    Function.Surjective (synth P μ α v k) := by
  rw [← LinearMap.range_eq_top, synth, Fintype.range_linearCombination]
  refine top_unique (hv.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨i,rfl⟩
  exact ⟨(i,0),by simp [chain]⟩

theorem synth_step (P : End ℂ V) (μ : ι → ℂ) (ha : 0 < α) (v : ι → V)
    (hv : ∀ i, ((P - μ i • 1) ^ k) (v i) = 0) (x : ι × Fin (k+1) → ℂ) :
    P (synth P μ α v k x) =
    synth P μ α v k ((fun i => μ i.1 * x i) + shift α x) := by
  simp only [synth, Fintype.linearCombination_apply, Fintype.sum_prod_type, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_smul, chain_step _ _ ha, Pi.add_apply, add_smul, smul_add,
    Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
  · have hz : chain P (μ i) α (v i) (k+1) = 0 := by
      rw [chain, pow_succ' (P - μ i • 1), mul_apply_eq_comp, hv, map_zero, smul_zero]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun j =>
      shift α x (i,j) • chain P (μ i) α (v i) j.val)]
    simp only [Fin.val_last, hz, smul_zero, add_zero, shift, Fin.cons_zero,
      zero_smul, zero_add, Fin.cons_succ, Fin.val_castSucc, Fin.val_succ]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]

end Kdv.Proof.ProfileLift
