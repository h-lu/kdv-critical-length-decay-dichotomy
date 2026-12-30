module

public import KdvSpec

/-!
# Algebraic phase independence from the explicit Schanuel hypothesis
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


/-- A generating finite tuple with the full lower bound on transcendence degree
over the rationals is algebraically independent over the algebraic numbers. -/
theorem tuple_criterion {n : ℕ} (x : Fin n → ℂ)
    (h : (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin Alg (range x))) :
    AlgebraicIndependent Alg x := by
  let E := IntermediateField.adjoin Alg (range x)
  let y : Fin n → E := fun i => ⟨x i, IntermediateField.subset_adjoin _ _ (mem_range_self i)⟩
  let K := IntermediateField.adjoin Alg (range y)
  have he (a : E) : a ∈ K := by
    obtain ⟨a, ha⟩ := a
    refine IntermediateField.adjoin_induction Alg (motive := fun b hb =>
      (⟨b,hb⟩ : E) ∈ K) ?_ ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i,rfl⟩
      exact IntermediateField.subset_adjoin Alg _ (mem_range_self (f := y) i)
    · intro c
      exact K.algebraMap_mem c
    · exact fun _ _ _ _ hx hy => K.add_mem hx hy
    · exact fun _ _ hx => K.inv_mem hx
    · exact fun _ _ _ _ hx hy => K.mul_mem hx hy
  have halg : Algebra.IsAlgebraic K E :=
    ⟨fun a => isAlgebraic_algebraMap (A := E) (⟨a,he a⟩ : K)⟩
  have h' : Algebra.IsAlgebraic (Algebra.adjoin Alg (range y)) E :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp halg
  have hfaith : FaithfulSMul Alg E := (faithfulSMul_iff_algebraMap_injective Alg E).mpr
    (algebraMap Alg E).injective
  have htr : Cardinal.mk (Fin n) ≤ Algebra.trdeg Alg E := by
    change (n : Cardinal) ≤ Algebra.trdeg ℚ E at h
    rw [← trdeg_add_eq ℚ Alg, trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic ℚ Alg),
      zero_add] at h
    rwa [Cardinal.mk_fin]
  have ht := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Alg y htr
  exact ht.1.map' (f := E.val) E.val.injective

/-- The argument 2πi contributes the same transcendence parameter as π. -/
theorem independent_phases (schanuel : ComplexSchanuel) {k : ℕ} (t : Fin k → ℂ)
    (ht : ∀ i, IsAlgebraic ℚ (t i)) (hli : LinearIndependent ℚ (Fin.cons (1 : ℂ) t)) :
    AlgebraicIndependent Alg (Fin.cons (π : ℂ) (ePhase ∘ t)) := by
  let c : ℂ := 2 * π * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  let z := LinearMap.mulLeft ℚ c ∘ (Fin.cons (1 : ℂ) t : Fin (k+1) → ℂ)
  let x := (Fin.cons (π : ℂ) (ePhase ∘ t) : Fin (k+1) → ℂ)
  let E := IntermediateField.adjoin Alg (range x)
  have hz : LinearIndependent ℚ z := hli.map' _ (LinearMap.ker_eq_bot.mpr
    (fun _ _ h => mul_left_cancel₀ hc h))
  have halg (a : ℂ) (ha : IsAlgebraic ℚ a) : a ∈ E :=
    E.algebraMap_mem (⟨a,mem_algebraicClosure_iff.mpr ha⟩ : Alg)
  have hcE : c ∈ E := by
    have hI : Complex.I ∈ E := halg _ <| IsAlgebraic.of_pow (n := 2) (by decide)
      (by rw [Complex.I_sq]; exact isAlgebraic_one.neg)
    have hp : (π : ℂ) ∈ E := by
      have := IntermediateField.subset_adjoin Alg (range x) (mem_range_self (f := x) 0)
      simpa [x,E] using this
    exact E.mul_mem (E.mul_mem (by norm_num [show (2:ℂ) = 1+1 by norm_num]) hp) hI
  have hle : IntermediateField.adjoin ℚ (range z ∪ range (Complex.exp ∘ z)) ≤
      E.restrictScalars ℚ := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · change z i ∈ E
      refine E.mul_mem hcE ?_
      cases i using Fin.cases with
      | zero => simp
      | succ i => simpa using halg _ (ht i)
    · change Complex.exp (z i) ∈ E
      cases i using Fin.cases with
      | zero =>
        simp only [z, Function.comp_apply, Fin.cons_zero, LinearMap.mulLeft_apply, mul_one]
        rw [show Complex.exp c = 1 from Complex.exp_two_pi_mul_I]
        exact E.one_mem
      | succ i =>
        have := IntermediateField.subset_adjoin Alg (range x) (mem_range_self (f := x) i.succ)
        change x i.succ ∈ E at this
        simpa only [x,z,c,ePhase, Function.comp_apply, Fin.cons_succ,
          LinearMap.mulLeft_apply] using this
  exact tuple_criterion x ((schanuel _ z hz).trans (trdeg_le_of_injective
    (IntermediateField.inclusion hle) (IntermediateField.inclusion hle).injective))

/-- The exponential of a rational multiple of 2πi has finite order. -/
theorem rational_phase (q : ℚ) : ∃ l : ℕ, 0 < l ∧ ePhase q ^ l = 1 := by
  refine ⟨q.den, q.den_pos, ?_⟩
  rw [ePhase, ← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I q.num]
  congr 1
  have h : (q : ℂ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  linear_combination (2 * (π : ℂ) * Complex.I) * h

end Kdv.Proof
