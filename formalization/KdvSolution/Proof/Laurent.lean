module

public import KdvSolution.Proof.Transcendence

/-!
# Distinct integral exponents give independent Laurent monomials
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


/-- The monomial basis survives evaluation at an algebraically independent tuple. -/
theorem li_monomials {n k : ℕ} {x : Fin k → ℂ} (h : AlgebraicIndependent Alg x)
    {d : Fin n → Fin k →₀ ℕ} (hd : Function.Injective d) :
    LinearIndependent Alg (fun j => ∏ i, x i ^ (d j i)) := by
  let f := MvPolynomial.aeval (R := Alg) x
  have hf : Function.Injective f := algebraicIndependent_iff_injective_aeval.mp h
  have hi := ((MvPolynomial.basisMonomials (Fin k) Alg).linearIndependent.comp d hd).map'
    f.toLinearMap (LinearMap.ker_eq_bot.mpr hf)
  convert hi using 1
  funext j
  change _ = MvPolynomial.aeval x ((MvPolynomial.basisMonomials (Fin k) Alg) (d j))
  rw [MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype]
  simp

/-- Multiplying by one common Laurent monomial clears all negative exponents. -/
theorem li_laurent {n k : ℕ} {x : Fin k → ℂ} (h : AlgebraicIndependent Alg x)
    {m : Fin n → Fin k → ℤ} (hm : Function.Injective m) :
    LinearIndependent Alg (fun j => ∏ i, x i ^ (m j i)) := by
  let a : Fin k → ℤ := fun i => ∑ j, |m j i|
  have ha (i) (j) : 0 ≤ m j i + a i := by
    have hle : |m j i| ≤ a i := Finset.single_le_sum
      (f := fun l => |m l i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    linarith [neg_le_abs (m j i)]
  let d : Fin n → Fin k →₀ ℕ :=
    fun j => Finsupp.equivFunOnFinite.symm (fun i => (m j i + a i).toNat)
  have hd (j i) : (d j i : ℤ) = m j i + a i := Int.toNat_of_nonneg (ha i j)
  have hi : Function.Injective d := by
    intro j l heq
    apply hm
    funext i
    exact add_right_cancel ((hd j i).symm.trans (by rw [heq, hd]))
  let c := ∏ i, x i ^ (a i)
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => zpow_ne_zero _ (h.ne_zero i))
  have he (j) : (∏ i, x i ^ (d j i)) = c * (∏ i, x i ^ (m j i)) := by
    rw [mul_comm, show c = ∏ i, x i ^ a i from rfl, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← zpow_natCast, hd, zpow_add₀ (h.ne_zero i)]
  have hc' := (li_monomials h hi).map' (LinearMap.mulLeft Alg c⁻¹)
    (LinearMap.ker_eq_bot.mpr (fun _ _ hh => mul_left_cancel₀ (inv_ne_zero hc) hh))
  convert hc' using 1
  funext j
  simp only [Function.comp_apply, LinearMap.mulLeft_apply, he, inv_mul_cancel_left₀ hc]

/-- Rational phases are nonzero scalars in the chosen algebraic closure. -/
theorem li_phased {n : ℕ} {v : Fin n → ℂ}
    (hv : LinearIndependent Alg v) (q : Fin n → ℚ) :
    LinearIndependent Alg (fun j => ePhase (q j) * v j) := by
  have mem (j) : ePhase (q j) ∈ algebraicClosure ℚ ℂ := by
    obtain ⟨l,hl,hpow⟩ := rational_phase (q j)
    exact mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hl (hpow.symm ▸ isAlgebraic_one))
  let w : Fin n → Alg := fun j => ⟨ePhase (q j),mem j⟩
  have hw (j) : w j ≠ 0 := fun h => Complex.exp_ne_zero _
    (congrArg (fun a : Alg => (a : ℂ)) h)
  exact hv.units_smul (fun j => Units.mk0 _ (hw j))

end Kdv.Proof
