module

public import KdvSolution.Proof.Transcendence

/-!
# Extracting one rational phase class by an algebraic-linear projection
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


/-- The conclusion of the separation part of Lemma 4.1, supplied by its proof. -/
def Separated : Prop :=
  ∀ (n : ℕ) (b : Fin n → ℂ), (∀ j, IsAlgebraic ℚ (b j)) →
    (∀ i j, i ≠ j → ∀ q : ℚ, b i - b j ≠ (q : ℂ)) → LinearIndependent Alg (ePhase ∘ b)

/-- Reduction of the exponent modulo the rational line. -/
def cl := (Submodule.span ℚ ({1} : Set ℂ)).mkQ

theorem cl_eq {x y : ℂ} : cl x = cl y ↔ ∃ q : ℚ, x - y = q := by
  rw [cl,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq,
    Submodule.mem_span_singleton]
  simp [Rat.smul_def,eq_comm]

theorem cl_zero {x : ℂ} : cl x = 0 ↔ ∃ q : ℚ, x = q := by
  simpa using (cl_eq (x := x) (y := 0))

theorem map_alg_mul (L : ℂ →ₗ[Alg] ℂ) {x : ℂ} (hx : IsAlgebraic ℚ x) (y : ℂ) :
    L (x*y) = x*L y :=
  L.map_smul (⟨x,mem_algebraicClosure_iff.mpr hx⟩ : Alg) y

theorem linear_prescribe {ι : Type} {u : ι → ℂ} (hu : LinearIndependent Alg u)
    (v : ι → ℂ) : ∃ L : ℂ →ₗ[Alg] ℂ, ∀ i, L (u i) = v i := by
  obtain ⟨L,hL⟩ := ((Finsupp.linearCombination Alg v).comp hu.repr).exists_extend
  refine ⟨L,fun i => ?_⟩
  let x : Submodule.span Alg (range u) :=
    ⟨u i, Submodule.subset_span (mem_range_self _)⟩
  have e := LinearMap.congr_fun hL x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,hu.repr_eq_single i x rfl,
    Finsupp.linearCombination_single,one_smul] at e
  exact e

/-- Project a finite list of phases onto any one coset.
Repeated cosets are kept together so that their coefficients can cancel. -/
theorem phase_projection (sep : Separated) {ι : Type} [Finite ι] (b : ι → ℂ)
    (hb : ∀ i, IsAlgebraic ℚ (b i)) (a : ℂ) :
    ∃ L : ℂ →ₗ[Alg] ℂ, ∀ i,
      L (ePhase (b i)) = if cl (b i) = cl a then ePhase (b i) else 0 := by
  let S := range (cl ∘ b)
  let f : S → ℂ := fun p => b p.property.choose
  have hf (p : S) : cl (f p) = p.val := p.property.choose_spec
  let _ := (finite_range (cl ∘ b)).fintype
  let e := (Fintype.equivFin S).symm
  have hi : LinearIndependent Alg (ePhase ∘ f) := by
    apply (linearIndependent_equiv e).mp
    refine sep _ (f ∘ e) (fun i => hb _) ?_
    intro i j hne q hq
    have he := cl_eq.mpr (show ∃ t : ℚ, f (e i) - f (e j) = t from ⟨q,hq⟩)
    rw [hf,hf] at he
    exact hne (e.injective (Subtype.ext he))
  obtain ⟨L,hL⟩ := linear_prescribe hi (fun p => if p.val = cl a then ePhase (f p) else 0)
  refine ⟨L,fun i => ?_⟩
  let p : S := ⟨cl (b i),mem_range_self (f := cl ∘ b) i⟩
  obtain ⟨q,hq⟩ := cl_eq.mp (show cl (b i) = cl (f p) from (hf p).symm)
  have he : ePhase (b i) = ePhase q * ePhase (f p) := by
    rw [← sub_add_cancel (b i) (f p), hq,ePhase,mul_add,Complex.exp_add]
    rfl
  obtain ⟨l,hl,heq⟩ := rational_phase q
  have halg : IsAlgebraic ℚ (ePhase q) := IsAlgebraic.of_pow hl (heq.symm ▸ isAlgebraic_one)
  have hLp : L (ePhase (f p)) = if cl (b i) = cl a then ePhase (f p) else 0 := hL p
  rw [he,map_alg_mul L halg,hLp]
  split <;> simp

end Kdv.Proof
