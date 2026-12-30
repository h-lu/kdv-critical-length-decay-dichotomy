module

public import KdvSolution.Proof.Laurent
public import KdvSolution.Proof.DetNonzero
public import KdvSolution.Response

/-!
# External premise and the phase separation step
The signatures are frozen. See the per-declaration proof inventory for verification status.
Haibo Lu, A sharp decay dichotomy for the Korteweg–de Vries equation at critical lengths.
Source revision 59d85fd7f6fe5fdc0cce71a5ebc0c2f0d336cfde.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv

/-- Algebraic choice of coordinates at the start of Lemma 4.1. -/
theorem phase_basis (n : ℕ) (b : Fin n → ℂ) (hb : ∀ j, IsAlgebraic ℚ (b j)) :
    ∃ k t q m, PhaseExpansion (k := k) b t q m := by
  have hone : LinearIndepOn ℚ id ({1} : Set ℂ) :=
    (linearIndepOn_singleton_iff ℚ).mpr one_ne_zero
  obtain ⟨u, hu, h1, hspan, hli⟩ :=
    exists_linearIndepOn_id_extension hone
      (show ({1} : Set ℂ) ⊆ insert 1 (range b) from singleton_subset_iff.mpr (mem_insert _ _))
  have hu₁ : (1 : ℂ) ∈ u := h1 (mem_singleton 1)
  let s := u \ {1}
  have hs : s.Finite := (((finite_range b).insert 1).subset hu).sdiff
  let _ := hs.fintype
  let k := Fintype.card s
  let e : Fin k ≃ s := (Fintype.equivFin s).symm
  let v : Fin k → ℂ := fun i => (e i).val
  have hv : range v = s := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · intro hx
      exact ⟨e.symm ⟨x,hx⟩, by simp [v]⟩
  have hl : LinearIndependent ℚ v :=
    (hli.mono (show s ⊆ u from sdiff_subset)).linearIndependent.comp e e.injective
  have hne : (1 : ℂ) ∉ Submodule.span ℚ (range v) := by
    rw [hv]
    simpa [s] using hli.notMem_span hu₁
  have hcons : range (Fin.cons (1 : ℂ) v) = u := by
    rw [Fin.range_cons, hv]
    ext x
    simp [s]
    grind
  have hc (j : Fin n) : ∃ c : Fin (k+1) → ℚ,
      ∑ i, c i • Fin.cons (1 : ℂ) v i = b j := by
    rw [← Submodule.mem_span_range_iff_exists_fun, hcons]
    exact hspan (mem_insert_of_mem _ (mem_range_self j))
  choose c hcoeff using hc
  let A : Matrix (Fin n) (Fin k) ℚ := Matrix.of fun j i => c j i.succ
  let t : Fin k → ℂ := fun i => (A.den : ℚ)⁻¹ • v i
  have hd : (A.den : ℚ) ≠ 0 := by exact_mod_cast A.den_ne_zero
  refine ⟨k, t, fun j => c j 0, fun j i => A.num j i, ?_, ?_, ?_⟩
  · intro i
    apply IsAlgebraic.smul
    have hmem := hu (e i).property.1
    rcases hmem with h | ⟨j,h⟩
    · exact (e i).property.2 h |>.elim
    · change b j = v i at h
      exact h ▸ hb j
  · refine linearIndependent_finCons.mpr ⟨?_, ?_⟩
    · exact hl.units_smul (fun _ => Units.mk0 _ (inv_ne_zero hd))
    · intro h
      have hsub : Submodule.span ℚ (range t) ≤ Submodule.span ℚ (range v) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
      exact hne (hsub h)
  · intro j
    have h := (hcoeff j).symm
    rw [Fin.sum_univ_succ, Fin.cons_zero] at h
    refine h.trans ?_
    simp only [Rat.smul_def, mul_one, Fin.cons_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change (A j i : ℂ) * v i = _ * ((A.den : ℚ)⁻¹ • v i)
    rw [← A.num_div_den, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
      Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv, mul_assoc]

/-- Lemma 4.1 in the indicated coordinates, with Laurent exponents in ℤ. -/
theorem laurent_phases (schanuel : ComplexSchanuel) {n k : ℕ}
    (b : Fin n → ℂ) (t : Fin k → ℂ) (q : Fin n → ℚ) (m : Fin n → Fin k → ℤ)
    (h : PhaseExpansion b t q m) :
    AlgebraicIndependent Alg (Fin.cons (π : ℂ) (ePhase ∘ t)) ∧
    ∀ j, (∃ l : ℕ, 0 < l ∧ ePhase (q j) ^ l = 1) ∧
      ePhase (b j) = ePhase (q j) * ∏ i, ePhase (t i) ^ (m j i) := by
  refine ⟨Proof.independent_phases schanuel t h.1 h.2.1, ?_⟩
  intro j
  refine ⟨Proof.rational_phase _, ?_⟩
  rw [h.2.2 j]
  simp only [ePhase, mul_add, Finset.mul_sum, Complex.exp_add, Complex.exp_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← Complex.exp_int_mul]
  congr 1
  ring

/-- Lemma 4.1, independence for distinct rational cosets. -/
theorem separated_phases (schanuel : ComplexSchanuel)
    (n : ℕ) (b : Fin n → ℂ) (hb : ∀ j, IsAlgebraic ℚ (b j))
    (h : ∀ i j, i ≠ j → ∀ q : ℚ, b i - b j ≠ (q : ℂ)) :
    LinearIndependent Alg (ePhase ∘ b) := by
  obtain ⟨k,t,q,m,hexp⟩ := phase_basis n b hb
  obtain ⟨hai, hmon⟩ := laurent_phases schanuel b t q m hexp
  have hphase : AlgebraicIndependent Alg (ePhase ∘ t) := by
    simpa only [Function.comp_def, Fin.cons_succ] using hai.comp Fin.succ (Fin.succ_injective k)
  have hm : Function.Injective m := by
    intro i j heq
    by_contra hij
    apply h i j hij (q i - q j)
    rw [hexp.2.2 i, hexp.2.2 j, heq, Rat.cast_sub]
    ring
  have hli := Proof.li_phased (Proof.li_laurent hphase hm) q
  convert hli using 1
  funext j
  exact (hmon j).2

/-- Proposition 4.2, converse only on nonzero sums of two nonzero signed frequencies. -/
theorem response_converse (schanuel : ComplexSchanuel) (N : ℕ) (hN : Critical N) :
    ∀ σ ∈ sums N, σ ≠ 0 → (Γ N σ = 0 ↔ SplitsAt N σ) := by
  intro σ hs hn
  refine ⟨?_,(split_and_determinant N hN σ hs hn).1⟩
  intro hz
  by_contra hns
  obtain ⟨r,hr⟩ := Proof.roots_exist N σ
  obtain ⟨-,hd,-,he,-⟩ := (split_and_determinant N hN σ hs hn).2 hns r hr
  have hsep : Proof.Separated := separated_phases schanuel
  have hb := Proof.numerator_nonzero hsep hN hs hn hr hns (k:=1) (by decide)
  rw [he] at hz
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hb)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Proof.rho_pos hN).ne') hd) hz

/-- Proposition 4.2, conditional nonvanishing for all signed doubles, and the
alternative phase convention for nonzero modes at the end of §4.1. -/
theorem all_doubles (schanuel : ComplexSchanuel) (N : ℕ) (hN : Critical N) :
    DoubleTest N ∧ ∀ a ∈ signed N,
      let σ := 2 * freq N a
      Γ N σ ≠ 0 ∧ β N a ≠ 0 ∧
      ∀ r, RootList N σ r → (phase N σ)⁻¹ * detB r (rootPhase N σ r 3) ≠ 0 := by
  have hd (p : ℝ) (hp : p ∈ Ω N) (hn : p ≠ 0) (hs : 2*p ∈ sums N) : Γ N (2*p) ≠ 0 :=
    mt (response_converse schanuel N hN _ hs (mul_ne_zero two_ne_zero hn)).mp
      (harmonic_exclusion N hN p hp hn).1
  constructor
  · apply (test_equivalence N hN).2.mpr
    intro p hp hpos
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    have hs : a ∈ positive N := Finset.mem_filter.mpr ⟨ha,(Proof.freq_pos_iff ha).mp hpos⟩
    exact hd _ (Finset.mem_image_of_mem _ ha) hpos.ne' (Proof.double_mem (Proof.pos_signed hs))
  · intro a ha
    have hp : freq N a ∈ Ω N := Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).1
    have hn := Proof.freq_ne ha
    have hs := Proof.double_mem ha
    have hg := hd _ hp hn hs
    refine ⟨hg,div_ne_zero (mul_ne_zero hg (pow_ne_zero _
      (Complex.ofReal_ne_zero.mpr (Proof.d_ne ha)))) (by norm_num),?_⟩
    intro r hr
    exact mul_ne_zero (inv_ne_zero (Proof.phase_ne _ _))
      (Proof.numerator_nonzero (separated_phases schanuel) hN hs (mul_ne_zero two_ne_zero hn)
        hr (harmonic_exclusion N hN _ hp hn).1 (by decide))

end Kdv
