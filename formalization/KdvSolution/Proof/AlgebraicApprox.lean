module

public import KdvSpec

/-!
# Reduced Dirichlet approximations with a power lower bound on the denominator
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Bases

variable {x : ℝ} {d k q : ℕ}

lemma lower_bound (hx : Irrational x) (ha : IsAlgebraic ℚ x) :
    ∃ d : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ q : ℚ, 1 ≤ (q.den:ℝ)^d * (|x - (q:ℝ)| * A) := by
  obtain ⟨f,hf,he⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr ha
  rw [← Polynomial.eval_map_algebraMap] at he
  obtain ⟨A,hA,h⟩ := Liouville.exists_pos_real_of_irrational_root hx hf he
  refine ⟨f.natDegree,A,hA,fun q => ?_⟩
  have hb : ((q.den-1:ℕ):ℝ) + 1 = q.den := by exact_mod_cast Nat.sub_add_cancel q.den_pos
  specialize h q.num (q.den-1)
  rw [hb,← Rat.cast_def] at h
  exact h

lemma denom_growth (hx : Irrational x) (ha : IsAlgebraic ℚ x) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ k : ℕ in atTop, ∃ a : ℤ, ∃ q : ℕ,
      0 < q ∧ IsCoprime a (q:ℤ) ∧ |x-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 ∧ q ≤ k ∧
      (k:ℝ) ≤ (q:ℝ)^d := by
  obtain ⟨d,A,hA,h⟩ := lower_bound hx ha
  refine ⟨2*d+1,by omega,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (A^2))] with k hk hK
  obtain ⟨r,hr,hrk⟩ := Real.exists_rat_abs_sub_le_and_den_le x hk
  have h1 : (1:ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have hk' : (0:ℝ) < k := by positivity
  have hr' : (r.den:ℝ) ≤ k := by exact_mod_cast hrk
  have hr0 : (0:ℝ) < r.den := by linarith
  have hi : IsCoprime r.num (r.den:ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using r.reduced)
  refine ⟨r.num,r.den,r.den_pos,hi,?_,hrk,?_⟩
  · rw [← Rat.cast_def]
    apply hr.trans
    rw [sq]
    gcongr
    linarith
  have h2 : |x - (r:ℝ)| ≤ 1 / (k:ℝ) := hr.trans (by
    apply one_div_le_one_div_of_le hk'
    nlinarith)
  have h3 : 1 ≤ (r.den:ℝ)^d * ((1/(k:ℝ)) * A) := by
    apply (h r).trans
    gcongr
  have h4 : (k:ℝ) ≤ (r.den:ℝ)^d * A := by
    field_simp at h3
    linarith
  apply le_of_mul_le_mul_right _ hk'
  calc
    (k:ℝ)*k ≤ ((r.den:ℝ)^d * A)^2 := by rw [sq]; gcongr
    _ ≤ (r.den:ℝ)^(2*d)*k := by rw [mul_pow,mul_comm 2 d,pow_mul]; gcongr
    _ ≤ (r.den:ℝ)^(2*d+1)*k := by gcongr <;> omega

end Kdv.Proof.Bases
