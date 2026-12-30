module

public import KdvSolution.Proof.PhaseClass
public import KdvSolution.Proof.Determinants

/-!
# Separating the positive and negative root phases
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {σ : ℝ} {r : Fin 3 → ℂ}

theorem algebraic_roots (h : Critical N) (hs : σ ∈ sums N)
    (hr : RootList N σ r) (i) : IsAlgebraic ℚ (r i) := by
  obtain ⟨z,hz⟩ := scale_sum h hs
  have he : (ρ N:ℂ)^3 * σ = z := by exact_mod_cast hz
  have ht := roots_eq hr i
  rw [he] at ht
  refine isAlgebraic_iff_isIntegral.mpr ⟨_,(poly_degree (3*(N:ℚ)) (z:ℚ)).1,?_⟩
  change Polynomial.aeval (r i) (poly (3*(N:ℚ)) (z:ℚ)) = 0
  simp only [poly,map_add,map_sub,map_pow,map_mul,Polynomial.aeval_X,Polynomial.aeval_C]
  simpa using ht

theorem cl_injective (h : Critical N) (hs : σ ∈ sums N) (hn : σ ≠ 0)
    (hr : RootList N σ r) (hns : ¬SplitsAt N σ) :
    Function.Injective (cl ∘ r) := by
  intro i j he
  obtain ⟨q,hq⟩ := cl_eq.mp he
  exact by_contra fun hij => gap_irrational h hs hn hr hns i j hij q hq

theorem integer_of_rational_root (h : Critical N) (hs : σ ∈ sums N)
    (hr : RootList N σ r) {i : Fin 3} (hi : cl (r i) = 0) :
    ∃ z : ℤ, r i = z := by
  obtain ⟨q,hq⟩ := cl_zero.mp hi
  obtain ⟨b,hb⟩ := scale_sum h hs
  have he : (ρ N:ℂ)^3 * σ = b := by exact_mod_cast hb
  have ht := roots_eq hr i
  rw [he,hq] at ht
  have hq' : q^3 - 3*(N:ℚ)*q + b = 0 := by exact_mod_cast ht
  obtain ⟨z,hz⟩ := integer_root hq'
  exact ⟨z,by rw [hq,← hz]; norm_cast⟩

theorem root_phase_cube (h : Critical N) (hs : σ ∈ sums N)
    (hr : RootList N σ r) {i : Fin 3} (hi : cl (r i) = 0) (k : ℕ) :
    rootPhase N σ r k i ^ 3 = 1 := by
  obtain ⟨z,hz⟩ := integer_of_rational_root h hs hr hi
  rw [rootPhase,div_pow,phase_cube h hs,div_one,pow_right_comm,hz,
    ← Complex.exp_nat_mul]
  have hh : (↑(3:ℕ) : ℂ) * (2*π*Complex.I*z/3) = z*(2*π*Complex.I) := by push_cast; ring
  rw [hh,Complex.exp_int_mul_two_pi_mul_I,one_pow]

theorem root_phase_add_inv (h : Critical N) (hs : σ ∈ sums N)
    (hr : RootList N σ r) {i : Fin 3} (hi : cl (r i) = 0) (k : ℕ) :
    rootPhase N σ r k i + (rootPhase N σ r k i)⁻¹ ≠ 0 := by
  set x := rootPhase N σ r k i
  have hx : x^3 = 1 := root_phase_cube h hs hr hi k
  have hx0 : x ≠ 0 := by intro hz; simp [hz] at hx
  intro he
  have hz : x^2+1 = 0 := by
    rw [sq,← mul_inv_cancel₀ hx0,← mul_add,he,mul_zero]
  have he' : x = -1 := by linear_combination x*hz-hx
  rw [he'] at hx
  norm_num at hx

theorem opposite_classes (hr : RootList N σ r) (hi : ∀ i, cl (r i) ≠ 0)
    (j : Fin 3) : -cl (r j) ≠ cl (r 0) := by
  have ht : cl (r 0) + cl (r 1) + cl (r 2) = 0 := by
    rw [← map_add,← map_add,(roots_vieta hr).1,map_zero]
  intro he
  fin_cases j
  · apply hi 0
    change -cl (r 0) = cl (r 0) at he
    have h2 : (2:ℚ) • cl (r 0) = 0 := by
      rw [two_smul]
      exact neg_eq_iff_add_eq_zero.mp he
    simpa only [inv_smul_smul₀ (show (2:ℚ) ≠ 0 by norm_num), smul_zero] using
      congrArg (fun z => (2:ℚ)⁻¹ • z) h2
  · apply hi 2
    change -cl (r 1) = _ at he
    rw [← he, neg_add_cancel,zero_add] at ht
    exact ht
  · apply hi 1
    change -cl (r 2) = _ at he
    rw [← he, add_comm (-cl (r 2)),add_assoc,neg_add_cancel,add_zero] at ht
    exact ht

theorem root_project (sep : Separated) (h : Critical N) (hs : σ ∈ sums N)
    (hr : RootList N σ r) {k : ℕ} (hk : 0 < k) (a : ℂ) :
    let x := rootPhase N σ r k
    ∃ L : ℂ →ₗ[Alg] ℂ, ∀ i,
      (L (x i) = if cl (r i) = cl a then x i else 0) ∧
      (L (x i)⁻¹ = if -cl (r i) = cl a then (x i)⁻¹ else 0) := by
  let s : ℚ := k / 3
  have hs0 : s ≠ 0 := by unfold s; positivity
  let b (p : Bool × Fin 3) := s • (if p.1 then -r p.2 else r p.2)
  have hb (p) : IsAlgebraic ℚ (b p) := by
    unfold b
    apply IsAlgebraic.smul
    split
    · exact (algebraic_roots h hs hr _).neg
    · exact algebraic_roots h hs hr _
  obtain ⟨L,hL⟩ := phase_projection sep b hb (s • a)
  have hα : IsAlgebraic ℚ (phase N σ) :=
    IsAlgebraic.of_pow (n := 3) (by decide) (by rw [phase_cube h hs]; exact isAlgebraic_one)
  refine ⟨L,fun i => ?_⟩
  have he : rootPhase N σ r k i = (phase N σ)⁻¹ * ePhase (b (false,i)) := by
    rw [rootPhase,← Complex.exp_nat_mul,div_eq_inv_mul,ePhase]
    congr 2
    simp only [b,Bool.false_eq_true,↓reduceIte,Rat.smul_def,s]
    push_cast
    ring
  have he' : (rootPhase N σ r k i)⁻¹ = phase N σ * ePhase (b (true,i)) := by
    rw [he,mul_inv_rev,inv_inv,mul_comm,ePhase,ePhase,← Complex.exp_neg]
    congr 2
    simp [b]
  have hm : cl (b (false,i)) = cl (s • a) ↔ cl (r i) = cl a := by
    simp only [b,Bool.false_eq_true,↓reduceIte,map_smul]
    constructor
    · intro heq
      simpa only [inv_smul_smul₀ hs0] using congrArg (fun z => s⁻¹ • z) heq
    · exact fun heq => congrArg (fun z => s • z) heq
  have hp : cl (b (true,i)) = cl (s • a) ↔ -cl (r i) = cl a := by
    simp only [b,↓reduceIte,map_smul,map_neg]
    constructor
    · intro heq
      simpa only [inv_smul_smul₀ hs0] using congrArg (fun z => s⁻¹ • z) heq
    · exact fun heq => congrArg (fun z => s • z) heq
  constructor
  · rw [he,map_alg_mul L hα.inv,hL,hm]
    split <;> simp
  · rw [he',map_alg_mul L hα,hL,hp]
    split <;> simp

end Kdv.Proof
