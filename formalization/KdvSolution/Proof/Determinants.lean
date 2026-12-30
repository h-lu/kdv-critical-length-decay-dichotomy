module

public import KdvSolution.Proof.Separation

/-!
# The two boundary determinants and their conjugation laws
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {σ : ℝ} {r x : Fin 3 → ℂ}

theorem phase_vector_ne (N : ℕ) (σ : ℝ) (r : Fin 3 → ℂ) (i : Fin 3) :
    rootPhase N σ r 1 i ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)) (phase_ne _ _)

theorem phase_product (h : Critical N) (hs : σ ∈ sums N) (hr : RootList N σ r) :
    ∏ i, rootPhase N σ r 1 i = 1 := by
  simp only [rootPhase,pow_one,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,phase_cube h hs,div_one,← Complex.exp_sum,Fin.sum_univ_three]
  have he := (roots_vieta hr).1
  convert Complex.exp_zero using 2
  linear_combination (2*(π:ℂ)*Complex.I/3)*he

theorem detD_three (r x : Fin 3 → ℂ) : detD r x =
    (r 2-r 1)*x 0 + (r 0-r 2)*x 1 + (r 1-r 0)*x 2 := by
  rw [detD,Fin.sum_univ_three]
  rfl

theorem detB_three (r x : Fin 3 → ℂ) : detB r x =
    r 0*(r 2-r 1)*(x 0+(x 0)⁻¹) + r 1*(r 0-r 2)*(x 1+(x 1)⁻¹) +
    r 2*(r 1-r 0)*(x 2+(x 2)⁻¹) := by
  rw [detB,Fin.sum_univ_three]
  rfl

theorem D_not_both (hr : Function.Injective r) (hx : Function.Injective x)
    (hne : ∀ i, x i ≠ 0) (hp : detD r x = 0)
    (hm : detD r (fun i => (x i)⁻¹) = 0) : False := by
  have h0 := hne 0
  have h1 := hne 1
  have h2 := hne 2
  have he : (r 2-r 1)*(x 0-x 1)*(x 0-x 2) = x 0*detD r x +
      x 0*x 1*x 2 * detD r (fun i => (x i)⁻¹) := by
    rw [detD_three,detD_three]
    field_simp
    ring
  rw [hp,hm,mul_zero,mul_zero,add_zero] at he
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hr.ne (by decide : (2:Fin 3) ≠ 1)))
    (sub_ne_zero.mpr (hx.ne (by decide : (0:Fin 3) ≠ 1))))
      (sub_ne_zero.mpr (hx.ne (by decide : (0:Fin 3) ≠ 2))) he

theorem conj_permutation (hr : RootList N σ r) (hi : Function.Injective r) :
    ∃ g : Fin 3 → Fin 3, Function.Injective g ∧ ∀ i, conj (r i) = r (g i) := by
  have hmem (i) : ∃ j, conj (r i) = r j := by
    have h := congrArg (conj : ℂ → ℂ) (roots_eq hr i)
    simp only [map_sub,map_add,map_pow,map_mul,map_ofNat,map_natCast,Complex.conj_ofReal,map_zero] at h
    rw [factor_eval (A := 3*(N:ℂ)) (B := (ρ N : ℂ)^3 * σ) (r := r) hr] at h
    rcases mul_eq_zero.mp h with h|h
    · rcases mul_eq_zero.mp h with h|h
      · exact ⟨0,sub_eq_zero.mp h⟩
      · exact ⟨1,sub_eq_zero.mp h⟩
    · exact ⟨2,sub_eq_zero.mp h⟩
  choose g hg using hmem
  exact ⟨g,fun i j h => hi ((starRingEnd ℂ).injective (by rw [hg,hg,h])),hg⟩

theorem conj_phase (N : ℕ) (σ : ℝ) : conj (phase N σ) = (phase N σ)⁻¹ := by
  rw [phase, ← Complex.exp_conj, ← Complex.exp_neg,map_mul,Complex.conj_ofReal,Complex.conj_I,
    mul_neg]

theorem conj_endpoint (N : ℕ) (σ : ℝ) (r : Fin 3 → ℂ) (g : Fin 3 → Fin 3)
    (hg : ∀ i, conj (r i) = r (g i)) (i : Fin 3) :
    conj (rootPhase N σ r 1 i) = (rootPhase N σ r 1 (g i))⁻¹ := by
  simp only [rootPhase,pow_one,map_div₀,conj_phase,← Complex.exp_conj,map_mul,map_ofNat,
    Complex.conj_ofReal,Complex.conj_I,hg]
  rw [show 2 * (π:ℂ) * -Complex.I * r (g i) / 3 = -(2 * π * Complex.I * r (g i) / 3)
    by ring, Complex.exp_neg, inv_div_inv,inv_div]

theorem sign_permutation (g : Fin 3 → Fin 3) (hg : Function.Injective g) (r x : Fin 3 → ℂ) :
    (detD (r ∘ g) (x ∘ g) = detD r x ∧ detB (r ∘ g) (x ∘ g) = detB r x) ∨
    (detD (r ∘ g) (x ∘ g) = -detD r x ∧ detB (r ∘ g) (x ∘ g) = -detB r x) := by
  have perms : ∀ f : Fin 3 → Fin 3, f 0 ≠ f 1 → f 0 ≠ f 2 → f 1 ≠ f 2 →
      (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2) ∨ (f 0 = 1 ∧ f 1 = 2 ∧ f 2 = 0) ∨
      (f 0 = 2 ∧ f 1 = 0 ∧ f 2 = 1) ∨ (f 0 = 0 ∧ f 1 = 2 ∧ f 2 = 1) ∨
      (f 0 = 1 ∧ f 1 = 0 ∧ f 2 = 2) ∨ (f 0 = 2 ∧ f 1 = 1 ∧ f 2 = 0) := by decide
  have h := perms g (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  case inl => left; simp [detD_three,detB_three,a,b,c]
  all_goals
    first
    | (left; constructor <;> simp only [detD_three,detB_three,Function.comp_apply,a,b,c] <;> ring1)
    | (right; constructor <;> simp only [detD_three,detB_three,Function.comp_apply,a,b,c] <;> ring1)

theorem conjugate_det (hr : RootList N σ r) (hi : Function.Injective r)
    (hx : x = rootPhase N σ r 1) :
    (conj (detD r (fun i => (x i)⁻¹)) = detD r x ∧ conj (detB r x) = detB r x) ∨
    (conj (detD r (fun i => (x i)⁻¹)) = -detD r x ∧ conj (detB r x) = -detB r x) := by
  obtain ⟨g,hg,he⟩ := conj_permutation hr hi
  have hce (i : Fin 3) : conj (x i) = (x (g i))⁻¹ := hx ▸ conj_endpoint N σ r g he i
  have hd : conj (detD r (fun i => (x i)⁻¹)) = detD (r ∘ g) (x ∘ g) := by
    simp only [detD_three,Function.comp_apply,map_add,map_mul,map_sub,map_inv₀,hce,he,inv_inv]
  have hb : conj (detB r x) = detB (r ∘ g) (x ∘ g) := by
    simp only [detB_three,Function.comp_apply,map_add,map_mul,map_sub,map_inv₀,hce,he,inv_inv]
    ring
  rw [hd,hb]
  exact sign_permutation g hg r x

theorem dets_ne (h : Critical N) (hs : σ ∈ sums N) (hn : σ ≠ 0)
    (hr : RootList N σ r) (hns : ¬SplitsAt N σ) (hx : x = rootPhase N σ r 1) :
    detD r (fun i => (x i)⁻¹) ≠ 0 ∧ detD r x ≠ 0 := by
  have hi := roots_injective h hs hn hr hns
  have hf := D_not_both hi (x := x) (by rw [hx]; exact root_phase_injective h hs hn hr hns)
    (by rw [hx]; exact phase_vector_ne _ _ _)
  rcases conjugate_det hr hi hx with ⟨he,-⟩|⟨he,-⟩
  all_goals
    constructor
    · intro hz
      exact hf (by simpa [hz,eq_comm] using he) hz
    · intro hz
      exact hf hz (by simpa [hz] using he)

theorem norm_det (hr : RootList N σ r) (hi : Function.Injective r) (hx : x = rootPhase N σ r 1)
    {g : ℂ} (hg : g = -Complex.I * detB r x / (ρ N * detD r (fun i => (x i)⁻¹)))
    (hρ : ρ N ≠ 0) :
    ((ρ N ^ 2 * ‖g‖ ^ 2 : ℝ) : ℂ) =
      (detB r x)^2 / (detD r x * detD r (fun i => (x i)⁻¹)) := by
  rw [Complex.ofReal_mul,Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,hg]
  rw [map_div₀,map_mul,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg]
  have hρ' := Complex.ofReal_ne_zero.mpr hρ
  rcases conjugate_det hr hi hx with ⟨hd,hb⟩|⟨hd,hb⟩
  all_goals
    rw [hd,hb]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_neg]
    conv_lhs => ring_nf
    simp only [Complex.I_sq]
    field_simp

end Kdv.Proof
