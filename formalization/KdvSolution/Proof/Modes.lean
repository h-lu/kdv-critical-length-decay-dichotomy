module

public import KdvSolution.Proof.BoundaryODE
public import KdvSolution.Proof.CubicRoots

/-!
# Exponential modes and the boundary response selected by uniqueness
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {σ : ℝ} {r : Fin 3 → ℂ}

/-- The change from scaled roots to spatial exponents. -/
def exponent (N : ℕ) (u : ℂ) := Complex.I / (ρ N : ℂ) * u

theorem exponent_injective (h : Critical N) : Function.Injective (exponent N) :=
  fun _ _ he => mul_left_cancel₀
    (div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (rho_pos h).ne')) he

theorem exponent_root (h : Critical N) {z : ℂ}
    (he : z^3 - 3*(N:ℂ)*z + (ρ N : ℂ)^3 * σ = 0) :
    exponent N z ^ 3 + exponent N z = Complex.I * σ := by
  have hρ := Complex.ofReal_ne_zero.mpr (rho_pos h).ne'
  have hr : (ρ N : ℂ)^2 = 3*(N:ℂ) := by exact_mod_cast rho_sq N
  unfold exponent
  field_simp
  rw [Complex.I_sq,hr]
  linear_combination -he

theorem exponent_endpoint (h : Critical N) (z : ℂ) :
    Complex.exp (exponent N z * len N) = Complex.exp (2*π*Complex.I*z/3) := by
  have hρ := Complex.ofReal_ne_zero.mpr (rho_pos h).ne'
  rw [len_eq]
  unfold exponent
  push_cast
  congr 1
  field_simp

theorem mode_endpoint (h : Critical N) (σ : ℝ) (r : Fin 3 → ℂ) (i) :
    Complex.exp (exponent N (r i)*len N) = phase N σ * rootPhase N σ r 1 i := by
  rw [exponent_endpoint h,rootPhase,pow_one,mul_div_cancel₀ _ (phase_ne _ _)]

section
variable {ι : Type} [Fintype ι] (d c : ι → ℂ)

/-- Superposition of exponential modes, differentiated p times in space. -/
def series (p : ℕ) (t : ℝ) : ℂ :=
  ∑ i, c i * d i ^ p * Complex.exp (d i * t)

theorem series_deriv (p : ℕ) (x : ℝ) (s : Set ℝ) :
    HasDerivWithinAt (series d c p) (series d c (p+1) x) s x := by
  unfold series
  apply HasDerivWithinAt.fun_sum
  intro i _
  exact ((exp_deriv (d i) x s).const_mul (c i * d i ^ p)).congr_deriv
    (by rw [pow_succ]; ring)

theorem series_system (hd : ∀ i, d i ^ 3 + d i = Complex.I*σ) (L : ℝ) :
    System L σ (series d c 0) (series d c 1) (series d c 2) := by
  intro x _
  refine ⟨series_deriv _ _ 0 _ _,series_deriv _ _ 1 _ _,(series_deriv _ _ 2 _ _).congr_deriv ?_⟩
  simp only [series,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hd i]
  ring

theorem series_initial (p : ℕ) : series d c p 0 = ∑ i, c i * d i^p := by simp [series]

end

/-- The three equations for the modal amplitudes give the full boundary problem
and a derivative measured at zero. No independence assumption on the modes. -/
theorem boundary_of_coeff {ι : Type} [Fintype ι] (h : Critical N) (σ : ℝ) (α : ℂ)
    (r x c : ι → ℂ) (hr : ∀ i, (r i)^3 - 3*(N:ℂ)*r i + (ρ N : ℂ)^3*σ = 0)
    (hx : ∀ i, Complex.exp (exponent N (r i)*len N) = α*x i)
    (h0 : ∑ i, c i = -1) (h1 : ∑ i, c i*x i = -1) (h2 : ∑ i, c i*r i*x i = 0) :
    ∃ u v w, Boundary N σ α u v w ∧ v 0 = Complex.I / ρ N * ∑ i, c i*r i := by
  let d := exponent N ∘ r
  have he i : d i ^ 3 + d i = Complex.I*σ := exponent_root h (hr i)
  refine ⟨series d c 0,series d c 1,series d c 2,⟨?_,?_,?_,series_system d c he _⟩,?_⟩
  · simpa [series_initial] using h0
  · calc
      _ = α * ∑ i, c i*x i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [d]
        rw [hx]
        ring
      _ = -α := by rw [h1]; ring
  · calc
      _ = α * (Complex.I / ρ N) * ∑ i, c i*r i*x i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [d]
        rw [hx]
        unfold exponent
        ring
      _ = 0 := by rw [h2,mul_zero]
  · rw [series_initial,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [d, Function.comp_apply,exponent,pow_one]
    ring

theorem gamma_of_solution {u v w : ℝ → ℂ} (h : Critical N)
    (hn : σ ≠ 0) (ho : σ ∉ Ω N) (hz : ZeroBC (len N) σ)
    (hb : Boundary N σ (phase N σ) u v w) :
    Γ N σ = v 0 ∧ UniqueBoundary N σ (phase N σ) (Γ N σ) := by
  have hu (g) (hg : Responds N σ g) : g = v 0 := by
    rw [Responds,ite_eq_right (not_or.mpr ⟨hn,ho⟩)] at hg
    obtain ⟨u',v',w',hs,rfl⟩ := hg
    have hp : System (len N) σ u' v' w' := hs.2.2.2
    have hq : System (len N) σ u v w := hb.2.2.2
    have he := hz _ _ _ (hp.sub hq) (by simp [hs.1,hb.1]) (by simp [hs.2.1,hb.2.1])
      (by simp [hs.2.2.1,hb.2.2.1]) 0 (left_mem_Icc.mpr (len_pos h).le)
    exact sub_eq_zero.mp he.2.1
  have he : ∃! g, Responds N σ g := by
    refine ⟨v 0,?_,hu⟩
    change Responds N σ (v 0)
    rw [Responds,ite_eq_right (not_or.mpr ⟨hn,ho⟩)]
    exact ⟨u,v,w,hb,rfl⟩
  have hg : Γ N σ = v 0 := by
    rw [Γ,dite_eq_left he]
    exact hu _ he.exists.choose_spec
  rw [hg]
  exact ⟨rfl,unique_boundary hz hb⟩

end Kdv.Proof
