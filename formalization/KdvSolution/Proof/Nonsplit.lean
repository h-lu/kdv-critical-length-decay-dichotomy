module

public import KdvSolution.Proof.Modes
public import KdvSolution.Proof.Cramer

/-!
# Nonresonant boundary inversion when the rational cubic does not split
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {σ : ℝ} {r : Fin 3 → ℂ}

theorem nonsplit_homogeneous (h : Critical N) (hs : σ ∈ sums N) (hn : σ ≠ 0)
    (hr : RootList N σ r) (hns : ¬SplitsAt N σ) : ZeroBC (len N) σ := by
  intro u v w hu hu₀ huL hvL
  let x := rootPhase N σ r 1
  have hl := len_pos h
  have hr' (i) := exponent_root h (roots_eq hr i)
  have he (i) : w (len N) = phase N σ * x i * (w 0 + r i*(Complex.I/ρ N*v 0)) := by
    rw [hu.endpoint hl (hr' i) hu₀ huL hvL,mode_endpoint h σ r i]
    unfold x exponent
    ring
  have hw := homogeneous_det he (phase_vector_ne _ _ _) (dets_ne h hs hn hr hns rfl).1
  have ei (i) : w 0 + exponent N (r i)*v 0 = 0 := by
    have hi := (hu.endpoint hl (hr' i) hu₀ huL hvL).symm.trans hw
    exact (mul_eq_zero.mp hi).resolve_left (Complex.exp_ne_zero _)
  have ne := ((exponent_injective h).comp (roots_injective h hs hn hr hns)).ne
    (show (0:Fin 3) ≠ 1 by decide)
  have hv₀ : v 0 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show exponent N (r 0) ≠ exponent N (r 1) from ne))
    linear_combination ei 0 - ei 1
  have hw₀ : w 0 = 0 := by simpa [hv₀] using ei 0
  exact hu.zero_initial hl (hr' 0) (hr' 1) ne hu₀ hv₀ hw₀

theorem nonsplit_solution (h : Critical N) (hs : σ ∈ sums N) (hn : σ ≠ 0)
    (hr : RootList N σ r) (hns : ¬SplitsAt N σ) :
    let x := rootPhase N σ r 1
    let den := detD r (fun i => (x i)⁻¹)
    UniqueBoundary N σ (phase N σ) (Γ N σ) ∧
      Γ N σ = -Complex.I * detB r x / (ρ N * den) := by
  have hd := (dets_ne h hs hn hr hns rfl).1
  obtain ⟨c,hc,hx,hd',hv⟩ := coefficient_law (phase_product h hs hr) hd
  obtain ⟨u,v,w,hu,he⟩ := boundary_of_coeff h σ (phase N σ) r (rootPhase N σ r 1)
    c (roots_eq hr) (mode_endpoint h σ r) hc hx hd'
  have ho : σ ∉ Ω N := fun hz => hns (omega_split h hz)
  obtain ⟨hg,hb⟩ := gamma_of_solution h hn ho (nonsplit_homogeneous h hs hn hr hns) hu
  refine ⟨hb,?_⟩
  rw [hg,he,hv]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem nonsplit_response (h : Critical N) (hs : σ ∈ sums N) (hn : σ ≠ 0)
    (hns : ¬SplitsAt N σ) :
    UniqueBoundary N σ (phase N σ) (Γ N σ) := by
  obtain ⟨r,hr⟩ := roots_exist N σ
  exact (nonsplit_solution h hs hn hr hns).1

end Kdv.Proof
