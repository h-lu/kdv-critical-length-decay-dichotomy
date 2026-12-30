module

public import KdvSolution.Proof.ScaledBases
public import KdvSolution.Response

/-!
# Determinants of a doubled frequency after scaling the base
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Bases

variable {e m n N B q : ℕ} {a : Pair} {r : Fin 3 → ℂ} {σ : ℝ}

def dilated (r : Fin 3 → ℂ) (q : ℕ) := fun i => (q:ℂ)*r i

lemma roots_dilate (hr : RootList B σ r) (q : ℕ) :
    RootList (multiple B q) σ (dilated r q) := by
  obtain ⟨h₁,h₂,h₃⟩ := roots_vieta hr
  unfold RootList
  rw [Fin.prod_univ_three]
  apply factor_of_vieta
  · unfold dilated
    linear_combination (q:ℂ)*h₁
  · unfold dilated multiple
    push_cast
    linear_combination (q:ℂ)^2*h₂
  · rw [rho_dilate]
    unfold dilated
    push_cast
    linear_combination (q:ℂ)^3*h₃

def endpoint (r : Fin 3 → ℂ) (α : ℂ) (q : ℕ) (i : Fin 3) := χ (r i/3) q / α

lemma endpoint_dilate (h : Critical B) (hs : σ ∈ sums B) (hq : inert q) (r : Fin 3 → ℂ) :
    rootPhase (multiple B q) σ (dilated r q) 1 = endpoint r (phase B σ^2) q := by
  funext i
  rw [rootPhase,pow_one,phase_dilate h hs hq,endpoint,χ,ePhase]
  unfold dilated
  congr 2
  ring

lemma detB_dilate (r x : Fin 3 → ℂ) (q : ℕ) :
    detB (dilated r q) x = (q:ℂ)^2*detB r x := by
  rw [detB,detB,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold diffRoot dilated
  ring

lemma detD_dilate (r x : Fin 3 → ℂ) (q : ℕ) :
    detD (dilated r q) x = (q:ℂ)*detD r x := by
  rw [detD,detD,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold diffRoot dilated
  ring

lemma nonsplit_double (ha : a ∈ positive B) : ¬SplitsAt B (2*freq B a) := by
  have hp := (Finset.mem_filter.mp ha).1
  exact (harmonic_exclusion B ⟨_,hp⟩ _ (Finset.mem_image_of_mem _ hp) (freq_ne (pos_signed ha))).1

lemma double_ne (ha : a ∈ positive B) : 2*freq B a ≠ 0 :=
  mul_ne_zero two_ne_zero (freq_ne (pos_signed ha))

lemma gamma_dilate (ha : a ∈ positive B) (hr : RootList B (2*freq B a) r) (hq : inert q) :
    let x := endpoint r (phase B (2*freq B a)^2) q
    Γ (multiple B q) (2*freq B a) =
      -Complex.I * detB r x / (ρ B * detD r (fun i => (x i)⁻¹)) := by
  have h : Critical B := ⟨_,(Finset.mem_filter.mp ha).1⟩
  have hs := double_mem (pos_signed ha)
  have hns := nonsplit_double (pos_dilate ha hq)
  rw [freq_dilate B hq.1.pos] at hns
  have he := (nonsplit_solution (critical_dilate h hq) (sum_dilate ha hq)
    (double_ne ha) (roots_dilate hr q) hns).2
  dsimp only at he ⊢
  rw [endpoint_dilate h hs hq,detB_dilate,detD_dilate,rho_dilate,Complex.ofReal_mul,
    Complex.ofReal_natCast] at he
  rw [he]
  have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.1.ne_zero
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

end Kdv.Proof.Bases
