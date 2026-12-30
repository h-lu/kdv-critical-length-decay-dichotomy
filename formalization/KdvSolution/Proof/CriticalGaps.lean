module

public import KdvSolution.Proof.PhaseGaps
public import KdvSolution.Proof.Waves

/-!
# Recovering the critical index and signed frequency from the two gaps
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {L p : ℝ} {N M : ℕ}

theorem len_sq (N : ℕ) : 3 * len N ^ 2 = (2 * π)^2 * N := by
  rw [len,mul_pow,Real.sq_sqrt (by positivity)]
  ring

theorem len_inj (he : len N = len M) : N = M := by
  have hh := len_sq N
  rw [he,len_sq] at hh
  exact Nat.cast_injective (mul_left_cancel₀ (by positivity : (2*π)^2 ≠ 0) hh.symm)

theorem gap_length {k l : ℕ} (hL : 0 < L) (ha : (k,l) ∈ pairs N)
    {x y z : ℂ} (q : Vieta3 p x y z)
    (hx : 3*L*x = 2*(π:ℂ)*(-2*(k:ℂ)-l))
    (hy : 3*L*y = 2*(π:ℂ)*((k:ℂ)-l))
    (hz : 3*L*z = 2*(π:ℂ)*((k:ℂ)+2*l)) : L = len N := by
  have he : (3*L*x)*(3*L*y)+(3*L*x)*(3*L*z)+(3*L*y)*(3*L*z) = -(3*(L:ℂ))^2 := by
    linear_combination (3*L)^2 * q.pair
  rw [hx,hy,hz] at he
  have hl : 3 * L ^ 2 = (2*π)^2 * N := by
    apply Complex.ofReal_injective
    rw [← (pair_iff.mp ha).2.2]
    push_cast
    linear_combination he / 3
  nlinarith [len_sq N,len_pos (N:=N) ⟨_,ha⟩]

theorem OrderedGaps.frequency (hL : 0 < L) (h : OrderedGaps L p) :
    ∃ N, Critical N ∧ L = len N ∧ p ∈ Ω N := by
  obtain ⟨x,y,z,k,l,q,hk,hl,he,hf⟩ := h
  let N := k^2+k*l+l^2
  have ha : (k,l) ∈ pairs N := pair_iff.mpr ⟨hk,hl,rfl⟩
  have hN : Critical N := ⟨_,ha⟩
  have hx : 3*L*x = 2*(π:ℂ)*(-2*(k:ℂ)-l) := by
    linear_combination (L:ℂ) * q.sum - 2*he - hf
  have hy : 3*L*y = 2*(π:ℂ)*((k:ℂ)-l) := by
    linear_combination (L:ℂ) * q.sum + he - hf
  have hz : 3*L*z = 2*(π:ℂ)*((k:ℂ)+2*l) := by
    linear_combination (L:ℂ) * q.sum + he + 2*hf
  have hlen := gap_length hL ha q hx hy hz
  refine ⟨N,hN,hlen,Finset.mem_image.mpr ⟨(k,l),ha,?_⟩⟩
  have hw : (wave N (k,l) 0:ℂ) = x := by
    apply mul_left_cancel₀ (show 3*(L:ℂ) ≠ 0 by exact_mod_cast (by positivity : 3*L ≠ 0))
    rw [hx,hlen,len_eq]
    simp only [wave,Matrix.cons_val_zero]
    push_cast
    have hp := Complex.ofReal_ne_zero.mpr (rho_pos hN).ne'
    field_simp
  apply Complex.ofReal_injective
  rw [← wave_cubic ha 0,Complex.ofReal_sub,Complex.ofReal_pow,hw,q.root]

theorem Tone.critical (hL : 0 < L) {u : H L ℂ} (hu : u ≠ 0) (h : Tone p u) :
    ∃ N, Critical N ∧ L = len N ∧ p ∈ Ω N := by
  obtain ⟨r,s,w,hs,he⟩ := h.classical hL
  exact (hs.gaps hL (hs.w_ne hL hu he)).frequency hL

end Kdv.Proof
