module

public import KdvSolution.Proof.CubicFlow

/-!
# Reciprocal energy inequalities without a restriction on initial size
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm

variable {N : ℕ} (q : NormalForm N)

variable {t s T lo hi : ℝ} {z a : Z N}

omit q in
theorem slope_bounds {f : ℝ → ℝ} (hs : 0 ≤ s)
    (hd : ∀ t ≥ 0, ∃ v ∈ Icc lo hi, HasDerivWithinAt f v (Ici 0) t) :
    f 0 + lo * s ≤ f s ∧ f s ≤ f 0 + hi * s := by
  choose! g hg h using hd
  have ht (r t : ℝ) (h₀ : t ∈ Ici (0:ℝ)) :
      HasDerivWithinAt (fun v => f v - r*v) (g t-r) (Ici 0) t := by
    simpa only [mul_one] using (h t h₀).fun_sub ((hasDerivAt_id' t).const_mul r).hasDerivWithinAt
  have hl := deriv_increasing (convex_Ici _) (ht lo) (fun t h => sub_nonneg.mpr (hg t h).1)
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  have hu := deriv_decreasing (convex_Ici _) (ht hi) (fun t h => sub_nonpos.mpr (hg t h).2)
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  dsimp only at hl hu
  constructor <;> linarith

theorem Φ_inv_energy (ha : a ≠ 0) (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t => (‖q.Φ t a‖^2)⁻¹)
      (D q.m (q.Φ s a) / ‖q.Φ s a‖^4) (Ici 0) s := by
  have hp := norm_pos_iff.mpr (q.Φ_ne ha hs)
  refine ((q.Φ_path a s hs).norm_sq.fun_inv (pow_ne_zero _ hp.ne')).congr_deriv ?_
  rw [q.radial,neg_neg,← pow_mul]

theorem Φ_bounds (he : Extrema q.m lo hi) (ha : a ≠ 0) (hs : 0 ≤ s) :
    1 / ((‖a‖ ^ 2)⁻¹ + hi * s) ≤ ‖q.Φ s a‖ ^ 2 ∧
    ‖q.Φ s a‖ ^ 2 ≤ 1 / ((‖a‖ ^ 2)⁻¹ + lo * s) := by
  have hb (t : ℝ) (ht : 0 ≤ t) :
      D q.m (q.Φ t a) / ‖q.Φ t a‖^4 ∈ Icc lo hi := by
    have hp := pow_pos (norm_pos_iff.mpr (q.Φ_ne ha ht)) 4
    exact ⟨(le_div_iff₀ hp).mpr (d_bounds q he _).1,(div_le_iff₀ hp).mpr (d_bounds q he _).2⟩
  obtain ⟨hl,hu⟩ := slope_bounds hs (fun t ht => ⟨_,hb _ ht,q.Φ_inv_energy ha ht⟩)
  rw [q.Φ_zero] at hl hu
  have h₁ := he.1
  have h₂ := h₁.trans_le he.2.1
  have hp := norm_pos_iff.mpr ha
  have hq := norm_pos_iff.mpr (q.Φ_ne ha hs)
  constructor
  · simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (by positivity) hu
  · simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (by positivity) hl

theorem Φ_upper (he : Extrema q.m lo hi) (hs : 0 < s) (a : Z N) :
    ‖q.Φ s a‖ ≤ (Real.sqrt (lo*s))⁻¹ := by
  have hl := he.1
  by_cases ha : a = 0
  · rw [ha,q.Φ_origin hs.le,norm_zero]
    positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [inv_pow,Real.sq_sqrt (by positivity),← one_div]
  exact (q.Φ_bounds he ha hs.le).2.trans (one_div_le_one_div_of_le
    (by positivity) (le_add_of_nonneg_left (by positivity)))

end Kdv.Proof.NormalForm
