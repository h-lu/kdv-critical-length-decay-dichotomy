module

public import KdvSolution.Proof.ProductSection
public import KdvSolution.Proof.SpectralFrame

/-!
# Forward and backward one-step bounds with a common spectral gap
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.ProfileLift

variable {ι : Type} [Fintype ι]


def gain (μ : ℂ) (r : ℝ) := 1 + r • μ

def Split (μ : ℂ) (α r : ℝ) : Prop :=
  (μ.re < 0 → ‖gain μ r‖ + 2 * α * r ≤ 1) ∧
  (0 ≤ μ.re → 1 + 2 * α * r ≤ ‖gain μ r‖)

theorem split_small {μ : ℂ} {α : ℝ} (ha : 0 < α) (hg : 4 * α ≤ |μ.re|) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Split μ α r := by
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := continuous_id.continuousWithinAt
  have hm : Tendsto (fun r : ℝ => r * (μ.re^2 + μ.im^2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hi.mul_const (μ.re^2 + μ.im^2)
  have ht : Tendsto (fun r : ℝ => 2 * α * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using hi.const_mul (2 * α)
  filter_upwards [eventually_mem_nhdsWithin, hm.eventually_le_const (show 0 < 4 * α by positivity),
    ht.eventually_le_const zero_lt_one] with r hr h1 h2
  change 0 < r at hr
  constructor
  · intro h
    rw [abs_of_neg h] at hg
    rw [← le_sub_iff_add_le, ← sq_le_sq₀ (norm_nonneg _) (sub_nonneg.mpr h2)]
    simp only [gain, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
      Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.add_im, Complex.one_im]
    nlinarith only [mul_le_mul_of_nonneg_left h1 hr.le, mul_le_mul_of_nonneg_left hg hr.le,
      sq_nonneg (2 * α * r)]
  · intro h
    rw [abs_of_nonneg h] at hg
    apply le_trans _ (Complex.re_le_norm _)
    simp only [gain, Complex.add_re, Complex.one_re, Complex.smul_re, smul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_left (show 2 * α ≤ μ.re by linarith) hr.le]

theorem forward_bound {μ x e : ℂ} {α r : ℝ} (hs : Split μ α r) (h : μ.re < 0)
    (hx : ‖x‖ ≤ 1) (he : ‖e‖ ≤ 2 * α * r) : ‖gain μ r * x + e‖ ≤ 1 := by
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact (add_le_add (mul_le_of_le_one_right (norm_nonneg _) hx) he).trans (hs.1 h)

theorem gain_pos {μ : ℂ} {α r : ℝ} (ha : 0 < α) (hr : 0 < r) (hs : Split μ α r)
    (h : 0 ≤ μ.re) : 0 < ‖gain μ r‖ :=
  lt_of_lt_of_le (by positivity) (hs.2 h)

theorem backward_bound {μ x e : ℂ} {α r : ℝ} (ha : 0 < α) (hr : 0 < r) (hs : Split μ α r)
    (h : 0 ≤ μ.re) (hx : ‖x‖ ≤ 1) (he : ‖e‖ ≤ 2 * α * r) : ‖(x - e) / gain μ r‖ ≤ 1 := by
  rw [norm_div, div_le_iff₀ (gain_pos ha hr hs h), one_mul]
  exact (norm_sub_le _ _).trans ((add_le_add hx he).trans (hs.2 h))

end Kdv.Proof.ProfileLift
