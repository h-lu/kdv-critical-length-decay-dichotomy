module

public import KdvSolution.Proof.LogIncrement

/-!
# The n to n+1 step of the logarithmic dynamics
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm.Regime


variable {N : ℕ} {T s t a b ε r C : ℝ} {u v : State N} {z : Z N} {w : Stable N}
  {q : NormalForm N}
variable (g : q.Regime T)
variable {n j m : ℕ} {X M : ℝ}

theorem sqrt_ratio_error {x : ℝ} (hx : 1 ≤ x) (z : Z N) :
    ‖ratio x • (z + x⁻¹ • q.m.K₃ z) - z - x⁻¹ • F q.m z‖ ≤
      x⁻¹^2 * (‖z‖ + ‖q.m.K₃ z‖) := by
  obtain ⟨_,_,ha,hb⟩ := ratio_id hx
  have he : ratio x • (z + x⁻¹ • q.m.K₃ z) - z - x⁻¹ • F q.m z =
      (ratio x-1-x⁻¹*(1/2)) • z + ((ratio x-1)*x⁻¹) • q.m.K₃ z := by
    unfold F Kdv.dilate
    module
  rw [he,mul_add]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (show 0 ≤ x⁻¹ from inv_nonneg.mpr (by linarith))]
  exact add_le_add (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (by rw [sq]; gcongr) (norm_nonneg _))

theorem euler_ratio :
    ∃ C > 0, ∀ u : State N, ‖u‖ ≤ g.ε → ∀ n : ℕ, 1 ≤ n →
      ‖g.vn u (n+1) - ratio n • (g.vn u n + (n:ℝ)⁻¹ • q.m.K₃ (g.vn u n))‖ ≤
        C / (n*Real.sqrt n) := by
  obtain ⟨B,hB,hb⟩ := g.euler_unscaled
  have ht := g.hT
  refine ⟨2*Real.sqrt T*B,by positivity,fun u hu n hn => ?_⟩
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h₁ : Real.sqrt ((n+1:ℕ)*T) ≤ 2*Real.sqrt T * Real.sqrt n := by
    rw [Nat.cast_succ,Real.sqrt_mul (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (RecordMean.sqrt_next _ (by exact_mod_cast hn : 1 ≤ (n:ℝ)))
      (Real.sqrt_nonneg T)]
  rw [g.v_scale u hn,vn,← smul_sub (Real.sqrt ((n+1:ℕ)*T)) (g.rot u (n+1)) (g.rot u n + T • q.m.K₃ (g.rot u n)),← sub_sub,norm_smul,Real.norm_of_nonneg (by positivity),
    le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
    (by positivity)).trans
  have h := hb u hu n
  generalize ‖g.rot u (n+1) - g.rot u n - T • q.m.K₃ (g.rot u n)‖ = r at h ⊢
  calc
    _ = 2*Real.sqrt T * ((n:ℝ)^2*r) := by
      linear_combination 2*Real.sqrt T*r*n * Real.sq_sqrt hp.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact h) (by positivity)

theorem euler :
    ∃ C > 0, ∀ u : State N, ‖u‖ ≤ g.ε → ∀ n : ℕ, 1 ≤ n →
      ‖g.vn u (n+1) - g.vn u n - (n:ℝ)⁻¹ • F q.m (g.vn u n)‖ ≤
        C / (n*Real.sqrt n) := by
  obtain ⟨C,hC,hc⟩ := g.euler_ratio
  obtain ⟨B,hB,hb⟩ := q.k₃.bound
  let M := 4*g.upperK+B*(4*g.upperK)^3
  have hp := g.upperK_pos
  have hm : 0 < M := by unfold M; positivity
  refine ⟨C+M,by positivity,fun u hu n hn => ?_⟩
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₂ : 0 < (n:ℝ) := by linarith
  have h₃ := g.vn_bounded hu n
  have h₄ : ‖g.vn u n‖ + ‖q.m.K₃ (g.vn u n)‖ ≤ M :=
    add_le_add h₃ ((hb _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) h₃ 3) hB.le))
  let y := ratio n • (g.vn u n + (n:ℝ)⁻¹ • q.m.K₃ (g.vn u n))
  apply (norm_sub_le_norm_sub_add_norm_sub _ (y-g.vn u n) _).trans
  rw [sub_sub_sub_cancel_right,add_div]
  refine add_le_add (hc u hu n hn) ((sqrt_ratio_error h₁ (g.vn u n)).trans ?_)
  apply (mul_le_mul_of_nonneg_left h₄ (sq_nonneg _)).trans
  rw [inv_pow,inv_mul_eq_div]
  apply div_le_div_of_nonneg_left hm.le (by positivity)
  rw [sq]
  gcongr
  exact Real.sqrt_le_iff.mpr ⟨h₂.le,by nlinarith⟩

end Kdv.Proof.NormalForm.Regime
