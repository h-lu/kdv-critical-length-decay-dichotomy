module

public import KdvSolution.Proof.Terminal

/-!
# A uniform fourth-order local error for the unscaled rotated samples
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

theorem euler_unscaled :
    ∃ C > 0, ∀ u : State N, ‖u‖ ≤ g.ε → ∀ n : ℕ,
      n^2 * ‖g.rot u (n+1) - g.rot u n - T • q.m.K₃ (g.rot u n)‖ ≤ C := by
  have ht := g.hT
  obtain ⟨B,hB,hb⟩ := q.Φ_expansion ht
  have hs := g.stepK_pos (by norm_num : (0:ℝ) < 256)
  refine ⟨g.stepK 256+B*(16*g.energyK 256)^2,by positivity,fun u hu n => ?_⟩
  have p := g.weight_all hu
  have ha := pow_le_pow_left₀ (by positivity) (p.center n) 2
  rw [mul_pow,← pow_mul] at ha
  have hx : ‖g.rot u n‖ ≤ 1 := by
    rw [g.rot_norm]
    exact g.center_one (g.in_ball hu (by positivity))
  have hr := (hb (g.rot u n)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (norm_nonneg _) hx (by decide : 4 ≤ 5)) hB.le)
  have hd : (n:ℝ)^2 ≤ (n+8:ℝ)^2 := by gcongr; linarith
  have h₁ := norm_sub_le_norm_sub_add_norm_sub
    (g.rot u (n+1)-g.rot u n) (q.Φ T (g.rot u n)-g.rot u n) (T • q.m.K₃ (g.rot u n))
  rw [sub_sub_sub_cancel_right] at h₁
  apply (mul_le_mul hd h₁ (norm_nonneg _) (by positivity)).trans
  rw [mul_add]
  exact add_le_add (p.iterate n)
    ((mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans (by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left ha hB.le))

def ratio (x : ℝ) := Real.sqrt (x+1)/Real.sqrt x

theorem ratio_id {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ ratio x ∧ ratio x ≤ 2 ∧
    |ratio x - 1| ≤ x⁻¹ ∧ |ratio x - 1 - x⁻¹*(1/2)| ≤ x⁻¹^2 := by
  have hp : 0 < x := by linarith
  have h₁ : 1 ≤ ratio x := by
    rw [ratio,le_div_iff₀ (by positivity),one_mul]
    exact Real.sqrt_le_sqrt (by linarith)
  have h₂ : ratio x ^ 2 = 1+x⁻¹ := by
    rw [ratio,div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hp.le]
    field_simp
  have h₃ : ratio x - 1 ≤ x⁻¹ := by nlinarith [sq_nonneg (ratio x-1)]
  refine ⟨h₁,(div_le_iff₀ (by positivity)).mpr (RecordMean.sqrt_next x hx),
    (abs_of_nonneg (by linarith : 0 ≤ ratio x-1)).le.trans h₃,?_⟩
  have h₄ := pow_le_pow_left₀ (sub_nonneg.mpr h₁) h₃ 2
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (ratio x-1),sq_nonneg x⁻¹]

theorem v_scale (u : State N) (hn : 1 ≤ n) :
    ratio n • (g.vn u n + (n:ℝ)⁻¹ • q.m.K₃ (g.vn u n)) =
      Real.sqrt ((n+1:ℕ)*T) • (g.rot u n + T • q.m.K₃ (g.rot u n)) := by
  have ht := g.hT
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : (n:ℝ)⁻¹ * Real.sqrt (n*T)^3 = Real.sqrt (n*T)*T := by
    rw [pow_succ,Real.sq_sqrt (by positivity)]
    field_simp
  have hr : ratio n * Real.sqrt (n*T) = Real.sqrt ((n+1:ℕ)*T) := by
    rw [ratio,Real.sqrt_mul hp.le,Nat.cast_succ,Real.sqrt_mul (by positivity)]
    field_simp
  rw [vn,q.k₃.scale,smul_smul,he,← smul_smul,← smul_add,smul_smul,hr]

end Kdv.Proof.NormalForm.Regime
