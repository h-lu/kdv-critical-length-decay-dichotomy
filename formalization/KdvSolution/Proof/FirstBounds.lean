module

public import KdvSolution.Proof.Delta

/-!
# The two strict error bounds at the first mixed length
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


theorem len_first : len 147 = 14 * π := by
  norm_num [len,show (147:ℝ)/3=7^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 7)]
  ring

theorem freq_first : freq 147 firstPair = 120 / 343 := by
  have hr : ρ 147 = 21 := by
    rw [ρ,show (3:ℝ)*(147:ℕ)=21^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 21)]
  norm_num [freq,hr,numerator,firstPair]

theorem first_b : b 147 firstPair = (4 - 27 * (120 / 343)^2) / 36 := by
  rw [b,freq_first]

theorem square_enclosure {y d a b : ℝ} (hy : 0 ≤ y) (hd : 0 < d) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hl : a^2*d < y^2*d) (hu : y^2*d < b^2*d) : a < y ∧ y < b := by
  have hl' := lt_of_mul_lt_mul_right hl hd.le
  have hu' := lt_of_mul_lt_mul_right hu hd.le
  constructor <;> nlinarith

local notation "q" => δ 147 firstPair
local notation "m" => mixedLimit 147 firstPair
local notation "w" => oscillatory 147 firstPair

theorem first_osc : 285.678992823587 < w ∧ w < 285.678992823589 := by
  obtain ⟨hl,hu⟩ := Ball.delta147
  have hd : 0 < q := by linarith
  have he : w^2*q = 1 := by
    rw [oscillatory,inv_pow,Real.sq_sqrt hd.le,inv_mul_cancel₀ hd.ne']
  apply square_enclosure (by unfold oscillatory; positivity) hd (by norm_num) (by norm_num)
  · rw [he]; linarith
  · rw [he]; linarith

theorem first_mix : 259.684662933445 < m ∧ m < 259.684662933447 := by
  obtain ⟨hl,hu⟩ := Ball.delta147
  have hd : 0 < q := by linarith
  have ht : 0 < 1 - 9*b 147 firstPair := by rw [first_b]; norm_num
  have he : m^2*q = 9*q + (1-9*b 147 firstPair) := by
    rw [mixedLimit,Real.sq_sqrt (by positivity),add_mul,div_mul_cancel₀ _ hd.ne']
  apply square_enclosure (y:=m) (Real.sqrt_nonneg _) hd (by norm_num) (by norm_num)
  · rw [he,first_b]; linarith
  · rw [he,first_b]; linarith

end Kdv.Proof
