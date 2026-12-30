module

public import KdvSolution.Proof.MeanSum

/-!
# The individual coefficient error at all sufficiently large observation times
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.RecordMean.Estimates


variable {T t l h : ℝ} {j n : ℕ} {e : ℝ → ℝ} {a : ℕ → ℝ}
variable (p : Estimates T l h j e a)
include p

theorem between (ht : 0 ≤ t) (hn : j ≤ n)
    (ht₁ : (n:ℝ)*T ≤ t) (ht₂ : t < ((n:ℝ)+1)*T) :
    (e (n*T))⁻¹ ≤ (e t)⁻¹ ∧ (e t)⁻¹ ≤ (e ((n+1:ℕ)*T))⁻¹ ∧
    T*total a j n ≤ t*avg a j n ∧ t*avg a j n ≤ T*total a j n + T*h := by
  have hp := p.time
  have hm : t ≤ ((n+1:ℕ):ℝ)*T := by rw [Nat.cast_succ]; exact ht₂.le
  have hn' := zero_lt_one.trans_le (p.index hn)
  have he : T*total a j n = (n:ℝ)*T*avg a j n := by
    unfold avg
    field_simp
  obtain ⟨-,hu,hl⟩ := p.avg_bounds hn
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [one_div] using one_div_le_one_div_of_le (p.pos t ht)
      (p.anti _ (by positivity) _ ht₁)
  · simpa only [one_div] using one_div_le_one_div_of_le (p.pos _ (ht.trans hm))
      (p.anti t ht _ hm)
  · rw [he]; exact mul_le_mul_of_nonneg_right ht₁ hl
  · rw [he]; linarith [mul_le_mul_of_nonneg_right ht₂.le hl,mul_le_mul_of_nonneg_left hu hp.le]

theorem continuous :
    ∃ C > 0, ∀ᶠ t in atTop, 0 < t*e t ∧
      |(t*e t)⁻¹ - avg a j ⌊t/T⌋₊| ≤ C/Real.sqrt t := by
  obtain ⟨C,hc,hs⟩ := p.discrete
  have hp := p.time
  have hh := p.lo.trans_le p.hi
  let B := 2*C + T*h
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B/Real.sqrt T,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,(floor_top hp).eventually (eventually_ge_atTop j)]
    with t ht hn
  let n := ⌊t/T⌋₊
  change j ≤ n at hn
  obtain ⟨ha,ha'⟩ := NormalForm.Regime.time_cell hp ht.le
  change (n:ℝ)*T ≤ t at ha
  have h₁ := p.index hn
  have h₂ : 1 ≤ Real.sqrt n := (Real.le_sqrt zero_le_one (by positivity)).mpr (by simpa using h₁)
  obtain ⟨h₃,h₄,h₅,h₆⟩ := p.between ht.le hn ha ha'
  have h₇ := hs n hn
  have h₈ := hs (n+1) (by omega)
  rw [show total a j (n+1) = total a j n + a n from Finset.sum_Ico_succ_top hn a] at h₈
  conv_rhs at h₈ => rw [Nat.cast_succ]
  have hn' : |(e t)⁻¹ - t*avg a j n| ≤ B*Real.sqrt n := by
    rw [abs_le] at h₇ h₈ ⊢
    have hm := mul_le_mul_of_nonneg_left (p.bounds n hn).2 hp.le
    have hm' := mul_le_mul_of_nonneg_left (sqrt_next n h₁) hc.le
    have hm'' := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ T*h by positivity)
    unfold B
    constructor <;> linarith [h₇.1,h₈.2,show 0 ≤ C*Real.sqrt n by positivity]
  refine ⟨mul_pos ht (p.pos _ ht.le),?_⟩
  apply le_of_mul_le_mul_left _ ht
  rw [← abs_of_pos ht,← abs_mul,abs_of_pos ht,mul_sub,mul_inv,mul_inv_cancel_left₀ ht.ne']
  apply hn'.trans
  have he : Real.sqrt n ≤ Real.sqrt t / Real.sqrt T := by
    rw [le_div_iff₀ (by positivity),← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt ha
  apply (mul_le_mul_of_nonneg_left he hb.le).trans_eq
  field_simp
  rw [Real.sq_sqrt ht.le]

end Kdv.Proof.RecordMean.Estimates
