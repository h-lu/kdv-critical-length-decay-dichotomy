module

public import KdvSolution.Proof.TrackingLower

/-!
# The two transverse bounds with the exact continuous-time scale
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm.Regime.Tracking


variable {N : ℕ} {T s t a b ε r C : ℝ} {u v : State N} {z : Z N} {w : Stable N}
  {q : NormalForm N}
variable {g : q.Regime T} (d : g.Tracking) {n : ℕ}

def lowerK := 4 + d.zone.D + d.zone.D/T
theorem lowerK_pos : 0 < d.lowerK := by
  have ht := g.hT
  have hd := d.zone.dp
  unfold lowerK
  positivity

theorem lower (hu : ‖u‖ ≤ d.radius) (ht : 0 ≤ t) :
    (Real.sqrt d.lowerK)⁻¹ * scale t (gap d.γ u) ≤ ‖q.U u t‖ := by
  have hp := g.hT
  have hd := d.zone.dp
  have hr := gap_nn d.γ u
  apply scale_lower ht (norm_nonneg _) d.lowerK_pos
  rcases hr.eq_or_lt with h|h
  · have hk := d.lowerK_pos
    rw [← h]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero,mul_one]
    positivity
  let n := ⌊t/T⌋₊
  have hb : t < ((n+1:ℕ):ℝ) * T := by
    rw [Nat.cast_succ]; exact (time_cell hp ht).2
  have hs := (time_cell hp ht).1
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (flow_antitone q.length u ht hb.le) 2
  have h₂ : ((n:ℝ)+1)*d.zone.D ≤ (t/T+1)*d.zone.D :=
    mul_le_mul_of_nonneg_right (add_le_add (Nat.floor_le (by positivity : 0 ≤ t/T)) le_rfl) hd.le
  have h₃ : gap d.γ u ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hr (d.gap_le_one hu) 2
  apply (d.all_samples hu h (n+1)).trans
  apply (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans
  rw [Nat.cast_succ,mul_comm d.lowerK,mul_assoc _ d.lowerK]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold lowerK
  have ha := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (gap d.γ u))
  have he : t/T*d.zone.D = (d.zone.D/T)*t := by ring
  rw [add_mul (t/T),he] at ha
  linarith [mul_le_mul_of_nonneg_left h₃ hd.le,show 0 ≤ d.zone.D/T by positivity,
    show 0 ≤ (4+d.zone.D)*t*gap d.γ u^2 by positivity]

theorem simple_upper (hu : ‖u‖ ≤ d.radius) (n : ℕ) :
    ‖q.U u (n*T)‖ ≤ 3*gap d.γ u + d.C*η n*‖u‖ := by
  have hr := gap_nn d.γ u
  by_cases h : (n:ℝ)*gap d.γ u ≤ d.δ
  · linarith [(d.early_bounds (hu.trans d.radius_e) h).1]
  have hp := g.hT
  have hc := d.germ.constant
  have h₁ := d.stop_le u
  have hh : 0 < gap d.γ u := by
    rcases hr.eq_or_lt with hr'|h'
    · rw [← hr',mul_zero] at h
      exact (h d.dp.le).elim
    exact h'
  have hj : (d.stop u:ℝ) ≤ n := le_of_mul_le_mul_right (h₁.trans (le_of_not_ge h)) hh
  exact (flow_antitone q.length u (by positivity)
    (mul_le_mul_of_nonneg_right hj hp.le)).trans
    ((d.stop_state (hu.trans d.radius_e) hh).2.1.trans
      (le_add_of_nonneg_right (by have := eta_pos n; positivity)))

def rate (T : ℝ) := -Real.log (1/2) / T
include g in
theorem rate_pos : 0 < rate T :=
  div_pos (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))) g.hT

theorem continuous_upper (hu : ‖u‖ ≤ d.radius) (ht : 0 ≤ t) :
    ‖q.U u t‖ ≤ 3*gap d.γ u + 2*d.C*(Real.exp (-rate T*t)*‖u‖) := by
  have hp := g.hT
  have hc := d.germ.constant
  apply (flow_antitone q.length u (by positivity) (time_cell hp ht).1).trans
  apply (d.simple_upper hu _).trans
  have h : η ⌊t/T⌋₊ ≤ 2*Real.exp (-rate T*t) := by
    simpa only [η,rate,one_div,inv_inv] using
      (decay_step (t:=t) (T:=T) (by norm_num : (1/2:ℝ) ∈ Ioo 0 1))
  linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ d.C*‖u‖ by positivity)]

end Kdv.Proof.NormalForm.Regime.Tracking
