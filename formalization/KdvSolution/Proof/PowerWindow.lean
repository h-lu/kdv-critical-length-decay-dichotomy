module

public import KdvSolution.Proof.PhaseChoice

/-!
# A common cutoff and a positive power of the actual observation time
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Envelope


variable {P j m : ℕ} {T t Y A : ℝ}

structure WindowScale (P m j : ℕ) (Y : ℝ) : Prop where
  base : 8 ≤ (j:ℝ)
  large : 4 ≤ Y
  below : (m:ℝ) ≤ j*Y
  above : (j:ℝ)*Y ≤ 2*m
  power : Y^(P+3) ≤ Real.sqrt m

namespace WindowScale
variable (p : WindowScale P m j Y)
include p

theorem pos : 0 < Y := by linarith [p.large]
theorem cutoff : 0 < (j:ℝ) := by linarith [p.base]
theorem half : 2*(j:ℝ) ≤ m := by
  linarith [p.above,mul_le_mul_of_nonneg_left p.large p.cutoff.le]
theorem m_pos : 0 < (m:ℝ) := by linarith [p.cutoff,p.half]
theorem lower : 8 ≤ (m:ℝ) := by linarith [p.base,p.half]
theorem le : j ≤ m := by exact_mod_cast (show (j:ℝ) ≤ m by linarith [p.cutoff,p.half])
theorem one : 1 ≤ m := by exact_mod_cast p.m_pos
theorem fraction : (j:ℝ)/m ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos p.cutoff p.m_pos,(div_lt_one p.m_pos).mpr (by linarith [p.cutoff,p.half])⟩
theorem fraction_bound : (j:ℝ)/m ≤ 2/Y :=
  (div_le_div_iff₀ p.m_pos p.pos).mpr p.above
theorem root : 1/2 ≤ Real.sqrt (1-(j:ℝ)/m) ∧
    Real.sqrt (1-(j:ℝ)/m) ≤ 1 ∧
    1-Real.sqrt (1-(j:ℝ)/m) ≤ 2/Y := by
  have ht := p.fraction
  have ha : (j:ℝ)/m ≤ 1/2 := (div_le_iff₀ p.m_pos).mpr (by linarith [p.half])
  have hb : 1-(j:ℝ)/m ≤ Real.sqrt (1-(j:ℝ)/m) := by
    rw [Real.le_sqrt (by linarith) (by linarith)]
    nlinarith [ht.1]
  exact ⟨by linarith,Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith [ht.1]⟩,
    by linarith [p.fraction_bound]⟩
end WindowScale

def exponent (P : ℕ) : ℝ := (4*((P:ℝ)+3))⁻¹
theorem exponent_pos (P : ℕ) : 0 < exponent P := by unfold exponent; positivity

theorem scale_power (ht : 0 < t) (hm : t ≤ (m:ℝ)^2) (P : ℕ) :
    (t^exponent P)^(P+3) ≤ Real.sqrt m := by
  have he : ((t^exponent P)^(P+3))^4 = t := by
    rw [← pow_mul,← Real.rpow_mul_natCast ht.le]
    push_cast
    rw [show exponent P*(((P:ℝ)+3)*4) = 1 by unfold exponent; field_simp,Real.rpow_one]
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  apply le_of_sq_le_sq _ (Nat.cast_nonneg m)
  rw [← pow_mul]
  exact he.le.trans hm

theorem choose_window (P : ℕ) (hY : 8 ≤ Y) (hp : Y^(P+3) ≤ Real.sqrt m) :
    ∃ j : ℕ, Y ≤ j ∧ WindowScale P m j Y := by
  have hy : 0 < Y := by linarith
  have h : Y ≤ Real.sqrt m :=
    (by simpa using pow_le_pow_right₀ (show 1 ≤ Y by linarith) (by omega : 1 ≤ P+3)
      : Y ≤ Y^(P+3)).trans hp
  have h₁ := (Real.le_sqrt hy.le (by positivity)).mp h
  let j := ⌈(m:ℝ)/Y⌉₊
  have h₂ : (m:ℝ)/Y ≤ j := Nat.le_ceil _
  have h₃ : Y ≤ j := ((le_div_iff₀ hy).mpr (by nlinarith)).trans h₂
  refine ⟨j,h₃,hY.trans h₃,by linarith,(div_le_iff₀ hy).mp h₂,?_,hp⟩
  have hh : (j:ℝ) < m/Y+1 := Nat.ceil_lt_add_one (by positivity)
  have hd : ((j:ℝ)-1)*Y < m := (lt_div_iff₀ hy).mp (by linarith)
  nlinarith

theorem windows (hT : 0 < T) (P : ℕ) (A : ℝ) :
    ∀ᶠ t : ℝ in atTop, 0 < t ∧
      ∃ j : ℕ, A ≤ j ∧ WindowScale P ⌊t/T⌋₊ j (t^exponent P) := by
  have hp := tendsto_rpow_atTop (exponent_pos P)
  have hn := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (RecordMean.floor_top hT)
  filter_upwards [hp.eventually (eventually_ge_atTop (max 8 A)),eventually_gt_atTop 0,
    hn.eventually (eventually_ge_atTop (max (2*T) 1))] with t hy ht hm
  obtain ⟨ha,hb⟩ := max_le_iff.mp hy
  let m := ⌊t/T⌋₊
  change max (2*T) 1 ≤ (m:ℝ) at hm
  have hs : t ≤ (m:ℝ)^2 := by
    have h : t < ((m:ℝ)+1)*T := (NormalForm.Regime.time_cell hT ht.le).2
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hm
    nlinarith
  obtain ⟨j,hj,h⟩ := choose_window P ha (scale_power ht hs P)
  exact ⟨ht,j,hb.trans hj,h⟩

end Kdv.Proof.Envelope
