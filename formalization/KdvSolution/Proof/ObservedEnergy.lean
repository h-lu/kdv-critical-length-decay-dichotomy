module

public import KdvSolution.Proof.PeriodStep
public import KdvSolution.Proof.QuarticBounds

/-!
# Squared observation norms and loss on one or two windows
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {L T t s : ℝ}

theorem flow_antitone (hL : 0 < L) (x : H L ℝ) (hs : 0 ≤ s) (ht : s ≤ t) :
    ‖flow hL x t‖ ≤ ‖flow hL x s‖ := by
  simpa only [← flow_add hL x hs (sub_nonneg.mpr ht),add_sub_cancel] using
    flow_noninc hL (flow hL x s) (sub_nonneg.mpr ht)

theorem free_sq (hL : 0 < L) (hT : 0 < T) (w : H L ℝ) :
    ‖(maximal hL ℝ).S T w‖^2 + ‖freeTrace hL hT w‖^2 = ‖w‖^2 := by
  have hm : Duhamel (maximal hL ℝ).S T w (fun s => (maximal hL ℝ).S s w) 0 := by
    simp [Duhamel]
  have he := hm.balance hL hT (freeTrace_spec hL hT w) (right_mem_Icc.mpr hT.le)
  rw [norm2_sq (freeTrace hL hT w)]
  simpa using he

theorem free_upper (hL : 0 < L) (hT : 0 < T) (w : H L ℝ) :
    ‖freeTrace hL hT w‖ ≤ ‖w‖ :=
  le_of_sq_le_sq (by linarith [free_sq hL hT w,sq_nonneg ‖(maximal hL ℝ).S T w‖]) (norm_nonneg _)

theorem stable_bound (h : Critical N) (hg : GoodPeriod N T) (w : Stable N) :
    ‖stableMap h T w‖ ≤ ‖w‖/4 := by
  refine ((stableMap h T).le_opNorm w).trans ?_
  exact (mul_le_mul_of_nonneg_right (good_contraction h hg).le (norm_nonneg w)).trans_eq (by ring)

theorem free_lower (h : Critical N) (hg : GoodPeriod N T) (w : Stable N) :
    9/10*‖w‖ ≤ ‖freeTrace (len_pos h) (good_pos h hg) (w:State N)‖ := by
  have ht := good_pos h hg
  have hb : ‖semi h T (w:State N)‖ ≤ ‖w‖/4 := by
    rw [← stableMap_apply h ht.le]
    exact stable_bound h hg w
  have hh := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have he : ‖semi h T (w:State N)‖^2 + ‖freeTrace (len_pos h) ht (w:State N)‖^2 =
      ‖w‖^2 := free_sq (len_pos h) ht (w:State N)
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖w‖]) (norm_nonneg _)

namespace NormalForm
variable (q : NormalForm N)

theorem record_sq (hT : 0 < T) (u : State N) :
    ‖q.record hT u‖^2 = ‖u‖^2 - ‖flow q.length u T‖^2 := by
  rw [record,norm2_sq,eq_sub_iff_add_eq,add_comm]
  exact (on_window q.length hT u).energy hT (observation q.length hT u) (right_mem_Icc.mpr hT.le)

theorem record_mono (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t) (x : State N) :
    ‖q.record hs x‖ ≤ ‖q.record ht x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [q.record_sq,q.record_sq]
  exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) (flow_antitone q.length x hs.le hst) _) _

theorem signal_twice (hg : GoodPeriod N T) (z : Z N) :
    ‖q.signal (2*T) z‖^2 = 2 * ‖q.signal T z‖^2 := by
  rw [q.signal_sq hg]
  have ht := good_pos q.crit hg
  obtain ⟨n,hn,rfl⟩ := hg.1
  have h₂ : (0:ℝ) < (↑(2*n:ℕ) : ℝ)*period N := by push_cast; linarith
  rw [signal,pack_sq,← mul_assoc,← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_mul]
  simp only [Real.norm_eq_abs,sq_abs]
  rw [(div_eq_iff h₂.ne').mp (q.D_multiple _ (by omega : 0 < 2*n) z)]
  push_cast
  ring
end NormalForm

end Kdv.Proof
