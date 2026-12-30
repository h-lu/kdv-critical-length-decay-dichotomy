module

public import KdvSolution.Proof.HarmonicTrace

/-!
# Orthogonality on the physical common period
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {p q : ℝ}

theorem frequency_pos {a : Pair} (ha : a ∈ positive N) : 0 < freq N a :=
  (freq_pos_iff (Finset.mem_filter.mp ha).1).mpr (Finset.mem_filter.mp ha).2

abbrev lineWave (a : ℂ) (p t : ℝ) : ℝ := (a * osc p t).re

theorem line_cont (a : ℂ) (p : ℝ) : Continuous (lineWave a p) := by
  unfold lineWave osc
  fun_prop

theorem line_int (h : Critical N) (hp : HarmonicAt N p) (a : ℂ) :
    (∫ t, lineWave a p t ∂interval (period N)) =
      if p = 0 then period N * a.re else 0 := by
  have hT := (period_pos h).le
  split
  · rename_i e
    subst p
    simp only [lineWave,osc_zero,mul_one,int_const hT,smul_eq_mul]
  rename_i e
  have he := exp_mean_zero hT (z:=-Complex.I * p)
    (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr e)) hp
  have hi : Integrable (fun t : ℝ => a * osc p t) (interval (period N)) :=
    cont_int (by unfold osc; fun_prop) _
  have hx := integral_re hi
  change (∫ t, lineWave a p t ∂interval (period N)) = (∫ t, a * osc p t ∂interval (period N)).re at hx
  change (∫ t, osc p t ∂interval (period N)) = 0 at he
  rw [hx,integral_const_mul,he,mul_zero,Complex.zero_re]

theorem line_product (a b : ℂ) (p q t : ℝ) :
    lineWave a p t * lineWave b q t =
      (lineWave (a*b) (p+q) t + lineWave (a*conj b) (p + -q) t) / 2 := by
  have hid (x y : ℂ) : x.re*y.re = ((x*y).re + (x*conj y).re)/2 := by
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [lineWave,lineWave,hid]
  simp only [lineWave,osc_add,map_mul,osc_conj,mul_mul_mul_comm a]

theorem line_pair (h : Critical N) (hp : HarmonicAt N p) (hq : HarmonicAt N q)
    (h₁ : 0 < p) (h₂ : 0 < q) (a b : ℂ) :
    (∫ t, lineWave a p t * lineWave b q t ∂interval (period N)) =
      if p = q then period N * (a * conj b).re / 2 else 0 := by
  simp_rw [line_product]
  rw [integral_div,integral_add (cont_int (line_cont _ _) _) (cont_int (line_cont _ _) _),
    line_int h (hp.add hq),line_int h (hp.add hq.neg),ite_eq_right (add_pos h₁ h₂).ne',
    zero_add,← sub_eq_add_neg]
  simp only [sub_eq_zero]
  split <;> simp

end Kdv.Proof
