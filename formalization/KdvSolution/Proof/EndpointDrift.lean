module

public import KdvSolution.Proof.StationaryComparison

/-!
# Averaging the observed trace and deriving the multiplicative energy step
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm.Regime.Level


open SturmTheory ScalarSelection
variable {N n j : ℕ} {T s t : ℝ} {q : NormalForm N} {g : q.Regime T} (l : g.Level n)
  {u : State N}

theorem integral_diff (hT : 0 < T) (f h : Lp ℝ 2 (interval T)) :
    |(∫ s, f s ∂interval T) - ∫ s, h s ∂interval T| ≤ Real.sqrt T * ‖f-h‖ := by
  rw [← integral_sub (int2 f) (int2 h),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := l1_l2 hT.le ((Lp.memLp f).sub (Lp.memLp h))
  rw [MemLp.toLp_sub (Lp.memLp f) (Lp.memLp h),Lp.toLp_coeFn,Lp.toLp_coeFn] at hi
  exact hi

theorem signal_mean (hg : GoodPeriod N T) (z : Z N) :
    (∫ s, q.signal T z s ∂interval T) = -(T * X z / 3) := by
  have ht := good_pos q.crit hg
  have hp := period_pos q.crit
  obtain ⟨i,hi,rfl⟩ := hg.1
  have hm := (div_eq_iff hp.ne').mp (q.average z)
  rw [integral_congr_ae (q.signal_ae _ z),as_intervalIntegral ht.le,
    circle_multiple (q.G_periodic z) (q.G_cont z),smul_eq_mul,
    ← as_intervalIntegral hp.le,hm,X]
  ring

def drift (g : q.Regime T) (u : State N) :=
  -(∫ s, q.record g.hT u s ∂interval T) / 3

def driftK := Real.sqrt T * (64*g.C*(g.energyK 256*(g.energyK 256+1)) +
  2*g.stableK 256) / 3 + T*l.E / 9

theorem driftK_pos : 0 < l.driftK := by
  have ht := g.hT
  have he := g.energyK_pos (by norm_num : 0 < (256:ℝ))
  have hs := g.stableK_pos (by norm_num : 0 < (256:ℝ))
  have hp := l.E_pos
  have hc := g.positive
  unfold driftK
  positivity

theorem record_bound (hu : ‖u‖ ≤ l.ε) (hj : 1 ≤ j) :
    j*Real.sqrt j * ‖q.record g.hT (q.U u (j*T)) - q.signal T (g.zn u j)‖ ≤
      64*g.C*(g.energyK 256*(g.energyK 256+1)) + 2*g.stableK 256 := by
  have ht := g.hT
  have hc := g.positive
  have ha := g.energyK_pos (by norm_num : 0 < (256:ℝ))
  have hp := g.weight_all (hu.trans l.small)
  have he : j*Real.sqrt j * ‖q.U u (j*T)‖^3 ≤ g.energyK 256*(g.energyK 256+1) := by
    apply le_trans _ (mul_le_mul (l.energy hu j) (l.root_norm hu j) (by positivity) ha.le)
    exact le_of_eq (by ring)
  have hs : j*Real.sqrt j ≤ ((j:ℝ)+8)^2 := by
    have h1 : 1 ≤ (j:ℝ) := by exact_mod_cast hj
    nlinarith [mul_le_mul_of_nonneg_left (ScalarSelection.sqrt_le h1) (Nat.cast_nonneg j)]
  have hw := (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans (hp.remainder j)
  have hh := g.trace_step (g.in_ball (hu.trans l.small) (show 0 ≤ (j:ℝ)*T by positivity))
  unfold zn
  unfold wn at hw
  linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ j*Real.sqrt j),
    mul_le_mul_of_nonneg_left he hc.le]

theorem drift_bound (hu : ‖u‖ ≤ l.ε) (hj : 1 ≤ j) :
    j*Real.sqrt j * |drift g (q.U u (j*T)) - T*a q n (q.U u (j*T))| ≤ l.driftK := by
  let v := q.U u (j*T)
  let z := g.zn u j
  let D := ‖q.record g.hT v - q.signal T z‖
  have ht := g.hT
  have h := integral_diff g.hT (q.record g.hT v) (q.signal T z)
  rw [signal_mean g.good] at h
  have h₁ : |drift g v - T*X z/9| ≤ Real.sqrt T * D / 3 := by
    rw [drift,show -(∫ s, q.record g.hT v s ∂interval T) / 3 - T*X z/9 =
      -((∫ s, q.record g.hT v s ∂interval T) - -(T*X z/3))/3 by ring,
      abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    exact div_le_div_of_nonneg_right h (by norm_num)
  have h₂ : |T*X z/9 - T*a q n v| = T*|X z-9*a q n v| / 9 := by
    rw [show T*X z/9 - T*a q n v = T*(X z-9*a q n v)/9 by ring,abs_div,
      abs_mul,abs_of_pos ht,abs_of_pos (by norm_num : (0:ℝ)<9)]
  have hh := (abs_sub_le (drift g v) (T*X z/9) (T*a q n v)).trans (add_le_add h₁ h₂.le)
  have h3 : j*Real.sqrt j * D ≤ _ := l.record_bound hu hj
  have h4 : j*Real.sqrt j * |X z-9*a q n v| ≤ l.E := l.X_sample hu hj
  change j*Real.sqrt j * |drift g v - T*a q n v| ≤ _
  unfold driftK
  linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ j*Real.sqrt j),
    mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg T),mul_le_mul_of_nonneg_left h4 ht.le]

theorem step_energy (hu : ‖u‖ ≤ l.ε) (j : ℕ) :
    a q n (q.U u ((j+1:ℕ)*T)) =
    a q n (q.U u (j*T)) * Real.exp (-drift g (q.U u (j*T))) := by
  have ht := g.hT
  rw [g.U_succ,a,a,l.step _ (l.in_ball hu (by positivity)),mul_pow,mul_assoc,drift]
  rw [← Real.exp_nat_mul]
  push_cast
  congr 3
  ring

end Kdv.Proof.NormalForm.Regime.Level
