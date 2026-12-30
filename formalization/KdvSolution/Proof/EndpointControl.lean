module

public import KdvSolution.Proof.EndpointEvolution
public import KdvSolution.Proof.Terminal
public import KdvSolution.Proof.SelectedSamples
public import KdvSolution.Proof.TimeParseval

/-!
# A local second-order endpoint bound and its signed transport over one period
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm.Regime


open SturmTheory
variable {N n : ℕ} {T : ℝ} {q : NormalForm N} (g : q.Regime T)

theorem first_order (hL : 0 < len N) (he : len N = 2*π*n) :
    ∃ ε > 0, ∃ K > 0, ∀ x : State N, ‖x‖ ≤ ε →
      |ell hL n x - fderiv ℝ (ell hL n) 0 x| ≤ K * ‖x‖^2 := by
  let f := ell hL n
  obtain ⟨K,s,hs,hk⟩ := (ell_analytic hL n 0).fderiv.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨ε,he',hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  refine ⟨ε,he',K+1,by positivity,fun x hx => ?_⟩
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => f (s • x)) (fderiv ℝ f (t • x) x) t := by
    have h := (hasDerivAt_id' t).smul_const x
    rw [one_smul] at h
    exact (ell_analytic hL n _).differentiableAt.hasFDerivAt.comp_hasDerivAt t h
  obtain ⟨t,ht,hh⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
    (fun t _ => hd t)
  simp only [zero_smul,one_smul,f,ell_zero hL he,sub_zero,div_one] at hh
  have hv : ‖t • x‖ ≤ ‖x‖ := by
    rw [norm_smul,Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  have hu : t • x ∈ s := hb (by rw [Metric.mem_closedBall,dist_zero_right]; exact hv.trans hx)
  have hd' := hk.dist_le_mul _ hu _ (mem_of_mem_nhds hs)
  rw [dist_eq_norm,dist_zero_right] at hd'
  rw [← hh,← Real.norm_eq_abs,← sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  linarith [mul_le_mul_of_nonneg_right (hd'.trans
    (mul_le_mul_of_nonneg_left hv K.coe_nonneg)) (norm_nonneg x),sq_nonneg ‖x‖]

structure Level (g : q.Regime T) (n : ℕ) where
  stat : Stationary N
  length : len N = 2*π*n
  ε : ℝ
  pos : 0 < ε
  small : ε ≤ g.ε
  K : ℝ
  kp : 0 < K
  quad : ∀ x, ‖x‖ ≤ ε → |ell q.length n x - c (P N x)| ≤ K*‖x‖^2
  step : ∀ x, ‖x‖ ≤ ε → ell q.length n (q.U x T) =
    ell q.length n x * Real.exp ((∫ s, q.record g.hT x s ∂interval T) / 6)

theorem level (hs : Stationary N) (he : len N = 2*π*n) : Nonempty (g.Level n) := by
  obtain ⟨b,hb,K,hk,hq⟩ := first_order q.length he
  obtain ⟨a,ha,ht⟩ := transport q.length n
  refine ⟨⟨hs,he,min g.ε (min a b),lt_min g.pos (lt_min ha hb),min_le_left _ _,
    K,hk,?_,?_⟩⟩
  · intro x hx
    have hh := hq x (hx.trans ((min_le_right _ _).trans (min_le_right _ _)))
    rwa [zero_formula q.length he,← projection_formula hs] at hh
  intro x hx
  have hv := ht x (hx.trans ((min_le_right _ _).trans (min_le_left _ _))) T g.hT
  have h := primitive_exponential g.hT.le (observed_int q.length g.hT x) hv
  rw [Function.comp_apply,Function.comp_apply,flow_zero,
    integral_congr_ae (observed_ae q.length g.hT x)] at h
  exact h

variable {g} (l : g.Level n)

namespace Level

def lin (q : NormalForm N) (n : ℕ) := fderiv ℝ (ell q.length n) 0

include l in
theorem proj (x : State N) : lin q n x = c (P N x) := by
  rw [lin,zero_formula q.length l.length,projection_formula l.stat]

theorem norm_bound {x : State N} (hx : ‖x‖ ≤ l.ε) :
    |ell q.length n x| ≤ (l.K + ‖lin q n‖)*‖x‖ := by
  have ha := l.quad x hx
  rw [← l.proj] at ha
  have hb := (lin q n).le_opNorm x
  rw [Real.norm_eq_abs] at hb
  have hh := abs_sub_le (ell q.length n x) (lin q n x) 0
  rw [sub_zero,sub_zero] at hh
  linarith [mul_le_mul_of_nonneg_left
    (pow_le_of_le_one (norm_nonneg _) (g.one (hx.trans l.small)) (by decide : 2 ≠ 0)) l.kp.le]

end Level

end Kdv.Proof.NormalForm.Regime
