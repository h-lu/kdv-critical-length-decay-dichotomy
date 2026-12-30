module

public import KdvSpec

/-!
# Continuous extension and the marginal gain for the three-dimensional objective
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.SingleObjective


variable {p k x y q : ℝ}

def den (p q : ℝ) := 1-(1-q)^p
def rate (p q : ℝ) := p*(1-q)^(p-1)
def accel (p q : ℝ) := p*(1-p)*(1-q)^(p-2)
def value (p k q : ℝ) := if q=0 then 1 else k*q+p*q/den p q
def gain (p k q : ℝ) := (k*q-1)*den p q+p*q
def gainD (p k q : ℝ) := k*den p q+(k*q-1)*rate p q+p
def threshold (p : ℝ) := (1-p)/2

theorem den_zero (p : ℝ) : den p 0 = 0 := by simp [den]
theorem rate_zero (p : ℝ) : rate p 0 = p := by simp [rate]
theorem gain_zero (p k : ℝ) : gain p k 0 = 0 := by simp [gain,den_zero]
theorem gainD_zero (p k : ℝ) : gainD p k 0 = 0 := by simp [gainD,den_zero,rate_zero]
theorem value_zero (p k : ℝ) : value p k 0 = 1 := by simp [value]
theorem value_one (hp : 0 < p) (k : ℝ) : value p k 1 = k+p := by
  simp [value,den,Real.zero_rpow hp.ne']

theorem den_pos (hp : 0 < p) (hq : q ∈ Ioc (0:ℝ) 1) : 0 < den p q :=
  sub_pos.mpr (Real.rpow_lt_one (sub_nonneg.mpr hq.2) (sub_lt_self _ hq.1) hp)

theorem den_cont (hp : 0 < p) : Continuous (den p) :=
  continuous_const.sub ((Real.continuous_rpow_const hp.le).comp (continuous_const.sub continuous_id))

theorem den_deriv (p : ℝ) (hq : q < 1) : HasDerivAt (den p) (rate p q) q := by
  apply (((((hasDerivAt_id' q).const_sub 1).rpow_const (p:=p)
    (Or.inl (sub_pos.mpr hq).ne'))).const_sub 1).congr_deriv
  unfold rate
  ring

theorem rate_deriv (p : ℝ) (hq : q < 1) : HasDerivAt (rate p) (accel p q) q := by
  apply ((((hasDerivAt_id' q).const_sub 1).rpow_const (p:=p-1)
    (Or.inl (sub_pos.mpr hq).ne')).const_mul p).congr_deriv
  rw [show p-1-1=p-2 by ring,accel]
  ring

theorem value_cont (hp : 0 < p) (k : ℝ) :
    ContinuousOn (value p k) (Icc 0 1) := by
  intro q hq
  by_cases h : q = 0
  · subst q
    have ht := (den_deriv p zero_lt_one).tendsto_slope_zero_right
    simp only [den_zero,zero_add,sub_zero,smul_eq_mul,rate_zero] at ht
    have hu : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hv := (hu.const_mul k).add ((tendsto_const_nhds (x:=p)).div ht hp.ne')
    rw [mul_zero,zero_add,div_self hp.ne'] at hv
    apply ContinuousWithinAt.mono (t:=Ici 0) _ Icc_subset_Ici_self
    rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt,value_zero]
    refine hv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have h : 0 < t := ht'
    rw [value,ite_eq_right h.ne',Pi.div_apply,inv_mul_eq_div,div_div_eq_mul_div]
  apply ContinuousAt.continuousWithinAt
  have he : value p k =ᶠ[𝓝 q] (fun t => k*t+p*t/den p t) := by
    filter_upwards [eventually_ne_nhds h] with t ht
    rw [value,ite_eq_right ht]
  have hd := (den_pos hp (show q ∈ Ioc (0:ℝ) 1 from ⟨lt_of_le_of_ne hq.1 (Ne.symm h),hq.2⟩)).ne'
  exact ((continuousAt_const.mul continuousAt_id).add
    ((continuousAt_const.mul continuousAt_id).div (den_cont hp).continuousAt hd)).congr he.symm

theorem gain_identity (hp : 0 < p) (k : ℝ) (hq : q ∈ Ioc (0:ℝ) 1) :
    (value p k q - 1)*den p q = gain p k q := by
  rw [value,ite_eq_right hq.1.ne',gain]
  have := den_pos hp hq
  field_simp
  ring

theorem gain_deriv (p k : ℝ) (hq : q < 1) :
    HasDerivAt (gain p k) (gainD p k q) q := by
  apply (((((hasDerivAt_id' q).const_mul k).sub_const 1).fun_mul (den_deriv p hq)).fun_add
    ((hasDerivAt_id' q).const_mul p)).congr_deriv
  simp [gainD]

theorem gainD_deriv (p k : ℝ) (hq : q < 1) :
    HasDerivAt (gainD p k) (2*k*rate p q+(k*q-1)*accel p q) q := by
  apply ((((den_deriv p hq).const_mul k).fun_add
    ((((hasDerivAt_id' q).const_mul k).sub_const 1).fun_mul (rate_deriv p hq))).add_const p).congr_deriv
  ring

end Kdv.Proof.SingleObjective
