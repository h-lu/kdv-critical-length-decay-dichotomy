module

public import KdvSolution.Proof.SingleObjective

/-!
# Strict threshold at the axis, including the equality case
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.SingleObjective


variable {p k x y q : ℝ}

theorem threshold_rate (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) :
    gainD p (threshold p) q < 0 := by
  have hx := sub_pos.mpr hq.2
  have ht : (1-q)^(1-p) < 1-(1-p)*q := by
    have h := rpow_one_add_lt_one_add_mul_self (s:=-q) (by linarith [hq.2])
      (neg_ne_zero.mpr hq.1.ne') (sub_pos.mpr hp.2)
      (show 1-p < 1 by linarith [hp.1])
    simpa only [mul_neg,sub_eq_add_neg] using h
  have ha := mul_lt_mul_of_pos_left ht (Real.rpow_pos_of_pos hx (p-1))
  rw [← Real.rpow_add hx,show p-1+(1-p)=0 by ring,Real.rpow_zero] at ha
  have h1 : (1-q)^p = (1-q)^(p-1)*(1-q) := by
    rw [← Real.rpow_add_one hx.ne',sub_add_cancel]
  rw [gainD,threshold,den,rate,h1]
  have h2 := mul_lt_mul_of_pos_left ha (show 0 < 1+p by linarith [hp.1])
  linarith

theorem gain_neg (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioc (0:ℝ) 1) :
    gain p (threshold p) q < 0 := by
  have hc : Continuous (gain p (threshold p)) :=
    (((continuous_const.mul continuous_id).sub continuous_const).mul (den_cont hp.1)).add
      (continuous_const.mul continuous_id)
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope _ (gainD p (threshold p)) hq.1 hc.continuousOn
    (fun t ht => gain_deriv _ _ (ht.2.trans_le hq.2))
  have h := threshold_rate hp (show x ∈ Ioo (0:ℝ) 1 from ⟨hx.1,hx.2.trans_le hq.2⟩)
  rw [he,gain_zero,sub_zero,sub_zero,div_neg_iff] at h
  exact h.elim (fun ha => (not_lt_of_ge hq.1.le ha.2).elim) And.left

theorem below (hp : p ∈ Ioo (0:ℝ) 1) (hk : k ≤ threshold p) (hq : q ∈ Ioc (0:ℝ) 1) :
    value p k q < 1 := by
  have hh := den_pos hp.1 hq
  apply sub_neg.mp
  apply neg_of_mul_neg_left _ hh.le
  rw [gain_identity hp.1 k hq]
  apply lt_of_le_of_lt _ (gain_neg hp hq)
  unfold gain
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (sub_le_sub_right (mul_le_mul_of_nonneg_right hk hq.1.le) _) hh.le) _

theorem above (hp : p ∈ Ioo (0:ℝ) 1) (hk : threshold p < k) :
    ∃ q ∈ Ioo (0:ℝ) 1, 1 < value p k q := by
  have hd := (gainD_deriv p k zero_lt_one).tendsto_slope_zero_right
  simp only [zero_add,smul_eq_mul,gainD_zero,sub_zero,rate_zero,accel,mul_zero,
    zero_sub,Real.one_rpow] at hd
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t⁻¹*gainD p k t ∧ t < 1 := by
    apply Eventually.and _ (eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds zero_lt_one))
    apply hd.eventually
    apply eventually_gt_nhds
    unfold threshold at hk
    linarith [mul_lt_mul_of_pos_right hk hp.1]
  obtain ⟨ε,he,hε⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  change 0 < ε at he
  let q := ε/2
  have hq : q ∈ Ioo (0:ℝ) ε := by constructor <;> unfold q <;> linarith
  have hq1 : q < 1 := (hε hq).2
  have hc : Continuous (gain p k) :=
    (((continuous_const.mul continuous_id).sub continuous_const).mul (den_cont hp.1)).add
      (continuous_const.mul continuous_id)
  obtain ⟨x,hx,hh⟩ := exists_hasDerivAt_eq_slope _ (gainD p k) hq.1 hc.continuousOn
    (fun t ht => gain_deriv _ _ (ht.2.trans hq1))
  have hv : 0 < gainD p k x := pos_of_mul_pos_right
    (hε (show x ∈ Ioo (0:ℝ) ε from ⟨hx.1,hx.2.trans hq.2⟩)).1 (inv_pos.mpr hx.1).le
  rw [hh,gain_zero,sub_zero,sub_zero] at hv
  have hm : q ∈ Ioc (0:ℝ) 1 := ⟨hq.1,hq1.le⟩
  have hh' : 0 < gain p k q := (div_pos_iff_of_pos_right hq.1).mp hv
  rw [← gain_identity hp.1 k hm] at hh'
  exact ⟨q,⟨hq.1,hq1⟩,sub_pos.mp (pos_of_mul_pos_left hh' (den_pos hp.1 hm).le)⟩

theorem final_end (hp : p ∈ Ioo (0:ℝ) 1) (hk : 0 < k) :
    ∃ q ∈ Ioo (0:ℝ) 1, value p k 1 < value p k q := by
  have h := sub_pos.mpr hp.2
  have ha := hp.1
  have ht := ((Real.continuous_rpow_const h.le).tendsto (0:ℝ)).mul_const (p+k)
  rw [Real.zero_rpow h.ne',zero_mul] at ht
  obtain ⟨x,hx,hx1,hb⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds
      ((eventually_lt_nhds zero_lt_one).and (ht.eventually (eventually_lt_nhds ha))))).exists
  have hx0 : 0 < x := hx
  have hq : 1-x ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hx1,sub_lt_self _ hx0⟩
  have hh := mul_lt_mul_of_pos_left hb (Real.rpow_pos_of_pos hx0 p)
  rw [← mul_assoc,← Real.rpow_add hx0,show p+(1-p)=1 by ring,Real.rpow_one] at hh
  have hr := Real.rpow_pos_of_pos hx0 p
  have hd := den_pos ha (Ioo_subset_Ioc_self hq)
  refine ⟨_,hq,?_⟩
  rw [value_one ha,value,ite_eq_right hq.1.ne',← sub_lt_iff_lt_add',lt_div_iff₀ hd,den,
    sub_sub_cancel]
  linarith [mul_pos (mul_pos hk hx0) hr]

end Kdv.Proof.SingleObjective
