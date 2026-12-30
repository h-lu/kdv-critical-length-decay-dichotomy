module

public import KdvSolution.Proof.ObjectiveThreshold

/-!
# Strict decrease of the derivative on the open interval
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.SingleObjective


variable {p k x y q : ℝ}

def slope (p k q : ℝ) :=
  k + (p*den p q - p*q*rate p q) / den p q ^ 2

theorem value_deriv (hp : 0 < p) (k : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (value p k) (slope p k q) q := by
  have hd := den_deriv p hq.2
  have hh := (den_pos hp (Ioo_subset_Ioc_self hq)).ne'
  have h := ((hasDerivAt_id' q).const_mul k).fun_add
    (((hasDerivAt_id' q).const_mul p).fun_div hd hh)
  simp only [mul_one] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hq.1.ne'] with t ht
  rw [value,ite_eq_right ht]

theorem identity (hq : q < 1) (p : ℝ) :
    1-den p q = (1-q)^(p-2)*(1-q)^2 ∧
    rate p q = p*((1-q)^(p-2)*(1-q)) := by
  have h := (sub_pos.mpr hq).ne'
  constructor
  · rw [den,sub_sub_cancel,sq,← mul_assoc,← Real.rpow_add_one h,← Real.rpow_add_one h,
      show p-2+1+1=p by ring]
  · rw [rate,← Real.rpow_add_one h,show p-2+1=p-1 by ring]

theorem slope_deriv (hp : 0 < p) (k : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (slope p k)
      (2*p^2*(1-q)^(p-2)*gain p (threshold p) q / den p q ^ 3) q := by
  have hd := den_deriv p hq.2
  have hh := (den_pos hp (Ioo_subset_Ioc_self hq)).ne'
  have hv := ((hd.const_mul p).fun_sub
    (((hasDerivAt_id' q).const_mul p).fun_mul (rate_deriv p hq.2))).fun_div
      (hd.pow 2) (pow_ne_zero 2 hh)
  apply (hv.const_add k).congr_deriv
  obtain ⟨h1,h2⟩ := identity hq.2 p
  norm_num only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  field_simp
  rw [h2,accel,gain,threshold,show den p q = 1-(1-q)^(p-2)*(1-q)^2 by linarith]
  ring

theorem slope_strict (hp : p ∈ Ioo (0:ℝ) 1) (k : ℝ) :
    StrictAntiOn (slope p k) (Ioo 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · exact fun x hx => (slope_deriv hp.1 k hx).continuousAt.continuousWithinAt
  intro x hx
  have h := interior_subset hx
  rw [(slope_deriv hp.1 k h).deriv]
  have hu := sub_pos.mpr h.2
  have h0 := hp.1
  have ha := Ioo_subset_Ioc_self h
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by positivity) (gain_neg hp ha)) (pow_pos (den_pos hp.1 ha) _)

theorem only_critical (hp : p ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Ioo (0:ℝ) 1) (hx' : HasDerivAt (value p k) 0 x)
    (hy' : HasDerivAt (value p k) 0 y) : x = y :=
  (slope_strict hp k).injOn hx hy
    (((value_deriv hp.1 k hx).unique hx').trans ((value_deriv hp.1 k hy).unique hy').symm)

theorem internal (hp : p ∈ Ioo (0:ℝ) 1) (hk : 0 < k) (ht : threshold p < k)
    (hx : x ∈ Icc (0:ℝ) 1)
    (hm : ∀ y ∈ Icc (0:ℝ) 1, value p k y ≤ value p k x) :
    x ∈ Ioo (0:ℝ) 1 ∧ HasDerivAt (value p k) 0 x := by
  have h0 : x ≠ 0 := by
    rintro rfl
    obtain ⟨y,hy,hb⟩ := above hp ht
    exact hb.not_ge (by simpa only [value_zero] using hm y (Ioo_subset_Icc_self hy))
  have h1 : x ≠ 1 := by
    rintro rfl
    obtain ⟨y,hy,hb⟩ := final_end hp hk
    exact hb.not_ge (hm y (Ioo_subset_Icc_self hy))
  have hu : x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 h0.symm,lt_of_le_of_ne hx.2 h1⟩
  have hl : IsLocalMax (value p k) x := by
    filter_upwards [Icc_mem_nhds hu.1 hu.2] with t ht'
    exact hm t ht'
  have hh := value_deriv hp.1 k hu
  exact ⟨hu,(hl.hasDerivAt_eq_zero hh) ▸ hh⟩

end Kdv.Proof.SingleObjective
