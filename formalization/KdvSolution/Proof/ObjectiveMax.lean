module

public import KdvSolution.Proof.ObjectiveCurvature
public import KdvSolution.Proof.Quartic

/-!
# Optimizer characterization for the exact normalized objective
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.SingleObjective


variable {N : ℕ} {a : Pair} {C x : ℝ}

def power (N : ℕ) (a : Pair) := 1-9*b N a

theorem power_range (ha : a ∈ positive N) : power N a ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨h1,h2⟩ := b_range ha
  unfold power
  constructor <;> linarith

theorem normalized (hd : 0 < δ N a) (x : ℝ) :
    value (power N a) (9*δ N a) x = δ N a * objective N a x := by
  unfold value power objective den
  split
  · field_simp
  rw [mul_add,← mul_div_assoc,mul_div_mul_left _ _ hd.ne']
  ring

theorem continuous (ha : a ∈ positive N) (hd : 0 < δ N a) :
    ContinuousOn (objective N a) (Icc 0 1) := by
  apply ((value_cont (power_range ha).1 (9*δ N a)).div_const (δ N a)).congr
  intro x _
  dsimp only
  rw [normalized hd,mul_div_cancel_left₀ _ hd.ne']

theorem crit_iff (hd : 0 < δ N a) :
    HasDerivAt (objective N a) 0 x ↔ HasDerivAt (value (power N a) (9*δ N a)) 0 x := by
  have he : value (power N a) (9*δ N a) = fun y => δ N a * objective N a y :=
    funext (normalized hd)
  rw [he]
  constructor
  · intro h
    simpa only [mul_zero] using h.const_mul (δ N a)
  intro h
  simpa only [zero_div,mul_div_cancel_left₀ _ hd.ne'] using h.div_const (δ N a)

theorem optimizer (ha : a ∈ positive N) (hd : 0 < δ N a) (hc : 0 < C)
    (hm : IsGreatest (objective N a '' Icc 0 1) (C^2)) : ThreeOptimum N a C := by
  have hp := power_range ha
  let d := δ N a
  let f := value (power N a) (9*d)
  have hmax (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : f x ≤ d*C^2 := by
    rw [show f x = d*objective N a x from normalized hd x]
    exact mul_le_mul_of_nonneg_left (hm.2 (mem_image_of_mem _ hx)) hd.le
  have he (x : ℝ) : f x = d*C^2 ↔ objective N a x = C^2 := by
    rw [show f x = d*objective N a x from normalized hd x]
    exact mul_right_inj' hd.ne'
  obtain ⟨q,hq,hv⟩ := hm.1
  have hq' := (he q).mpr hv
  refine ⟨b_range ha,hd,continuous ha hd,hm,?_,?_⟩
  · intro ht
    have hk : 9*d ≤ threshold (power N a) := by unfold threshold power d; linarith
    have h0 := hmax 0 (left_mem_Icc.mpr zero_le_one)
    rw [show f 0 = 1 from value_zero _ _] at h0
    have hu (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (he' : f x = d*C^2) : x = 0 := by
      by_contra hn
      exact (below hp hk ⟨lt_of_le_of_ne hx.1 (Ne.symm hn),hx.2⟩).not_ge (h0.trans_eq he'.symm)
    have hq0 := hu q hq hq'
    have hmax0 : objective N a 0 = C^2 := hq0 ▸ hv
    refine ⟨?_,fun x hx => ⟨fun hx' => hu x hx ((he x).mpr hx'),fun e => e.symm ▸ hmax0⟩⟩
    have hc2 : C^2 = (oscillatory N a)^2 := by
      rw [← hmax0,oscillatory,inv_pow,Real.sq_sqrt hd.le]
      simp [objective]
    exact (sq_eq_sq₀ hc.le (by unfold oscillatory; positivity)).mp hc2
  intro ht
  have hk : threshold (power N a) < 9*d := by unfold threshold power d; linarith
  have hu (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (he' : f x = d*C^2) :
      x ∈ Ioo (0:ℝ) 1 ∧ HasDerivAt f 0 x :=
    internal hp (by unfold d; positivity) hk hx (fun y hy => (hmax y hy).trans_eq he'.symm)
  obtain ⟨hi,hc'⟩ := hu q hq hq'
  refine ⟨q,hi,(crit_iff hd).mpr hc',fun r hr h => only_critical hp hr hi ((crit_iff hd).mp h) hc',
    fun r hr => ⟨fun h => ?_,fun h => h.symm ▸ hv⟩⟩
  obtain ⟨hi',hd'⟩ := hu r hr ((he r).mpr h)
  exact only_critical hp hi' hi hd' hc'

end Kdv.Proof.SingleObjective
