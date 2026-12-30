module

public import KdvSolution.Proof.EndpointDrift

/-!
# Selection at the original time and exclusion of a nonzero endpoint for fast data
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

theorem sample_rate (hu : ‖u‖ ≤ l.ε) :
    ∃ D > 0, ∀ᶠ j : ℕ in atTop,
      Real.sqrt j * |j*T*(9*a q n (q.U u (j*T))) - Kdv.selected (ell q.length n) u| ≤ D := by
  by_cases hz : ell q.length n u = 0
  · have hm (j : ℕ) : a q n (q.U u (j*T)) = 0 := by
      induction j with
      | zero => simp [a,U_zero,hz]
      | succ j ih => rw [l.step_energy hu,ih,zero_mul]
    refine ⟨1,zero_lt_one,.of_forall fun j => ?_⟩
    simp [hm,Kdv.selected,hz]
  have hl := q.length
  have hp := l.H_pos
  have hm (j : ℕ) : 0 < a q n (q.U u (j*T)) := by
    induction j with
    | zero => rw [Nat.cast_zero,zero_mul,U_zero,a]; positivity
    | succ j ih => rw [l.step_energy hu]; exact mul_pos ih (Real.exp_pos _)
  have h : Samples T (len N / 6*l.H^2) l.driftK
      (fun j => a q n (q.U u (j*T))) (fun j => drift g (q.U u (j*T))) :=
    ⟨g.hT,by positivity,l.driftK_pos,hm,l.step_energy hu,fun j _ => l.a_bound hu j,
      fun _ hj => l.drift_bound hu hj⟩
  obtain ⟨D,hd,hb⟩ := h.selected
  refine ⟨9*D,by positivity,?_⟩
  filter_upwards [hb] with j hj
  rw [Kdv.selected,ite_eq_right hz,Nat.cast_ofNat,
    show j*T*(9*a q n (q.U u (j*T))) - 9 =
      9*(j*T*a q n (q.U u (j*T))-1) by ring,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<9),mul_left_comm]
  exact mul_le_mul_of_nonneg_left hj (by norm_num)

theorem cell_rate (hu : ‖u‖ ≤ l.ε) :
    ∃ D > 0, ∀ᶠ j : ℕ in atTop, ∀ s ∈ Icc (0:ℝ) T,
      Real.sqrt j * |(j*T+s)*X (P N (q.U u (j*T+s))) - Kdv.selected (ell q.length n) u| ≤ D := by
  obtain ⟨D,hd,hb⟩ := l.sample_rate hu
  have he := l.E_pos
  have ht := g.hT
  have hl := q.length
  refine ⟨2*T*l.E + 9*T*(len N / 6*l.H^2) + D,by positivity,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with j hj hp
  intro s hs
  let y := X (P N (q.U u (j*T+s)))
  let A := a q n (q.U u (j*T))
  let d := Kdv.selected (ell q.length n) u
  have ha : 0 ≤ A := by unfold A a; positivity
  have hx : 1 ≤ (j:ℝ) := by exact_mod_cast hp
  have h0 : 0 ≤ (j:ℝ)*T+s := add_nonneg (by positivity) hs.1
  have h1 : j*T+s ≤ 2*T*j := by linarith [hs.2,mul_le_mul_of_nonneg_right hx ht.le]
  have h2 : Real.sqrt j * A ≤ len N/6*l.H^2 :=
    (mul_le_mul_of_nonneg_right (ScalarSelection.sqrt_le hx) ha).trans (l.a_bound hu j)
  have h3 : j*Real.sqrt j * |y-9*A| ≤ l.E := l.X_actual hu hp hs
  have h4 : Real.sqrt j * |(j*T+s)*(y-9*A)| ≤ 2*T*l.E := by
    rw [abs_mul,abs_of_nonneg h0]
    linarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2*T),
      mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.sqrt j * |y-9*A|)]
  have h5 : Real.sqrt j * |s*(9*A)| ≤ 9*T*(len N / 6*l.H^2) := by
    rw [abs_of_nonneg (mul_nonneg hs.1 (by positivity))]
    linarith [mul_le_mul_of_nonneg_left h2 ht.le,mul_le_mul_of_nonneg_right hs.2
      (by positivity : 0 ≤ Real.sqrt j*A)]
  change Real.sqrt j * |(j*T+s)*y-d| ≤ _
  rw [show (j*T+s)*y-d = (j*T+s)*(y-9*A) + s*(9*A) + (j*T*(9*A)-d) by ring]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.sqrt_nonneg j)).trans
  rw [mul_add]
  refine add_le_add ?_ hj
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.sqrt_nonneg j)).trans
  rw [mul_add]
  exact add_le_add h4 h5

theorem rate (hu : ‖u‖ ≤ l.ε) :
    ∃ D > 0, ∀ᶠ t in atTop,
      |t*X (P N (q.U u t)) - Kdv.selected (ell q.length n) u| ≤ D / Real.sqrt t := by
  obtain ⟨D,hd,hb⟩ := l.cell_rate hu
  have ht := g.hT
  refine ⟨2*Real.sqrt T * D,by positivity,?_⟩
  have hn := RecordMean.floor_top ht
  filter_upwards [eventually_gt_atTop 0,hn.eventually hb,
    hn.eventually (eventually_ge_atTop 1)] with t hp h hj
  let j := ⌊t/T⌋₊
  let s := t - j*T
  have hs : s ∈ Icc (0:ℝ) T := by
    obtain ⟨ha,hb⟩ := time_cell ht hp.le
    exact ⟨sub_nonneg.mpr ha,by unfold s j; linarith⟩
  have hw := (root_window hj ht hs).2.1
  have hy := h s hs
  have he : (j:ℝ)*T+s = t := by unfold s; ring
  change Real.sqrt (j*T+s) ≤ 2*Real.sqrt T*Real.sqrt j at hw
  change Real.sqrt j * |(j*T+s)*X (P N (q.U u (j*T+s))) -
    Kdv.selected (ell q.length n) u| ≤ D at hy
  rw [he] at hy hw
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hy (by positivity)

theorem result (hu : ‖u‖ ≤ l.ε) : SelectedEnergy (ell q.length n) (q.U u) := by
  obtain ⟨D,hd,hb⟩ := l.rate hu
  have ha : Tendsto (fun t => t*X (P N (q.U u t))) atTop
      (𝓝 (Kdv.selected (ell q.length n) u)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq]
    exact squeeze_zero' (.of_forall fun _ => abs_nonneg _) hb
      (Real.tendsto_sqrt_atTop.const_div_atTop D)
  simp only [SelectedEnergy,U_zero]
  refine ⟨?_,⟨D,hd,hb⟩,ha⟩
  intro hf
  have hh : Tendsto (fun t => t*X (P N (q.U u t))) atTop (𝓝 0) := by
    have hc := ((fast_tends hf).pow 2).const_mul (3*len N/2 * ‖lin q n‖^2)
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hc
    have hl := q.length
    refine squeeze_zero' ?_ ?_ hc
    · filter_upwards [eventually_ge_atTop 0] with t ht
      unfold X; positivity
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [X,← l.proj,mul_pow (Real.sqrt t),Real.sq_sqrt ht]
    have h := pow_le_pow_left₀ (norm_nonneg _) ((lin q n).le_opNorm (q.U u t)) 2
    rw [Real.norm_eq_abs,sq_abs,mul_pow] at h
    linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ t*(3*len N/2))]
  have h := tendsto_nhds_unique ha hh
  by_contra hz
  simp [Kdv.selected,hz] at h

end Kdv.Proof.NormalForm.Regime.Level
