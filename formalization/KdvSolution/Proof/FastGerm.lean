module

public import KdvSolution.Proof.GraphOrbit

/-!
# Local analytic graph of exponentially decaying trajectories
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {T ε r a b k C : ℝ} {γ : Stable N → Z N} {u v : State N}

def graphPoint (γ : Stable N → Z N) (v : Stable N) : State N :=
  (γ v:State N) + (v:State N)

structure FastGerm (h : Critical N) (T : ℝ) (γ : Stable N → Z N) (r C : ℝ) : Prop where
  period : GoodPeriod N T
  pos : 0 < r
  constant : 0 < C
  analytic : AnalyticOnNhd ℝ γ (Metric.ball 0 r)
  zero : γ 0 = 0
  deriv : HasFDerivAt γ (0 : Stable N →L[ℝ] Z N) 0
  small : ∀ w, ‖w‖ ≤ r → ‖γ w‖ ≤ ‖w‖
  estimate : ∀ w, ‖w‖ ≤ r → ∀ n : ℕ, ‖flow (len_pos h) (graphPoint γ w) (n*T)‖ ≤ C*η n*‖w‖

open FastGraph in
theorem fast_germ (h : Critical N) (hg : GoodPeriod N T) :
    ∃ γ r C, FastGerm h T γ r C := by
  obtain ⟨p,l,h0,ha,hd,hl,he⟩ := germ h hg
  obtain ⟨B,hB,hb⟩ := analytic_bound h0 ha
  let γ := center N T ∘ p
  have hγ : AnalyticAt ℝ γ 0 := ((center N T).analyticAt _).comp ha
  have hz : γ 0 = 0 := by
    change center N T (p 0) = _
    rw [h0]
    rfl
  have hdγ : HasFDerivAt γ 0 0 :=
    ((center N T).hasFDerivAt.comp 0 hd).congr_fderiv (ContinuousLinearMap.ext hl)
  have hs : ∀ᶠ v in 𝓝 (0:Stable N), ‖γ v‖ ≤ ‖v‖ := by
    have hh := hdγ.isLittleO.bound zero_lt_one
    simpa only [hz,zero_apply,sub_zero,one_mul] using hh
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hγ.eventually_analyticAt.and (hs.and (hb.and he)))
  refine ⟨γ,r,2*B,hg,hr,by positivity,
    fun _ hx => (hr' (Metric.ball_subset_closedBall hx)).1,hz,hdγ,?_,?_⟩
  · intro v hv
    exact (hr' (Metric.mem_closedBall.mpr (by rwa [dist_zero_right]))).2.1
  intro v hv n
  obtain ⟨h1,h2⟩ := (hr' (Metric.mem_closedBall.mpr
    (show dist v 0 ≤ r by rwa [dist_zero_right]))).2.2
  have h3 : graphPoint γ v = sample (p v) 0 := by
    rw [sample,h2.initial]
    rfl
  rw [h3,h2.orbit,norm_smul,Real.norm_of_nonneg (eta_pos n).le]
  calc
    _ ≤ η n * (2*(B*‖v‖)) := mul_le_mul_of_nonneg_left ((sample_bound _ n).trans
      (mul_le_mul_of_nonneg_left h1 (by norm_num))) (eta_pos n).le
    _ = _ := by ring

theorem graph_projection (γ : Stable N → Z N) (u : State N) :
    u - graphPoint γ (Q N u) = ((P N u - γ (Q N u):Z N):State N) := by
  rw [graphPoint,Submodule.coe_sub]
  nth_rw 1 [← PQ u]
  abel

theorem gap_eq (γ : Stable N → Z N) (u : State N) :
    gap γ u = ‖u - graphPoint γ (Q N u)‖ := by rw [graph_projection]; rfl

theorem gap_zero : gap γ u = 0 ↔ OnGraph γ u := by rw [gap,norm_eq_zero,sub_eq_zero]; rfl
theorem gap_nn (γ : Stable N → Z N) (u : State N) : 0 ≤ gap γ u := norm_nonneg _

namespace FastGerm
variable {h : Critical N}

theorem gap_upper (g : FastGerm h T γ r C) (hu : ‖u‖ ≤ r) : gap γ u ≤ 2 * ‖u‖ := by
  apply (norm_sub_le _ _).trans
  linarith [P_norm u,Q_norm u,g.small _ ((Q_norm u).trans hu)]

theorem close (g : FastGerm h T γ r C) (hu : ‖u‖ ≤ r) (n : ℕ) :
    ‖flow (len_pos h) (graphPoint γ (Q N u)) (n*T)‖ ≤ C*η n*‖u‖ :=
  (g.estimate _ ((Q_norm u).trans hu) n).trans
    (mul_le_mul_of_nonneg_left (Q_norm u) (mul_nonneg g.constant.le (eta_pos n).le))
end FastGerm

end Kdv.Proof
