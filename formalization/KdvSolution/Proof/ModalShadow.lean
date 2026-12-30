module

public import KdvSolution.Proof.SpinTangent

/-!
# Passage of a rotating asymptotic to the original orthogonal projections
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {u : ℝ → State N} {v : ℝ → Z N} {a : Pair} {x y : ℝ}

theorem X_cont (N : ℕ) : Continuous (X (N := N)) :=
  continuous_const.mul ((standing N).continuous.pow 2)

theorem Y_cont (N : ℕ) (a : Pair) : Continuous (fun z : Z N => Y z a) :=
  continuous_const.mul ((oscillating N a).continuous.norm.pow 2)

theorem X_scale (z : Z N) {t : ℝ} (ht : 0 ≤ t) :
    X (Real.sqrt t • z) = t * X z := by
  change 3 * len N / 2 * (standing N (Real.sqrt t • z))^2 = t * (3*len N/2*(standing N z)^2)
  rw [map_smul,smul_eq_mul,mul_pow,Real.sq_sqrt ht]
  ring

theorem Y_scale (a : Pair) (z : Z N) {t : ℝ} (ht : 0 ≤ t) :
    Y (Real.sqrt t • z) a = t * Y z a := by
  change 12 * len N * ‖oscillating N a (Real.sqrt t • z)‖^2 =
    t * (12*len N*‖oscillating N a z‖^2)
  rw [map_smul,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt ht]
  ring

theorem Y_rotate (ha : a ∈ positive N) (s : ℝ) (z : Z N) : Y (R s z) a = Y z a := by
  have hm : ‖turn N a s‖ = 1 := by
    rw [turn,Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  rw [Y,Y,amp_rotate ha,norm_mul,hm,one_mul]

structure Shadow (u : ℝ → State N) (v : ℝ → Z N) : Prop where
  critical : Critical N
  bounded : ∃ M, ∀ t, ‖v t‖ ≤ M
  close : ∃ θ : ℝ → ℝ, Tendsto (fun t =>
    Real.sqrt t • u t - (R (θ t) (v t) : State N)) atTop (𝓝 0)

namespace Shadow

theorem observable (h : Shadow u v) (G : Z N → ℝ) (hc : Continuous G)
    (he : ∀ s z, G (R s z) = G z) (hs : ∀ t ≥ 0, ∀ z, G (Real.sqrt t • z) = t*G z) :
    Tendsto (fun t => t*G (P N (u t)) - G (v t)) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := h.bounded
  obtain ⟨θ,hθ⟩ := h.close
  let f (t : ℝ) := Real.sqrt t • P N (u t)
  let g (t : ℝ) := R (θ t) (v t)
  have hg (t : ℝ) : ‖g t‖ ≤ M := (norm_rotate h.critical _ _).le.trans (hM t)
  have hf : Tendsto (fun t => f t - g t) atTop (𝓝 0) := by
    simpa only [Function.comp_def,map_zero,map_sub,map_smul,P_self] using!
      ((P N).continuous.tendsto _).comp hθ
  have hu := (isCompact_closedBall (0 : Z N) (M+1)).uniformContinuousOn_of_continuous
    hc.continuousOn
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [Metric.tendsto_nhds.mp hf _ (lt_min hδ zero_lt_one),eventually_ge_atTop 0]
    with t ht ht'
  rw [dist_zero_right,lt_min_iff] at ht
  have ha : f t ∈ Metric.closedBall 0 (M+1) := Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]
    linarith [norm_le_norm_sub_add (f t) (g t), hg t, ht.2])
  have hb : g t ∈ Metric.closedBall 0 (M+1) := Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]; linarith [hg t])
  have hh := hd _ ha _ hb (by rw [dist_eq_norm]; exact ht.1)
  unfold f g at hh
  rw [hs _ ht',he,dist_eq_norm] at hh
  rwa [dist_zero_right]

theorem stationary (h : Shadow u v) :
    Tendsto (fun t => t*X (P N (u t)) - X (v t)) atTop (𝓝 0) :=
  h.observable X (X_cont N) (fun s z => by rw [X,X,c_rotate h.critical])
    (fun _ ht z => X_scale z ht)

theorem plane (h : Shadow u v) (ha : a ∈ positive N) :
    Tendsto (fun t => t*Y (P N (u t)) a - Y (v t) a) atTop (𝓝 0) :=
  h.observable (fun z => Y z a) (Y_cont N a) (Y_rotate ha) fun _ ht z => Y_scale a z ht

theorem norm (h : Shadow u v) :
    Tendsto (fun t => Real.sqrt t * ‖u t‖ - ‖v t‖) atTop (𝓝 0) := by
  obtain ⟨θ,hθ⟩ := h.close
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_zero_iff_norm_tendsto_zero.mp hθ)
  intro t
  have he := abs_norm_sub_norm_le (Real.sqrt t • u t) (R (θ t) (v t) : State N)
  rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),Submodule.norm_coe,
    norm_rotate h.critical] at he
  exact he

end Shadow

end Kdv.Proof
