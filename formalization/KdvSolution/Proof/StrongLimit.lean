module

public import KdvSolution.Proof.Yosida

/-!
# Uniform convergence on bounded time intervals for every datum
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.MD


variable {𝕜 : Type} {E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
  {A : E → E → Prop} (H : MD 𝕜 A)


theorem Y_cauchy (x : E) {T : ℝ} (hT : 0 ≤ T) :
    UniformCauchySeqOn (fun n t => H.Y n t x) atTop (Icc 0 T) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε he
  obtain ⟨u,hu⟩ := (H.J_dense 0).exists_dist_lt x (show 0 < ε/3 by positivity)
  let y := H.J 0 u
  have hc := (H.B_lim (H.J_graph 0 u)).cauchySeq
  obtain ⟨K,hK⟩ := Metric.cauchySeq_iff.mp hc (ε/3/(T+1)) (by positivity)
  refine ⟨K,?_⟩
  intro m hm n hn t ht
  have hmn : dist (H.B m y) (H.B n y) * (T+1) < ε/3 :=
    (lt_div_iff₀ (by positivity : 0 < T+1)).mp (hK m hm n hn)
  have h0 := H.Y_compare m n ht.1 y
  have h1 := mul_le_mul_of_nonneg_left (show t ≤ T+1 by linarith [ht.2])
    (dist_nonneg (x:=H.B m y) (y:=H.B n y))
  have h2 := H.Y_dist m ht.1 x y
  have h3 := H.Y_dist n ht.1 y x
  rw [dist_comm y x] at h3
  change dist x y < ε/3 at hu
  apply lt_of_le_of_lt (dist_triangle _ (H.Y m t y) _)
  apply lt_of_le_of_lt (add_le_add h2 (dist_triangle _ (H.Y n t y) _))
  linarith only [h3,hu,h1,h0,hmn]

theorem Y_exists (t : ℝ) (x : E) :
    ∃ z, Tendsto (fun n => H.Y n (max 0 t) x) atTop (𝓝 z) :=
  cauchySeq_tendsto_of_complete ((H.Y_cauchy x (le_max_left (0:ℝ) t)).cauchySeq
    (right_mem_Icc.mpr (le_max_left _ _)))

def orbit (t : ℝ) (x : E) : E := (H.Y_exists t x).choose

theorem orbit_eq (t : ℝ) (x : E) :
    Tendsto (fun n => H.Y n (max 0 t) x) atTop (𝓝 (H.orbit t x)) :=
  (H.Y_exists t x).choose_spec

theorem orbit_norm (t : ℝ) (x : E) : ‖H.orbit t x‖ ≤ ‖x‖ :=
  le_of_tendsto (H.orbit_eq t x).norm (Eventually.of_forall fun n =>
    H.Y_contract n (le_max_left 0 t) x)

def S (t : ℝ) : E →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := H.orbit t
      map_add' := fun x y => tendsto_nhds_unique (H.orbit_eq t (x+y)) (by
        simp_rw [map_add]
        exact (H.orbit_eq t x).add (H.orbit_eq t y))
      map_smul' := fun a x => tendsto_nhds_unique (H.orbit_eq t (a • x)) (by
        simp_rw [map_smul]
        exact (H.orbit_eq t x).const_smul a) }
    1 (fun x => by rw [one_mul]; exact H.orbit_norm _ _)

theorem Y_lim {t : ℝ} (ht : 0 ≤ t) (x : E) :
    Tendsto (fun n => H.Y n t x) atTop (𝓝 (H.S t x)) := by
  have e := H.orbit_eq t x
  rw [max_eq_right ht] at e
  exact e

theorem Y_lim_vary {t : ℝ} (ht : 0 ≤ t) {f : ℕ → E} {x : E}
    (hf : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun n => H.Y n t (f n)) atTop (𝓝 (H.S t x)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n =>
    (dist_triangle _ (H.Y n t x) _).trans (add_le_add (H.Y_dist n ht (f n) x) le_rfl)) ?_
  simpa using (tendsto_iff_dist_tendsto_zero.mp hf).add
    (tendsto_iff_dist_tendsto_zero.mp (H.Y_lim ht x))

theorem Y_uniform {T : ℝ} (hT : 0 ≤ T) (x : E) :
    TendstoUniformlyOn (fun n s => H.Y n s x) (fun s => H.S s x) atTop (Icc 0 T) :=
  (H.Y_cauchy x hT).tendstoUniformlyOn_of_tendsto fun _ ht => H.Y_lim ht.1 x

theorem S_zero (x : E) : H.S 0 x = x :=
  tendsto_nhds_unique (H.Y_lim le_rfl x) (by simp [Y_zero])

theorem S_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : E) :
    H.S (s+t) x = H.S s (H.S t x) :=
  tendsto_nhds_unique (H.Y_lim (add_nonneg hs ht) x) (by
    simp only [Y_add,mul_apply_eq_comp]
    exact H.Y_lim_vary hs (H.Y_lim ht x))

theorem S_contract (t : ℝ) (x : E) : ‖H.S t x‖ ≤ ‖x‖ := H.orbit_norm _ _

theorem S_contOn {T : ℝ} (hT : 0 ≤ T) (x : E) :
    ContinuousOn (fun s => H.S s x) (Icc 0 T) :=
  (H.Y_uniform hT x).continuousOn <| .of_forall fun n _ _ =>
    (H.Y_apply_deriv n x _).continuousAt.continuousWithinAt

theorem S_cont (x : E) : Continuous (fun t => H.S t x) := by
  rw [continuous_iff_continuousAt]
  intro t
  let f := fun u : ℝ => max 0 u
  have ht : 0 ≤ f t := le_max_left _ _
  have hf : Continuous f := continuous_const.max continuous_id
  have he : (fun t => H.S t x) = (fun t => H.S t x) ∘ f := by
    funext s
    exact tendsto_nhds_unique (H.orbit_eq s x) (H.Y_lim (le_max_left 0 s) x)
  rw [he]
  have hl : ∀ᶠ u in 𝓝 t, f u ∈ Icc (0:ℝ) (f t+1) := by
    filter_upwards [hf.continuousAt (gt_mem_nhds (show f t < f t+1 by linarith))] with u hu
    exact ⟨le_max_left _ _,le_of_lt hu⟩
  exact (H.S_contOn (by linarith : 0 ≤ f t+1) x (f t)
    ⟨ht,by linarith⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hf.continuousAt,hl⟩)

theorem S_J (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    H.S t (H.J n x) = H.J n (H.S t x) := by
  have he (m : ℕ) : H.Y m t (H.J n x) = H.J n (H.Y m t x) := by
    have hc : Commute (H.Y m t) (H.J n) := ((H.BJ_comm m n).smul_left t).exp_left
    exact DFunLike.congr_fun hc.eq x
  apply tendsto_nhds_unique (H.Y_lim ht (H.J n x))
  simp_rw [he]
  exact (H.J n).continuous.continuousAt.tendsto.comp (H.Y_lim ht x)

end Kdv.Proof.MD
