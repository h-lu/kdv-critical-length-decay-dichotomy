module

public import KdvSolution.Proof.Semilinear
public import KdvSolution.Proof.QuadraticFixed

/-!
# Uniform existence and uniqueness in the entire energy class on short intervals
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {L T t R : ℝ} {hL : 0 < L} {u v f p q k : ℝ → H L ℝ} {g r : ℝ → ℝ}
  {x y : H L ℝ}

def Short (hL : 0 < L) (R δ : ℝ) :=
  ∀ {T : ℝ} (hT : 0 < T), T ≤ δ → ‖nonlinear hL hT‖ * R ≤ 1/4

theorem short_exists (hL : 0 < L) (hR : 0 < R) : ∃ δ > 0, Short hL R δ := by
  let d := dBound L
  have hd : 0 < d := by unfold d dBound; positivity
  let ε := (8*d*d*R)⁻¹
  have he : 0 < ε := by unfold ε; positivity
  let F (s : ℝ) := (ε*d + ε⁻¹ * (2 * √s)) * d * R
  have hF : Continuous F := by unfold F; fun_prop
  have hz : F 0 < 1/4 := by
    have h0 : F 0 = 1/8 := by
      simp only [F,Real.sqrt_zero,mul_zero,add_zero]
      unfold ε
      field_simp
    rw [h0]
    norm_num
  obtain ⟨δ,hδ,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hF.tendsto 0) (gt_mem_nhds hz))
  refine ⟨min 1 δ,lt_min zero_lt_one hδ,?_⟩
  intro s hs ht
  obtain ⟨h1,h2⟩ := le_min_iff.mp ht
  have hb : s ∈ Metric.closedBall (0:ℝ) δ := by
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_pos hs]
    exact h2
  exact (mul_le_mul_of_nonneg_right (op_bound hL hs h1 he) hR.le).trans (le_of_lt (h hb))

theorem short_existence (hL : 0 < L) (hT : 0 < T) (hx : ‖x‖ ≤ R)
    (hs : Short hL R T) : ∃ u f, Semi hL T x u f := by
  obtain ⟨b,_,he⟩ := solve_quadratic (nonlinear hL hT) (hs hT le_rfl) hx
  exact ⟨_,_,Semi.of_fixed hL hT (p:=(x,b)) he⟩

theorem Short.mono {δ : ℝ} (h : Short hL R δ) (ht : T ≤ δ) : Short hL R T :=
  fun hb hh => h hb (hh.trans ht)

theorem Semi.short_bound (h : Semi hL T x u f) (hT : 0 < T) (hR : 0 < R) (hx : ‖x‖ ≤ R)
    (hs : Short hL R T) : ‖h.data.2‖ ≤ R := by
  let M := fun s => ∫ z, ‖f z‖ ∂interval s
  have hc : ContinuousOn M (Icc 0 T) := primitive_cont h.eqn.1.norm hT.le
  have h0 : M 0 = 0 := integral_0 _
  have he (t : ℝ) (ht : t ≤ T) : ‖(h.mono ht).data.2‖ = M t :=
    L1.norm_of_fun_eq_integral_norm (h.mono ht).eqn.1
  change ‖(h.mono le_rfl).data.2‖ ≤ R
  rw [he T le_rfl]
  by_contra! hn
  obtain ⟨t,ht,het⟩ := intermediate_value_Icc hT.le hc
    (show R ∈ Icc (M 0) (M T) from ⟨h0.trans_le hR.le,hn.le⟩)
  have hp : 0 < t := lt_of_le_of_ne ht.1 (by intro h'; subst t; linarith)
  have hb : ‖(h.mono ht.2).data.2‖ = R := (he t ht.2).trans het
  have hd : ‖(h.mono ht.2).data‖ ≤ R := max_le hx hb.le
  have hh := quadratic_small (nonlinear hL hp) (hs hp ht.2) hd
  rw [← (h.mono ht.2).fixed hp,hb] at hh
  linarith

theorem Semi.diff_cost (h : Semi hL T x u f) (j : Semi hL T y p k) :
    ‖h.data.2 - j.data.2‖ = ∫ t, ‖f t - k t‖ ∂interval T := by
  change ‖h.eqn.1.toL1 _ - j.eqn.1.toL1 _‖ = _
  rw [← Integrable.toL1_sub,L1.norm_of_fun_eq_integral_norm]
  rfl

theorem Semi.short_compare (h : Semi hL T x u f) (j : Semi hL T y p k)
    (hT : 0 < T) (hR : 0 < R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hs : Short hL R T) :
    (∫ t, ‖f t - k t‖ ∂interval T) ≤ ‖x-y‖ := by
  rw [← h.diff_cost j]
  exact quadratic_compare _ (hs hT le_rfl) hx hy (h.short_bound hT hR hx hs)
    (j.short_bound hT hR hy hs) (h.fixed hT) (j.fixed hT)

theorem Semi.distance (h : Semi hL T x u f) (j : Semi hL T y p k) (ht : t ∈ Icc 0 T) :
    ‖u t - p t‖ ≤ ‖x-y‖ + ∫ s, ‖f s - k s‖ ∂interval T := by
  let A := maximal hL ℝ
  have hu := h.eqn.unique (mild_duhamel hL _ h.eqn.1) .rfl
  have hp := j.eqn.unique (mild_duhamel hL _ j.eqn.1) .rfl
  rw [hu ht,hp ht,A.mild_sub _ _ h.eqn.1 j.eqn.1 ht.2]
  exact A.mild_bound _ (h.eqn.1.sub j.eqn.1) ht.2

end Kdv.Proof
