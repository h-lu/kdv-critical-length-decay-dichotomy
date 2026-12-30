module

public import KdvSolution.Proof.LogSlope

/-!
# Almost-everywhere perturbation bound in logarithmic time
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N n : ℕ} {s t x C B L H : ℝ} {v : ℕ → Z N}

theorem LogMesh.EulerData.ae_error {f : Z N → Z N} (p : LogMesh.EulerData v f C B H)
    (hf : ContDiff ℝ 1 f) :
    ∃ A > 0, (∀ s ≥ 0, ‖LogMesh.interp v s‖ ≤ A) ∧
      ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))), ∃ d,
        HasDerivAt (LogMesh.interp v) d s ∧
        ‖d - f (LogMesh.interp v s)‖ ≤ A * Real.exp (-s/2) := by
  have hc := p.pos
  have hb := p.field
  have hh := p.size
  obtain ⟨k,hk⟩ := ball_lipschitz hf (H+2*(C+B))
  let D := 2*C+B+k*(2*(C+B))
  have hd : 0 < D := by unfold D; positivity
  refine ⟨max (H+2*(C+B)) (D*2),by positivity,?_,?_⟩
  · intro s hs
    obtain ⟨n,hn,ht⟩ := LogMesh.locate hs
    exact (p.segment_bound hn (Ico_subset_Icc_self ht)).trans (le_max_left _ _)
  filter_upwards [LogMesh.ae_segment] with s hs
  obtain ⟨n,hn,ht⟩ := hs
  have ht' := Ioo_subset_Icc_self ht
  have hv := hk.dist_le_mul (v n)
    (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith [p.nodes n]))
    (LogMesh.interp v s)
    (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact p.segment_bound hn ht'))
  rw [dist_eq_norm,dist_comm,dist_eq_norm] at hv
  refine ⟨_,LogMesh.deriv v hn ht,?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (f (v n)) _).trans
  apply (add_le_add (p.slope_error hn) (hv.trans (mul_le_mul_of_nonneg_left
    (p.near hn ht') k.coe_nonneg))).trans
  calc
    _ = D*(Real.sqrt n)⁻¹ := by unfold D; ring
    _ ≤ D*(2*Real.exp (-s/2)) := mul_le_mul_of_nonneg_left (LogMesh.decay_convert hn ht'.2) hd.le
    _ ≤ _ := by rw [← mul_assoc]; gcongr; exact le_max_right _ _

namespace NormalForm
theorem F_smooth (q : NormalForm N) : ContDiff ℝ 1 (F q.m) := by
  have h := q.k₃_smooth
  unfold F Kdv.dilate
  fun_prop

namespace Regime
variable {q : NormalForm N} {T : ℝ} (g : q.Regime T) {u : State N}

theorem euler_data (hu : ‖u‖ ≤ g.ε) :
    ∃ C B H, LogMesh.EulerData (g.vn u) (F q.m) C B H := by
  obtain ⟨C,hC,hc⟩ := g.euler
  obtain ⟨L,hL,hl⟩ := q.k₃.bound
  have hp := g.upperK_pos
  refine ⟨C,4*g.upperK+L*(4*g.upperK)^3,4*g.upperK,hC,by positivity,by positivity,
    g.vn_bounded hu,?_,hc u hu⟩
  intro n
  have h := g.vn_bounded hu n
  apply (norm_add_le _ _).trans
  unfold Kdv.dilate
  rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
  exact add_le_add (by linarith [norm_nonneg (g.vn u n)]) ((hl _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 3) hL.le))

theorem log_path (hu : ‖u‖ ≤ g.ε) : LogPath q.m q.Φ T g.r (q.U u) := by
  obtain ⟨C,B,H,h⟩ := g.euler_data hu
  obtain ⟨A,hA,hb,hd⟩ := h.ae_error q.F_smooth
  let K := max A (max C g.terminalK)
  have ha : A ≤ K := le_max_left _ _
  have hc : C ≤ K := (le_max_left C g.terminalK).trans (le_max_right _ _)
  have ht : g.terminalK ≤ K := (le_max_right C g.terminalK).trans (le_max_right _ _)
  refine ⟨g.zn u,g.wn u,g.θ u,g.vn u,LogMesh.interp (g.vn u),g.θ_zero _,?_,
    LogMesh.interpolates _,K,hA.trans_le ha,?_,fun s hs => (hb s hs).trans ha,?_⟩
  · intro n
    exact ⟨(g.sample_decomp hu n).1,(g.sample_decomp hu n).2,g.θ_succ u n,rfl⟩
  · intro n hn
    refine ⟨(h.diff n hn).trans (div_le_div_of_nonneg_right hc (by positivity)),fun s hs => ?_⟩
    exact (g.terminal hu hn (Ico_subset_Icc_self hs)).trans
      (div_le_div_of_nonneg_right ht (by positivity))
  filter_upwards [hd] with s hs
  obtain ⟨d,h₁,h₂⟩ := hs
  exact ⟨d,h₁,h₂.trans (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)⟩
end Regime
end NormalForm

end Kdv.Proof
