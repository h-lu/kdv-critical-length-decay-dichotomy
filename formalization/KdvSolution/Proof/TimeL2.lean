module

public import KdvSolution.Proof.WindowBounds

/-!
# L² limits on all shorter intervals and convergence of indefinite integrals
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {T t : ℝ} {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {p : ℝ → E} {q : ℝ → F}

theorem restrict_bound (hp : MemLp p 2 (interval T)) (ht : t ≤ T) :
    ‖(hp.mono_measure (small_interval ht)).toLp p‖ ≤ ‖hp.toLp p‖ := by
  rw [Lp.norm_toLp,Lp.norm_toLp]
  exact ENNReal.toReal_mono hp.eLpNorm_ne_top (eLpNorm_mono_measure p (small_interval ht))

theorem pack_lim {p : ℕ → ℝ → E} {q : ℝ → E}
    (hp : ∀ n, MemLp (p n) 2 (interval T)) (hq : MemLp q 2 (interval T))
    (ht : t ≤ T) (h : Tendsto (fun n => (hp n).toLp _) atTop (𝓝 (hq.toLp _))) :
    Tendsto (fun n => ((hp n).mono_measure (small_interval ht)).toLp _)
      atTop (𝓝 ((hq.mono_measure (small_interval ht)).toLp _)) := by
  rw [tendsto_iff_dist_tendsto_zero] at *
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h
  rw [dist_eq_norm,dist_eq_norm,← MemLp.toLp_sub,← MemLp.toLp_sub]
  exact restrict_bound ((hp n).sub hq) ht

theorem pack_ae {p : ℕ → ℝ → E} (hp : ∀ n, MemLp (p n) 2 (interval T))
    {v : Lp E 2 (interval T)} (h : Tendsto (fun n => (hp n).toLp _) atTop (𝓝 v)) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ᵐ s ∂interval T, Tendsto (fun n => p (m n) s) atTop (𝓝 (v s)) := by
  obtain ⟨m,hm,he⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  refine ⟨m,hm,?_⟩
  filter_upwards [he, ae_all_iff.mpr (fun n => (hp n).coeFn_toLp)] with t ht ha
  exact ht.congr fun i => ha (m i)

variable [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]

theorem product_norm_bound (hp : MemLp p 2 (interval T)) (hq : MemLp q 2 (interval T)) :
    (∫ s, ‖p s‖ * ‖q s‖ ∂interval T) ≤ ‖hp.toLp _‖ * ‖hq.toLp _‖ := by
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun s => norm_nonneg (p s)) (.of_forall fun s => norm_nonneg (q s))
    (by simpa using hp.norm) (by simpa using hq.norm)
  simpa only [Real.rpow_two,← Real.sqrt_eq_rpow,← pack_sq hp,← pack_sq hq,
    Real.sqrt_sq (norm_nonneg _)] using hh

theorem l1_l2 (ht : 0 ≤ T) (hp : MemLp p 2 (interval T)) :
    (∫ s, ‖p s‖ ∂interval T) ≤ √T * ‖hp.toLp _‖ := by
  have hc : MemLp (fun _ => (1:ℝ)) 2 (interval T) := memLp_const _
  have he : ‖hc.toLp _‖ = √T := by
    rw [← Real.sqrt_sq (norm_nonneg _),pack_sq,as_intervalIntegral ht,intervalIntegral.integral_const]
    simp
  simpa only [he,norm_one,one_mul] using product_norm_bound hc hp

theorem short_l1_l2 (hp : MemLp p 2 (interval T)) (ht : t ∈ Icc 0 T) :
    (∫ s, ‖p s‖ ∂interval t) ≤ √t * ‖hp.toLp _‖ :=
  (l1_l2 ht.1 (hp.mono_measure (small_interval ht.2))).trans
    (mul_le_mul_of_nonneg_left (restrict_bound hp ht.2) (Real.sqrt_nonneg _))

theorem integral_lim {r : ℕ → ℝ → E} (hr : ∀ n, MemLp (r n) 2 (interval T))
    {p : ℝ → E} (hp : MemLp p 2 (interval T))
    (h : Tendsto (fun n => (hr n).toLp _) atTop (𝓝 (hp.toLp _))) (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => ∫ s, r n s ∂interval t) atTop (𝓝 (∫ s, p s ∂interval t)) := by
  rw [tendsto_iff_dist_tendsto_zero] at *
  have h0 := h.const_mul (√t)
  rw [mul_zero] at h0
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h0
  have hi (p : ℝ → E) (h : MemLp p 2 (interval T)) :=
    (h.mono_measure (small_interval ht.2)).integrable (by norm_num)
  rw [dist_eq_norm,dist_eq_norm,← integral_sub (hi _ (hr n)) (hi _ hp),← MemLp.toLp_sub]
  exact (norm_integral_le_integral_norm _).trans (short_l1_l2 ((hr n).sub hp) ht)

theorem integral_lim_class {r : ℕ → ℝ → E} (hr : ∀ n, MemLp (r n) 2 (interval T))
    {v : Lp E 2 (interval T)} (h : Tendsto (fun n => (hr n).toLp _) atTop (𝓝 v))
    (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => ∫ s, r n s ∂interval t) atTop (𝓝 (∫ s, v s ∂interval t)) :=
  integral_lim hr (Lp.memLp v) (by simpa using h) ht

theorem square_lim {r : ℕ → ℝ → E} (hr : ∀ n, MemLp (r n) 2 (interval T))
    {v : Lp E 2 (interval T)} (h : Tendsto (fun n => (hr n).toLp _) atTop (𝓝 v))
    (ht : t ≤ T) :
    Tendsto (fun n => ∫ s, ‖r n s‖ ^ 2 ∂interval t) atTop (𝓝 (∫ s, ‖v s‖ ^ 2 ∂interval t)) := by
  have hh := (pack_lim hr (Lp.memLp v) ht (by simpa using h)).norm.pow 2
  simpa only [pack_sq] using hh

end Kdv.Proof
