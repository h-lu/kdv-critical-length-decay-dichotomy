module

public import KdvSolution.Proof.TimeL2

/-!
# Closedness of the Dirichlet derivative and integration in the domain
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {L T t B : ℝ} {𝕜 : Type} [RCLike 𝕜] 
  {u a f v u' a' f' v' : ℝ → H L 𝕜} {g g' : ℝ → 𝕜} {x : H L 𝕜}


theorem dx_unique (hL : 0 < L) {p q r : H L 𝕜} (hp : ZeroEnds p q) (hq : ZeroEnds p r) :
    q = r :=
  (((zero_iff_edge hL.le).mp hp).unique hL ((zero_iff_edge hL.le).mp hq)).1

theorem zero_ends_limit (hL : 0 < L) {p q : ℕ → H L 𝕜} {x y : H L 𝕜}
    (hp : Tendsto p atTop (𝓝 x)) (hq : Tendsto q atTop (𝓝 y))
    (hz : ∀ n, ZeroEnds (p n) (q n)) : ZeroEnds x y := by
  have hi {t : ℝ} (ht : t ∈ Icc 0 L) := integral_lim_class (fun n => Lp.memLp (q n)) (v:=y) (by simpa using hq) ht
  constructor
  · obtain ⟨m,hm,h⟩ := (tendstoInMeasure_of_tendsto_Lp hp).exists_seq_tendsto_ae
    have ha : ∀ᵐ s ∂interval L, ∀ n, p n s = 0 + ∫ z, q n z ∂interval s :=
      ae_all_iff.mpr fun n => (hz n).1
    filter_upwards [ae_closed L,h,ha] with s hs hh he
    apply tendsto_nhds_unique hh
    exact ((tendsto_const_nhds.add (hi hs)).comp hm.tendsto_atTop).congr fun j => (he (m j)).symm
  · exact tendsto_nhds_unique (hi (right_mem_Icc.mpr hL.le))
      (tendsto_const_nhds.congr fun i => (hz i).2.symm)

theorem trace_unique (hL : 0 < L) (hT : 0 < T) (h : TraceOn T x u f g) (k : TraceOn T x u f g') :
    g =ᵐ[interval T] g' :=
  int_unique hT (h.1.integrable (by norm_num)) (k.1.integrable (by norm_num))
    fun t ht => graph_trace hL (h.2 t ht) (k.2 t ht)

theorem jet_integral (hL : 0 < L) (hu : Integrable u (interval T)) (ha : Integrable a (interval T))
    (hv : Integrable v (interval T)) (hg : Integrable g (interval T))
    (hj : ∀ᵐ t ∂interval T, KJet (u t) (a t) (v t) (g t)) :
    KJet (∫ s, u s ∂interval T) (∫ s, a s ∂interval T)
      (∫ s, v s ∂interval T) (∫ s, g s ∂interval T) := by
  have h := liftJet_spec hL (∫ s, u s - a s ∂interval T)
  rw [← ((maximal hL 𝕜).J 0).integral_comp_comm (hu.sub' ha),
    ← ((maximal hL 𝕜).B 0).integral_comp_comm (hu.sub' ha),
    ← (liftJet hL 𝕜).integral_comp_comm (hu.sub' ha),
    integral_congr_ae (hj.mono fun t ht => (jet_recovers hL ht).1),
    integral_congr_ae (hj.mono fun t ht => (jet_recovers hL ht).2.1),
    integral_congr_ae (hj.mono fun t ht => (jet_recovers hL ht).2.2),
    integral_pair hv hg] at h
  exact h

theorem DomainPath.integrated (hL : 0 < L) (hT : 0 ≤ T) (h : DomainPath T u a f v g) :
    KJet (∫ s, u s ∂interval T) (u T - u 0 - ∫ s, f s ∂interval T)
      (∫ s, v s ∂interval T) (∫ s, g s ∂interval T) := by
  have he := h.primitive.integral (right_mem_Icc.mpr hT)
  rw [integral_add (integral_closed h.gen) h.forcing] at he
  rw [← he,add_sub_cancel_right]
  exact jet_integral hL (integral_closed h.primitive.cont) (integral_closed h.gen)
    (integral_closed h.deriv) (integral_closed h.trace) ((ae_closed T).mono h.jet)

end Kdv.Proof
