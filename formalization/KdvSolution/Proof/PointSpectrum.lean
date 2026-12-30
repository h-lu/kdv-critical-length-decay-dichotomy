module

public import KdvSolution.Proof.CriticalGaps
public import KdvSolution.Proof.Reconstruction

/-!
# The full imaginary point spectrum, including the diagonal standing wave
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {a : Pair}

def psiH (N : ℕ) (a : Pair) : H (len N) ℂ :=
  (mem2_closed (psi_cont N a).continuousOn).toLp _

theorem psiH_ae (N : ℕ) (a : Pair) : ⇑(psiH N a) =ᵐ[interval (len N)] ψ N a :=
  MemLp.coeFn_toLp _

theorem psiH_ne (ha : a ∈ pairs N) : psiH N a ≠ 0 := by
  intro he
  have hz : (∫ t, ψ N a t * conj (ψ N a t) ∂interval (len N)) = 0 := by
    have h := psiH_ae N a
    rw [he] at h
    apply integral_eq_zero_of_ae
    filter_upwards [h,Lp.coeFn_zero ℂ 2 (interval (len N))] with t ht hv
    rw [← ht,hv,Pi.zero_apply,zero_mul]
  rw [gram_self ha] at hz
  exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr
    (len_pos (N:=N) ⟨_,ha⟩).ne') hz

theorem standing_mode (ha : a ∈ pairs N) :
    Standing (len N) (freq N a) (ψ N a) (jet N a 1) (jet N a 2) := by
  rw [← jet_base]
  refine ⟨?_,(jet_initial N a).1,(jet_ends ha).1,(jet_initial N a).2,(jet_ends ha).2⟩
  intro t _
  exact ⟨(jet_deriv N a 0 t).hasDerivWithinAt,(jet_deriv N a 1 t).hasDerivWithinAt,
    (jet_third ha t).hasDerivWithinAt⟩

theorem psi_tone (ha : a ∈ pairs N) : Tone (freq N a) (psiH N a) := by
  have h := standing_mode ha
  exact ⟨_,h.sys.graph (psiH_ae N a) h.left h.right h.right' (len_pos (N:=N) ⟨_,ha⟩)⟩

theorem Tone.smul {L p : ℝ} (hL : 0 < L) {u : H L ℂ} (h : Tone p u) (c : ℂ) :
    Tone p (c • u) := by
  obtain ⟨τ,h⟩ := h
  have h1 := h.smul hL.le c
  rw [smul_comm] at h1
  exact ⟨_,h1⟩

theorem tone_iff (ha : a ∈ pairs N) {u : H (len N) ℂ} :
    Tone (freq N a) u ↔ ∃ d : ℂ, u = d • psiH N a := by
  have hL := len_pos (N:=N) ⟨_,ha⟩
  constructor
  · intro h
    obtain ⟨r,s,w,h1,he⟩ := h.classical hL
    have hk := standing_mode ha
    obtain ⟨d,hd⟩ := h1.proportional hL hk (hk.w_ne hL (psiH_ne ha) (psiH_ae N a))
    refine ⟨d,Lp.ext ?_⟩
    filter_upwards [he,ae_closed (len N),Lp.coeFn_smul d (psiH N a),psiH_ae N a]
      with t ht hs h2 h3
    rw [ht,hd t hs,h2,Pi.smul_apply,smul_eq_mul,h3]
  rintro ⟨d,rfl⟩
  exact (psi_tone ha).smul hL d

theorem normalized_mode (ha : a ∈ pairs N) : ∃ c : ℂ, c ≠ 0 ∧ ∀ t : ℝ,
    ψ N a t = c * (if a.1 = a.2 then (1-Real.cos t:ℂ) else ψ N a t) := by
  by_cases h : a.1 = a.2
  · obtain ⟨k,l⟩ := a
    change k=l at h
    subst l
    exact ⟨-2,by norm_num,fun t => by simpa only [ite_true] using diagonal_psi ha t⟩
  exact ⟨1,one_ne_zero,fun t => by simp [h]⟩

theorem spectrum (hN : Critical N) : Spectrum N := by
  have hL := len_pos hN
  refine ⟨fun p => ⟨?_,?_⟩,?_,fun p u v h hu => Tone.no_chain hL h hu⟩
  · intro hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨_,psiH_ne ha,psi_tone ha⟩
  · rintro ⟨u,hu,h⟩
    obtain ⟨M,_,hl,hp⟩ := Tone.critical hL hu h
    rwa [len_inj hl]
  intro a ha u
  obtain ⟨c,hc,he⟩ := normalized_mode ha
  change Tone (freq N a) u ↔ _
  rw [tone_iff ha]
  constructor
  · rintro ⟨d,rfl⟩
    refine ⟨d*c,?_⟩
    filter_upwards [psiH_ae N a,Lp.coeFn_smul d (psiH N a)] with s hs hd
    rw [hd,Pi.smul_apply,smul_eq_mul,hs,mul_assoc]
    exact congrArg (d * ·) (he s)
  rintro ⟨d,hd⟩
  refine ⟨d/c,Lp.ext ?_⟩
  filter_upwards [psiH_ae N a,Lp.coeFn_smul (d/c) (psiH N a),hd] with s hs h1 h2
  rw [h1,Pi.smul_apply,smul_eq_mul,hs,he,← mul_assoc,div_mul_cancel₀ _ hc,h2]

end Kdv.Proof
