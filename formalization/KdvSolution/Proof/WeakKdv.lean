module

public import KdvSolution.Proof.Edges

/-!
# The forward KdV operator with its left trace and first derivative
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {L : ℝ} {𝕜 : Type} [RCLike 𝕜]
  {u v w z g p q : H L 𝕜} {a b c d τ σ : 𝕜}


/-- A version of the frozen graph retaining its first derivative as a coordinate. -/
def KJet (u g v : H L 𝕜) (τ : 𝕜) : Prop :=
  Edge u v 0 0 ∧ ∃ w a b, Edge v w τ 0 ∧ Edge w (-g-v) a b

def Forward (u g : H L 𝕜) : Prop := ∃ τ, Graph u g τ

theorem graph_jet (hL : 0 ≤ L) : Graph u g τ ↔ ∃ v, KJet u g v τ := by
  constructor
  · rintro ⟨v,w,a,hu,hv,hb,hw⟩
    exact ⟨v,(zero_iff_edge hL).mp hu,w,a,_,(edge_iff hL).mpr ⟨hv,hb⟩,
      (edge_iff hL).mpr ⟨hw,rfl⟩⟩
  rintro ⟨v,hu,w,a,b,hv,hw⟩
  have hv' := (edge_iff hL).mp hv
  exact ⟨v,w,a,(zero_iff_edge hL).mpr hu,hv'.1,hv'.2,((edge_iff hL).mp hw).1⟩

theorem KJet.graph (hL : 0 ≤ L) (h : KJet u g v τ) : Graph u g τ :=
  (graph_jet hL).mpr ⟨v,h⟩

theorem KJet.unique (hL : 0 < L) (h : KJet u g v τ) (k : KJet u p q σ) :
    v = q ∧ τ = σ ∧ g = p := by
  obtain ⟨hu,w,a,b,hv,hw⟩ := h
  obtain ⟨hu',w',a',b',hv',hw'⟩ := k
  obtain rfl := (hu.unique hL hu').1
  obtain ⟨rfl,rfl,_⟩ := hv.unique hL hv'
  have he := (hw.unique hL hw').1
  exact ⟨rfl,rfl,neg_injective (sub_left_inj.mp he)⟩

theorem graph_trace (hL : 0 < L) (h : Graph u g τ) (k : Graph u p σ) : τ = σ := by
  obtain ⟨v,hv⟩ := (graph_jet hL.le).mp h
  obtain ⟨q,hq⟩ := (graph_jet hL.le).mp k
  exact (hv.unique hL hq).2.1

theorem kjet_zero (L : ℝ) (𝕜 : Type) [RCLike 𝕜] : KJet (0 : H L 𝕜) 0 0 0 := by
  have h := edge_zero L 𝕜
  exact ⟨h,0,0,0,h,by simpa using h⟩

theorem KJet.add (h : KJet u g v τ) (k : KJet z p q σ) :
    KJet (u+z) (g+p) (v+q) (τ+σ) := by
  obtain ⟨hu,w,a,b,hv,hw⟩ := h
  obtain ⟨hu',w',a',b',hv',hw'⟩ := k
  refine ⟨by simpa using hu.add hu',w+w',a+a',b+b',by simpa using hv.add hv',?_⟩
  rw [show -(g+p)-(v+q) = (-g-v)+(-p-q) by abel]
  exact hw.add hw'

theorem KJet.smul (h : KJet u g v τ) (r : 𝕜) : KJet (r•u) (r•g) (r•v) (r•τ) := by
  obtain ⟨hu,w,a,b,hv,hw⟩ := h
  refine ⟨by simpa using hu.smul r,r•w,r•a,r•b,by simpa using hv.smul r,?_⟩
  simpa only [smul_sub,smul_neg] using hw.smul r

theorem KJet.sub (h : KJet u g v τ) (k : KJet z p q σ) :
    KJet (u-z) (g-p) (v-q) (τ-σ) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (k.smul (-1))

theorem KJet.smul_real (h : KJet u g v τ) (r : ℝ) : KJet (r•u) (r•g) (r•v) (r•τ) := by
  simp only [RCLike.real_smul_eq_coe_smul (K:=𝕜)]
  exact h.smul _

theorem KJet.energy (hL : 0 ≤ L) (h : KJet u g v τ) :
    2 * inner ℝ u g = -‖τ‖ ^ 2 := by
  obtain ⟨hu,w,a,b,hv,hw⟩ := h
  have hu' := hu.energy hL
  have hv' := hv.energy hL
  have h1 := hu.parts hL hw
  simp only [inner_sub_right,inner_neg_right,inner_zero_left,norm_zero] at h1 hu' hv'
  linarith

theorem KJet.diss (hL : 0 ≤ L) (h : KJet u g v τ) :
    RCLike.re (inner 𝕜 u g) ≤ 0 := by
  rw [← hilbert_re]
  linarith [h.energy hL,sq_nonneg ‖τ‖]

end Kdv.Proof
