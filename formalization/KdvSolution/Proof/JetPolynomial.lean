module

public import KdvSolution.Proof.Corrector
public import KdvSolution.Proof.SpatialProduct
public import KdvSolution.Proof.TraceMaps
public import KdvSolution.Proof.ClosedGraph

/-!
# Weak spatial derivatives, symmetric forcing and boundary traces of polynomials
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {t s T : ℝ}
variable {F G : Z N → State N} {k : ℕ}

variable {L : ℝ}

def symFlux (hL : 0 < L) : H L ℝ →L[ℝ] H L ℝ →L[ℝ] H L ℝ :=
  (2:ℝ)⁻¹ • (flux hL + (flux hL).flip)

theorem symFlux_apply (hL : 0 < L) (v w : H L ℝ) :
    symFlux hL v w = (2:ℝ)⁻¹ • (flux hL v w + flux hL w v) := rfl

theorem symFlux_comm (hL : 0 < L) (v w : H L ℝ) :
    symFlux hL v w = symFlux hL w v := by
  rw [symFlux_apply,symFlux_apply,add_comm]

theorem symFlux_self (hL : 0 < L) (v : H L ℝ) :
    symFlux hL v v = flux hL v v := by
  rw [symFlux_apply,← two_smul ℝ,inv_smul_smul₀ two_ne_zero]

theorem produces (hL : 0 < L) {u x v y : H L ℝ} (hu : ZeroEnds u v) (hx : ZeroEnds x y) :
    Bilinear u x (symFlux hL v y) := by
  refine ⟨v,y,hu,hx,?_⟩
  rw [symFlux_apply]
  filter_upwards [flux_ae hL hu y,flux_ae hL hx v,
    Lp.coeFn_smul ((2:ℝ)⁻¹) (flux hL v y + flux hL y v),
    Lp.coeFn_add (flux hL v y) (flux hL y v)] with s h₁ h₂ h₃ h₄
  rw [h₃,Pi.smul_apply,smul_eq_mul,h₄,Pi.add_apply,h₁,h₂]
  ring

theorem bilin_unique {𝕜 : Type} [RCLike 𝕜] (hL : 0 < L) {u v f g : H L 𝕜}
    (h : Bilinear u v f) (k : Bilinear u v g) : f = g := by
  obtain ⟨x,y,hx,hy,hf⟩ := h
  obtain ⟨a,b,ha,hb,hg⟩ := k
  obtain rfl := dx_unique hL hx ha
  obtain rfl := dx_unique hL hy hb
  apply Lp.ext
  filter_upwards [hf,hg] with z hz hw
  exact hz.trans hw.symm

theorem poly_jet (h : Critical N) (hF : Homogeneous k F) (hG : Homogeneous k G)
    (hg : ∀ z, Forward (F z) (G z)) :
    ∃ v τ, Homogeneous k v ∧ Homogeneous k τ ∧ ∀ z, KJet (F z) (G z) (v z) (τ z) := by
  have hL := len_pos h
  let J := liftJet hL ℝ
  have hd := (hF.sub hG).post J
  refine ⟨_,_,hd.post (.fst ℝ (State N) ℝ),hd.post (.snd ℝ (State N) ℝ),fun z => ?_⟩
  obtain ⟨v,τ,hv⟩ := forward_jet hL.le (hg z)
  change KJet _ _ (J (F z - G z)).1 (J (F z - G z)).2
  rw [(jet_recovers hL hv).2.2]
  exact hv

theorem poly_solution (h : Critical N) (hk : 0 < k) (hF : Homogeneous (k+1) F) :
    ∃ (K : Z N → Z N) (H v : Z N → State N) (τ : Z N → ℝ),
      Homogeneous (k+1) K ∧ Homogeneous (k+1) H ∧ Homogeneous (k+1) v ∧
      Homogeneous (k+1) τ ∧ Homological F K H τ ∧
      (∀ z, KJet (H z) (rhs F H z) (v z) (τ z)) := by
  obtain ⟨T,hg⟩ := good h
  have hK := mean_hom h hF
  have hH := corrector_hom h T hF
  obtain ⟨v,τ,hv,hτ,hs⟩ := poly_jet h hH (rhs_hom h hk hF hH) (corrector_graph h hg hF)
  exact ⟨_,_,v,τ,hK,hH,hv,hτ,⟨hF.cont,hK.cont,hH.diff,hτ.cont,fun z =>
    ⟨rfl,corrector_mean h T hF z,(hs z).graph (len_pos h).le⟩⟩,hs⟩

end Kdv.Proof
