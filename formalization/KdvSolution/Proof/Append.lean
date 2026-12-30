module

public import KdvSolution.Proof.Restart
public import KdvSolution.Proof.LocalWellposed

/-!
# Continuation and the uniform forcing comparison on adjacent windows
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {L T t R : ℝ} {hL : 0 < L} {u v f p q k : ℝ → H L ℝ} {g r : ℝ → ℝ}
  {x y : H L ℝ}

theorem duhamel_cont {𝕜 : Type} [RCLike 𝕜] {x : H L 𝕜} {u f : ℝ → H L 𝕜}
    (h : Duhamel (maximal hL 𝕜).S T x u f) : ContinuousOn u (Icc 0 T) :=
  ((maximal hL 𝕜).mild_cont _ h.1).congr ((duhamel_iff hL).mp h).2

theorem Semi.restart (hT : 0 ≤ T) (hR : 0 ≤ R) (h : Semi hL (T+R) x u f) :
    Semi hL R (u T) (shift T u) (shift T f) := by
  obtain ⟨v,hv,_,he⟩ := h.nonlin
  have hd := ((duhamel_split hL hT hR).mp h.eqn).2
  exact ⟨hd,shift T v,⟨duhamel_cont (hL:=hL) hd,((lp_append hT hR).mp hv.2.1).2,
    ((lp_append hT hR).mp hv.2.2.1).2,((ae_append hT hR).mp hv.2.2.2).2⟩,
    hd.1,((ae_append hT hR).mp he).2⟩

theorem Semi.join (hT : 0 ≤ T) (hR : 0 ≤ R)
    (h : Semi hL T x u f) (j : Semi hL R (u T) (shift T u) (shift T f)) :
    Semi hL (T+R) x u f := by
  have hd := (duhamel_split hL hT hR).mpr ⟨h.eqn,j.eqn⟩
  obtain ⟨v,hv,_,he⟩ := h.nonlin
  obtain ⟨w,hw,_,hk⟩ := j.nonlin
  let z := splice T v w
  have hl : v =ᵐ[interval T] z := ae_of_eqOn (splice_left v w T)
  have hr : w =ᵐ[interval R] shift T z := splice_right_ae v w T R
  have ha := hv.congr (show EqOn u u (Icc 0 T) from fun _ _ => rfl) hl
  have hb := hw.congr (show EqOn (shift T u) (shift T u) (Icc 0 R) from fun _ _ => rfl) hr
  have hc := duhamel_cont (hL:=hL) hd
  refine ⟨hd,z,⟨hc,mem2_closed hc,(lp_append hT hR).mpr ⟨ha.2.2.1,hb.2.2.1⟩,
    (ae_append hT hR).mpr ⟨ha.2.2.2,hb.2.2.2⟩⟩,hd.1,(ae_append hT hR).mpr ⟨?_,?_⟩⟩
  · filter_upwards [hl,he] with s hs h1
    rwa [← hs]
  · filter_upwards [hr,hk] with s hs h1
    change w s = z (T+s) at hs
    rw [← hs]
    exact h1

theorem Semi.paste (hT : 0 ≤ T) (hR : 0 ≤ R) (h : Semi hL T x u f) (j : Semi hL R (u T) p k) :
    Semi hL (T+R) x (splice T u p) (splice T f k) := by
  apply Semi.join hT hR
  · exact h.congr (splice_left _ _ _) (ae_of_eqOn (splice_left _ _ _))
  · have he : splice T u p T = u T := (splice_left u p T (right_mem_Icc.mpr hT)).symm
    rw [he]
    exact j.congr (splice_right u p (j.init hR).symm) (splice_right_ae f k T R)

theorem Semi.compare_append {C D : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    (h : Semi hL (T+R) x u f) (j : Semi hL (T+R) y p k)
    (h1 : (∫ s, ‖f s - k s‖ ∂interval T) ≤ C * ‖x-y‖)
    (h2 : (∫ s, ‖shift T f s - shift T k s‖ ∂interval R) ≤ D * ‖u T-p T‖) (hD : 0 ≤ D) :
    (∫ s, ‖f s - k s‖ ∂interval (T+R)) ≤ (C + D*(1+C)) * ‖x-y‖ := by
  have ht := le_add_of_nonneg_right (a:=T) hR
  have hb := (h.mono ht).distance (j.mono ht) (right_mem_Icc.mpr hT)
  have hu : ‖u T - p T‖ ≤ (1+C)*‖x-y‖ := by linarith
  have hi := (h.eqn.1.sub' j.eqn.1).norm
  rw [integral_append hT hR hi,add_mul,mul_assoc D]
  exact add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left hu hD))

end Kdv.Proof
