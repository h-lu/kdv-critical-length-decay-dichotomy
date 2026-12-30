module

public import KdvSolution.Proof.WindowSizes

/-!
# Comparison after subtracting the free stable trajectory
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem quad_difference (B : E →L[ℝ] E →L[ℝ] F) (x y : E) :
    ‖B x x - B y y‖ ≤ ‖B‖ * (‖x‖ + ‖y‖) * ‖x-y‖ := by
  have he : B x x - B y y = B x (x-y) + B (x-y) y := by
    rw [map_sub,map_sub,sub_apply]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)).trans_eq ?_)
  ring

theorem subtract_free (B : E × F →L[ℝ] E × F →L[ℝ] F)
    {x y : E × F} {v : E} {a c e r : ℝ}
    (he : x.1 - y.1 = v) (hx : x.2 = B x x)
    (hh : ‖B‖ * (‖x‖ + ‖y‖) ≤ a * r)
    (hs : a * r ≤ 1/2) (hy : ‖y.2 - B y y‖ ≤ c * e) :
    ‖x-y-(v,0)‖ ≤ 2 * (a * (r * ‖v‖) + c * e) := by
  have ht : ‖x-y-(v,0)‖ = ‖x.2-y.2‖ := by
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Prod.fst_sub,Prod.snd_sub,he,sub_self,norm_zero,
      sub_zero,max_eq_right (norm_nonneg _)]
  have hp : ‖x-y‖ ≤ ‖x.2-y.2‖ + ‖v‖ := by
    have hh := norm_le_norm_sub_add (x-y) (v,(0:F))
    rw [ht,Prod.norm_def (v,(0:F)), norm_zero,max_eq_left (norm_nonneg _)] at hh
    exact hh
  have hu : 0 ≤ a * r := le_trans (by positivity) hh
  have hd : ‖x.2-y.2‖ ≤ a * r * (‖x.2-y.2‖ + ‖v‖) + c * e := by
    have eq : x.2-y.2 = (B x x - B y y) - (y.2 - B y y) := by rw [hx]; abel
    conv_lhs => rw [eq]
    exact (norm_sub_le _ _).trans (add_le_add ((quad_difference B x y).trans
      (mul_le_mul hh hp (norm_nonneg _) hu)) hy)
  rw [ht]
  linarith [mul_le_mul_of_nonneg_right hs (norm_nonneg (x.2-y.2))]
end

namespace NormalForm

variable {N : ℕ} (q : NormalForm N) {T : ℝ}

theorem input_error (hT : 0 < T) :
    ∃ r > 0, ∃ C > 0, ∀ {z : Z N} {A : ℝ} {y}, ∀ h : q.CenterPath T A z y,
      ∀ w : Stable N, ‖z‖ + ‖w‖ ≤ r →
      ‖input q.length hT (q.reassemble z w) - h.data - ((w:State N),0)‖ ≤ C * stepError z w := by
  let B := nonlinear q.length hT
  obtain ⟨r,hr,D,hD,hp⟩ := q.exact_size hT
  obtain ⟨L,hL,hl⟩ := q.lifted_size hT
  obtain ⟨c,hc,hd⟩ := q.discrepancy_size hT
  let a := (‖B‖+1)*(D+L)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨min (min r (1/2)) ((1/2)/a),by positivity,2 * (a+c),by positivity,?_⟩
  intro z A y h w hw
  obtain ⟨hw₁,hw₂⟩ := le_min_iff.mp hw
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hw₁
  have hz : ‖z‖ ≤ 1/2 := by linarith [norm_nonneg w]
  let X := input q.length hT (q.reassemble z w)
  have hb : ‖B‖ * (‖X‖ + ‖h.data‖) ≤ a * (‖z‖ + ‖w‖) := by
    unfold a
    rw [mul_assoc,add_mul D]
    apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
    exact add_le_add (hp z w h₁) ((hl h hz).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (norm_nonneg w)) hL.le))
  have he : X.1 - h.data.1 = (w:State N) := add_sub_cancel_left _ _
  refine (subtract_free B he (input_fixed q.length hT _) hb
    (by rw [mul_comm]; exact (le_div_iff₀ ha).mp hw₂) (hd h hz)).trans ?_
  change 2 * (a * ((‖z‖+‖w‖) * ‖w‖) + c * ‖z‖ ^ 4) ≤ _
  unfold stepError
  linarith [show 0 ≤ a*‖z‖^4 by positivity, show 0 ≤ c*((‖z‖+‖w‖)*‖w‖) by positivity]

end NormalForm

end Kdv.Proof
