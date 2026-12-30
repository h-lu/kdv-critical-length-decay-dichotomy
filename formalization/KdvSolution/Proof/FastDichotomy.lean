module

public import KdvSolution.Proof.ScaledNorm

/-!
# The exact graph criterion, forward invariance and two-sided slow rates
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm.Regime.Tracking


variable {N : ℕ} {T s t a b ε r C : ℝ} {u v : State N} {z : Z N} {w : Stable N}
  {q : NormalForm N}
variable {g : q.Regime T} (d : g.Tracking) {n : ℕ}

def c₀ := (Real.sqrt d.lowerK)⁻¹
theorem c₀_pos : 0 < d.c₀ := inv_pos.mpr (Real.sqrt_pos.mpr d.lowerK_pos)

def big := 6 + 2*d.C + 2*g.upperK
theorem big_pos : 0 < d.big := by
  have hp := d.germ.constant
  have h := g.upperK_pos
  unfold big
  positivity

theorem mixed (hu : ‖u‖ ≤ d.radius) (ht : 0 ≤ t) :
    ‖q.U u t‖ ≤ d.big * (scale t (gap d.γ u) + Real.exp (-rate T*t)*‖u‖) := by
  have hr := gap_nn d.γ u
  have hs := scale_nonneg ht hr
  have he : 0 ≤ Real.exp (-rate T*t)*‖u‖ := by positivity
  have hp := d.germ.constant
  have hh := g.upperK_pos
  rw [mul_add]
  rcases le_or_gt (t*gap d.γ u^2) 1 with h|h
  · have hl : gap d.γ u ≤ 2*scale t (gap d.γ u) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,scale_sq ht,mul_div_assoc',le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (gap d.γ u)),sq_nonneg (gap d.γ u)]
    apply (d.continuous_upper hu ht).trans
    have hk : 6 ≤ d.big := by unfold big; linarith
    exact add_le_add (by linarith [mul_le_mul_of_nonneg_right hk hs])
      (mul_le_mul_of_nonneg_right (by unfold big; linarith) he)
  have ht' : 0 < t := lt_of_le_of_ne ht (by intro h'; rw [← h',zero_mul] at h; norm_num at h)
  have hl : scale t ‖u‖ ≤ 2*scale t (gap d.γ u) := by
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr ht')
    linarith [scale_sqrt_upper ht ‖u‖,scale_sqrt_lower ht hr h.le]
  apply (g.upper (hu.trans d.radius_eps) ht).trans
  apply le_add_of_le_of_nonneg _ (mul_nonneg d.big_pos.le he)
  linarith [mul_le_mul_of_nonneg_left hl hh.le,
    mul_le_mul_of_nonneg_right (show 2*g.upperK ≤ d.big by unfold big; linarith) hs]

theorem slow (hu : ‖u‖ ≤ d.radius) (hx : ¬OnGraph d.γ u) : SlowRates (q.U u) :=
  slow_of_bounds ((gap_nn d.γ u).lt_of_ne (Ne.symm (mt gap_zero.mp hx)))
    d.c₀_pos g.upperK_pos (fun _ ht => d.lower hu ht)
      (fun _ ht => g.upper (hu.trans d.radius_eps) ht)

theorem iff_fast (hu : ‖u‖ ≤ d.radius) : OnGraph d.γ u ↔ Fast (q.U u) := by
  refine ⟨fun hx => ?_,fun hf => by_contra fun hx => slow_not_fast (d.slow hu hx) hf⟩
  have hc := d.germ.constant
  refine ⟨2*d.C*‖u‖+1,by positivity,rate T,rate_pos (g:=g),fun t ht => ?_⟩
  have he := d.continuous_upper hu ht
  rw [gap_zero.mpr hx] at he
  linarith [Real.exp_pos (-rate T*t)]

theorem transverse (hm : u ∈ M N) (hn : u ≠ 0) : ¬OnGraph d.γ u := by
  intro h
  let z : Z N := ⟨u,hm⟩
  change P N (z:State N) = d.γ (Q N (z:State N)) at h
  rw [P_self,Q_mode,d.germ.zero] at h
  exact hn (congrArg Subtype.val h)

theorem bounds : GraphBounds q.U d.γ d.radius d.c₀ d.big (rate T) := by
  refine ⟨d.radius_pos,d.c₀_pos,d.big_pos,rate_pos (g:=g),⟨d.r,d.radius_e.trans_lt d.graph,
    d.germ.analytic⟩,d.germ.zero,d.germ.deriv,fun u hu => ⟨?_,?_,d.iff_fast hu,d.slow hu,
      fun hm hn => d.transverse hm hn⟩⟩
  · intro t ht
    have hc := d.germ.constant
    have hh := g.upperK_pos
    exact ⟨(g.upper (hu.trans d.radius_eps) ht).trans
      (mul_le_mul_of_nonneg_right (by unfold big; linarith) (scale_nonneg ht (norm_nonneg _))),
      d.lower hu ht,d.mixed hu ht⟩
  intro hx t ht
  have hb : ‖q.U u t‖ ≤ d.radius := (flow_noninc q.length _ ht).trans hu
  exact ⟨hb,(d.iff_fast hb).mpr (fast_forward ((d.iff_fast hu).mp hx) ht)⟩

end Kdv.Proof.NormalForm.Regime.Tracking
