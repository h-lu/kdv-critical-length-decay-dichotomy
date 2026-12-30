module

public import KdvSolution.Proof.Classical

/-!
# Imaginary-axis eigenvectors, classical regularity and absence of Jordan chains
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {L p : ℝ} {u v w : H L ℂ}

def Tone (p : ℝ) (u : H L ℂ) := ∃ τ, Graph u ((-Complex.I * p) • u) τ

theorem skew_value (p : ℝ) (u : H L ℂ) :
    RCLike.re (inner ℂ u ((-Complex.I * p) • u)) = 0 := by
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
  change (-Complex.I * (p:ℂ) * (‖u‖:ℂ)^2).re = 0
  rw [← Complex.ofReal_pow]
  simp only [Complex.mul_re,Complex.neg_re,Complex.I_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero,neg_zero]

theorem Tone.graph (hL : 0 < L) (h : Tone p u) : Graph u ((-Complex.I * p) • u) 0 := by
  obtain ⟨τ,h⟩ := h
  obtain ⟨_,hh⟩ := (graph_jet hL.le).mp h
  have he := hh.energy hL.le
  rw [hilbert_re,skew_value] at he
  have hz : τ = 0 := norm_eq_zero.mp (by nlinarith)
  exact hz ▸ h

theorem Tone.no_chain (hL : 0 < L) (h : Tone p v)
    (hu : ∃ τ, Graph u ((-Complex.I * p) • u + v) τ) : v = 0 := by
  have hh (r : ℝ) : RCLike.re (inner ℂ u v) + r * ‖v‖ ^ 2 ≤ 0 := by
    let A := maximal hL ℂ
    have h1 : Forward (u + (r:ℂ) • v) ((-Complex.I * p) • (u + (r:ℂ) • v) + v) := by
      have h2 := A.add (show Forward u ((-Complex.I * p) • u + v) from hu)
        (A.smul r (show Forward v ((-Complex.I * p) • v) from h))
      rw [smul_add,smul_comm (-Complex.I * (p:ℂ)) (r:ℂ),add_right_comm]
      exact h2
    have he := A.diss h1
    rw [inner_add_right,map_add,skew_value,zero_add,inner_add_left,map_add,
      inner_smul_left,inner_self_eq_norm_sq_to_K] at he
    change _ + (conj (r:ℂ) * (‖v‖:ℂ)^2).re ≤ 0 at he
    rw [← Complex.ofReal_pow,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re] at he
    exact he
  by_contra hv
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have he := hh ((1 - RCLike.re (inner ℂ u v))/‖v‖^2)
  rw [div_mul_cancel₀ _ hn] at he
  linarith

/-- The scalar and its first two derivatives, with all four boundary values. -/
structure Standing (L p : ℝ) (r s w : ℝ → ℂ) : Prop where
  sys : System L p r s w
  left : r 0 = 0
  right : r L = 0
  left' : s 0 = 0
  right' : s L = 0

theorem Tone.classical (hL : 0 < L) (h : Tone p u) :
    ∃ r s w, Standing L p r s w ∧ ⇑u =ᵐ[interval L] r := by
  obtain ⟨v,hu,w,a,b,hv,hw⟩ := (graph_jet hL.le).mp (h.graph hL)
  obtain ⟨r,hr,eu,hr0,hr1⟩ := hu
  obtain ⟨s,hs,ev,hs0,hs1⟩ := hv
  obtain ⟨z,hz,ew,_⟩ := hw
  have hp : PrimitiveOn L z (fun t => Complex.I * p * r t - s t) := by
    apply hz.congr
    filter_upwards [Lp.coeFn_sub (-((-Complex.I * (p:ℂ)) • u)) v,
      Lp.coeFn_neg ((-Complex.I * (p:ℂ)) • u),Lp.coeFn_smul (-Complex.I * (p:ℂ)) u,
      eu,ev] with t ha hb hc he he'
    rw [ha,Pi.sub_apply,hb,Pi.neg_apply,hc,Pi.smul_apply,smul_eq_mul,he,he']
    ring
  refine ⟨r,s,z,⟨?_,hr0,hr1,hs0,hs1⟩,eu⟩
  intro t ht
  exact ⟨(hr.congr ev).deriv hs.cont ht,(hs.congr ew).deriv hz.cont ht,
    hp.deriv ((continuousOn_const.mul hr.cont).sub hs.cont) ht⟩

end Kdv.Proof
