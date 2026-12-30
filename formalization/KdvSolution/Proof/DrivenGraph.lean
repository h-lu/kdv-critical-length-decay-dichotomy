module

public import KdvSolution.Proof.SpatialJet

/-!
# Spatial inhomogeneous equations and the actual generator graph
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {L p : ℝ} {u v w f : ℝ → ℂ} {g : ℂ}

def Driven (L p : ℝ) (f : ℝ → ℂ) (g : ℂ) : Prop :=
  ∃ x b : H L ℂ, ⇑b =ᵐ[interval L] f ∧ Graph x ((-Complex.I*p) • x - b) g

theorem driven_of_within (hL : 0 < L) (hc : Continuous f)
    (h : ∀ x ∈ Icc 0 L, HasDerivWithinAt u (v x) (Icc 0 L) x ∧
      HasDerivWithinAt v (w x) (Icc 0 L) x ∧
      HasDerivWithinAt w (Complex.I*p*u x - v x + f x) (Icc 0 L) x)
    (h₀ : u 0 = 0) (h₁ : u L = 0) (h₂ : v L = 0) (h₃ : v 0 = g) :
    Driven L p f g := by
  have cu : ContinuousOn u (Icc 0 L) := fun t ht => (h t ht).1.continuousWithinAt
  have cv : ContinuousOn v (Icc 0 L) := fun t ht => (h t ht).2.1.continuousWithinAt
  have cw : ContinuousOn w (Icc 0 L) := fun t ht => (h t ht).2.2.continuousWithinAt
  let a := (mem2_closed cu).toLp u
  let b := (mem2_closed (L:=L) hc.continuousOn).toLp f
  let c := (mem2_closed cv).toLp v
  let d := (mem2_closed cw).toLp w
  have ha : ⇑a =ᵐ[interval L] u := (mem2_closed cu).coeFn_toLp
  have hb : ⇑b =ᵐ[interval L] f := (mem2_closed hc.continuousOn).coeFn_toLp
  have hd : ⇑d =ᵐ[interval L] w := (mem2_closed cw).coeFn_toLp
  have he : ⇑c =ᵐ[interval L] v := (mem2_closed cv).coeFn_toLp
  have p₁ := primitive_of_within (fun t ht => (h t ht).1) cv
  have p₂ := primitive_of_within (fun t ht => (h t ht).2.1) cw
  have p₃ := primitive_of_within (fun t ht => (h t ht).2.2)
    (((continuousOn_const.mul cu).sub cv).add hc.continuousOn)
  refine ⟨a,b,hb,(graph_jet hL.le).mpr ⟨c,⟨u,p₁.congr he.symm,ha,h₀,h₁⟩,d,w 0,w L,
    ⟨v,p₂.congr hd.symm,he,h₃,h₂⟩,w,p₃.congr ?_,hd,rfl,rfl⟩⟩
  let z := (-Complex.I*(p:ℂ)) • a
  filter_upwards [Lp.coeFn_sub (-(z-b)) c,Lp.coeFn_neg (z-b),Lp.coeFn_sub z b,
    Lp.coeFn_smul (-Complex.I*(p:ℂ)) a,ha,hb,he] with t h1 h2 h3 h4 h5 h6 h7
  rw [h1,Pi.sub_apply,h2,Pi.neg_apply,h3,Pi.sub_apply,h4,Pi.smul_apply,smul_eq_mul,h5,h6,h7]
  ring

theorem SpatialJet.driven (X : SpatialJet) (hL : 0 < L) (he : ∀ t, X.act p t = f t)
    (h₀ : X.u 0 = 0) (h₁ : X.u L = 0) (h₂ : X.v L = 0) (h₃ : X.v 0 = g) :
    Driven L p f g := by
  have hc : Continuous f := by
    rw [← funext he]
    exact (X.cr.add X.cv).sub (continuous_const.mul X.cu)
  apply driven_of_within (w:=X.w) hL hc _ h₀ h₁ h₂ h₃
  intro t _
  refine ⟨(X.du t).hasDerivWithinAt,(X.dv t).hasDerivWithinAt,
    (X.dw t).hasDerivWithinAt.congr_deriv ?_⟩
  rw [← he,act]
  ring

theorem SpatialJet.correct (X : SpatialJet) (hL : 0 < L) (he : ∀ t, X.act p t = f t)
    {u v w : ℝ → ℂ} (h : System L p u v w) (k : ℂ)
    (h₀ : X.u 0 + k*u 0 = 0) (h₁ : X.u L + k*u L = 0)
    (h₂ : X.v L + k*v L = 0) (h₃ : X.v 0 + k*v 0 = g) :
    Driven L p f g := by
  have hc : Continuous f := by
    rw [← funext he]
    exact (X.cr.add X.cv).sub (continuous_const.mul X.cu)
  apply driven_of_within (u:=fun t => X.u t + k*u t) (v:=fun t => X.v t + k*v t)
    (w:=fun t => X.w t + k*w t) hL hc _ h₀ h₁ h₂ h₃
  intro t ht
  obtain ⟨hu,hv,hw⟩ := h t ht
  refine ⟨(X.du t).hasDerivWithinAt.add (hu.const_mul k),
    (X.dv t).hasDerivWithinAt.add (hv.const_mul k),
    ((X.dw t).hasDerivWithinAt.add (hw.const_mul k)).congr_deriv ?_⟩
  rw [← he,act]
  ring

end Kdv.Proof
