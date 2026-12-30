module

public import KdvSolution.Proof.Shooting
public import KdvSolution.Proof.Generation

/-!
# Surjectivity of I − h A and maximal dissipativity of the frozen operator
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {L : ℝ} {𝕜 : Type} [RCLike 𝕜]
  {u v w z g p q : H L 𝕜} {a b c d τ σ : 𝕜}


open Shooting

theorem trivial_shoot (hL : 0 < L) {h : ℝ} (hh : 0 < h) (y : ℝ → Trip 𝕜)
    (hy : BC L y) (sol : PrimitiveOn L y (fun t => ode h (y t))) : (y 0).2 = 0 := by
  obtain ⟨u,v,w,hu,hv,hw⟩ := weak_steps (h:=h) (0 : H L 𝕜) hy (sol.congr (by
    filter_upwards [Lp.coeFn_zero 𝕜 2 (interval L)] with t ht
    simp only [ht,Pi.zero_apply,map_zero,add_zero]))
  have hp : KJet u (h⁻¹ • (u-0)) v (y 0).2.1 := ⟨hu,w,_,_,hv,hw⟩
  have hn := hp.energy hL.le
  rw [sub_zero,real_inner_smul_right,real_inner_self_eq_norm_sq] at hn
  have he : u = 0 := by
    by_contra hne
    have hpos := norm_pos_iff.mpr hne
    linarith [show 0 < h⁻¹ * ‖u‖ ^ 2 by positivity,sq_nonneg ‖(y 0).2.1‖]
  subst u
  obtain rfl := (hu.unique hL (edge_zero L 𝕜)).1
  obtain ⟨rfl,h1,_⟩ := hv.unique hL (edge_zero L 𝕜)
  exact Prod.ext h1 (hw.unique hL (edge_zero L 𝕜)).2.1

theorem full_range (hL : 0 < L) (h : ℝ) (hh : 0 < h) (f : H L 𝕜) :
    ∃ x g, Forward x g ∧ x - h • g = f := by
  obtain ⟨y,hy,sol⟩ := solve (ode h) (trivial_shoot hL hh)
    ((load h).integrable_comp (int2 f))
  obtain ⟨u,v,w,hu,hv,hw⟩ := weak_steps f hy sol
  refine ⟨u,h⁻¹ • (u-f),⟨_,(graph_jet hL.le).mpr ⟨v,hu,w,_,_,hv,hw⟩⟩,?_⟩
  rw [smul_inv_smul₀ hh.ne',sub_sub_cancel]

theorem forward_jet (hL : 0 ≤ L) (h : Forward u g) : ∃ v τ, KJet u g v τ := by
  obtain ⟨τ,h⟩ := h
  obtain ⟨v,hv⟩ := (graph_jet hL).mp h
  exact ⟨v,τ,hv⟩

theorem maximal (hL : 0 < L) (𝕜 : Type) [RCLike 𝕜] :
    MD 𝕜 (Forward (L:=L) (𝕜:=𝕜)) where
  add := by
    intro x y p q hx hp
    obtain ⟨_,_,h1⟩ := forward_jet hL.le hx
    obtain ⟨_,_,h2⟩ := forward_jet hL.le hp
    exact ⟨_,(h1.add h2).graph hL.le⟩
  smul := by
    intro r x y hx
    obtain ⟨_,_,h1⟩ := forward_jet hL.le hx
    exact ⟨_,(h1.smul r).graph hL.le⟩
  single := by
    intro x hx
    obtain ⟨_,_,h1⟩ := forward_jet hL.le hx
    exact (h1.unique hL (kjet_zero L 𝕜)).2.2
  diss := by
    intro x y hx
    obtain ⟨_,_,h1⟩ := forward_jet hL.le hx
    exact h1.diss hL.le
  onto := full_range hL

theorem generation (hL : 0 < L) (𝕜 : Type) [RCLike 𝕜] :
    Generates (maximal hL 𝕜).S := (maximal hL 𝕜).generation

theorem generated_unique (hL : 0 < L) {U : LinearFamily L 𝕜} (h : Generates U) :
    EqOn U (maximal hL 𝕜).S (Ici 0) := (maximal hL 𝕜).unique_semigroup h

end Kdv.Proof
