module

public import KdvSolution.Proof.Maximal
public import KdvSolution.Proof.Multiplier

/-!
# Continuous spatial and trace maps on the graph of the generator
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {L : ℝ} {𝕜 : Type} [RCLike 𝕜]
  {u v w z g p q : H L 𝕜} {a b c d τ σ : 𝕜}


theorem KJet.trace_bound (hL : 0 ≤ L) (h : KJet u g v τ) : ‖τ‖ ≤ ‖u‖ + ‖g‖ := by
  have hi := abs_le.mp (abs_real_inner_le_norm u g)
  nlinarith [h.energy hL,hi.1,sq_nonneg (‖u‖-‖g‖),norm_nonneg u,norm_nonneg g]

theorem KJet.dx_bound (hL : 0 ≤ L) (h : KJet u g v τ) : ‖v‖ ≤ ‖u‖ + L * ‖g‖ := by
  have hi := (abs_le.mp ((abs_real_inner_le_norm (W L 𝕜 u) g).trans
    (mul_le_mul_of_nonneg_right (W_bound u) (norm_nonneg g)))).1
  have hp := mul_nonneg hL (norm_nonneg g)
  nlinarith [h.kato hL, norm_nonneg u, sq_nonneg (L * ‖g‖),sq_nonneg ‖v‖]

theorem KJet.same (hL : 0 < L) (h : KJet u g v τ) (k : KJet u p q σ) :
    (v,τ) = (q,σ) :=
  Prod.ext (h.unique hL k).1 (h.unique hL k).2.1

variable (hL : 0 < L)

theorem regular_jet (f : H L 𝕜) :
    ∃ z : H L 𝕜 × 𝕜, KJet ((maximal hL 𝕜).J 0 f) ((maximal hL 𝕜).B 0 f) z.1 z.2 := by
  obtain ⟨v,τ,h⟩ := forward_jet hL.le ((maximal hL 𝕜).J_graph 0 f)
  exact ⟨(v,τ),h⟩

def liftJet (𝕜 : Type) [RCLike 𝕜] : H L 𝕜 →L[ℝ] H L 𝕜 × 𝕜 := by
  let U := maximal hL 𝕜
  let Z := fun f : H L 𝕜 => (regular_jet hL f).choose
  have hZ (f : H L 𝕜) : KJet (U.J 0 f) (U.B 0 f) (Z f).1 (Z f).2 :=
    (regular_jet hL f).choose_spec
  let A : H L 𝕜 →ₗ[ℝ] H L 𝕜 × 𝕜 :=
    { toFun := Z
      map_add' := by
        intro x y
        have h := hZ (x+y)
        rw [map_add,map_add] at h
        exact h.same hL ((hZ x).add (hZ y))
      map_smul' := by
        intro r x
        have h := hZ (r • x)
        rw [ContinuousLinearMap.map_smul_of_tower,ContinuousLinearMap.map_smul_of_tower] at h
        exact h.same hL ((hZ x).smul_real r) }
  refine A.mkContinuous (1 + (L+1)*‖U.B 0‖) fun x => ?_
  change ‖Z x‖ ≤ _
  rw [Prod.norm_def]
  have hj := U.J_norm 0 x
  have hb := (U.B 0).le_opNorm x
  apply max_le
  · apply ((hZ x).dx_bound hL.le).trans
    nlinarith [mul_le_mul_of_nonneg_left hb hL.le,norm_nonneg (U.B 0 x)]
  · apply ((hZ x).trace_bound hL.le).trans
    nlinarith [mul_nonneg hL.le (mul_nonneg (norm_nonneg (U.B 0)) (norm_nonneg x))]

theorem liftJet_spec (f : H L 𝕜) :
    KJet ((maximal hL 𝕜).J 0 f) ((maximal hL 𝕜).B 0 f)
      (liftJet hL 𝕜 f).1 (liftJet hL 𝕜 f).2 := (regular_jet hL f).choose_spec

theorem jet_recovers (h : KJet u g v τ) :
    (maximal hL 𝕜).J 0 (u-g) = u ∧ (maximal hL 𝕜).B 0 (u-g) = g ∧
    liftJet hL 𝕜 (u-g) = (v,τ) := by
  let U := maximal hL 𝕜
  have hj : U.J 0 (u-g) = u := by
    simpa only [MD.dt,Nat.cast_zero,zero_add,inv_one,one_smul] using
      U.J_of 0 (show Forward u g from ⟨τ,h.graph hL.le⟩)
  have hh := liftJet_spec hL (u-g)
  rw [show (maximal hL 𝕜).J 0 (u-g) = u from hj] at hh
  exact ⟨hj,(hh.unique hL h).2.2, hh.same hL h⟩

include hL in
theorem jet_limit {α : Type} {l : Filter α} [l.NeBot]
    {x y z : α → H L 𝕜} {r : α → 𝕜}
    (hx : Tendsto x l (𝓝 u)) (hy : Tendsto y l (𝓝 g)) (hz : Tendsto z l (𝓝 v))
    (hr : Tendsto r l (𝓝 τ)) (hj : ∀ i, KJet (x i) (y i) (z i) (r i)) :
    KJet u g v τ := by
  have h0 := hx.sub hy
  have h1 := tendsto_nhds_unique (((maximal hL 𝕜).J 0).continuous.continuousAt.tendsto.comp h0)
    (hx.congr' (.of_forall fun i => (jet_recovers hL (hj i)).1.symm))
  have h2 := tendsto_nhds_unique (((maximal hL 𝕜).B 0).continuous.continuousAt.tendsto.comp h0)
    (hy.congr' (.of_forall fun i => (jet_recovers hL (hj i)).2.1.symm))
  have h3 := tendsto_nhds_unique ((liftJet hL 𝕜).continuous.continuousAt.tendsto.comp h0)
    ((hz.prodMk_nhds hr).congr' (.of_forall fun i => (jet_recovers hL (hj i)).2.2.symm))
  have h := liftJet_spec hL (u-g)
  rw [h1,h2,h3] at h
  exact h

end Kdv.Proof
