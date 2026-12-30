module

public import KdvSolution.Proof.Saturation
public import KdvSolution.Proof.CompactTime
public import KdvSolution.Proof.Integrated

/-!
# Finite-dimensionality of invariant isometries and the generator on them
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.MD

variable {𝕜 : Type} {E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
  {A : E → E → Prop} (H : MD 𝕜 A)
  {T t : ℝ} {f : ℝ → E}


variable {W K : Submodule 𝕜 E}

theorem isometric_closed (hW : IsClosed (W : Set E)) :
    IsClosed (H.isometricPart W : Set E) := by
  change IsClosed ((W : Set E) ∩ {x | ∀ t ≥ 0, ‖H.S t x‖ = ‖x‖})
  apply hW.inter
  simp only [ofPred_forall]
  exact isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_eq (H.S t).continuous.norm continuous_norm

theorem isometric_finite (hW : IsClosed (W : Set E)) (hc : CompactOne (H.S 1)) :
    FiniteDimensional 𝕜 (H.isometricPart W) := by
  apply FiniteDimensional.of_isCompact_closedBall 𝕜 (c:=0) zero_lt_one
  apply isCompact_iff_isSeqCompact.mpr
  intro x hx
  have hb (n : ℕ) : ‖(x n : E)‖ ≤ 1 := by
    have hh := hx n
    rwa [Metric.mem_closedBall,dist_zero_right] at hh
  obtain ⟨a,m,hm,ha⟩ := hc (fun n => (x n : E)) hb
  let B := ContinuousLinearMap.adjoint (H.S 1)
  have he : Tendsto (fun n => (x (m n) : E)) atTop (𝓝 (B a)) := by
    apply (B.continuous.continuousAt.tendsto.comp ha).congr
    exact fun n => (saturation (H.S_contract 1) _).mp ((x (m n)).2.2 1 zero_le_one)
  have hh := (H.isometric_closed hW).mem_of_tendsto he (.of_forall fun n => (x (m n)).2)
  refine ⟨⟨B a,hh⟩,?_,m,hm,tendsto_subtype_rng.mpr he⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_tendsto he.norm (.of_forall fun n => hb (m n))

def inDomain (K : Submodule 𝕜 E) : Submodule 𝕜 E where
  carrier := {x | x ∈ K ∧ ∃ y ∈ K, A x y}
  zero_mem' := ⟨K.zero_mem,0,K.zero_mem,by simpa using H.J_graph 0 0⟩
  add_mem' := by
    rintro x y ⟨hx,u,hu,h1⟩ ⟨hy,v,hv,h2⟩
    exact ⟨K.add_mem hx hy,_,K.add_mem hu hv,H.add h1 h2⟩
  smul_mem' := by
    rintro c x ⟨hx,u,hu,h1⟩
    exact ⟨K.smul_mem _ hx,_,K.smul_mem c hu,H.smul c h1⟩

theorem orbit_integral (x : E) (ht : 0 ≤ t) :
    A (∫ s, H.S s x ∂interval t) (H.S t x - x) := by
  have h := H.integrated x ht (integrable_zero ℝ E (interval t))
  simpa [mild,conv] using h

theorem restricted [FiniteDimensional 𝕜 K] (hi : H.Invariant K) {x : E} (hx : x ∈ K) :
    ∃ y ∈ K, A x y := by
  have hle : H.inDomain K ≤ K := fun _ h => h.1
  let _ := Submodule.finiteDimensional_of_le hle
  have hd := intervalIntegral.integral_hasDerivAt_right ((H.S_cont x).intervalIntegrable 0 0)
    ((H.S_cont x).stronglyMeasurableAtFilter _ _) (H.S_cont x).continuousAt
  have he := hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  simp only [H.S_zero,zero_add,intervalIntegral.integral_same,sub_zero] at he
  have hh : x ∈ H.inDomain K := by
    apply (H.inDomain K).isClosed_of_finiteDimensional.mem_of_tendsto he
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 ≤ s := le_of_lt hs
    rw [← as_intervalIntegral hs',RCLike.real_smul_eq_coe_smul (K:=𝕜)]
    apply (H.inDomain K).smul_mem
    refine ⟨?_,_,K.sub_mem (hi _ hs' x hx) hx,H.orbit_integral x hs'⟩
    rw [← Submodule.starProjection_eq_self_iff,
      ← K.starProjection.integral_comp_comm (integral_closed (H.S_cont x).continuousOn)]
    exact integral_congr_ae ((ae_closed s).mono fun t ht =>
      Submodule.starProjection_eq_self_iff.mpr (hi t ht.1 x hx))
  exact hh.2

theorem restricted_end [FiniteDimensional 𝕜 K] (hi : H.Invariant K) :
    ∃ B : Module.End 𝕜 K, ∀ x : K, A x (B x) := by
  have hex (x : K) : ∃ y : K, A x y := by
    obtain ⟨y,hy,h⟩ := H.restricted hi x.2
    exact ⟨⟨y,hy⟩,h⟩
  choose f hf using hex
  exact ⟨{toFun := f
          map_add' := fun x y => Subtype.ext (H.functional (hf _) (H.add (hf x) (hf y)))
          map_smul' := fun c x => Subtype.ext (H.functional (hf _) (H.smul c (hf x)))},hf⟩

end Kdv.Proof.MD
