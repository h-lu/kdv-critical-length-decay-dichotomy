module

public import KdvSolution.Proof.TraceMaps

/-!
# Energy and weighted Green formulas for paths in the generator domain
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {L T t B : ℝ} {𝕜 : Type} [RCLike 𝕜] 
  {u a f v u' a' f' v' : ℝ → H L 𝕜} {g g' : ℝ → 𝕜} {x : H L 𝕜}


structure DomainPath (T : ℝ) (u a f v : ℝ → H L 𝕜) (g : ℝ → 𝕜) : Prop where
  gen : ContinuousOn a (Icc 0 T)
  deriv : ContinuousOn v (Icc 0 T)
  trace : ContinuousOn g (Icc 0 T)
  forcing : Integrable f (interval T)
  primitive : PrimitiveOn T u (fun s => a s + f s)
  jet : ∀ s ∈ Icc 0 T, KJet (u s) (a s) (v s) (g s)

theorem pair_int {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r w : ℝ → E} (hr : ContinuousOn r (Icc 0 T)) (hw : Integrable w (interval T)) :
    Integrable (fun s => inner ℝ (r s) (w s)) (interval T) :=
  product_int (innerSL ℝ (E:=E)).flip hw hr

namespace DomainPath

theorem mono (h : DomainPath T u a f v g) (ht : t ≤ T) : DomainPath t u a f v g :=
  ⟨h.gen.mono (Icc_subset_Icc_right ht),h.deriv.mono (Icc_subset_Icc_right ht),
    h.trace.mono (Icc_subset_Icc_right ht),h.forcing.mono_measure (small_interval ht),
    h.primitive.mono ht,fun s hs => h.jet s ⟨hs.1,hs.2.trans ht⟩⟩

theorem sub (h : DomainPath T u a f v g) (k : DomainPath T u' a' f' v' g') :
    DomainPath T (u-u') (a-a') (f-f') (v-v') (g-g') := by
  refine ⟨h.gen.sub k.gen,h.deriv.sub k.deriv,h.trace.sub k.trace,h.forcing.sub k.forcing,
    (h.primitive.sub k.primitive).congr ?_,fun t ht => (h.jet t ht).sub (k.jet t ht)⟩
  refine .of_forall fun t => ?_
  simp only [Pi.sub_apply]
  abel

theorem energy (hL : 0 ≤ L) (hT : 0 ≤ T) (h : DomainPath T u a f v g) :
    ‖u T‖ ^ 2 + (∫ s, ‖g s‖ ^ 2 ∂interval T) =
      ‖u 0‖ ^ 2 + 2 * ∫ s, inner ℝ (u s) (f s) ∂interval T := by
  have he := norm_balance h.primitive hT
  simp only [inner_add_right] at he
  rw [integral_add (pair_int h.primitive.cont (integral_closed h.gen))
    (pair_int h.primitive.cont h.forcing)] at he
  have h1 : 2 * (∫ s, inner ℝ (u s) (a s) ∂interval T) = -(∫ s, ‖g s‖ ^ 2 ∂interval T) := by
    rw [← integral_const_mul,← integral_neg]
    exact integral_congr_ae ((ae_closed T).mono fun t ht => (h.jet t ht).energy hL)
  linarith

theorem weighted (hL : 0 ≤ L) (hT : 0 ≤ T) (h : DomainPath T u a f v g) :
    inner ℝ (W L 𝕜 (u T)) (u T) + 3 * (∫ t, ‖v t‖ ^ 2 ∂interval T) =
    inner ℝ (W L 𝕜 (u 0)) (u 0) + (∫ t, ‖u t‖ ^ 2 ∂interval T) +
      2 * ∫ s, inner ℝ (W L 𝕜 (u s)) (f s) ∂interval T := by
  have p := h.primitive.map (W L 𝕜)
  have he := p.by_parts h.primitive (innerSL ℝ) hT
  let d := fun s => a s + f s
  change (∫ s, inner ℝ (W L 𝕜 (d s)) (u s) ∂interval T) +
    (∫ s, inner ℝ (W L 𝕜 (u s)) (d s) ∂interval T) =
    inner ℝ (W L 𝕜 (u T)) (u T) - inner ℝ (W L 𝕜 (u 0)) (u 0) at he
  have eq (s : ℝ) : inner ℝ (W L 𝕜 (d s)) (u s) = inner ℝ (W L 𝕜 (u s)) (d s) := by
    rw [W_symm,real_inner_comm]
  simp only [eq] at he
  simp only [d,inner_add_right] at he
  rw [integral_add (pair_int p.cont (integral_closed h.gen)) (pair_int p.cont h.forcing)] at he
  have h1 : 2 * (∫ s, inner ℝ (W L 𝕜 (u s)) (a s) ∂interval T) =
      (∫ s, ‖u s‖ ^ 2 ∂interval T) - 3 * ∫ s, ‖v s‖ ^ 2 ∂interval T := by
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_sub]
    · exact integral_congr_ae ((ae_closed T).mono fun t ht => (h.jet t ht).kato hL)
    · exact integral_closed (h.primitive.cont.norm.pow 2)
    · exact (integral_closed (h.deriv.norm.pow 2)).const_mul _
  linarith

end DomainPath
end Kdv.Proof
