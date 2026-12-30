module

public import KdvSolution.Proof.TraceLimit

/-!
# The forced estimate including energy equality and uniqueness of the observation
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {L T t B : ℝ} {𝕜 : Type} [RCLike 𝕜] 
  {u a f v u' a' f' v' : ℝ → H L 𝕜} {g g' : ℝ → 𝕜} {x : H L 𝕜}


def linearConstant (L B : ℝ) := 1 + √(4*L+2*B) + √3

theorem x_bound (hL : 0 ≤ L) (ht : T ∈ Icc 0 B) {M : ℝ} (hM : 0 ≤ M)
    (hc : ContinuousOn u (Icc 0 T)) (hm : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M)
    {v : Lp (H L 𝕜) 2 (interval T)} {g : Lp 𝕜 2 (interval T)}
    (hv : ‖v‖ ≤ √(4*L+B) * M) (hg : ‖g‖ ≤ √3 * M) :
    xNorm T u v + Real.sqrt (∫ s, ‖g s‖ ^ 2 ∂interval T) ≤ linearConstant L B * M := by
  have hB := ht.1.trans ht.2
  have hs : sSup ((fun t => ‖u t‖) '' Icc 0 T) ≤ M := by
    apply csSup_le ((nonempty_Icc.mpr ht.1).image _)
    rintro _ ⟨t,ht,rfl⟩
    exact hm t ht
  have hu := (sup_bound ht.1 hc hm).trans (mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _))
  have hd := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hd
  have h2 : √((∫ t, ‖u t‖ ^ 2 ∂interval T) + ‖v‖ ^ 2) ≤ √(4*L+2*B)*M := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith
  rw [xNorm,integral_add (sq_int (mem2_closed hc)) (sq_int (Lp.memLp v)),
    ← norm2_sq,← norm2_sq, Real.sqrt_sq (norm_nonneg _),linearConstant]
  linarith

theorem cost_pos (x : H L 𝕜) (f : ℝ → H L 𝕜) (T : ℝ) : 0 ≤ MD.cost x f T :=
  add_nonneg (norm_nonneg _) (integral_nonneg (fun _ => norm_nonneg _))

variable (hL : 0 < L)
local notation "U" => maximal hL 𝕜

theorem mild_duhamel (x : H L 𝕜) (hf : Integrable f (interval T)) :
    Duhamel (U).S T x ((U).mild x f) f :=
  ⟨hf,fun _ ht => ⟨(U).conv_int hf ht.2,rfl⟩⟩

theorem lin_exists (ht : T ∈ Ioc 0 B) (x : H L 𝕜) (hf : Integrable f (interval T)) :
    ∃ (v : Lp (H L 𝕜) 2 (interval T)) (g : Lp 𝕜 2 (interval T)),
      InX T ((U).mild x f) v ∧ TraceOn T x ((U).mild x f) f g ∧
      ForcedEstimate T (linearConstant L B) x ((U).mild x f) v f g ∧
      ‖v‖ ≤ √(4*L+B) * MD.cost x f T ∧ ‖g‖ ≤ √3 * MD.cost x f T := by
  have h := Approx.both_cauchy hL ht.1.le x hf
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete h.1
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete h.2
  have hi := Approx.derivative hL hf hv
  have hb := Approx.bound hL (Ioc_subset_Icc_self ht) x hf
  have h1 := le_of_tendsto hv.norm (.of_forall fun n => (hb n).1)
  have h2 := le_of_tendsto hg.norm (.of_forall fun n => (hb n).2)
  exact ⟨v,g,hi,Approx.trace hL hf hv hg,
    ⟨x_bound hL.le (Ioc_subset_Icc_self ht) (cost_pos x f T) hi.1
      (fun _ ht => (U).mild_bound x hf ht.2) h1 h2,fun _ => Approx.energy hL hf hg⟩,
    h1,h2⟩

include hL in
theorem forced (𝕜 : Type) [RCLike 𝕜] : Forced L 𝕜 := by
  refine ⟨(maximal hL 𝕜).S,generation hL 𝕜,fun _ => generated_unique hL,fun B hB =>
    ⟨linearConstant L B,by unfold linearConstant; positivity,?_⟩⟩
  intro T ht x f hf
  obtain ⟨v,g,hv,hg,he,_⟩ := lin_exists hL ht x hf
  exact ⟨_,v,g,mild_duhamel hL x hf,hv,hg,he,fun _ h => trace_unique hL ht.1 h hg⟩

end Kdv.Proof
