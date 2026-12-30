module

public import KdvSolution.Proof.Shift
public import KdvSolution.Proof.LinearPath

/-!
# Restarting the forced equation and the observed trace at a time in the window
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {𝕜 : Type} {E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
  {A : E → E → Prop} (H : MD 𝕜 A)
  {T t : ℝ} {f : ℝ → E}


variable {R : ℝ}

theorem MD.mild_append (hT : 0 ≤ T) (hR : 0 ≤ R) (x : E) (hf : Integrable f (interval (T+R))) :
    H.mild x f (T+R) = H.mild (H.mild x f T) (shift T f) R := by
  have hi := H.conv_int hf le_rfl
  have hj := H.conv_int hf (le_add_of_nonneg_right hR)
  rw [MD.mild,MD.mild,MD.mild,MD.conv,MD.conv,MD.conv,
    integral_append hT hR hi,map_add,← (H.S R).integral_comp_comm hj]
  have he : (∫ s, H.S (T+R-s) (f s) ∂interval T) =
      ∫ s, H.S R (H.S (T-s) (f s)) ∂interval T := by
    apply integral_congr_ae
    filter_upwards [ae_closed T] with s hs
    rw [show T+R-s = R+(T-s) by ring,H.S_add hR (sub_nonneg.mpr hs.2)]
  rw [he,← add_assoc,← H.S_add hR hT,add_comm R T]
  congr 1
  simp only [shift,add_sub_add_left_eq_sub]

end Kdv.Proof

namespace Kdv.Proof

variable {L T R : ℝ} {𝕜 : Type} [RCLike 𝕜] {hL : 0 < L}
  {x : H L 𝕜} {u f : ℝ → H L 𝕜} {g : ℝ → 𝕜}

theorem duhamel_iff (hL : 0 < L) :
    Duhamel (maximal hL 𝕜).S T x u f ↔
    Integrable f (interval T) ∧ EqOn u ((maximal hL 𝕜).mild x f) (Icc 0 T) := by
  constructor
  · intro h
    exact ⟨h.1,h.unique (mild_duhamel hL x h.1) .rfl⟩
  rintro ⟨hf,he⟩
  exact (mild_duhamel hL x hf).congr he.symm .rfl

theorem duhamel_split (hL : 0 < L) (hT : 0 ≤ T) (hR : 0 ≤ R) :
    Duhamel (maximal hL 𝕜).S (T+R) x u f ↔
    Duhamel (maximal hL 𝕜).S T x u f ∧
      Duhamel (maximal hL 𝕜).S R (u T) (shift T u) (shift T f) := by
  let U := maximal hL 𝕜
  rw [duhamel_iff hL,duhamel_iff hL,duhamel_iff hL]
  constructor
  · rintro ⟨hi,he⟩
    obtain ⟨h1,h2⟩ := (int_append hT hR).mp hi
    have hm := le_add_of_nonneg_right (a:=T) hR
    refine ⟨⟨h1,he.mono (Icc_subset_Icc_right hm)⟩,h2,?_⟩
    intro t ht
    have hj := hi.mono_measure (small_interval (add_le_add_right ht.2 T))
    change u (T+t) = _
    rw [he (show T+t ∈ Icc 0 (T+R) from ⟨add_nonneg hT ht.1,add_le_add_right ht.2 T⟩),
      he (show T ∈ Icc 0 (T+R) from ⟨hT,hm⟩),U.mild_append hT ht.1 x hj]
  rintro ⟨⟨h1,e1⟩,h2,e2⟩
  have hi := (int_append hT hR).mpr ⟨h1,h2⟩
  refine ⟨hi,?_⟩
  intro s hs
  rcases le_total s T with ht|ht
  · exact e1 ⟨hs.1,ht⟩
  have hm : s-T ∈ Icc 0 R := ⟨sub_nonneg.mpr ht,by linarith [hs.2]⟩
  have hj := hi.mono_measure (small_interval (add_le_add_right hm.2 T))
  have hh := U.mild_append hT hm.1 x hj
  have hk := e2 hm
  rw [shift,add_sub_cancel,e1 (right_mem_Icc.mpr hT)] at hk
  rw [add_sub_cancel] at hh
  exact hk.trans hh.symm

theorem trace_shift (hL : 0 < L) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hu : Integrable u (interval (T+R))) (hf : Integrable f (interval (T+R)))
    (hg : TraceOn (T+R) x u f g) :
    TraceOn R (u T) (shift T u) (shift T f) (shift T g) := by
  refine ⟨((lp_append hT hR).mp hg.1).2,fun t ht => ?_⟩
  have hj : T+t ∈ Icc 0 (T+R) := ⟨add_nonneg hT ht.1,add_le_add_right ht.2 T⟩
  have hh := (hg.2 _ hj).sub hL.le (hg.2 _ ⟨hT,le_add_of_nonneg_right hR⟩)
  have hm := small_interval hj.2
  rw [integral_append hT ht.1 (hu.mono_measure hm),
    integral_append hT ht.1 (hf.mono_measure hm),
    integral_append hT ht.1 ((hg.1.integrable (by norm_num)).mono_measure hm),
    add_sub_cancel_left,add_sub_cancel_left] at hh
  simp only [shift]
  convert hh using 1
  abel

end Kdv.Proof
