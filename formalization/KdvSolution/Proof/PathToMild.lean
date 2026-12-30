module

public import KdvSolution.Proof.Classical
public import KdvSolution.Proof.LinearPath
public import KdvSolution.Proof.Integrated

/-!
# From the integrated generator equation back to the mild and trace solution
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


namespace MD

variable {𝕜 : Type} {E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
  {A : E → E → Prop} (H : MD 𝕜 A)
  {T t : ℝ} {f : ℝ → E}


theorem of_integrated (x : E) {u : ℝ → E} (hu : ContinuousOn u (Icc 0 T))
    (hf : Integrable f (interval T))
    (h : ∀ s ∈ Icc (0:ℝ) T, A (∫ r, u r ∂interval s) (u s - x - ∫ r, f r ∂interval s)) :
    EqOn u (H.mild x f) (Icc 0 T) := by
  let v := fun s => u s - H.mild x f s
  let w := fun t => ∫ s, v s ∂interval t
  have hc : ContinuousOn v (Icc 0 T) := hu.sub (H.mild_cont x hf)
  have he : w 0 = 0 := by simp [w,interval]
  have hp : PrimitiveOn T w v := ⟨integral_closed hc,fun s _ => by rw [he,zero_add]⟩
  have ha (s : ℝ) (hs : s ∈ Icc 0 T) : A (w s) (v s) := by
    have hm := H.integrated x hs.1 (hf.mono_measure (small_interval hs.2))
    have hh := H.sub (h s hs) hm
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at hh
    unfold w v
    rw [integral_sub ((integral_closed hu).mono_measure (small_interval hs.2))
      ((integral_closed (H.mild_cont x hf)).mono_measure (small_interval hs.2))]
    exact hh
  intro t ht
  have hw : w t = 0 := by
    apply H.zero_orbit (g:=v) ht.1 (hp.cont.mono (Icc_subset_Icc_right ht.2)) he
    · intro s hs
      have hs' : s ∈ Icc 0 T := ⟨hs.1,hs.2.le.trans ht.2⟩
      exact (hp.deriv hc hs').mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE (hs.2.trans_le ht.2)) (Icc_subset_Icc_left hs.1))
    exact fun s hs => ha s ⟨hs.1,hs.2.le.trans ht.2⟩
  have hm := ha t ht
  rw [hw] at hm
  exact sub_eq_zero.mp (H.functional hm (by simpa using H.J_graph 0 0))

end MD

theorem DomainPath.linear {L T : ℝ} {𝕜 : Type} [RCLike 𝕜]
    (hL : 0 < L) {u a f v : ℝ → H L 𝕜} {g : ℝ → 𝕜}
    (h : DomainPath T u a f v g) :
    LinearOn hL T (u 0) u v f g := by
  have ht : TraceOn T (u 0) u f g :=
    ⟨mem2_closed h.trace,fun _ hs => ((h.mono hs.2).integrated hL hs.1).graph hL.le⟩
  have he := (maximal hL 𝕜).of_integrated (u 0) h.primitive.cont h.forcing
    (fun s hs => ⟨_,ht.2 s hs⟩)
  exact ⟨(mild_duhamel hL _ h.forcing).congr he.symm .rfl,
    ⟨h.primitive.cont,mem2_closed h.primitive.cont,mem2_closed h.deriv,
      (ae_closed T).mono fun s hs => (zero_iff_edge hL.le).mpr (h.jet s hs).1⟩,ht⟩

end Kdv.Proof
