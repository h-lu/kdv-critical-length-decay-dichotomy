module

public import KdvSolution.Proof.ForcedLinear

/-!
# Canonical representatives and restrictions of the linear equation
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv

open Proof
variable {L T t : ℝ} {𝕜 : Type} [RCLike 𝕜] {hL : 0 < L}
  {u v f p q k : ℝ → H L 𝕜} {g r : ℝ → 𝕜} {x y : H L 𝕜} {S : LinearFamily L 𝕜}


theorem Proof.ae_of_eqOn {E : Type} {a b : ℝ → E} (he : EqOn a b (Icc 0 T)) :
    a =ᵐ[interval T] b := (ae_closed T).mono fun _ ht => he ht

theorem Proof.short_ae {E : Type} {a b : ℝ → E} (he : a =ᵐ[interval T] b) (ht : t ≤ T) :
    a =ᵐ[interval t] b := he.filter_mono (ae_mono (small_interval ht))

theorem InX.mono (h : InX T u v) (ht : t ≤ T) : InX t u v :=
  ⟨h.1.mono (Icc_subset_Icc_right ht),h.2.1.mono_measure (small_interval ht),
    h.2.2.1.mono_measure (small_interval ht),h.2.2.2.filter_mono (ae_mono (small_interval ht))⟩

theorem InX.congr (h : InX T u v) (hu : EqOn u p (Icc 0 T)) (hv : v =ᵐ[interval T] q) :
    InX T p q := by
  have he := ae_of_eqOn hu
  refine ⟨h.1.congr hu.symm,h.2.1.ae_eq he,h.2.2.1.ae_eq hv,?_⟩
  filter_upwards [h.2.2.2,he,hv] with t ht h1 h2
  rwa [← h1,← h2]

theorem InX.unique (hL : 0 < L) (h : InX T u v) (k : InX T p q)
    (he : EqOn u p (Icc 0 T)) : v =ᵐ[interval T] q := by
  filter_upwards [h.2.2.2,k.2.2.2,ae_of_eqOn he] with t ht hk h1
  rw [h1] at ht
  exact dx_unique hL ht hk

theorem Duhamel.mono (h : Duhamel S T x u f) (ht : t ≤ T) : Duhamel S t x u f :=
  ⟨h.1.mono_measure (small_interval ht),fun s hs => h.2 s ⟨hs.1,hs.2.trans ht⟩⟩

theorem Duhamel.congr (h : Duhamel S T x u f) (hu : EqOn u p (Icc 0 T)) (hf : f =ᵐ[interval T] k) :
    Duhamel S T x p k := by
  refine ⟨h.1.congr hf,fun t ht => ?_⟩
  have e : (fun s => S (t-s) (f s)) =ᵐ[interval t] fun s => S (t-s) (k s) :=
    (short_ae hf ht.2).mono fun s hs => congrArg (S (t-s)) hs
  exact ⟨(h.2 t ht).1.congr e,by rw [← hu ht,(h.2 t ht).2,integral_congr_ae e]⟩

theorem Duhamel.unique (h : Duhamel S T x u f) (b : Duhamel S T x p k)
    (hf : f =ᵐ[interval T] k) : EqOn u p (Icc 0 T) := by
  intro t ht
  rw [((h.congr (show EqOn u u (Icc 0 T) from fun _ _ => rfl) hf).2 t ht).2,(b.2 t ht).2]

theorem Duhamel.semigroup {S' : LinearFamily L 𝕜} (h : Duhamel S T x u f)
    (he : EqOn S S' (Ici 0)) : Duhamel S' T x u f := by
  refine ⟨h.1,fun t ht => ?_⟩
  have e : (fun s => S (t-s) (f s)) =ᵐ[interval t] fun s => S' (t-s) (f s) := by
    filter_upwards [ae_closed t] with s hs
    rw [he (show t-s ∈ Ici 0 from sub_nonneg.mpr hs.2)]
  exact ⟨(h.2 t ht).1.congr e,by rw [(h.2 t ht).2,he ht.1,integral_congr_ae e]⟩

theorem TraceOn.mono (h : TraceOn T x u f g) (ht : t ≤ T) : TraceOn t x u f g :=
  ⟨h.1.mono_measure (small_interval ht),fun s hs => h.2 s ⟨hs.1,hs.2.trans ht⟩⟩

theorem TraceOn.congr (h : TraceOn T x u f g) (hu : EqOn u p (Icc 0 T))
    (hf : f =ᵐ[interval T] k) (hg : g =ᵐ[interval T] r) : TraceOn T x p k r := by
  refine ⟨h.1.ae_eq hg,fun t ht => ?_⟩
  rw [← integral_congr_ae (short_ae (ae_of_eqOn hu) ht.2),← hu ht,
    ← integral_congr_ae (short_ae hf ht.2),← integral_congr_ae (short_ae hg ht.2)]
  exact h.2 t ht

theorem Duhamel.balance (hL : 0 < L) (hT : 0 < T)
    (h : Duhamel (maximal hL 𝕜).S T x u f) (hg : TraceOn T x u f g) (ht : t ∈ Icc 0 T) :
    ‖u t‖ ^ 2 + (∫ s, ‖g s‖ ^ 2 ∂interval t) =
    ‖x‖ ^ 2 + 2 * ∫ s, RCLike.re (inner 𝕜 (u s) (f s)) ∂interval t := by
  obtain ⟨v,r,_,hr,he,_⟩ := lin_exists hL (show T ∈ Ioc 0 T from ⟨hT,le_rfl⟩) x h.1
  have hu := h.unique (mild_duhamel hL x h.1) .rfl
  have hi := trace_unique hL hT (hg.congr hu .rfl .rfl) hr
  refine Eq.trans ?_ ((he.2 t ht).trans ?_)
  · rw [hu ht]
    congr 1
    exact integral_congr_ae ((short_ae hi ht.2).mono fun s hs => congrArg (fun z => ‖z‖^2) hs)
  · congr 2
    apply integral_congr_ae
    filter_upwards [short_ae (ae_of_eqOn hu) ht.2] with s hs
    rw [hs]

end Kdv
