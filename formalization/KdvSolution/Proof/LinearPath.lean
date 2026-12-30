module

public import KdvSolution.Proof.PathEquivalence

/-!
# Linearity of the full state, derivative and trace in the two data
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


theorem ZeroEnds.add (hL : 0 ≤ L) (h : ZeroEnds x y) {z w : H L 𝕜} (k : ZeroEnds z w) :
    ZeroEnds (x+z) (y+w) := by
  rw [zero_iff_edge hL] at *
  simpa using h.add k

theorem ZeroEnds.smul (hL : 0 ≤ L) (h : ZeroEnds x y) (c : 𝕜) :
    ZeroEnds (c • x) (c • y) := by
  rw [zero_iff_edge hL] at *
  simpa using h.smul c

theorem Graph.add (hL : 0 ≤ L) {τ σ : 𝕜} (h : Graph x y τ) {z w : H L 𝕜} (k : Graph z w σ) :
    Graph (x+z) (y+w) (τ+σ) := by
  obtain ⟨_,hx⟩ := (graph_jet hL).mp h
  obtain ⟨_,hz⟩ := (graph_jet hL).mp k
  exact (hx.add hz).graph hL

theorem Graph.smul (hL : 0 ≤ L) {τ : 𝕜} (h : Graph x y τ) (c : 𝕜) :
    Graph (c • x) (c • y) (c • τ) := by
  obtain ⟨_,hx⟩ := (graph_jet hL).mp h
  exact (hx.smul c).graph hL

theorem Graph.sub (hL : 0 ≤ L) {τ σ : 𝕜} (h : Graph x y τ) {z w : H L 𝕜} (k : Graph z w σ) :
    Graph (x-z) (y-w) (τ-σ) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add hL (k.smul hL (-1))

namespace Proof

structure LinearOn (hL : 0 < L) (T : ℝ) (x : H L 𝕜) (u v f : ℝ → H L 𝕜) (g : ℝ → 𝕜) :
    Prop where
  eqn : Duhamel (maximal hL 𝕜).S T x u f
  space : InX T u v
  trace : TraceOn T x u f g

namespace LinearOn

theorem congr (h : LinearOn hL T x u v f g) (hu : EqOn u p (Icc 0 T)) (hv : v =ᵐ[interval T] q)
    (hf : f =ᵐ[interval T] k) (hg : g =ᵐ[interval T] r) : LinearOn hL T x p q k r :=
  ⟨h.eqn.congr hu hf,h.space.congr hu hv,h.trace.congr hu hf hg⟩

theorem unique (hT : 0 < T) (h : LinearOn hL T x u v f g) (j : LinearOn hL T x p q k r)
    (hf : f =ᵐ[interval T] k) : EqOn u p (Icc 0 T) ∧ v =ᵐ[interval T] q ∧ g =ᵐ[interval T] r := by
  have hu := h.eqn.unique j.eqn hf
  exact ⟨hu,h.space.unique hL j.space hu,trace_unique hL hT (h.trace.congr hu hf .rfl) j.trace⟩

theorem add (h : LinearOn hL T x u v f g) (j : LinearOn hL T y p q k r) :
    LinearOn hL T (x+y) (u+p) (v+q) (f+k) (g+r) := by
  refine ⟨⟨h.eqn.1.add j.eqn.1,fun t ht => ?_⟩,
    ⟨h.space.1.add j.space.1,h.space.2.1.add j.space.2.1,h.space.2.2.1.add j.space.2.2.1,?_⟩,
    ⟨h.trace.1.add j.trace.1,fun t ht => ?_⟩⟩
  · obtain ⟨ha,he⟩ := h.eqn.2 t ht
    obtain ⟨hb,hj⟩ := j.eqn.2 t ht
    simp only [Pi.add_apply,map_add,he,hj,integral_add ha hb]
    exact ⟨ha.add hb,by abel⟩
  · filter_upwards [h.space.2.2.2,j.space.2.2.2] with t ht hj
    exact ht.add hL.le hj
  · have hh := (h.trace.2 t ht).add hL.le (j.trace.2 t ht)
    have hm := small_interval ht.2
    simp only [Pi.add_apply,integral_add ((integral_closed h.space.1).mono_measure hm)
      ((integral_closed j.space.1).mono_measure hm),integral_add (h.eqn.1.mono_measure hm)
        (j.eqn.1.mono_measure hm),integral_add ((h.trace.1.integrable (by norm_num)).mono_measure hm)
        ((j.trace.1.integrable (by norm_num)).mono_measure hm)]
    convert hh using 1
    abel

theorem smul (h : LinearOn hL T x u v f g) (c : 𝕜) :
    LinearOn hL T (c•x) (c•u) (c•v) (c•f) (c•g) := by
  refine ⟨⟨h.eqn.1.smul c,fun t ht => ?_⟩,
    ⟨continuousOn_const.smul h.space.1,h.space.2.1.const_smul c,h.space.2.2.1.const_smul c,?_⟩,
    ⟨h.trace.1.const_smul c,fun t ht => ?_⟩⟩
  · obtain ⟨ha,he⟩ := h.eqn.2 t ht
    simp only [Pi.smul_apply,map_smul,he,integral_smul,smul_add]
    exact ⟨ha.smul c,trivial⟩
  · filter_upwards [h.space.2.2.2] with t ht
    exact ht.smul hL.le c
  · simpa only [Pi.smul_apply,integral_smul,smul_sub] using (h.trace.2 t ht).smul hL.le c

end LinearOn
end Proof
end Kdv
