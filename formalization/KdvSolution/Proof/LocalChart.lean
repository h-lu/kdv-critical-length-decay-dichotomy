module

public import KdvSolution.Proof.PeriodStep

/-!
# Arbitrarily small common coordinate neighborhoods with quantitative inversion
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm

variable {N : ℕ} (q : NormalForm N)

variable {T r m M₀ C A ε lo hi : ℝ} {z : Z N} {w : Stable N}

theorem reassemble_zero : q.reassemble 0 0 = 0 := by simp [reassemble,q.W_zero]

structure LocalChart (ε r : ℝ) : Prop where
  pos : 0 < ε
  gap : 8 * ε < r
  chart : Chart q.m ε r
  inverse : ∀ z y : Z N, ‖z‖ ≤ r → ‖y‖ ≤ r → ∀ w v : Stable N,
    ‖z-y‖ + ‖w-v‖ ≤ 4 * ‖q.reassemble z w - q.reassemble y v‖

theorem chart_below (hr : 0 < r) : ∃ ε a, a ≤ r ∧ q.LocalChart ε a := by
  obtain ⟨b,hb,c,hc,h,h'⟩ := q.local_coordinates
  let a := min r c
  have ha : 0 < a := lt_min hr hc
  let e := min b (a/16)
  have he : 0 < e := by unfold e; positivity
  have hh : 8*e < a := by linarith [show e ≤ a/16 from min_le_right _ _]
  refine ⟨e,a,min_le_left _ _,he,hh,?_,fun z y hz hy =>
    h' z y (hz.trans (min_le_right _ _)) (hy.trans (min_le_right _ _))⟩
  intro u hu
  obtain ⟨z,w,hz,hd,hi⟩ := h u (hu.trans (min_le_left _ _))
  have hv := h' z 0 (by linarith [norm_nonneg w]) (by simpa using hc.le) w 0
  change u = q.reassemble z w at hd
  rw [sub_zero,sub_zero,q.reassemble_zero,sub_zero,← hd] at hv
  exact ⟨z,w,by linarith,hd,fun y v hy => hi y v (hy.trans_le (min_le_right _ _))⟩

namespace LocalChart
variable {q} {u : State N}

theorem radius_pos (h : q.LocalChart ε r) : 0 < r := by linarith [h.pos,h.gap]

theorem size (h : q.LocalChart ε r) (hz : ‖z‖+‖w‖ < r) (hu : Decomposes q.m u z w) :
    ‖z‖ + ‖w‖ ≤ 4*‖u‖ := by
  have hh := h.inverse z 0 (by linarith [norm_nonneg w]) (by simpa using h.radius_pos.le) w 0
  change u = q.reassemble z w at hu
  rwa [sub_zero,sub_zero,q.reassemble_zero,sub_zero,← hu] at hh

theorem compare (h : q.LocalChart ε r) {y : Z N} {v : Stable N}
    (hu : ‖u‖ ≤ ε) (hz : ‖z‖+‖w‖ < r) (hd : Decomposes q.m u z w)
    (hy : ‖y‖+‖v‖ < r) (he : Decomposes q.m u y v) : y = z ∧ v = w := by
  obtain ⟨p,a,_,_,hi⟩ := h.chart u hu
  obtain ⟨h1,h2⟩ := hi _ _ hz hd
  obtain ⟨h3,h4⟩ := hi _ _ hy he
  exact ⟨h3.trans h1.symm,h4.trans h2.symm⟩

theorem restrict (h : q.LocalChart ε r) {b : ℝ} (hb : 0 < b) (hle : b ≤ ε) :
    q.LocalChart b r :=
  ⟨hb,by linarith [h.gap],fun u hu => h.chart u (hu.trans hle),h.inverse⟩
end LocalChart

end Kdv.Proof.NormalForm
