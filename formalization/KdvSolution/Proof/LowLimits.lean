module

public import KdvSolution.Proof.ListedActions

/-!
# Individual limits, exclusion and attainability through dimension three
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm.Regime.Tracking

variable {N n : ℕ} {a : Pair} {T ε r x y s : ℝ} {u : State N} {q : NormalForm N}
  {g : q.Regime T}

variable (d : g.Tracking)
include d

theorem class_one (hd : dim N = 1) : Classification N q.U := by
  have ha := (dim_one hd).2
  obtain ⟨b,hb,h⟩ := g.choose_stationary
  have lim (u : State N) (hu : ‖u‖ ≤ min b d.radius) (hf : ¬Fast (q.U u)) :
      NormLimit (q.U u) 3 := by
    obtain ⟨h1,h2⟩ := le_min_iff.mp hu
    obtain ⟨x,hx,_,ht⟩ := h u h1
    exact g.stationary_orbit ha (h2.trans d.radius_eps) (d.slow h2 (mt (d.iff_fast h2).mp hf)) hx ht
  constructor
  · refine ⟨min b d.radius,lt_min hb d.radius_pos,fun u hu =>
      ⟨d.zero_iff (le_min_iff.mp hu).2,fun hf => ⟨3,?_,by norm_num,lim u hu hf⟩⟩⟩
    simp [listed,hd]
  intro s hs
  have he : s = 3 := by simpa [listed,hd] using hs
  subst s
  refine ⟨by norm_num,fun r hr => ?_⟩
  obtain ⟨u,hu,h0,h1,hf⟩ := d.small_slow (lt_min hr hb)
  exact ⟨u,hu,(lt_min_iff.mp h0).1,hf,lim u (le_min (lt_min_iff.mp h0).2.le h1) hf⟩

theorem class_plane (ha : Kdv.positive N = {a})
    (he : ∀ s, s ∈ listed N ↔ ∃ v ∈ levels N a, s = Real.sqrt (v.1+v.2)) :
    Classification N q.U := by
  obtain ⟨b,hb,h⟩ := g.choose_stationary
  constructor
  · refine ⟨min b d.radius,lt_min hb d.radius_pos,fun u hu =>
      ⟨d.zero_iff (le_min_iff.mp hu).2,fun hf => ?_⟩⟩
    obtain ⟨h1,h2⟩ := le_min_iff.mp hu
    obtain ⟨x,hx,hs,ht⟩ := h u h1
    have hslow := d.slow h2 (mt (d.iff_fast h2).mp hf)
    obtain ⟨y,hy,hl⟩ := g.single_orbit ha (h2.trans d.radius_eps) hslow hx hs ht
    exact ⟨_,(he _).mpr ⟨(x,y),hy,rfl⟩,slow_positive hslow hl.2.2.2,hl.2.2.2⟩
  intro s hs
  obtain ⟨v,hv,rfl⟩ := (he s).mp hs
  have hp := only_mode ha
  have hpos := level_pos hp (delta_pos q.crit g.test hp) hv
  refine ⟨hpos,fun r hr => ?_⟩
  obtain ⟨u,hu,hu',hl⟩ := g.attain_levels hp (separated_singleton ha) hv hr
  exact ⟨u,hu,hu',not_fast_of_pos hpos hl.2.2.2,hl.2.2.2⟩

theorem classify (hd : dim N ≤ 3) : Classification N q.U := by
  have hp := dim_pos q.crit
  rcases (by omega : dim N = 1 ∨ dim N = 2 ∨ dim N = 3) with hd|hd|hd
  · exact d.class_one hd
  · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (dim_two hd).2
    exact d.class_plane ha (fun _ => list_two hd ha)
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (dim_three hd).2
  exact d.class_plane ha (fun _ => list_three hd ha)

end Kdv.Proof.NormalForm.Regime.Tracking
