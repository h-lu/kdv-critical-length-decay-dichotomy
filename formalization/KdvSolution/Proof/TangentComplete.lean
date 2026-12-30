module

public import KdvSolution.Proof.CompleteIVP

/-!
# Complete flows for tangential extensions
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → E} {x y : ℝ → E} {a b t : ℝ} {s u : Set ℝ}

def Tangential (f : E → E) := ∀ x, inner ℝ x (f x) = 0

omit [FiniteDimensional ℝ E] in
theorem Tracks.preserve_norm (hx : Tracks f x s) (hs : Convex ℝ s) (hf : Tangential f)
    (ha : a ∈ s) (hb : b ∈ s) : ‖x b‖ = ‖x a‖ := by
  have he : AntitoneOn (fun t => ‖x t‖^2) s :=
    deriv_decreasing hs (fun t ht => (hx t ht).norm_sq)
      (fun t _ => by rw [hf,mul_zero])
  have hd : MonotoneOn (fun t => ‖x t‖^2) s :=
    deriv_increasing hs (fun t ht => (hx t ht).norm_sq)
      (fun t _ => by rw [hf,mul_zero])
  have eq : ‖x b‖^2 = ‖x a‖^2 := by
    rcases le_total a b with h|h
    · exact le_antisymm (he ha hb h) (hd ha hb h)
    exact le_antisymm (hd hb ha h) (he hb ha h)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq

theorem tangent_complete (hf : ContDiff ℝ 1 f) (ht : Tangential f) (z : E) :
    ∃ x : ℝ → E, x 0 = z ∧ ∀ t, HasDerivAt x (f (x t)) t := by
  have hn : RadialDecrease (fun x => -f x) := fun x => by rw [inner_neg_right,ht,neg_zero]
  obtain ⟨u,h0,hu⟩ := complete_ivp hf (fun x => (ht x).le) z
  obtain ⟨v,h1,hv⟩ := complete_ivp hf.neg hn z
  let x := fun t : ℝ => if 0 ≤ t then u t else v (-t)
  have he : EqOn x u (Ici 0) := fun t ht => ite_eq_left ht
  have he' : EqOn x (fun t => v (-t)) (Iic 0) := by
    intro t ht
    rcases lt_or_eq_of_le ht with h|rfl
    · exact ite_eq_right (not_le.mpr h)
    simp [x,h0,h1]
  have hU : Tracks f x (Ici 0) := by
    intro t h
    rw [he h]
    exact (hu t h).congr_of_mem (fun _ hh => he hh) h
  have hV : Tracks f x (Iic 0) := by
    intro t h
    rw [he' h]
    have hd := (hv (-t) (neg_nonneg.mpr h)).scomp t
      (hasDerivAt_id' t).neg.hasDerivWithinAt
      (show MapsTo (fun t : ℝ => -t) (Iic 0) (Ici 0) from fun _ h => neg_nonneg.mpr h)
    rw [neg_one_smul,neg_neg] at hd
    exact hd.congr_of_mem (fun _ hh => he' hh) h
  refine ⟨x,(he (mem_Ici.mpr le_rfl)).trans h0,fun t => ?_⟩
  rcases lt_trichotomy t 0 with h|rfl|h
  · exact (hV t h.le).hasDerivAt (Iic_mem_nhds h)
  · have hd := (hV 0 le_rfl).union (hU 0 le_rfl)
    rwa [Iic_union_Ici,hasDerivWithinAt_univ] at hd
  exact (hU t h.le).hasDerivAt (Ici_mem_nhds h)

theorem entire_unique (hf : ContDiff ℝ 1 f)
    (hx : ∀ t, HasDerivAt x (f (x t)) t) (hy : ∀ t, HasDerivAt y (f (y t)) t)
    (h0 : x 0 = y 0) (s : ℝ) : x s = y s := by
  have hu (S : Set ℝ) : Tracks f x S := fun t _ => (hx t).hasDerivWithinAt
  have hv (S : Set ℝ) : Tracks f y S := fun t _ => (hy t).hasDerivWithinAt
  rcases le_total 0 s with h|h
  · exact (hu _).unique (hv _) hf h0 (right_mem_Icc.mpr h)
  exact (hu _).backward (hv _) hf h0 (left_mem_Icc.mpr h)

end Kdv.Proof
