module

public import KdvSolution.Proof.Rotations

/-!
# The generator on the neutral modes and their zero trace
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {t s T : ℝ}

theorem R_deriv_zero (z : Z N) : HasDerivAt (fun t => R t z) (AM z) 0 :=
  (R_smooth z 0).hasDerivAt

theorem R_deriv (h : Critical N) (z : Z N) (t : ℝ) :
    HasDerivAt (fun s => R s z) (AM (R t z)) t := by
  have hd : HasDerivAt (fun s => R s (R t z)) (AM (R t z)) (t-t) := by
    rw [sub_self]
    exact R_deriv_zero _
  simpa only [← rotate_add h,sub_add_cancel] using hd.comp_sub_const t t

theorem R_neg_deriv (h : Critical N) (z : Z N) :
    HasDerivAt (fun s => R (-s) z) (-AM z) 0 := by
  have hd := (R_deriv h z (-0)).scomp 0 (hasDerivAt_id' (0:ℝ)).neg
  simpa only [Function.comp_def,neg_zero,rotate_zero h,neg_one_smul] using hd

def generatorM (h : Critical N) : Z N →L[ℝ] Z N :=
  LinearMap.toContinuousLinearMap
    { toFun := AM
      map_add' := by
        intro x y
        exact (R_deriv_zero (x+y)).unique <| by
          simp only [R_add h]
          exact (R_deriv_zero x).add (R_deriv_zero y)
      map_smul' := by
        intro r x
        exact (R_deriv_zero (r • x)).unique <| by
          simp only [R_smul h]
          exact (R_deriv_zero x).const_smul r }

theorem AM_commute (h : Critical N) (t : ℝ) (z : Z N) :
    AM (R t z) = R t (AM z) := by
  apply (R_deriv_zero (R t z)).unique
  have he : (fun s => R s (R t z)) = (rotation h t) ∘ (fun s => R s z) := by
    funext s
    change R s (R t z) = R t (R s z)
    rw [← rotate_add h,← rotate_add h,add_comm]
  rw [he]
  exact (rotation h t).hasFDerivAt.comp_hasDerivAt _ (R_deriv_zero _)

theorem AM_inner (h : Critical N) (z : Z N) : inner ℝ z (AM z) = 0 := by
  have hd := MD.norm_within (𝕜:=ℝ)
    ((R_deriv_zero z).hasDerivWithinAt (s:=Ici 0))
  have he := hd.derivWithin (uniqueDiffWithinAt_Ici 0)
  simp only [norm_rotate h,rotate_zero h,RCLike.re_to_real] at he
  rw [(hasDerivWithinAt_const 0 (Ici (0:ℝ)) (‖z‖^2)).derivWithin
    (uniqueDiffWithinAt_Ici 0)] at he
  exact (mul_eq_zero.mp he.symm).resolve_left two_ne_zero

theorem mode_graph (h : Critical N) (z : Z N) :
    Graph (z:State N) (AM z:State N) 0 := by
  have hd := (M N).subtypeL.hasFDerivAt.comp_hasDerivAt 0 (R_deriv_zero z)
  have ha : Forward (z:State N) (AM z:State N) := by
    apply ((maximal (len_pos h) ℝ).generator _ _).mp
    apply hd.hasDerivWithinAt.congr
    · exact fun t ht => S_mode h ht z
    exact S_mode h le_rfl z
  obtain ⟨v,τ,hv⟩ := forward_jet (len_pos h).le ha
  have he := hv.energy (len_pos h).le
  have hz : inner ℝ (z:State N) (AM z:State N) = 0 := AM_inner h z
  rw [hz,mul_zero,eq_neg_iff_add_eq_zero,zero_add] at he
  obtain rfl := norm_eq_zero.mp (sq_eq_zero_iff.mp he)
  exact hv.graph (len_pos h).le

end Kdv.Proof
