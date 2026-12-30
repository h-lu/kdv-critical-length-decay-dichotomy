module

public import KdvSolution.Proof.Trajectories

/-!
# Completeness for finite-dimensional dissipative vector fields
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → E} {x y : ℝ → E} {a b t : ℝ} {s u : Set ℝ}

theorem deriv_decreasing {f g : ℝ → ℝ} (hs : Convex ℝ s)
    (hd : ∀ t ∈ s, HasDerivWithinAt f (g t) s t) (hn : ∀ t ∈ s, g t ≤ 0) :
    AntitoneOn f s :=
  antitoneOn_of_hasDerivWithinAt_nonpos hs
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht => hn t (interior_subset ht))

theorem deriv_increasing {f g : ℝ → ℝ} (hs : Convex ℝ s)
    (hd : ∀ t ∈ s, HasDerivWithinAt f (g t) s t) (hn : ∀ t ∈ s, 0 ≤ g t) :
    MonotoneOn f s :=
  monotoneOn_of_hasDerivWithinAt_nonneg hs
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht => hn t (interior_subset ht))

def RadialDecrease (f : E → E) : Prop := ∀ z, inner ℝ z (f z) ≤ 0

omit [FiniteDimensional ℝ E] in
theorem Tracks.nonincreasing (hx : Tracks f x s) (hs : Convex ℝ s) (hd : RadialDecrease f) :
    AntitoneOn (fun t => ‖x t‖) s := by
  have he := deriv_decreasing hs (fun t ht => (hx t ht).norm_sq)
    (fun t _ => mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hd _))
  intro a ha b hb hab
  exact le_of_sq_le_sq (he ha hb hab) (norm_nonneg _)

theorem finite_ivp (hf : ContDiff ℝ 1 f) (hd : RadialDecrease f) (z : E) (ht : 0 ≤ t) :
    ∃ x, x 0 = z ∧ Tracks f x (Icc 0 t) := by
  let φ : ContDiffBump (0:E) := ⟨‖z‖+1,‖z‖+2,by positivity,by linarith⟩
  let g := fun y => φ y • f y
  have hg : ContDiff ℝ 1 g := φ.contDiff.smul hf
  have hn : RadialDecrease g := fun y => by
    rw [show g y = φ y • f y from rfl,real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos φ.nonneg (hd y)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) φ.rOut).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  let L := max C 0
  have hL : 0 ≤ L := le_max_right _ _
  have hb (y : E) : ‖g y‖ ≤ L := by
    rcases le_total (dist y 0) φ.rOut with hy|hy
    · exact (hC y (Metric.mem_closedBall.mpr hy)).trans (le_max_left _ _)
    simp only [g,φ.zero_of_le_dist hy,zero_smul,norm_zero]
    exact hL
  obtain ⟨K,hK⟩ := ball_lipschitz hg (‖z‖+L*t)
  obtain ⟨p,h0,hp⟩ := bounded_ivp ht (by positivity) hL hK (fun y _ => hb y)
    (z:=z) (by linarith)
  have hp' : Tracks g p (Icc 0 t) := fun s hs => (hp s hs).1
  refine ⟨p,h0,fun s hs => ?_⟩
  have hs' := hp'.nonincreasing (convex_Icc _ _) hn (left_mem_Icc.mpr ht) hs hs.1
  change ‖p s‖ ≤ ‖p 0‖ at hs'
  rw [h0] at hs'
  have he : p s ∈ Metric.closedBall (0:E) φ.rIn := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hs'.trans (le_add_of_nonneg_right zero_le_one)
  simpa only [g,φ.one_of_mem_closedBall he,one_smul] using hp' s hs

theorem complete_ivp (hf : ContDiff ℝ 1 f) (hd : RadialDecrease f) (z : E) :
    ∃ x, x 0 = z ∧ Tracks f x (Ici 0) := by
  choose y hy h using fun T : ℝ => finite_ivp hf hd z (le_max_right T 0)
  let x := fun s => y s s
  have hx (T : ℝ) (hT : 0 ≤ T) : EqOn x (y T) (Icc 0 T) := by
    intro t ht
    have hu := h t
    have hv := h T
    rw [max_eq_left ht.1] at hu
    rw [max_eq_left hT] at hv
    exact hu.unique (hv.mono (Icc_subset_Icc_right ht.2)) hf ((hy t).trans (hy T).symm)
      (right_mem_Icc.mpr ht.1)
  refine ⟨x,hy 0,fun t ht => ?_⟩
  have ht' : 0 ≤ t := ht
  have hT : 0 ≤ t+1 := by positivity
  have hu := h (t+1)
  rw [max_eq_left hT] at hu
  have hm : t ∈ Icc 0 (t+1) := ⟨ht',by linarith⟩
  rw [hx _ hT hm]
  exact ((hu t hm).congr_of_mem (fun _ hp => hx _ hT hp) hm).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith : t < t+1)))

end Kdv.Proof
