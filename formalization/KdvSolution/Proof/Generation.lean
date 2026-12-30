module

public import KdvSolution.Proof.Generator

/-!
# Uniqueness from right derivatives and the contraction generation theorem
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.MD


variable {𝕜 : Type} {E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
  {A : E → E → Prop} (H : MD 𝕜 A)


/-- Exactly the five components of Generates, with a general Hilbert graph. -/
def IsGen (A : E → E → Prop) (U : ℝ → E →L[𝕜] E) : Prop :=
  (∀ x, U 0 x=x) ∧
  (∀ s ≥ 0, ∀ t ≥ 0, ∀ x, U (s+t) x = U s (U t x)) ∧
  (∀ t ≥ 0, ∀ x, ‖U t x‖ ≤ ‖x‖) ∧
  (∀ x, ContinuousOn (fun t => U t x) (Ici 0)) ∧
  ∀ x y, HasDerivWithinAt (fun t => U t x) y (Ici 0) 0 ↔ A x y

theorem generation : IsGen A H.S :=
  ⟨H.S_zero,fun _ hs _ ht => H.S_add hs ht,fun t _ => H.S_contract t,
    fun x => (H.S_cont x).continuousOn,H.generator⟩

omit [CompleteSpace E] [IsScalarTower ℝ 𝕜 E] in
theorem norm_within {f : ℝ → E} {y : E} {t : ℝ} {s : Set ℝ}
    (hd : HasDerivWithinAt f y s t) :
    HasDerivWithinAt (fun r => ‖f r‖^2) (2*RCLike.re ⟪f t,y⟫_𝕜) s t := by
  have h := (RCLike.reCLM (K:=𝕜)).hasFDerivAt.comp_hasDerivWithinAt t (hd.inner 𝕜 hd)
  change HasDerivWithinAt (fun r => RCLike.re ⟪f r,f r⟫_𝕜)
    (RCLike.re (⟪f t,y⟫_𝕜 + ⟪y,f t⟫_𝕜)) s t at h
  simpa only [inner_self_eq_norm_sq,map_add,inner_re_symm y,two_mul] using h

omit [CompleteSpace E] [IsScalarTower ℝ 𝕜 E] in
include H in
theorem zero_orbit {f g : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn f (Icc 0 T)) (h0 : f 0 = 0)
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (g t) (Ici t) t)
    (ha : ∀ t ∈ Ico 0 T, A (f t) (g t)) : f T = 0 := by
  have he : ‖f T‖^2 ≤ 0 := image_le_of_deriv_right_le_deriv_boundary
    (f:=fun t => ‖f t‖^2) (f':=fun t => 2*RCLike.re ⟪f t,g t⟫_𝕜)
    (B:=fun _ => 0) (B':=fun _ => 0) (hc.norm.pow 2)
    (fun t ht => norm_within (hd t ht)) (by simp [h0]) continuousOn_const
    (fun _ _ => hasDerivWithinAt_const _ _ _) (fun t ht =>
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (H.diss (ha t ht))) (right_mem_Icc.mpr hT)
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (f T)])

variable {U : ℝ → E →L[𝕜] E}

omit [CompleteSpace E] in
theorem IsGen.shift {x y : E} (hu : IsGen A U) (ha : A x y) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => U (s+t) x) (U t y) (Ici 0) 0 := by
  have hd := ((U t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0
    ((hu.2.2.2.2 x y).mpr ha)
  apply hd.congr
  · intro s hs
    change U (s+t) x = U t (U s x)
    rw [add_comm,hu.2.1 _ ht _ hs]
  · change U (0+t) x = U t (U 0 x)
    rw [zero_add,hu.1]

omit [CompleteSpace E] in
theorem IsGen.invariant {x y : E} (hu : IsGen A U) (ha : A x y) {t : ℝ} (ht : 0 ≤ t) :
    A (U t x) (U t y) := by
  apply (hu.2.2.2.2 _ _).mp
  apply (hu.shift ha ht).congr
  · intro s hs; exact (hu.2.1 s hs t ht x).symm
  rw [zero_add,hu.1]

omit [CompleteSpace E] in
theorem IsGen.deriv {x y : E} (hu : IsGen A U) (ha : A x y) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => U s x) (U t y) (Ici t) t := by
  have hd := (hu.shift ha ht).scomp_of_eq t
    (((hasDerivAt_id' t).sub_const t).hasDerivWithinAt (s:=Ici t))
    (fun s hs => sub_nonneg.mpr hs) (sub_self _).symm
  simpa only [Function.comp_def,one_smul,sub_add_cancel] using hd

theorem unique_solution {f g : ℝ → E} {x y : E} (ha : A x y)
    (h0 : f 0=x) {T : ℝ} (hT : 0 ≤ T) (hc : ContinuousOn f (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (g t) (Ici t) t)
    (ha' : ∀ t ∈ Ico 0 T, A (f t) (g t)) : f T = H.S T x := by
  apply sub_eq_zero.mp
  exact H.zero_orbit (f:=fun t => f t - H.S t x) (g:=fun t => g t - H.S t y) hT
    (hc.sub (H.S_cont x).continuousOn) (by rw [h0,H.S_zero,sub_self])
    (fun t ht => (hd t ht).fun_sub (H.generation.deriv ha ht.1))
    (fun t ht => H.sub (ha' t ht) (H.S_invariant ha ht.1))

theorem unique_semigroup (hu : IsGen A U) : EqOn U H.S (Ici 0) := by
  intro t ht
  ext x
  have he (n : ℕ) : U t (H.J n x) = H.S t (H.J n x) :=
    H.unique_solution (f:=fun s => U s (H.J n x)) (g:=fun s => U s (H.B n x))
      (H.J_graph n x) (hu.1 _) ht ((hu.2.2.2.1 _).mono Icc_subset_Ici_self)
      (fun _ hs => hu.deriv (H.J_graph n x) hs.1) (fun _ hs => hu.invariant (H.J_graph n x) hs.1)
  have h1 := ((U t).continuous.tendsto x).comp (H.J_lim x)
  have h2 := ((H.S t).continuous.tendsto x).comp (H.J_lim x)
  apply tendsto_nhds_unique h1
  exact h2.congr (fun n => (he n).symm)

end Kdv.Proof.MD
