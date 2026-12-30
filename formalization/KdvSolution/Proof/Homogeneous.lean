module

public import KdvSpec

/-!
# Calculus of the homogeneous polynomials in the model
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Homogeneous

variable {N k j : ℕ} {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : Z N → E} {g : Z N → F}

theorem scale (h : Homogeneous k f) (r : ℝ) (x : Z N) : f (r • x) = r ^ k • f x := by
  obtain ⟨A,hA⟩ := h
  rw [hA,hA]
  simpa using A.map_smul_univ (fun _ => r) (fun _ => x)

theorem analytic (h : Homogeneous k f) (x : Z N) : AnalyticAt ℝ f x := by
  obtain ⟨A,hA⟩ := h
  let e : Z N →L[ℝ] (Fin k → Z N) := ContinuousLinearMap.pi (fun _ => .id _ _)
  have he : f = A ∘ e := funext hA
  rw [he]
  exact A.analyticAt.comp (e.analyticAt x)

theorem diff (h : Homogeneous k f) : Differentiable ℝ f :=
  fun x => (h.analytic x).differentiableAt

theorem cont (h : Homogeneous k f) : Continuous f := h.diff.continuous

theorem vanish (h : Homogeneous k f) (hk : k ≠ 0) : f 0 = 0 := by
  simpa [zero_pow hk] using h.scale 0 0

theorem bound (h : Homogeneous k f) : ∃ C > 0, ∀ x, ‖f x‖ ≤ C * ‖x‖ ^ k := by
  obtain ⟨A,hA⟩ := h
  refine ⟨‖A‖+1,by positivity,fun x => ?_⟩
  rw [hA]
  apply (A.le_opNorm _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  gcongr
  linarith

/-- Recover the exact multilinear coefficient by restricting the Taylor series to each ray. -/
theorem of_analytic (ha : AnalyticAt ℝ f 0)
    (hs : ∀ r : ℝ, ∀ x, f (r • x) = r ^ k • f x) : Homogeneous k f := by
  obtain ⟨p,hp⟩ := ha
  refine ⟨p k,fun z => ?_⟩
  let d := (ContinuousLinearMap.id ℝ ℝ).smulRight z
  let q : FormalMultilinearSeries ℝ ℝ E := fun n =>
    if n = k then ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (f z) else 0
  have hq : HasFPowerSeriesAt (f ∘ d) q 0 := by
    refine ⟨⊤,?_,by simp,?_⟩
    · rw [q.radius_eq_top_of_eventually_eq_zero]
      filter_upwards [eventually_gt_atTop k] with n hn
      simp [q,hn.ne']
    intro t _
    have h0 : HasSum (fun n => q n (fun _ => t)) (q k (fun _ => t)) :=
      hasSum_single k (fun n hn => by simp [q,hn])
    rw [Function.comp_apply,zero_add]
    change HasSum _ (f (t • z))
    simpa [q,hs] using h0
  have hd : HasFPowerSeriesAt f p (d 0) := by rwa [map_zero]
  have he := hq.eq_formalMultilinearSeries hd.compContinuousLinearMap
  have hh := congrArg (fun s : FormalMultilinearSeries ℝ ℝ E => s k (fun _ => 1)) he
  simpa [q,FormalMultilinearSeries.compContinuousLinearMap,d] using hh

theorem linear (A : Z N →L[ℝ] E) : Homogeneous 1 (fun x => A x) :=
  of_analytic (A.analyticAt 0) (by simp)

theorem post (h : Homogeneous k f) (A : E →L[ℝ] F) :
    Homogeneous k (fun x => A (f x)) := by
  apply of_analytic ((A.analyticAt _).comp (h.analytic 0))
  simp [h.scale]

theorem add (h : Homogeneous k f) {u : Z N → E} (hu : Homogeneous k u) :
    Homogeneous k (fun x => f x + u x) := by
  apply of_analytic ((h.analytic 0).add (hu.analytic 0))
  simp [h.scale,hu.scale,smul_add]

theorem sub (h : Homogeneous k f) {u : Z N → E} (hu : Homogeneous k u) :
    Homogeneous k (fun x => f x - u x) := by
  apply of_analytic ((h.analytic 0).sub (hu.analytic 0))
  simp [h.scale,hu.scale,smul_sub]

theorem smul (h : Homogeneous k f) (c : ℝ) : Homogeneous k (fun x => c • f x) :=
  h.post (c • ContinuousLinearMap.id ℝ E)

theorem bilin (h : Homogeneous k f) (hu : Homogeneous j g) (A : E →L[ℝ] F →L[ℝ] G) :
    Homogeneous (k+j) (fun x => A (f x) (g x)) := by
  apply of_analytic ((A.analyticAt_bilinear _).comp ((h.analytic 0).prod (hu.analytic 0)))
  intro r x
  simp [h.scale,hu.scale,smul_smul,pow_add,mul_comm]

end Kdv.Homogeneous
