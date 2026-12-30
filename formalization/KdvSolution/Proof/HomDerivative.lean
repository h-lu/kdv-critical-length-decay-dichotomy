module

public import KdvSolution.Proof.Homogeneous

/-!
# Differentiating the multilinear diagonal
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

theorem dscale (h : Homogeneous k f) (r : ℝ) (x y : Z N) :
    r • fderiv ℝ f (r • x) y = (r^k) • fderiv ℝ f x y := by
  have ha := (h.diff (r • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)
  have hb := (h.diff x).hasFDerivAt.const_smul (r^k)
  have he : f ∘ (fun z : Z N => r • z) = (r^k) • f := funext (h.scale r)
  rw [he] at ha
  have hh := DFunLike.congr_fun (ha.unique hb) y
  simpa using hh

theorem dzero (h : Homogeneous k f) (hk : 1 < k) : fderiv ℝ f 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change fderiv ℝ f 0 x = 0
  by_contra hx
  have he := h.dscale 2 0 x
  rw [smul_zero] at he
  have hs := smul_left_injective ℝ hx he
  exact ((pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)) hk).ne
    (by simpa using hs)

theorem derivative [CompleteSpace E] (hk0 : 0 < k) (h : Homogeneous (k+1) f) :
    Homogeneous k (fderiv ℝ f) := by
  apply of_analytic (h.analytic 0).fderiv
  intro r x
  by_cases hr : r = 0
  · subst r
    rw [zero_smul]
    rw [zero_pow hk0.ne',zero_smul,h.dzero (by omega)]
  apply ContinuousLinearMap.ext
  intro y
  apply smul_right_injective E hr
  change r • fderiv ℝ f (r • x) y = r • (r ^ k • fderiv ℝ f x y)
  rw [h.dscale,smul_smul,pow_succ']

theorem apply {u : Z N → (F →L[ℝ] E)}
    (h : Homogeneous k u) (hu : Homogeneous j g) :
    Homogeneous (k+j) (fun x => u x (g x)) :=
  h.bilin hu (ContinuousLinearMap.id ℝ (F →L[ℝ] E))

end Kdv.Homogeneous
