module

public import KdvSolution.Proof.LaxDerivative
public import KdvSolution.Proof.Remainders
public import KdvSolution.Proof.TimeParseval

/-!
# Differentiating the pullback of the endpoint on the normal-form graph
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm


open SturmTheory
variable {N n : ℕ} (q : NormalForm N) {r s t : ℝ}

def pull (n : ℕ) := ell q.length n ∘ Kdv.W q.m

theorem pull_analytic (n : ℕ) (z : Z N) : AnalyticAt ℝ (q.pull n) z :=
  (ell_analytic q.length n _).comp (q.W_analytic z)

theorem pull_zero (he : len N = 2*π*n) : q.pull n 0 = 0 := by
  rw [pull,Function.comp_apply,q.W_zero,ell_zero q.length he]

theorem Dpull (n : ℕ) (z v : Z N) :
    fderiv ℝ (q.pull n) z v =
    fderiv ℝ (ell q.length n) (Kdv.W q.m z) (fderiv ℝ (Kdv.W q.m) z v) := by
  rw [pull,fderiv_comp z (ell_analytic q.length n _).differentiableAt
    (q.W_analytic z).differentiableAt]
  rfl

theorem Dpull_zero (hs : Stationary N) (he : len N = 2*π*n) (v : Z N) :
    fderiv ℝ (q.pull n) 0 v = c v := by
  rw [q.Dpull,q.W_zero,q.W_deriv.fderiv,Submodule.subtypeL_apply,zero_formula q.length he,
    ← projection_formula hs,P_self]

theorem pull_lax (n : ℕ) (z : Z N) :
    (1+3/2*c z) * fderiv ℝ (q.pull n) z (AM z) +
      fderiv ℝ (q.pull n) z (q.m.K₃ z) =
    q.traceW z / 6 * q.pull n z +
      fderiv ℝ (ell q.length n) (Kdv.W q.m z) (q.defect z) := by
  have hd : fderiv ℝ (Kdv.W q.m) z (q.field z) =
      q.AW z + q.forceW z + q.defect z := by
    rw [← q.cancels]; abel
  have hl : fderiv ℝ (ell q.length n) (Kdv.W q.m z) (q.AW z + q.forceW z) =
      q.traceW z / 6 * q.pull n z := lax q.length n (q.jetW z)
  have h := q.Dpull n z (q.field z)
  rw [hd,map_add,hl,field,(q.trace_formula z).1,rotationDrift,map_add,map_add,map_smul,
    smul_eq_mul] at h
  rw [← h]
  ring

theorem pull_secant (he : len N = 2*π*n) (hr : 0 < r) (z : Z N) :
    ∃ s ∈ Ioo (0:ℝ) r, q.pull n (r • z) = r * fderiv ℝ (q.pull n) (s • z) z := by
  let f (t : ℝ) := q.pull n (t • z)
  let g (t : ℝ) := fderiv ℝ (q.pull n) (t • z) z
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have h := (hasDerivAt_id' t).smul_const z
    rw [one_smul] at h
    exact (q.pull_analytic n _).differentiableAt.hasFDerivAt.comp_hasDerivAt _ h
  obtain ⟨s,hs,hh⟩ := exists_hasDerivAt_eq_slope f g hr
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
    (fun t _ => hd t)
  simp only [f,g,zero_smul,q.pull_zero he,sub_zero] at hh
  exact ⟨s,hs,by rw [hh,mul_div_cancel₀ _ hr.ne']⟩

def scaledDefect (r : ℝ) (y : Z N) :=
  r • q.E₄ y + r^2 • q.E₅ y + r^3 • q.E₆ y

theorem defect_scale (r : ℝ) (y : Z N) :
    q.defect (r • y) = r^3 • q.scaledDefect r y := by
  simp only [defect,scaledDefect,q.hom₄.scale,q.hom₅.scale,q.hom₆.scale,
    smul_add,smul_smul]
  ring_nf

end Kdv.Proof.NormalForm
