module

public import KdvSolution.Proof.ModelUnique

/-!
# The actual leading trace and its invariant fourth-degree mean
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm

variable {N : ℕ} (q : NormalForm N)

theorem G_cont (z : Z N) : Continuous (G q.m z) :=
  q.t₂.cont.comp (R_smooth z).continuous

theorem G_periodic (z : Z N) : Function.Periodic (G q.m z) (period N) :=
  fun t => congrArg q.m.τ₂ (rotate_period q.crit t z)

theorem G_scale (r : ℝ) (z : Z N) (t : ℝ) : G q.m (r • z) t = r ^ 2 * G q.m z t := by
  rw [G,G,R_smul q.crit,q.t₂.scale,smul_eq_mul]

theorem G_shift (z : Z N) (s t : ℝ) : G q.m (R t z) s = G q.m z (s+t) := by
  rw [G,G,rotate_add q.crit]

theorem D_hom : Homogeneous 4 (D q.m) := by
  have hτ : Homogeneous 4 (fun z => q.m.τ₂ z ^ 2) := by
    simp only [sq]
    exact q.t₂.bilin q.t₂ (ContinuousLinearMap.mul ℝ ℝ)
  have hi := hτ.integrated 0 (period N) (rotation q.crit)
    (fun _ => ContinuousLinearMap.id ℝ ℝ) (R_joint N) continuous_snd
  have he : D q.m = fun z => (period N)⁻¹ • (∫ s in (0:ℝ)..period N, G q.m z s ^ 2) := by
    funext z
    rw [D,as_intervalIntegral (period_pos q.crit).le,div_eq_mul_inv,mul_comm,smul_eq_mul]
  rw [he]
  exact hi.smul _

theorem G_sq_periodic (z : Z N) :
    Function.Periodic (fun s => G q.m z s ^ 2) (period N) :=
  fun t => congrArg (fun x => x ^ 2) (q.G_periodic z t)

theorem D_rotate (t : ℝ) (z : Z N) : D q.m (R t z) = D q.m z := by
  simp only [D,as_intervalIntegral (period_pos q.crit).le,q.G_shift]
  rw [circle_shift (q.G_sq_periodic z)]

theorem D_multiple (n : ℕ) (hn : 0 < n) (z : Z N) :
    (∫ s, G q.m z s ^ 2 ∂interval (n * period N)) / (n * period N) = D q.m z := by
  have hp := period_pos q.crit
  rw [D,as_intervalIntegral (show 0 ≤ (n:ℝ) * period N by positivity),
    as_intervalIntegral hp.le,circle_multiple (q.G_sq_periodic z) ((q.G_cont z).pow 2),
    smul_eq_mul,mul_div_mul_left _ _ (by positivity : (n:ℝ) ≠ 0)]

theorem D_nonneg (z : Z N) : 0 ≤ D q.m z := by
  exact div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (period_pos q.crit).le

end Kdv.Proof.NormalForm
