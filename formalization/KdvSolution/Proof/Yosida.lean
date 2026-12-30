module

public import KdvSolution.Proof.ResolventLimit

/-!
# Yosida approximants, contraction, and the comparison estimate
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


omit [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
theorem norm_deriv {f : ℝ → E} {y : E} {t : ℝ} (hd : HasDerivAt f y t) :
    HasDerivAt (fun s => ‖f s‖^2) (2*RCLike.re ⟪f t,y⟫_𝕜) t := by
  have h := (RCLike.reCLM (K:=𝕜)).hasFDerivAt.comp_hasDerivAt t (hd.inner 𝕜 hd)
  change HasDerivAt (fun s => RCLike.re ⟪f s,f s⟫_𝕜)
    (RCLike.re (⟪f t,y⟫_𝕜 + ⟪y,f t⟫_𝕜)) t at h
  simpa only [inner_self_eq_norm_sq,map_add,inner_re_symm y,two_mul] using h

omit [CompleteSpace E] in
theorem B_diss (n : ℕ) (x : E) : RCLike.re ⟪x,H.B n x⟫_𝕜 ≤ 0 := by
  have hh := H.diss (H.J_graph n x)
  have he := H.J_eq n x
  calc
    _ = RCLike.re ⟪H.J n x - dt n • H.B n x,H.B n x⟫_𝕜 := by rw [he]
    _ ≤ _ := by
      rw [inner_sub_left,map_sub,RCLike.real_smul_eq_coe_smul (K:=𝕜),inner_smul_real_left,
        RCLike.smul_re,inner_self_eq_norm_sq]
      exact sub_nonpos.mpr (hh.trans (mul_nonneg (dt_pos n).le (sq_nonneg _)))

omit [CompleteSpace E] in
theorem eval_deriv {F : ℝ → E →L[𝕜] E} {D : E →L[𝕜] E} {t : ℝ}
    (h : HasDerivAt F D t) (x : E) : HasDerivAt (fun u => F u x) (D x) t :=
  ((ContinuousLinearMap.apply 𝕜 E x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

local instance realOpAlg : NormedAlgebra ℝ (E →L[𝕜] E) where
  toAlgebra := Algebra.ofModule smul_mul_assoc mul_smul_comm
  norm_smul_le := norm_smul_le

def Y (n : ℕ) (t : ℝ) : E →L[𝕜] E := NormedSpace.exp (t • H.B n)

omit [CompleteSpace E] in
theorem Y_zero (n : ℕ) : H.Y n 0 = 1 := by rw [Y,zero_smul,NormedSpace.exp_zero]

theorem Y_add (n : ℕ) (s t : ℝ) : H.Y n (s+t) = H.Y n s * H.Y n t := by
  let : NormedAlgebra ℚ (E →L[𝕜] E) := .restrictScalars ℚ 𝕜 _
  rw [Y,add_smul,NormedSpace.exp_add_of_commute]
  · rfl
  exact ((Commute.refl _).smul_left _).smul_right _

theorem Y_deriv (n : ℕ) (t : ℝ) : HasDerivAt (H.Y n) (H.Y n t * H.B n) t :=
  hasDerivAt_exp_smul_const (H.B n) t

theorem Y_apply_deriv (n : ℕ) (x : E) (t : ℝ) :
    HasDerivAt (fun s => H.Y n s x) (H.Y n t (H.B n x)) t :=
  eval_deriv (H.Y_deriv n t) x

theorem Y_contract (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : E) : ‖H.Y n t x‖ ≤ ‖x‖ := by
  have hd (s : ℝ) : HasDerivAt (fun u => H.Y n u x) (H.B n (H.Y n s x)) s :=
    eval_deriv (hasDerivAt_exp_smul_const' (H.B n) s) x
  have hm := antitone_of_hasDerivAt_nonpos (fun s => norm_deriv (𝕜:=𝕜) (hd s))
    (fun s => mul_nonpos_of_nonneg_of_nonpos (by norm_num) (H.B_diss n _)) ht
  simp only [Y_zero,one_apply_eq_self] at hm
  nlinarith [norm_nonneg x]

theorem Y_dist (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x y : E) :
    dist (H.Y n t x) (H.Y n t y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact H.Y_contract n ht _

theorem cross_deriv (m n : ℕ) (t s : ℝ) (x : E) :
    HasDerivAt (fun r => H.Y m r (H.Y n (t-r) x))
      (H.Y m s (H.Y n (t-s) (H.B m x - H.B n x))) s := by
  have h1 : HasDerivAt (fun r => H.Y n (t-r)) (-(H.Y n (t-s)*H.B n)) s := by
    simpa [Function.comp_def] using (H.Y_deriv n (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)
  have h2 := eval_deriv (𝕜:=𝕜) ((H.Y_deriv m s).mul h1) x
  have hc : Commute (H.B m) (H.Y n (t-s)) :=
    ((H.B_comm m n).smul_right _).exp_right
  apply h2.congr_deriv
  rw [mul_assoc,hc.eq, mul_neg,← sub_eq_add_neg,← mul_sub,← mul_sub]
  simp only [mul_apply_eq_comp,sub_apply]

theorem Y_compare (m n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    dist (H.Y m t x) (H.Y n t x) ≤ dist (H.B m x) (H.B n x)*t := by
  have hd := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (H.cross_deriv m n t s x).hasDerivWithinAt)
    (fun s (hs : s ∈ Icc (0:ℝ) t) => (H.Y_contract m hs.1 _).trans (H.Y_contract n (sub_nonneg.mpr hs.2) _))
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  simpa only [sub_self,sub_zero,Y_zero,one_apply_eq_self,
    Real.norm_eq_abs,abs_of_nonneg ht,dist_eq_norm] using hd

end Kdv.Proof.MD
