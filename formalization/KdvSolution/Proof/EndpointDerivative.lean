module

public import KdvSolution.Proof.SturmVariation
public import KdvSolution.Proof.Projections

/-!
# The endpoint at zero potential and its linearization by a Wronskian identity
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.SturmTheory


variable {L a b s t x : ℝ} {u p v : H L ℝ} {f g r w : ℝ → ℝ}

variable (hL : 0 < L)

theorem free_pair :
    EqOn (fun t => 2*Real.sin (t/2)) (leftSol hL 0) (Icc 0 L) ∧
    EqOn (fun t => Real.cos (t/2)) (slopeSol hL 0) (Icc 0 L) := by
  apply Driven.compare _ hL (driven_solution _ _ _)
  refine ⟨integrable_const _,by simp,by simp,?_,?_⟩
  · apply primitive_of_deriv _ (by fun_prop)
    intro x
    convert (((hasDerivAt_id' x).div_const 2).sin.const_mul 2) using 1
    ring
  · have hh : PrimitiveOn L (fun t => Real.cos (t/2))
        (fun t => -Real.sin (t/2)/2) := by
      apply primitive_of_deriv _ (by fun_prop)
      intro x
      convert ((hasDerivAt_id' x).div_const 2).cos using 1
      ring
    apply hh.congr
    filter_upwards [Lp.coeFn_zero ℝ 2 (interval L)] with x hx
    rw [potential,hx,Pi.zero_apply]
    ring

variable {n : ℕ}

theorem free_end (he : L = 2*π*n) :
    leftSol hL 0 L = 0 ∧ slopeSol hL 0 L = (-1:ℝ)^n := by
  have ht := right_mem_Icc.mpr hL.le
  rw [← (free_pair hL).1 ht,← (free_pair hL).2 ht]
  dsimp only
  rw [show L/2 = n*π by rw [he]; ring,Real.sin_nat_mul_pi,Real.cos_nat_mul_pi,mul_zero]
  exact ⟨rfl,rfl⟩

theorem ell_zero (he : L = 2*π*n) : ell hL n 0 = 0 := by
  rw [ell_eq,(free_end hL he).1,mul_zero]

theorem wronskian (u v : H L ℝ) :
    let y := tangent hL u v
    let f := leftSol hL u
    let g := slopeSol hL u
    PrimitiveOn L (fun t => read y.1 t * g t - read y.2 t * f t)
      (fun t => v t/6 * f t^2) := by
  have ha := left_driven hL u
  have hb := driven_tangent hL u v
  apply ((hb.first.mul ha.second).sub (hb.second.mul ha.first)).congr
  exact .of_forall fun t => by unfold perturb; ring

theorem zero_formula (he : L = 2*π*n) (v : H L ℝ) :
    fderiv ℝ (ell hL n) 0 v =
      2 / (3 * L) * ∫ x in Ioo 0 L, v x * (1 - Real.cos x) := by
  have h := (wronskian hL 0 v).integral (right_mem_Icc.mpr hL.le)
  have hh := driven_tangent hL 0 v
  rw [hh.left,hh.slope,(free_end hL he).1,(free_end hL he).2,mul_zero,zero_mul,
    zero_mul,sub_zero,sub_zero,sub_zero] at h
  have hi : (∫ t, v t/6 * leftSol hL 0 t^2 ∂interval L) =
      (1/3:ℝ)*(∫ t in Ioo 0 L, v t*(1-Real.cos t)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_closed L] with t ht
    rw [← (free_pair hL).1 ht]
    have ht' : Real.cos t = 1-2*Real.sin (t/2)^2 := by
      have hc := Real.cos_two_mul' (t/2)
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hc
      linarith [Real.sin_sq_add_cos_sq (t/2)]
    rw [ht']
    ring
  rw [hi] at h
  rw [ell_differential]
  field_simp
  linarith

variable {N : ℕ}

theorem proj_inner (z : State N) {y : State N} (hy : y ∈ M N) :
    ⟪(P N z:State N),y⟫_ℝ = ⟪z,y⟫_ℝ := by
  have hz : ⟪y,(Q N z:State N)⟫_ℝ = 0 :=
    ((M N).mem_orthogonal _).mp (Q N z).2 _ hy
  rw [real_inner_comm] at hz
  exact (by rw [inner_add_left,hz,add_zero] :
    ⟪(P N z:State N),y⟫_ℝ = ⟪(P N z:State N)+(Q N z:State N),y⟫_ℝ).trans
    (by rw [PQ])

theorem projection_formula (hs : Stationary N) (v : State N) :
    c (P N v) = 2 / (3 * len N) * ∫ x in Ioo 0 (len N), v x * (1 - Real.cos x) := by
  rw [c,ite_eq_left hs,proj_inner v (phi_mem hs),MeasureTheory.L2.inner_def,
    mul_div_right_comm]
  congr 1
  apply integral_congr_ae
  filter_upwards [sampled_ae (N:=N) (f:=fun x => 1-Real.cos x) (by fun_prop)] with x hx
  rw [φ,hx,RCLike.inner_apply]
  simp [mul_comm]

end Kdv.Proof.SturmTheory
