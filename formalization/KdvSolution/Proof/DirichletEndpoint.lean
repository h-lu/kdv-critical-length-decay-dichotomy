module

public import KdvSolution.Proof.SturmSolution

/-!
# The normalized endpoint and its exact Dirichlet zero set
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.SturmTheory


variable {L a b s t x : ℝ} {u p v : H L ℝ} {f g r w : ℝ → ℝ}

variable (hL : 0 < L)

def leftSol (u : H L ℝ) := read (solution hL 1 u).1
def slopeSol (u : H L ℝ) := read (solution hL 1 u).2

def observe (n : ℕ) : PairPath L →L[ℝ] ℝ :=
  (2 * (-1:ℝ)^n / L) • ((ContinuousMap.evalCLM ℝ ⟨L,right_mem_Icc.mpr hL.le⟩).comp
    (ContinuousLinearMap.fst ℝ _ _))

def ell (n : ℕ) := observe hL n ∘ solution hL 1

theorem ell_eq (n : ℕ) (u : H L ℝ) :
    ell hL n u = 2 * (-1:ℝ)^n / L * leftSol hL u L := by
  rw [leftSol,read_apply _ (right_mem_Icc.mpr hL.le)]
  rfl

theorem ell_analytic (n : ℕ) (u : H L ℝ) :
    AnalyticAt ℝ (ell hL n) u :=
  ((observe hL n).analyticAt _).comp (solution_analytic hL 1 u)

theorem left_driven (u : H L ℝ) :
    Driven u 1 (fun _ => 0) (leftSol hL u) (slopeSol hL u) :=
  driven_solution _ _ _

theorem solution_scale (a : ℝ) (u : H L ℝ) :
    solution hL a u = a • solution hL 1 u := by
  have he : start L a = a • start L 1 := by
    apply Prod.ext
    · exact (smul_zero a).symm
    ext t
    exact (mul_one _).symm
  unfold solution solve
  rw [he,map_smul]

theorem left_nontrivial (u : H L ℝ) :
    ∃ t ∈ Ioo 0 L, leftSol hL u t ≠ 0 := by
  by_contra! h
  have hp := left_driven hL u
  have hg (s : ℝ) (hs : s ∈ Icc 0 L) : slopeSol hL u s = 1 := by
    rw [hp.second.val s hs,hp.slope,add_eq_left]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_open s] with x hx
    rw [h x ⟨hx.1,hx.2.trans_le hs.2⟩,mul_zero,sub_zero]
    rfl
  obtain ⟨x,hx,hx'⟩ := exists_between hL
  have hh := hp.first.val x ⟨hx.le,hx'.le⟩
  rw [h x ⟨hx,hx'⟩,hp.left,zero_add] at hh
  have hi : (∫ s, slopeSol hL u s ∂interval x) = ∫ _s, (1:ℝ) ∂interval x := by
    apply integral_congr_ae
    filter_upwards [ae_closed x] with s hs
    exact hg s ⟨hs.1,hs.2.trans hx'.le⟩
  rw [hi,as_intervalIntegral hx.le,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at hh
  exact hx.ne hh

variable {N : ℕ} (hn : 0 < len N)

theorem endpoint (n : ℕ) : Endpoint (N:=N) n (ell hn n) := by
  intro z
  refine ⟨leftSol hn z,slopeSol hn z,(sturm_iff hn).mpr (left_driven hn z),
    ell_eq hn n z,fun f g h => ?_⟩
  exact ((sturm_iff hn).mp h).compare hn (driven_solution hn 1 z)

theorem quarter (n : ℕ) (z : State N) : ell hn n z = 0 ↔ QuarterLevel z := by
  rw [ell_eq,mul_eq_zero,or_iff_right (by exact div_ne_zero (by simp) hn.ne')]
  refine ⟨fun h => ⟨1,leftSol hn z,slopeSol hn z,
    (sturm_iff hn).mpr (left_driven hn z),h,left_nontrivial hn z⟩,?_⟩
  rintro ⟨a,f,g,hs,hf,t,ht,hne⟩
  have hh := (((sturm_iff hn).mp hs).compare hn (driven_solution hn a z)).1
  have he (x : ℝ) (hx : x ∈ Icc 0 (len N)) : f x = a*leftSol hn z x := by
    rw [hh hx,solution_scale,read_apply _ hx,leftSol,read_apply _ hx]
    rfl
  have ha : a ≠ 0 := by
    intro ha
    rw [he t (Ioo_subset_Icc_self ht),ha,zero_mul] at hne
    exact hne rfl
  rw [he _ (right_mem_Icc.mpr hn.le)] at hf
  exact (mul_eq_zero.mp hf).resolve_left ha

end Kdv.Proof.SturmTheory
