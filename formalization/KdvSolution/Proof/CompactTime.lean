module

public import KdvSolution.Proof.Oscillation
public import KdvSolution.Proof.ForcedLinear

/-!
# Compactness of the time-one map from the forced smoothing estimate
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {L : ℝ}

theorem lift_distance (hL : 0 < L) {u v p q : H L ℂ} (h : ZeroEnds u v) (k : ZeroEnds p q) :
    dist u p ≤ √L * dist (lifted hL v) (lifted hL q) := by
  let D := dist (lifted hL v) (lifted hL q)
  have hi : (∫ s, ‖(u-p) s‖ ^ 2 ∂interval L) ≤ ∫ _ : ℝ, D ^ 2 ∂interval L := by
    apply integral_mono_ae (sq_int (Lp.memLp (u-p))) (integrable_const _)
    filter_upwards [ae_closed L,h.1,k.1,Lp.coeFn_sub u p] with s hs h1 h2 h3
    rw [h3,Pi.sub_apply,h1,h2,zero_add,zero_add]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist
      (f:=lifted hL v) (g:=lifted hL q) (⟨s,hs⟩ : Icc 0 L)
  rw [← norm2_sq,as_intervalIntegral hL.le (fun _ => D^2),intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at hi
  rw [dist_eq_norm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hL.le]
  exact hi

theorem dirichlet_compact (hL : 0 < L) {C : ℝ} {u v : ℕ → H L ℂ}
    (hd : ∀ n, ZeroEnds (u n) (v n)) (hb : ∀ n, ‖v n‖ ≤ C) :
    ∃ a, ∃ m : ℕ → ℕ, StrictMono m ∧ Tendsto (u ∘ m) atTop (𝓝 a) := by
  obtain ⟨g,_,m,hm,hg⟩ := (spatial_compact hL hb).tendsto_subseq
    (x:=fun n => lifted hL (v n)) (fun n => subset_closure ⟨n,rfl⟩)
  have h0 := (cauchySeq_iff_tendsto_dist_atTop_0.mp hg.cauchySeq).const_mul (√L)
  rw [mul_zero] at h0
  have hc : CauchySeq (u ∘ m) :=
    cauchySeq_iff_tendsto_dist_atTop_0.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun _ => lift_distance hL (hd _) (hd _)) h0)
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨a,m,hm,ha⟩

theorem selected_time (hL : 0 < L) {x : H L ℂ} (hx : ‖x‖ ≤ 1) :
    ∃ t ∈ Icc (0:ℝ) 1, ∃ v, ZeroEnds ((maximal hL ℂ).S t x) v ∧ ‖v‖ ≤ √(4*L+1)+1 := by
  let f : ℝ → H L ℂ := fun _ => 0
  have hf : Integrable f (interval 1) := integrable_zero _ _ _
  obtain ⟨v,_,hv,_,_,hd,_⟩ := lin_exists hL (show (1:ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩) x hf
  have he (t : ℝ) : (maximal hL ℂ).mild x f t = (maximal hL ℂ).S t x := by
    simp [MD.mild,MD.conv,f]
  simp only [MD.cost,f,norm_zero,integral_zero,add_zero] at hd
  have hh := hd.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hx)
  by_contra! hn
  let C := √(4*L+1)+1
  have hc : 0 ≤ C := by unfold C; positivity
  have hi : (∫ _ : ℝ, C^2 ∂interval 1) ≤ ∫ s, ‖v s‖^2 ∂interval 1 := by
    apply integral_mono_ae (integrable_const _) (sq_int (Lp.memLp _))
    filter_upwards [ae_closed 1,hv.2.2.2] with t ht h1
    rw [he] at h1
    exact pow_le_pow_left₀ hc (hn t ht _ h1).le 2
  rw [as_intervalIntegral zero_le_one (fun _ => C^2),intervalIntegral.integral_const,
    sub_zero,one_smul,← norm2_sq] at hi
  have hle := le_of_sq_le_sq hi (norm_nonneg v)
  unfold C at hle
  linarith

/-- Sequential compactness on the unit ball suffices both for ruling out
persistent isometries and for obtaining a strict contraction time. -/
def CompactOne {E : Type} [NormedAddCommGroup E] (F : E → E) :=
  ∀ x : ℕ → E, (∀ n, ‖x n‖ ≤ 1) →
    ∃ a, ∃ m : ℕ → ℕ, StrictMono m ∧ Tendsto (fun n => F (x (m n))) atTop (𝓝 a)

theorem time_one_compact (hL : 0 < L) : CompactOne ((maximal hL ℂ).S 1) := by
  let A := maximal hL ℂ
  intro x hx
  choose t ht v hd hb using fun n => selected_time hL (hx n)
  obtain ⟨a,m,hm,ha⟩ := dirichlet_compact hL hd hb
  obtain ⟨s,hs,k,hk,he⟩ := isCompact_Icc.tendsto_subseq (x:=t ∘ m) (fun n => ht (m n))
  have hp := (tendsto_const_nhds (x:=(1:ℝ)) |>.sub he).prodMk_nhds (ha.comp hk.tendsto_atTop)
  refine ⟨A.S (1-s) a,m ∘ k,hm.comp hk,?_⟩
  apply (A.S_joint.continuousAt.tendsto.comp hp).congr
  intro n
  have hu := ht (m (k n))
  change A.S (1-t (m (k n))) (A.S (t (m (k n))) (x (m (k n)))) = A.S 1 (x (m (k n)))
  rw [← A.S_add (sub_nonneg.mpr hu.2) hu.1,sub_add_cancel]

end Kdv.Proof
