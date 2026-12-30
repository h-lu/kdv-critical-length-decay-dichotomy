module

public import KdvSolution.Proof.Shift
public import KdvSolution.Proof.TimeL2

/-!
# A common modulus of continuity for bounded spatial derivatives
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {L T R : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem shift_norm {f : ℝ → E} (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hf : MemLp f 2 (interval (T+R))) :
    ‖((lp_append hT hR).mp hf).2.toLp _‖ ≤ ‖hf.toLp _‖ := by
  have he : 0 ≤ ∫ s, ‖f s‖ ^ 2 ∂interval T := integral_nonneg (fun _ => sq_nonneg _)
  have hh : ‖((lp_append hT hR).mp hf).2.toLp _‖ ^ 2 ≤ ‖hf.toLp _‖ ^ 2 := by
    rw [pack_sq,pack_sq,integral_append hT hR (sq_int hf)]
    exact le_add_of_nonneg_left he
  nlinarith [norm_nonneg (hf.toLp _)]

def prim (v : H L ℂ) (s : ℝ) := ∫ t, v t ∂interval s

theorem prim_zero (v : H L ℂ) : prim v 0 = 0 := integral_0 _

theorem prim_mod_le (v : H L ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ L) (hab : a ≤ b) :
    ‖prim v b - prim v a‖ ≤ √(b-a) * ‖v‖ := by
  have hd := sub_nonneg.mpr hab
  have hm : a+(b-a) ≤ L := by linarith
  have hv := (Lp.memLp v).mono_measure (small_interval hm)
  have hh := (lp_append ha hd).mp hv
  have he := integral_append ha hd (hv.integrable (by norm_num))
  rw [add_sub_cancel] at he
  rw [prim,prim,he,add_sub_cancel_left]
  refine (norm_integral_le_integral_norm _).trans ((l1_l2 hd hh.2).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply (shift_norm ha hd hv).trans
  simpa using restrict_bound (Lp.memLp v) hm

theorem prim_mod (v : H L ℂ) (a b : Icc 0 L) :
    dist (prim v a) (prim v b) ≤ √(dist a b) * ‖v‖ := by
  rcases le_total (a:ℝ) b with h|h
  · rw [dist_comm,dist_eq_norm,Subtype.dist_eq,Real.dist_eq,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact prim_mod_le v a.2.1 b.2.2 h
  rw [dist_eq_norm,Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
  exact prim_mod_le v b.2.1 a.2.2 h

def lifted (hL : 0 < L) (v : H L ℂ) : BoundedContinuousFunction (Icc 0 L) ℂ :=
  BoundedContinuousFunction.mkOfCompact ⟨_,(primitive_cont (int2 v) hL.le).domRestrict⟩

theorem lifted_bound (hL : 0 < L) (v : H L ℂ) (a : Icc 0 L) :
    ‖lifted hL v a‖ ≤ √L * ‖v‖ := by
  have he := prim_mod_le v (a:=0) (b:=(a:ℝ)) le_rfl a.2.2 a.2.1
  rw [prim_zero,sub_zero,sub_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt a.2.2) (norm_nonneg _))

theorem spatial_compact (hL : 0 < L) {C : ℝ} {v : ℕ → H L ℂ} (hb : ∀ n, ‖v n‖ ≤ C) :
    IsCompact (closure (range (fun n => lifted hL (v n)))) := by
  apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0:ℂ) (√L*C))
    (isCompact_closedBall _ _)
  · rintro _ a ⟨n,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (lifted_bound hL (v n) a).trans (mul_le_mul_of_nonneg_left (hb n) (Real.sqrt_nonneg _))
  intro a
  apply Metric.equicontinuousAt_iff_right.mpr
  intro ε he
  have hc : Continuous (fun b : Icc 0 L => √(dist a b) * C) := by fun_prop
  have hh : ∀ᶠ b : Icc 0 L in 𝓝 a, √(dist a b) * C < ε :=
    (hc.tendsto a).eventually (gt_mem_nhds (by simpa using he))
  filter_upwards [hh] with b h
  rintro ⟨_,n,rfl⟩
  exact ((prim_mod (v n) a b).trans (mul_le_mul_of_nonneg_left (hb n)
    (Real.sqrt_nonneg _))).trans_lt h

end Kdv.Proof
