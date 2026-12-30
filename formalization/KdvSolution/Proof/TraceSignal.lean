module

public import KdvSolution.Proof.WindowError

/-!
# The boundary signal in the time L² space and the cubic trace remainder
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ}

theorem degree_lip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {k : ℕ} {f : Z N → E} (hk : 0 < k) (h : Homogeneous (k+1) f) :
    ∃ C > 0, ∀ r : ℝ, ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖f x - f y‖ ≤ C*r^k*‖x-y‖ := by
  obtain ⟨C,hC,hb⟩ := (h.derivative hk).bound
  refine ⟨C,hC,fun r x y hx hy => ?_⟩
  have hd (z : Z N) (hz : z ∈ Metric.closedBall 0 r) : ‖fderiv ℝ f z‖ ≤ C * r ^ k := by
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    apply (hb z).trans
    gcongr
  exact (convex_closedBall 0 r).norm_image_sub_le_of_norm_fderiv_le (fun z _ => h.diff z) hd
    (by rwa [Metric.mem_closedBall,dist_zero_right]) (by rwa [Metric.mem_closedBall,dist_zero_right])

namespace NormalForm

variable (q : NormalForm N) {T A : ℝ} {z : Z N} {y : ℝ → Z N}

def signal (T : ℝ) (z : Z N) : Lp ℝ 2 (interval T) :=
  (mem2_closed (L:=T) (q.G_cont z).continuousOn).toLp _

theorem signal_ae (T : ℝ) (z : Z N) :
    ⇑(q.signal T z) =ᵐ[interval T] G q.m z :=
  (mem2_closed (q.G_cont z).continuousOn).coeFn_toLp

theorem signal_sq (hg : GoodPeriod N T) (z : Z N) : ‖q.signal T z‖^2 = T * D q.m z := by
  have ht := good_pos q.crit hg
  obtain ⟨n,hn,rfl⟩ := hg.1
  rw [signal,pack_sq]
  simp only [Real.norm_eq_abs,sq_abs]
  exact (div_eq_iff ht.ne').mp (q.D_multiple n hn z) |>.trans (mul_comm _ _)

theorem trace_order (hA : 0 < A) (T : ℝ) :
    ∃ C > 0, ∀ {z : Z N} {y}, q.CenterPath T A z y →
      ∀ s ∈ Icc (0:ℝ) T, ‖q.traceW (y s) - G q.m z s‖ ≤ C * ‖z‖^3 := by
  obtain ⟨C,hC,hb⟩ := degree_lip (k:=1) (by decide) q.t₂
  obtain ⟨B,hB,hg⟩ := q.t₃.bound
  refine ⟨2*C*A+8*B,by positivity,?_⟩
  intro z y h s hs
  have hz := h.bounded s hs
  have he := hb _ _ (R s z) hz (by rw [norm_rotate q.crit]; linarith [norm_nonneg z])
  rw [pow_one] at he
  rw [traceW,G,add_sub_right_comm]
  apply (norm_add_le _ _).trans
  calc
    _ ≤ C * (2*‖z‖) * (A*‖z‖^2) + B*(2*‖z‖)^3 :=
      add_le_add (he.trans (mul_le_mul_of_nonneg_left (h.near s hs) (by positivity)))
        ((hg _).trans (by gcongr))
    _ = _ := by ring

theorem trace_compare (hT : 0 < T) (hA : 0 < A) :
    ∃ C > 0, ∀ {z : Z N} {y}, ∀ h : q.CenterPath T A z y,
      ‖(run q.length hT h.data).2.2 - q.signal T z‖ ≤ C * ‖z‖ ^ 3 := by
  obtain ⟨C,hC,hb⟩ := q.trace_order hA T
  refine ⟨√T*C,by positivity,?_⟩
  intro z y h
  let f := fun t => q.traceW (y t) - G q.m z t
  have hc : ContinuousOn f (Icc 0 T) :=
    (q.trace_cont.comp_continuousOn h.cont).sub (q.G_cont z).continuousOn
  have he : (run q.length hT h.data).2.2 - q.signal T z = (mem2_closed hc).toLp _ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (run q.length hT h.data).2.2 (q.signal T z),
      (h.record hT).2.2,q.signal_ae T z,(mem2_closed hc).coeFn_toLp] with s ha hr hs hf
    rw [ha,Pi.sub_apply,hr,hs,hf]
  rw [he,mul_assoc]
  exact pack_bound _ (by positivity) hT.le (sup_bound hT.le hc (hb h))

end NormalForm

end Kdv.Proof
