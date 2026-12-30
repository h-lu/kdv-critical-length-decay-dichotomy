module

public import KdvSolution.Proof.UniformScale
public import KdvSolution.Proof.FastGerm
public import KdvSolution.Proof.Exponential

/-!
# The nonlinear difference at a return time has a quadratic Lipschitz bound
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm.Regime


variable {N : ℕ} {T s t a b ε r C : ℝ} {u v : State N} {z : Z N} {w : Stable N}
  {q : NormalForm N}
variable (g : q.Regime T)

def Difference (q : NormalForm N) (T L : ℝ) : Prop :=
  ∀ x y : State N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ‖q.U x T - q.U y T - semi q.crit T (x-y)‖ ≤ L*(‖x‖+‖y‖)*‖x-y‖

theorem pair_sub_norm {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (p q : E × F) : ‖p-q-(p.1-q.1,0)‖ = ‖p.2-q.2‖ := by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
      sub_zero,max_eq_right (norm_nonneg _)]

set_option maxHeartbeats 400000 in
open FastGraph in
include g in
theorem difference : ∃ L > 0, Difference q T L := by
  obtain ⟨k,hk⟩ := input_bound q.length g.hT zero_lt_one
  obtain ⟨M,hM,hm⟩ := input_size q.length g.hT
  let B := nonlinear q.length g.hT
  let A := endpoint q.crit g.good
  let p := input q.length g.hT
  refine ⟨‖A‖*‖B‖*M*k + 1, by positivity, ?_⟩
  intro x y hx hy
  have hl := hk.dist_le_mul x (by rwa [Metric.mem_closedBall,dist_zero_right])
    y (by rwa [Metric.mem_closedBall,dist_zero_right])
  rw [dist_eq_norm,dist_eq_norm] at hl
  have hs : A (x-y,0) = semi q.crit T (x-y) :=
    run_zero_force q.length g.hT (x-y) ⟨T,g.hT.le,le_rfl⟩
  have he : q.U x T - q.U y T - semi q.crit T (x-y) = A (p x - p y - (x-y,0)) := by
    rw [map_sub A,map_sub A,hs,show A (p x) = q.U x T from endpoint_input q.crit g.good x,
      show A (p y) = q.U y T from endpoint_input q.crit g.good y]
  rw [he]
  refine (A.le_opNorm _).trans ?_
  have hn : ‖p x - p y - (x-y,0)‖ = ‖B (p x) (p x) - B (p y) (p y)‖ := by
    refine (pair_sub_norm (p x) (p y)).trans ?_
    rw [show (p x).2 = B (p x) (p x) from input_fixed q.length g.hT x,
      show (p y).2 = B (p y) (p y) from input_fixed q.length g.hT y]
  rw [hn]
  have h := (quad_difference B (p x) (p y)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (add_le_add (hm x hx) (hm y hy)) (norm_nonneg B))
    hl (norm_nonneg (p x-p y)) (by positivity))
  apply (mul_le_mul_of_nonneg_left h (norm_nonneg A)).trans
  linarith [show 0 ≤ (‖x‖+‖y‖)*‖x-y‖ by positivity]

include g in
theorem compare_step {L : ℝ} (hl : Difference q T L)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (z : Z N) :
    ‖q.U u T - q.U v T - (z:State N)‖ ≤
      ‖u-v-(z:State N)‖ + L*(‖u‖+‖v‖)*‖u-v‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (semi q.crit T (u-v)) _).trans
  rw [add_comm (‖u-v-(z:State N)‖)]
  apply add_le_add (hl u v hu hv)
  have h : ‖semi q.crit T (u-v-(z:State N))‖ ≤ ‖u-v-(z:State N)‖ :=
    (maximal q.length ℝ).S_contract _ _
  rwa [map_sub (semi q.crit T) (u-v),S_mode q.crit g.hT.le,good_return q.crit g.good] at h

end Kdv.Proof.NormalForm.Regime
