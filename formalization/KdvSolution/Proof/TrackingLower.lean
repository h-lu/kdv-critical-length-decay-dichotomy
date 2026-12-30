module

public import KdvSolution.Proof.TrackingStable
public import KdvSolution.Proof.StableCone

/-!
# Discrete lower comparison from the entrance time onward
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm.Regime.Tracking


variable {N : ℕ} {T s t a b ε r C : ℝ} {u v : State N} {z : Z N} {w : Stable N}
  {q : NormalForm N}
variable {g : q.Regime T} (d : g.Tracking) {n : ℕ}

def A := max (16*d.transientK*(1+d.B)) (4*(1024*g.C))
def zone : g.Cone d.A := Classical.choice (g.cone (le_max_right _ _))
def radius := min d.e d.zone.ε

theorem radius_pos : 0 < d.radius := lt_min d.ep d.zone.pos
theorem radius_e : d.radius ≤ d.e := min_le_left _ _
theorem radius_eps : d.radius ≤ g.ε := d.radius_e.trans d.chart
theorem radius_zone : d.radius ≤ d.zone.ε := min_le_right _ _

theorem gap_le_one (hu : ‖u‖ ≤ d.radius) : gap d.γ u ≤ 1 := by
  apply (d.germ.gap_upper (hu.trans (d.radius_e.trans d.graph.le))).trans
  linarith [d.radius_eps,g.eps,norm_nonneg u]

theorem stays (hu : ‖u‖ ≤ d.radius) (n : ℕ) :
    ‖q.U u (n*T)‖ ≤ d.zone.ε := by
  have h := g.hT
  exact (flow_noninc q.length _ (by positivity)).trans (hu.trans d.radius_zone)

theorem ready (hu : ‖u‖ ≤ d.radius) (hr : 0 < gap d.γ u) (hn : d.stop u ≤ n) :
    g.Ready d.A (q.U u (n*T)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact (d.stop_state (hu.trans d.radius_e) hr).2.2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  | succ n _ ih =>
    rw [g.U_succ]
    exact (d.zone.move (d.stays hu n) ih).1

theorem entrance_ratio {r e f a : ℝ} (hr : 0 < r) (he : r/2 ≤ e)
    (hf : e^2 ≤ f^2*(1+a*e^2)) :
    r^2 ≤ f^2*(4+a*r^2) := by
  have he' : 0 < e := by linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < e^2)
  linarith [mul_le_mul_of_nonneg_right hf (sq_nonneg r),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2) (sq_nonneg f)]

theorem after (hu : ‖u‖ ≤ d.radius) (hr : 0 < gap d.γ u) (n : ℕ) :
    gap d.γ u^2 ≤ ‖q.U u ((d.stop u+n:ℕ)*T)‖^2 * (4+n*d.zone.D*gap d.γ u^2) := by
  let e (j : ℕ) := ‖q.U u ((d.stop u+j:ℕ)*T)‖^2
  have h : e 0 ≤ e n * (1+n*d.zone.D*e 0) := by
    apply lower_iteration (e:=e) d.zone.dp (fun _ => sq_nonneg _)
    intro j
    unfold e
    rw [← Nat.add_assoc,g.U_succ]
    exact (d.zone.move (d.stays hu _) (d.ready hu hr (Nat.le_add_right _ _))).2.2.1
  apply entrance_ratio hr (d.stop_state (hu.trans d.radius_e) hr).1
  exact h

theorem all_samples (hu : ‖u‖ ≤ d.radius) (hr : 0 < gap d.γ u) (n : ℕ) :
    gap d.γ u^2 ≤ ‖q.U u (n*T)‖^2 * (4+n*d.zone.D*gap d.γ u^2) := by
  let j := n - d.stop u
  have hj : n ≤ d.stop u + j := by unfold j; omega
  have hp := g.hT
  have hd := d.zone.dp
  have hh : (j:ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le ..)
  apply (d.after hu hr j).trans
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (flow_antitone _ _
    (by positivity : 0 ≤ (n:ℝ)*T) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hp.le)) 2)
    ?_ (by positivity) (by positivity)
  gcongr

end Kdv.Proof.NormalForm.Regime.Tracking
