module

public import KdvSolution.Proof.EndpointControl

/-!
# Endpoint energy versus the stationary orthogonal coordinate on a full time cell
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.NormalForm.Regime.Level


open SturmTheory ScalarSelection
variable {N n j : ℕ} {T s t : ℝ} {q : NormalForm N} {g : q.Regime T} (l : g.Level n)
  {u : State N}

def a (q : NormalForm N) (n : ℕ) (u : State N) := len N / 6 * ell q.length n u ^ 2

def H := (l.K + ‖lin q n‖)*(g.energyK 256 + 1)
def B := l.K*g.energyK 256 + 2*‖lin q n‖*g.stateK
def E := 3*len N/2 * (l.B*(l.B + 2*l.H))

theorem H_pos : 0 < l.H := by
  have h := g.energyK_pos (by norm_num : (0:ℝ)<256)
  have h' := l.kp
  unfold H
  positivity

theorem B_pos : 0 < l.B := by
  have h := g.energyK_pos (by norm_num : (0:ℝ)<256)
  have hp := g.stateK_pos
  have hk := l.kp
  unfold B
  positivity

theorem E_pos : 0 < l.E := by
  have hl := q.length
  have h := l.H_pos
  have hb := l.B_pos
  unfold E
  positivity

theorem in_ball (hu : ‖u‖ ≤ l.ε) (ht : 0 ≤ t) : ‖q.U u t‖ ≤ l.ε :=
  (flow_noninc q.length _ ht).trans hu

theorem energy (hu : ‖u‖ ≤ l.ε) (j : ℕ) :
    j*‖q.U u (j*T)‖^2 ≤ g.energyK 256 :=
  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 8))
    (sq_nonneg _)).trans ((g.weight_all (hu.trans l.small)).energy j)

theorem root_norm (hu : ‖u‖ ≤ l.ε) (j : ℕ) :
    Real.sqrt j * ‖q.U u (j*T)‖ ≤ g.energyK 256 + 1 := by
  have h := l.energy hu j
  rw [show (j:ℝ)*‖q.U u (j*T)‖^2 = (Real.sqrt j * ‖q.U u (j*T)‖)^2 by
    rw [mul_pow,Real.sq_sqrt (by positivity)]] at h
  nlinarith [sq_nonneg (Real.sqrt j * ‖q.U u (j*T)‖ - 1)]

theorem ell_bound (hu : ‖u‖ ≤ l.ε) (j : ℕ) :
    Real.sqrt j * |ell q.length n (q.U u (j*T))| ≤ l.H := by
  have ht := g.hT
  have hk := l.kp
  unfold H
  linarith [mul_le_mul_of_nonneg_left (l.norm_bound (l.in_ball hu (by positivity : 0 ≤ (j:ℝ)*T)))
    (Real.sqrt_nonneg j),mul_le_mul_of_nonneg_left (l.root_norm hu j)
    (show 0 ≤ l.K + ‖lin q n‖ by positivity)]

theorem a_bound (hu : ‖u‖ ≤ l.ε) (j : ℕ) :
    j*a q n (q.U u (j*T)) ≤ len N / 6 * l.H^2 := by
  have h := pow_le_pow_left₀ (by positivity) (l.ell_bound hu j) 2
  rw [mul_pow,Real.sq_sqrt (by positivity),sq_abs] at h
  unfold a
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (div_nonneg q.length.le (by norm_num))

theorem state_c (hu : ‖u‖ ≤ l.ε) (j : ℕ) (hs : s ∈ Icc 0 T) :
    j * |c (P N (q.U u (j*T+s))) - c (g.zn u j)| ≤ ‖lin q n‖ * g.stateK := by
  have he : lin q n (R s (g.zn u j):State N) = c (g.zn u j) := by
    rw [l.proj,P_self,c_rotate q.crit]
  rw [← l.proj,← he,← map_sub,← Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left ((lin q n).le_opNorm _) (Nat.cast_nonneg _)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (g.state_restore (hu.trans l.small) j hs) (norm_nonneg _)

theorem sample_c (hu : ‖u‖ ≤ l.ε) (j : ℕ) :
    j*|c (g.zn u j) - ell q.length n (q.U u (j*T))| ≤
      l.K*g.energyK 256 + ‖lin q n‖*g.stateK := by
  have ht := g.hT
  have hc := l.state_c hu j (left_mem_Icc.mpr ht.le)
  rw [add_zero] at hc
  rw [abs_sub_comm]
  apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (c (P N (q.U u (j*T)))) _)
    (Nat.cast_nonneg _)).trans
  rw [mul_add]
  refine add_le_add ?_ hc
  apply (mul_le_mul_of_nonneg_left (l.quad _ (l.in_ball hu (by positivity)))
    (Nat.cast_nonneg _)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (l.energy hu j) l.kp.le

theorem compare (hu : ‖u‖ ≤ l.ε) (hj : 1 ≤ j) {d : ℝ}
    (hd : j*|d - ell q.length n (q.U u (j*T))| ≤ l.B) :
    j * Real.sqrt j * |3*len N/2*d^2 - 9*a q n (q.U u (j*T))| ≤ l.E := by
  let x := ell q.length n (q.U u (j*T))
  have ht : Real.sqrt j*|d-x| ≤ l.B := (mul_le_mul_of_nonneg_right
    (ScalarSelection.sqrt_le (by exact_mod_cast hj)) (abs_nonneg _)).trans hd
  have hh : Real.sqrt j * |d+x| ≤ l.B + 2*l.H := by
    have hs := abs_add_le (d-x) (2*x)
    rw [show d-x+2*x = d+x by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hs
    have hx : Real.sqrt j * |x| ≤ l.H := l.ell_bound hu j
    linarith [mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg j)]
  have hl := q.length
  rw [show 3*len N/2*d^2 - 9*a q n (q.U u (j*T)) = 3*len N/2*((d-x)*(d+x)) by
    unfold a x; ring,abs_mul,abs_of_pos (by positivity : 0 < 3*len N/2),abs_mul,
    show (j:ℝ)*Real.sqrt j*(3*len N/2*(|d-x| * |d+x|)) =
      3*len N/2*(j*|d-x| * (Real.sqrt j*|d+x|)) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hd hh (by positivity) l.B_pos.le) (by positivity)

theorem X_actual (hu : ‖u‖ ≤ l.ε) (hj : 1 ≤ j) (hs : s ∈ Icc 0 T) :
    j * Real.sqrt j * |X (P N (q.U u (j*T+s))) - 9*a q n (q.U u (j*T))| ≤ l.E := by
  apply l.compare hu hj
  apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (c (g.zn u j)) _)
    (Nat.cast_nonneg _)).trans
  unfold B
  linarith [l.state_c hu j hs,l.sample_c hu j]

theorem X_sample (hu : ‖u‖ ≤ l.ε) (hj : 1 ≤ j) :
    j * Real.sqrt j * |X (g.zn u j) - 9*a q n (q.U u (j*T))| ≤ l.E := by
  apply l.compare hu hj
  have h := g.stateK_pos
  unfold B
  linarith [l.sample_c hu j,mul_nonneg (norm_nonneg (lin q n)) h.le]

end Kdv.Proof.NormalForm.Regime.Level
