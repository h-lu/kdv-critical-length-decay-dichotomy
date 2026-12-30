module

public import KdvSolution.Proof.ScalarDecay

/-!
# Uniform small-data upper bound at all nonnegative times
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

theorem time_cell (hp : 0 < s) (ht : 0 ≤ t) :
    (⌊t/s⌋₊:ℝ)*s ≤ t ∧ t < ((⌊t/s⌋₊:ℝ)+1)*s :=
  ⟨(le_div_iff₀ hp).mp (Nat.floor_le (by positivity)), (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)⟩

theorem one (hu : ‖u‖ ≤ g.ε) : ‖u‖ ≤ 1 := by linarith [g.eps]

theorem U_add (u : State N) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    q.U u (s+t) = q.U (q.U u s) t := flow_add _ _ hs ht

theorem U_zero (u : State N) : q.U u 0 = u := flow_zero _ _

include g in
theorem U_succ (u : State N) (n : ℕ) :
    q.U u ((n+1:ℕ)*T) = q.U (q.U u (n*T)) T := by
  have h := g.hT
  rw [Nat.cast_succ,add_mul,one_mul,U_add _ (by positivity) h.le]

theorem samples (hu : ‖u‖ ≤ g.ε) (n : ℕ) :
    ‖q.U u (n*(2*T))‖^2 * (1 + n*g.k*‖u‖^2) ≤ ‖u‖^2 := by
  let e (j : ℕ) := ‖q.U u (j*(2*T))‖^2
  have ht := g.hT
  have h0 : e 0 = ‖u‖^2 := by simp [e,U,flow_zero]
  rw [← h0]
  apply upper_iteration (e:=e) g.lossPos (fun _ => sq_nonneg _)
  intro j
  unfold e
  rw [Nat.cast_succ,add_mul,one_mul,U_add _ (by positivity) (by positivity),← pow_mul]
  exact g.loss _ (g.in_ball hu (by positivity))

def upperK := Real.sqrt (1 + 2*T + 2*T/g.k)
theorem upperK_pos : 0 < g.upperK := by
  have ht := g.hT
  have hk := g.lossPos
  unfold upperK
  positivity

theorem upper (hu : ‖u‖ ≤ g.ε) (ht : 0 ≤ t) :
    ‖q.U u t‖ ≤ g.upperK * scale t ‖u‖ := by
  have hp := g.hT
  have hk := g.lossPos
  let n := ⌊t/(2*T)⌋₊
  obtain ⟨ha,hb⟩ := time_cell (by positivity : 0 < 2*T) ht
  have h₁ : ‖q.U u t‖^2 ≤ ‖q.U u (n*(2*T))‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (flow_antitone q.length _ (by positivity) ha) _
  have h₂ := (mul_le_mul_of_nonneg_right h₁
    (by positivity : 0 ≤ 1 + n*g.k*‖u‖^2)).trans (g.samples hu n)
  have h₃ : ‖q.U u t‖^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) ((flow_noninc q.length _ ht).trans (g.one hu)) 2
  have h₄ : ‖q.U u t‖^2 * (n:ℝ) * ‖u‖^2 ≤ ‖u‖^2 / g.k := by
    rw [le_div_iff₀ hk]
    linarith [sq_nonneg ‖q.U u t‖]
  apply scale_upper ht (norm_nonneg _) (by positivity)
  rw [add_mul,div_mul_eq_mul_div,mul_div_assoc]
  change t < ((n:ℝ)+1)*(2*T) at hb
  linarith [mul_le_mul_of_nonneg_right hb.le (by positivity : 0 ≤ ‖q.U u t‖^2*‖u‖^2),
    mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 2*T),
    mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ 2*T*‖u‖^2),
    pow_le_pow_left₀ (norm_nonneg _) (flow_noninc q.length u ht) 2]

end Kdv.Proof.NormalForm.Regime
