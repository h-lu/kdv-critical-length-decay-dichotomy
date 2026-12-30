module

public import KdvSolution.Proof.LocalDynamics

/-!
# Coordinate, state and boundary estimates in terms of the true energy norm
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

theorem step_error (hu : ‖u‖ ≤ g.ε) :
    4*g.C * stepError (g.zc u) (g.wc u) ≤
      1024*g.C*‖u‖^4 + 16*g.C*‖u‖*‖g.wc u‖ := by
  unfold stepError
  have h := g.positive
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (g.center_le hu) 4)
      (mul_le_mul_of_nonneg_right (g.size hu) (norm_nonneg _)))
      (by positivity : 0 ≤ 4*g.C))
  exact le_of_eq (by ring)

theorem center_step (hu : ‖u‖ ≤ g.ε) :
    ‖g.zc (q.U u T) - q.path T (g.zc u)‖ ≤
      1024*g.C*‖u‖^4 + 16*g.C*‖u‖*‖g.wc u‖ := by
  obtain ⟨y,hy⟩ := g.next_step hu
  have he : y T = q.path T (g.zc u) :=
    q.approx_unique hy.window.path.solves (q.path_solves T _) (right_mem_Icc.mpr g.hT.le)
  rw [← he]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hy.close.trans (g.step_error hu))

theorem stable_step (hu : ‖u‖ ≤ g.ε) :
    ‖g.wc (q.U u T)‖ ≤ ‖g.wc u‖/3 + 1024*g.C*‖u‖^4 := by
  obtain ⟨y,hy⟩ := g.next_step hu
  have h := hy.close.trans (g.step_error hu)
  have he : 16*g.C*‖u‖ ≤ 1/12 := by linarith [mul_le_mul_of_nonneg_left hu g.positive.le,g.close]
  linarith [norm_le_norm_sub_add (g.wc (q.U u T)) (stableMap q.crit T (g.wc u)),
    stable_bound q.crit g.good (g.wc u),norm_nonneg (g.zc (q.U u T)-y T),
    mul_le_mul_of_nonneg_right he (norm_nonneg (g.wc u))]

theorem trace_step (hu : ‖u‖ ≤ g.ε) :
    ‖q.record g.hT u - q.signal T (g.zc u)‖ ≤ 64*g.C*‖u‖^3 + 2*‖g.wc u‖ := by
  obtain ⟨y,hy⟩ := g.next_step hu
  have ht := hy.window.trace
  unfold timeError traceError at ht
  rw [g.assembles hu,sub_right_comm] at ht
  have he : g.C * (‖g.zc u‖ + ‖g.wc u‖) ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((g.size hu).trans (by linarith)) g.positive.le).trans
      (g.close.trans (by norm_num))
  have hs : ‖freeTrace q.length g.hT (g.wc u:State N)‖ ≤ ‖g.wc u‖ := free_upper _ _ _
  linarith [norm_le_norm_sub_add (q.record g.hT u - q.signal T (g.zc u))
    (freeTrace q.length g.hT (g.wc u:State N)),
    mul_le_mul_of_nonneg_right he (norm_nonneg (g.wc u)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (g.center_le hu) 3) g.positive.le]

theorem state_step (hu : ‖u‖ ≤ g.ε) (ht : t ∈ Icc 0 T) :
    ‖q.U u t - (R t (g.zc u):State N)‖ ≤ 48*g.C*‖u‖^2 + 2*‖g.wc u‖ := by
  obtain ⟨y,hy⟩ := g.next_step hu
  have hc := hy.window.path
  have he : y t = q.path t (g.zc u) :=
    q.approx_unique hc.solves (q.path_solves T _) ht
  have hm : ‖y t‖ ≤ ‖g.zc u‖ := by rw [he,q.path_norm]; exact q.Φ_norm ht.1 _
  have hr := (g.rem _ (hm.trans (g.center_one hu))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm _) g.positive.le)
  have h₁ := hy.window.uniform t ht
  rw [diffState,g.actual_eq hu,q.W_eq] at h₁
  have h₂ : ‖semi q.crit t (g.wc u:State N)‖ ≤ ‖g.wc u‖ :=
    (maximal q.length ℝ).S_contract _ _
  have h₃ : ‖(y t:State N) - (R t (g.zc u):State N)‖ ≤ g.C*‖g.zc u‖^2 := by
    rw [← Submodule.coe_sub]
    exact hc.near t ht
  have h₄ : g.C * (‖g.zc u‖ + ‖g.wc u‖) ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((g.size hu).trans (by linarith)) g.positive.le).trans
      (g.close.trans (by norm_num))
  have h₅ : g.C * stepError (g.zc u) (g.wc u) ≤ g.C*‖g.zc u‖^2 + ‖g.wc u‖ := by
    rw [stepError,mul_add,← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg _) (g.center_one hu) (by decide)) g.positive.le)
      (mul_le_of_le_one_left (norm_nonneg _) h₄)
  have hh := norm_le_norm_sub_add
    (q.U u t - ((y t:State N)+q.remW (y t))) (semi q.crit t (g.wc u:State N))
  have hd := norm_sub_le_norm_sub_add_norm_sub (q.U u t)
    ((y t:State N)+q.remW (y t)) (R t (g.zc u):State N)
  rw [add_sub_right_comm] at hd
  linarith [norm_add_le ((y t:State N) - (R t (g.zc u):State N)) (q.remW (y t)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (g.center_le hu) 2) g.positive.le]

end Kdv.Proof.NormalForm.Regime
