module

public import KdvSolution.Proof.TrackingData

/-!
# A forward invariant fourth-order bound for the stable error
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

def Ready (A : ℝ) (u : State N) := ‖g.wc u‖ ≤ A*‖u‖^4

theorem ready_loss {A : ℝ} (hA : 0 < A) :
    ∃ D > 0, ∀ u : State N, ‖u‖ ≤ g.ε → g.Ready A u →
      ‖u‖^2 - ‖q.U u T‖^2 ≤ D*‖u‖^4 := by
  obtain ⟨lo,hi,he,-⟩ := q.extrema g.test
  let L := 16*Real.sqrt (T*hi) + 64*g.C + 2*A
  have hc := g.positive
  have hl : 0 < L := by unfold L; positivity
  refine ⟨L^2,by positivity,fun u hu hr => ?_⟩
  have h₁ := (q.signal_est g.good he (g.zc u)).2
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (g.center_le hu) 2)
    (Real.sqrt_nonneg (T*hi))
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) (g.one hu)
    (by decide : 2 ≤ 3)) hc.le
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) (g.one hu)
    (by decide : 2 ≤ 4)) hA.le
  have hb : ‖q.record g.hT u‖ ≤ L*‖u‖^2 := by
    unfold L
    unfold Ready at hr
    linarith [g.trace_step hu,norm_le_norm_sub_add (q.record g.hT u) (q.signal T (g.zc u))]
  have hp := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [q.record_sq,mul_pow,← pow_mul] at hp
  exact hp

structure Cone (g : q.Regime T) (A : ℝ) where
  ε : ℝ
  D : ℝ
  pos : 0 < ε
  dp : 0 < D
  sub : ε ≤ g.ε
  ap : 0 < A
  move : ∀ {u : State N}, ‖u‖ ≤ ε → g.Ready A u →
    g.Ready A (q.U u T) ∧ (9/10)*‖u‖^2 ≤ ‖q.U u T‖^2 ∧
    ‖u‖^2 ≤ ‖q.U u T‖^2*(1+D*‖u‖^2) ∧ ‖u‖/2 ≤ ‖g.zc u‖

theorem cone {A : ℝ} (hA : 4*(1024*g.C) ≤ A) : Nonempty (g.Cone A) := by
  have hc := g.positive
  have ha : 0 < A := by linarith
  obtain ⟨D,hD,hd⟩ := g.ready_loss ha
  obtain ⟨e,he,h₀,h₁⟩ := small_choice (f:=fun x => D*x^2 + (16*g.C+A)*x)
    g.pos (by fun_prop) (b:=1/10) (by simp)
  have hl : D*e^2 ≤ 1/10 := (le_add_of_nonneg_right (by positivity)).trans h₁.le
  have hz : (16*g.C+A)*e ≤ 1/10 := (le_add_of_nonneg_left (by positivity)).trans h₁.le
  refine ⟨⟨e,2*D,he,by positivity,h₀.le,ha,?_⟩⟩
  intro u hu hr
  have hm := hu.trans h₀.le
  have hx := hd u hm hr
  have h₂ : 9/10*‖u‖^2 ≤ ‖q.U u T‖^2 := by
    have h := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) hD.le).trans hl
    linarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖u‖)]
  unfold Ready at hr
  refine ⟨?_,h₂,?_,?_⟩
  · apply (g.stable_step hm).trans
    have h₃ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h₂ 2) ha.le
    linarith [mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ ‖u‖^4),
      show 0 ≤ A*‖u‖^4 by positivity]
  · linarith [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ D*‖u‖^2 by positivity),
      show 0 ≤ D*‖u‖^4 by positivity]
  · have h₃ := (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 16*g.C+A)).trans hz
    have h₄ := norm_le_norm_sub_add u (g.zc u:State N)
    change ‖u‖ ≤ _ + ‖g.zc u‖ at h₄
    linarith [g.center_delta hm,mul_le_mul_of_nonneg_right h₃ (norm_nonneg u),
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) (g.one hm)
        (by decide : 2 ≤ 4)) ha.le,norm_nonneg u]

end Kdv.Proof.NormalForm.Regime
