module

public import KdvSolution.Proof.GraphDifference

/-!
# Constants for comparison with the analytic graph up to the inverse gap time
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

theorem eta_power (d : ℕ) : ∃ H > 0, ∀ n : ℕ, ((n:ℝ)+1)^d * η n ≤ H := by
  obtain ⟨M,hM⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one d
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).bddAbove_range
  refine ⟨2*(|M|+1),by positivity,fun n => ?_⟩
  have hh : ((n+1:ℕ):ℝ)^d * η (n+1) ≤ M := hM (mem_range_self _)
  rw [Nat.cast_succ,eta_succ] at hh
  linarith [le_abs_self M]

theorem eta_stop {δ : ℝ} (hd : 0 < δ) :
    ∃ B > 0, ∀ x : ℝ, 0 < x → η ⌊δ/x⌋₊ ≤ B*x^4 := by
  obtain ⟨H,hH,h⟩ := eta_power 4
  refine ⟨H/δ^4,by positivity,fun x hx => ?_⟩
  let n := ⌊δ/x⌋₊
  have hm : δ < ((n:ℝ)+1)*x := (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one _)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hh := pow_le_pow_left₀ hd.le hm.le 4
  rw [mul_pow] at hh
  exact (mul_le_mul_of_nonneg_left hh (eta_pos n).le).trans (by
    rw [← mul_assoc,mul_comm (η n)]
    exact mul_le_mul_of_nonneg_right (h n) (by positivity))

theorem small_choice {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hc : ContinuousAt f 0) (hb : f 0 < b) :
    ∃ r > 0, r < a ∧ f r < b := by
  obtain ⟨r,hr,hr'⟩ := ((eventually_lt_nhds ha).and (hc.eventually (eventually_lt_nhds hb)))
    |>.filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
    |>.and (self_mem_nhdsWithin (a:=0) (s:=Ioi 0) : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioi 0)
    |>.exists
  exact ⟨r,hr',hr⟩

structure Tracking (g : q.Regime T) where
  γ : Stable N → Z N
  r : ℝ
  C : ℝ
  L : ℝ
  δ : ℝ
  B : ℝ
  e : ℝ
  germ : FastGerm q.crit T γ r C
  lip : Difference q T L
  lp : 0 < L
  dp : 0 < δ
  bp : 0 < B
  ep : 0 < e
  chart : e ≤ g.ε
  graph : e < r
  err : 4*L*(δ + 2*C*e) ≤ 1/4
  eta : ∀ x : ℝ, 0 < x → η ⌊δ/x⌋₊ ≤ B*x^4
  tail : C*B*(2*e)^3 ≤ 1/4

theorem tracking : Nonempty g.Tracking := by
  obtain ⟨γ,r,C,h⟩ := fast_germ q.crit g.good
  obtain ⟨L,hL,hl⟩ := g.difference
  let δ := 1/(32*L)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨B,hB,hb⟩ := eta_stop hd
  have hr := h.pos
  have he := g.pos
  have hc := h.constant
  obtain ⟨e,h₁,h₂,h₃⟩ := small_choice (f:=fun x => 4*L*(δ+2*C*x)+C*B*(2*x)^3)
    (by positivity : 0 < min g.ε r) (by fun_prop) (b:=1/4) (by
      dsimp [δ]
      field_simp
      linarith)
  exact ⟨⟨γ,r,C,L,δ,B,e,h,hl,hL,hd,hB,h₁,(lt_min_iff.mp h₂).1.le,(lt_min_iff.mp h₂).2,
    (le_add_of_nonneg_right (by positivity)).trans h₃.le,hb,
    (le_add_of_nonneg_left (by positivity)).trans h₃.le⟩⟩

end Kdv.Proof.NormalForm.Regime
