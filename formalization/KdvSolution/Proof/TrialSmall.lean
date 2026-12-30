module

public import KdvSolution.Proof.TrialNode

/-!
# Uniform smallness for all trial inputs, independently of the initial index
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
variable {n j m : ℕ} {X M : ℝ}
variable {H B : ℝ} {x : Z N} {d : ℝ × Stable N}

theorem small_root (C : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C < Real.sqrt n * ε := by
  have hh : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hh.eventually (eventually_gt_atTop (C/ε))] with n hn
  exact (div_lt_iff₀ hε).mp hn

theorem scaled_stable (hn : 4 ≤ n) (hb : B ≤ n) (hw : (n:ℝ)^2 * ‖w‖ ≤ B) :
    Real.sqrt n * ‖w‖ ≤ 1 := by
  have hi : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hs : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith⟩
  apply (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc,← sq,mul_one]
  exact hw.trans hb

theorem uniform_small (hm : 0 ≤ M) (hε : 0 < ε) :
    ∃ H > 0, ∀ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x : Z N, ‖x‖ ≤ M →
      ∀ d : ℝ × Stable N, (n:ℝ)^2 * ‖d.2‖ ≤ B → g.Inside H ε n x d := by
  obtain ⟨C,hc,hc'⟩ := q.reassemble_size
  have ht := g.hT
  let L := M / Real.sqrt T + 1
  have hl : 0 < L := by unfold L; positivity
  refine ⟨C*L,by positivity,fun B => ?_⟩
  filter_upwards [eventually_ge_atTop 4, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop B), small_root L zero_lt_one, small_root L g.chart.radius_pos,
    small_root (C*L) g.pos,small_root (C*L) hε] with n hn hb h1 h2 h3 h4
  intro x hx d hw
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh : Real.sqrt n * (‖node T n x d‖+‖d.2‖) ≤ L := by
    rw [mul_add,node_size q.crit ht (by omega)]
    exact add_le_add (div_le_div_of_nonneg_right hx (Real.sqrt_nonneg _)) (scaled_stable hn hb hw)
  have hs : ‖node T n x d‖ + ‖d.2‖ < g.r :=
    lt_of_mul_lt_mul_left (hh.trans_lt h2) (Real.sqrt_nonneg _)
  have hu : ‖node T n x d‖ ≤ 1 :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans
      (le_of_mul_le_mul_left (hh.trans h1.le) (by positivity))
  have he : Real.sqrt n * ‖state q T n x d‖ ≤ C * L := by
    apply (mul_le_mul_of_nonneg_left (hc' _ hu _) (Real.sqrt_nonneg n)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hh hc.le
  have hi : ‖state q T n x d‖ ≤ g.ε := le_of_mul_le_mul_left (he.trans h3.le) (by positivity)
  exact ⟨hn,hi,lt_of_mul_lt_mul_left (he.trans_lt h4) (Real.sqrt_nonneg _),
    g.read hi hs rfl,he⟩

end Kdv.Proof.NormalForm.Regime
