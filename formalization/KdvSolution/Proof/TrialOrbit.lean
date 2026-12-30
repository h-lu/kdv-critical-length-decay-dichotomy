module

public import KdvSolution.Proof.TrialFit

/-!
# An exact initial datum and its unrotated samples from a consistent sequence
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
open ProfileLift Variation
variable {A : Z N →L[ℝ] Z N} {h : Z N} {ν : ℝ}

def scaleRatio (T : ℝ) (m j : ℕ) : ℝ :=
  Real.sqrt (j*T) / Real.sqrt ((m+j:ℕ)*T)

theorem scaleRatio_one (ht : 0 < T) (m : ℕ) :
    Tendsto (scaleRatio T m) atTop (𝓝 1) := by
  have hi := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (m:ℝ)
  have hv := ((hi.const_add 1).inv₀ (by norm_num)).sqrt
  simp only [add_zero,inv_one,Real.sqrt_one] at hv
  apply hv.congr'
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hp : 0 < (j:ℝ) := by exact_mod_cast hj
  rw [scaleRatio, ← Real.sqrt_div (by positivity), Nat.cast_add]
  congr 1
  field_simp
  exact add_comm _ _

variable {g} {U : ℕ → Z N}

theorem Fits.orbit (b : g.Fits ε m U) :
    ∃ u : State N, ‖u‖ ≤ g.ε ∧ ‖u‖ < ε ∧ ∀ j,
      g.vn u j = scaleRatio T m j • U j := by
  obtain ⟨H,hi⟩ := b.inside
  let d (j : ℕ) := g.guide m U j
  let a (j : ℕ) := state q T (m+j) (U j) (d j)
  have he (j : ℕ) : a (j+1) = q.U (a j) T := by
    change state q T (m+j+1) (U (j+1)) (g.guide m U (j+1)) = _
    rw [g.guide_next,b.next]
    exact g.state_successor (hi j)
  have hu (j : ℕ) : q.U (a 0) (j*T) = a j := by
    induction j with
    | zero => simp only [Nat.cast_zero,zero_mul,U_zero]
    | succ j h => rw [g.U_succ,h,he]
  have hz (j : ℕ) : g.zn (a 0) j = node T (m+j) (U j) (d j) := by
    rw [zn,hu]
    exact (hi j).chart.1
  have hθ (j : ℕ) : g.θ (a 0) j = (d j).1 := by
    induction j with
    | zero => rw [θ_zero]; simp [d,guide]
    | succ j h => rw [θ_succ,h,hz]; simp only [d,guide_next,advance]
  refine ⟨a 0,(hi 0).internal,(hi 0).small,fun j => ?_⟩
  rw [vn,rot,hθ,hz,node,R_smul q.crit,← rotate_add q.crit,neg_add_cancel,
    rotate_zero q.crit,smul_smul,scaleRatio,div_eq_mul_inv]

end Kdv.Proof.NormalForm.Regime
