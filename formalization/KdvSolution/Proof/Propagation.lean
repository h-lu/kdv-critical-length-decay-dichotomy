module

public import KdvSolution.Proof.CubicStability

/-!
# Cubic approximation on time intervals whose endpoint ratio can grow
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

theorem propagate_step {d X y r a e : ℝ} {P : ℕ} (hd : 0 < d) (hx : d ≤ X)
    (hr : 0 ≤ r)
    (ha : a ≤ y*r/d^2*(X/d)^P)
    (he : e ≤ r/X^2 + a*((X+1)/X)^P) :
    e ≤ (y+1)*r/d^2*((X+1)/d)^P := by
  have hp := hd.trans_le hx
  have hl : r/X^2 ≤ r/d^2*((X+1)/d)^P := by
    apply (div_le_div_of_nonneg_left hr (by positivity) (by gcongr : d^2 ≤ X^2)).trans
    apply le_mul_of_one_le_right (by positivity)
    exact one_le_pow₀ ((one_le_div hd).mpr (by linarith))
  have hh := mul_le_mul_of_nonneg_right ha (show 0 ≤ ((X+1)/X)^P by positivity)
  rw [mul_assoc (y*r/d^2),← mul_pow,show X/d*((X+1)/X)=(X+1)/d by field_simp] at hh
  apply he.trans
  exact (add_le_add hl hh).trans_eq (by ring)

def compareAt (u : State N) (j n : ℕ) := q.Φ (((n:ℝ)-j)*T) (g.rot u j)

theorem exact_succ (u : State N) (hj : j ≤ n) :
    g.compareAt u j (n+1) = q.Φ T (g.compareAt u j n) := by
  have ht := g.hT
  have h : 0 ≤ (n:ℝ)-j := sub_nonneg.mpr (Nat.cast_le.mpr hj)
  unfold compareAt
  rw [Nat.cast_succ,show ((n:ℝ)+1-j)*T = T + ((n:ℝ)-j)*T by ring,
    q.Φ_add ht.le (by positivity)]

def Propagation (M : ℝ) (P : ℕ) : Prop :=
  ∀ {u : State N} {X : ℝ}, g.Weighted u X M → ∀ j m : ℕ, j ≤ m →
    ‖g.rot u m - g.compareAt u j m‖ ≤
    ((m:ℝ)-j)*g.stepK M/(j+X)^2*((m+X)/(j+X))^P

variable {g}
theorem Weighted.exact_bound (p : g.Weighted u X M) (hj : j ≤ n) :
    ((n:ℝ)+X)*‖g.compareAt u j n‖^2 ≤ 16*g.energyK M+q.radius^2/T := by
  have ht := g.hT
  have h : 0 ≤ (n:ℝ)-j := sub_nonneg.mpr (Nat.cast_le.mpr hj)
  have hl := pow_le_pow_left₀ (norm_nonneg _) (q.Φ_norm
    (by positivity : 0 ≤ ((n:ℝ)-j)*T) (g.rot u j)) 2
  have hx := p.x_pos
  unfold compareAt
  linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (j:ℝ)+X by positivity),p.center j,
    q.Φ_weight g.test ht h (g.rot u j)]

theorem propagation (g : q.Regime T) (hM : 0 < M) : ∃ P, g.Propagation M P := by
  have ht := g.hT
  have he := g.energyK_pos hM
  have hs := g.stepK_pos hM
  obtain ⟨P,hP⟩ := q.Φ_factor ht (by positivity : 0 < 16*g.energyK M+q.radius^2/T)
  refine ⟨P,?_⟩
  intro u X p j m hj
  have hx := p.x_pos
  induction m, hj using Nat.le_induction with
  | base => simp [compareAt,q.Φ_zero]
  | succ n hj ih =>
    have hp := p.weight n
    have hd : (j:ℝ)+X ≤ n+X := by gcongr
    have hl := hP (n+X) (by linarith) (g.rot u n) (g.compareAt u j n)
      ((p.center n).trans (le_add_of_nonneg_right (by positivity))) (p.exact_bound hj)
    have he := (le_div_iff₀ (by positivity : 0 < ((n:ℝ)+X)^2)).mpr
      (show ‖g.rot u (n+1)-q.Φ T (g.rot u n)‖*((n:ℝ)+X)^2 ≤ g.stepK M by
        rw [mul_comm]; exact p.iterate n)
    rw [g.exact_succ u hj,Nat.cast_succ,show (n:ℝ)+1-j = (n:ℝ)-j+1 by ring,
      show (n:ℝ)+1+X = (n:ℝ)+X+1 by ring]
    exact propagate_step (by positivity) hd hs.le ih
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he hl))

end Kdv.Proof.NormalForm.Regime
