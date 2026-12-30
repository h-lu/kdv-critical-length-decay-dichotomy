module

public import KdvSolution.Proof.PlaneActions
public import KdvSolution.Proof.ObjectiveMax

/-!
# Exact scalar flow and integrating factors, including vanishing stationary energy
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.ActionFlow


variable {N : ℕ} {a : Pair} {z : Z N} {p x y t : ℝ}

theorem linear_zero {f g : ℝ → ℝ} (h0 : f 0 = 0)
    (hg : ∀ t ≥ 0, 0 ≤ g t)
    (hd : ∀ t ≥ 0, HasDerivWithinAt f (-(g t)*f t) (Ici 0) t)
    (ht : 0 ≤ t) : f t = 0 := by
  have h (s : ℝ) (hs : s ∈ Ici (0:ℝ)) :
      HasDerivWithinAt (fun t => f t*f t) (-2*g s*(f s)^2) (Ici 0) s := by
    apply ((hd s hs).fun_mul (hd s hs)).congr_deriv
    ring
  have ha := deriv_decreasing (convex_Ici _) h (fun s hs =>
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (hg s hs)) (sq_nonneg _)) (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [h0,mul_zero] at ha
  exact sq_eq_zero_iff.mp ((show f t^2 ≤ 0 by rwa [sq]).antisymm (sq_nonneg _))

def base (x t : ℝ) := 1+x*t

theorem base_pos (hx : 0 ≤ x) (ht : 0 ≤ t) : 0 < base x t := by unfold base; positivity

theorem base_zero (x : ℝ) : base x 0 = 1 := by simp [base]

theorem base_deriv (x t : ℝ) : HasDerivAt (base x) x t := by
  apply (((hasDerivAt_id' t).const_mul x).const_add 1).congr_deriv
  rw [mul_one]

def stationaryPart (x t : ℝ) := 9*x / base x t

theorem stationaryPart_deriv (hx : 0 ≤ x) (ht : 0 ≤ t) :
    HasDerivAt (stationaryPart x) (-(stationaryPart x t)^2/9) t := by
  apply ((hasDerivAt_const t (9*x)).fun_div (base_deriv x t) (base_pos hx ht).ne').congr_deriv
  unfold stationaryPart
  ring

theorem X_value (q : NormalForm N) (hx : X z = 9*x) (ht : 0 ≤ t) :
    X (q.Φ t z) = stationaryPart x t := by
  have hx0 : 0 ≤ x := by linarith [X_nn q.crit z]
  apply sub_eq_zero.mp
  apply linear_zero (f:=fun t => X (q.Φ t z) - stationaryPart x t)
    (g:=fun t => (X (q.Φ t z)+stationaryPart x t)/9) _ _ _ ht
  · simp only [q.Φ_zero,hx,stationaryPart,base_zero,div_one,sub_self]
  · intro s hs
    have h := X_nn q.crit (q.Φ s z)
    have h1 := base_pos hx0 hs
    unfold stationaryPart
    positivity
  intro s hs
  apply ((q.Φ_X z hs).fun_sub (stationaryPart_deriv hx0 hs).hasDerivWithinAt).congr_deriv
  ring

def powerFactor (p x t : ℝ) := base x t ^ (1-p)
def sourceFactor (p x t : ℝ) :=
  if x = 0 then t else (base x t-powerFactor p x t)/(p*x)

theorem power_deriv (p : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    HasDerivAt (powerFactor p x) ((1-p)*x / base x t * powerFactor p x t) t := by
  have hb := base_pos hx ht
  apply ((base_deriv x t).rpow_const (p:=1-p) (.inl hb.ne')).congr_deriv
  rw [Real.rpow_sub_one hb.ne',powerFactor]
  ring

theorem source_deriv (hp : 0 < p) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    HasDerivAt (sourceFactor p x) ((1-p)*x / base x t * sourceFactor p x t + 1) t := by
  have hb := base_pos hx ht
  unfold sourceFactor
  by_cases he : x=0
  · simp only [he,ite_true,mul_zero,zero_div,zero_mul,zero_add]
    exact hasDerivAt_id' t
  simp only [ite_eq_right he]
  apply (((base_deriv x t).fun_sub (power_deriv p hx ht)).div_const (p*x)).congr_deriv
  field_simp
  ring

def weight (p d x y t : ℝ) := powerFactor p x t + d*y*sourceFactor p x t

theorem weight_zero (p d x y : ℝ) : weight p d x y 0 = 1 := by
  simp only [weight,powerFactor,sourceFactor,base_zero,Real.one_rpow,sub_self,zero_div,
    ite_self,mul_zero,add_zero]

theorem weight_deriv (hp : 0 < p) (hx : 0 ≤ x) (ht : 0 ≤ t) (d y : ℝ) :
    HasDerivAt (weight p d x y) ((1-p)*x/base x t*weight p d x y t + d*y) t := by
  apply ((power_deriv p hx ht).fun_add
    ((source_deriv hp hx ht).const_mul (d*y))).congr_deriv
  unfold weight
  ring

end Kdv.Proof.ActionFlow
