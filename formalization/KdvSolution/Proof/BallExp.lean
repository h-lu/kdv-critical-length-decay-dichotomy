module

public import KdvSolution.Proof.BallBounds

/-!
# Taylor enclosure and repeated squaring for the complex exponential
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Ball


open Finset
variable {A : Box} {x : ℂ}

theorem Covers.series (h : Covers A x) (n k : ℕ) :
    Covers (series A n k) (∑ i ∈ range (n+1), x^i * k.factorial / (i+k).factorial) := by
  induction n generalizing k with
  | zero =>
    have hk : (k.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simpa [Ball.series,hk] using covers_one
  | succ n ih =>
    have hk : (k.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Ball.series,sum_range_succ',pow_zero,one_mul,zero_add,div_self hk,add_comm _ (1:ℂ)]
    have he := (h.prod (ih (k+1))).quot (Nat.succ_pos k)
    apply covers_one.plus
    convert he using 1
    rw [mul_sum,sum_div]
    apply sum_congr rfl
    intro i _
    rw [show i + 1 + k = i + (k+1) by omega, Nat.factorial_succ]
    push_cast
    rw [pow_succ]
    field_simp

theorem Covers.sqrs (h : Covers A x) (n : ℕ) : Covers (sqrs n A) (x^(2^n)) := by
  induction n with
  | zero => simpa [Ball.sqrs] using h
  | succ n ih =>
    rw [Ball.sqrs,pow_succ,pow_mul,pow_two]
    exact ih.prod ih

theorem Covers.expand {y : ℂ} (h : Covers A x) (he : (S:ℝ)*‖y-x‖ ≤ 1) :
    Covers (expand A) y := by
  have ht : ‖(S:ℂ) * (y-x)‖ ≤ 1 := by rw [norm_mul,Snorm]; exact he
  unfold Covers Ball.expand
  rw [Int.cast_add,Int.cast_one]
  convert norm_add_le_of_le h ht using 2
  ring

theorem Covers.taylor (h : Covers A x) (hx : ‖x‖ ≤ 1) :
    Covers (Ball.expand (Ball.series A 33 0)) (Complex.exp x) := by
  have hs := h.series 33 0
  simp only [Nat.factorial_zero,Nat.cast_one,mul_one,add_zero] at hs
  apply hs.expand
  have hp : ‖x‖^34 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
  have he := Complex.exp_bound hx (n:=34) (by decide)
  apply (mul_le_mul_of_nonneg_left he SposR.le).trans
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by positivity)) SposR.le).trans ?_
  norm_num [S,Nat.factorial]

theorem Covers.expo (h : Covers A x) (hm : upper (shrink A) ≤ S) :
    Covers (expo A) (Complex.exp x) := by
  have hh : Covers (shrink A) (x/((2^18:ℕ):ℂ)) := h.quot (by decide)
  have hb := hh.bound
  have ht : ‖x/((2^18:ℕ):ℂ)‖ ≤ 1 := by
    rw [norm_mul,Snorm] at hb
    apply le_of_mul_le_mul_left _ SposR
    rw [mul_one]
    exact hb.trans (by exact_mod_cast hm)
  have he := (hh.taylor ht).sqrs 18
  have hh' (n : ℕ) (hn : n ≠ 0) : Complex.exp (x/n)^n = Complex.exp x := by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
  exact (hh' (2^18) (by decide)) ▸ he

end Kdv.Proof.Ball
