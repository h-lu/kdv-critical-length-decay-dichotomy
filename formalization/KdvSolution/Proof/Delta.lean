module

public import KdvSolution.Proof.Index147
public import KdvSolution.Proof.Index11419
public import KdvSolution.Proof.AllPairs

/-!
# Conversion of certified response intervals to modal energy and δ
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Ball


variable {N : ℕ} {a : Pair} {l u : ℤ}

theorem len_sq (N : ℕ) : len N ^ 2 = 4 * N * π^2 / 3 := by
  rw [len_eq,div_pow,mul_pow,rho_sq]
  ring

def factor (N : ℕ) (a : Pair) : ℝ :=
  (27*a.1*a.2*((a.1:ℝ)+a.2)/(numerator a:ℝ))^4 / (3456*N)

theorem delta_identity (ha : a ∈ signed N) :
    δ N a * π^2 = ‖Γ N (2*freq N a)‖^2 * factor N a := by
  have hn := pair_pos (Finset.mem_filter.mp ha).1
  have hne : (numerator a:ℝ) ≠ 0 :=
    (scale_freq (N:=N) ⟨a,(Finset.mem_filter.mp ha).1⟩ a) ▸
      mul_ne_zero (pow_ne_zero _ (rho_pos (N:=N) ⟨a,(Finset.mem_filter.mp ha).1⟩).ne')
        (freq_ne ha)
  have hd := (eq_div_iff hne).mpr (d_formula ha)
  rw [δ,β,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,len_sq,
    hd,factor]
  norm_num
  field_simp
  ring

theorem Verified.delta (h : Verified N a l u) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h1 : p*T*3.14159265358979323847^2 < (l:ℝ)*factor N a)
    (h2 : (u:ℝ)*factor N a < q*T*3.14159265358979323846^2) : δ N a ∈ Ioo p q := by
  have hf : 0 ≤ factor N a := by unfold factor; positivity
  have ht : 0 < (T:ℝ)*π^2 := mul_pos Tpos (by positivity)
  have he : δ N a * ((T:ℝ)*π^2) = (T:ℝ)*‖Γ N (2*freq N a)‖^2 * factor N a := by
    linear_combination (T:ℝ)*delta_identity (pos_signed h.mem)
  constructor
  · apply lt_of_mul_lt_mul_right _ ht.le
    rw [he,← mul_assoc]
    refine lt_of_le_of_lt ?_ (h1.trans_le (mul_le_mul_of_nonneg_right h.lower.le hf))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le _)
      (mul_nonneg hp Tpos.le)
  · apply lt_of_mul_lt_mul_right _ ht.le
    rw [he,← mul_assoc q]
    refine lt_of_lt_of_le ((mul_le_mul_of_nonneg_right h.upper.le hf).trans_lt h2) ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) Real.pi_gt_d20.le _)
      (mul_nonneg hq Tpos.le)

theorem delta147 : δ 147 firstPair ∈ Ioo
    0.00001225302692621792919 0.00001225302692621792920 := by
  apply cert_147_11.delta <;> norm_num [factor,numerator,T]

theorem delta70 : δ 11419 (70,53) ∈ Ioo 0.00016023 0.00016024 := by
  apply cert_11419_70.delta <;> norm_num [factor,numerator,T]

theorem delta77 : δ 11419 (77,45) ∈ Ioo 0.00053014 0.00053015 := by
  apply cert_11419_77.delta <;> norm_num [factor,numerator,T]

theorem pairOf {b : Pair} {l' u' : ℤ} (h : positive N ⊆ {a,b})
    (h1 : Verified N a l u) (h2 : Verified N b l' u') :
    positive N = {a,b} :=
  Finset.Subset.antisymm h (Finset.insert_subset h1.mem (Finset.singleton_subset_iff.mpr h2.mem))

theorem singleOf (h : positive N ⊆ {a}) (h1 : Verified N a l u) : positive N = {a} :=
  Finset.Subset.antisymm h (Finset.singleton_subset_iff.mpr h1.mem)

theorem except_positive : positive 11419 = {(70,53), (77,45)} :=
  pairOf (N:=11419) (a:=(70,53)) (b:=(77,45)) subset_11419 cert_11419_70 cert_11419_77

theorem first_positive : positive 147 = {firstPair} :=
  singleOf (N:=147) (a:=(11,2)) subset_147 cert_147_11

end Kdv.Proof.Ball
