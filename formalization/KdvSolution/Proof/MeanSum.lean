module

public import KdvSolution.Proof.ReciprocalStep

/-!
# Summation of the reciprocal increments with the full sample count
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.RecordMean


variable {T t l h : ℝ} {j n : ℕ} {e : ℝ → ℝ} {a : ℕ → ℝ}

theorem sqrt_next (x : ℝ) (hx : 1 ≤ x) : Real.sqrt (x+1) ≤ 2*Real.sqrt x := by
  have h : 0 ≤ x := by linarith
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt h]
  linarith

theorem sqrt_increment (x : ℝ) (hx : 1 ≤ x) :
    1 ≤ 3*Real.sqrt x*(Real.sqrt (x+1)-Real.sqrt x) := by
  have h : 0 ≤ x := by linarith
  have hm := sqrt_next x hx
  have ht := sub_nonneg.mpr (Real.sqrt_le_sqrt (show x ≤ x+1 by linarith))
  linarith [Real.sq_sqrt h,Real.sq_sqrt (show 0 ≤ x+1 by positivity),
    mul_le_mul_of_nonneg_right hm ht]

theorem floor_top (ht : 0 < T) :
    Tendsto (fun t : ℝ => ⌊t/T⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const ht)

theorem sample_top (ht : 0 < T) :
    Tendsto (fun n : ℕ => n*T) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const ht

structure Estimates (T l h : ℝ) (j : ℕ) (e : ℝ → ℝ) (a : ℕ → ℝ) : Prop where
  time : 0 < T
  lo : 0 < l
  hi : l ≤ h
  start : 1 ≤ j
  pos : ∀ t ≥ 0, 0 < e t
  anti : ∀ s ≥ 0, ∀ t ≥ s, e t ≤ e s
  bounds : ∀ n ≥ j, a n ∈ Icc l h
  step : ∃ K > 0, ∀ n ≥ j,
    |(e ((n+1:ℕ)*T))⁻¹ - (e (n*T))⁻¹ - T*a n| ≤ K / Real.sqrt n

def total (a : ℕ → ℝ) (j n : ℕ) := ∑ i ∈ Finset.Ico j n, a i
def avg (a : ℕ → ℝ) (j n : ℕ) := total a j n / n

namespace Estimates
variable (p : Estimates T l h j e a)
include p

theorem index (hn : j ≤ n) : 1 ≤ (n:ℝ) := by exact_mod_cast p.start.trans hn

theorem sum_bounds (hn : j ≤ n) :
    (n-j:ℝ)*l ≤ total a j n ∧ total a j n ≤ (n-j:ℝ)*h := by
  have hl := Finset.sum_le_sum (s:=Finset.Ico j n)
    (f:=fun _ => l) (g:=a) fun i hi => (p.bounds i (Finset.mem_Ico.mp hi).1).1
  have hu := Finset.sum_le_sum (s:=Finset.Ico j n)
    (f:=a) (g:=fun _ => h) fun i hi => (p.bounds i (Finset.mem_Ico.mp hi).1).2
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hn,total] using And.intro hl hu

theorem avg_bounds (hn : j ≤ n) :
    l - j*l/n ≤ avg a j n ∧ avg a j n ≤ h ∧ 0 ≤ avg a j n := by
  have hn' : 0 < (n:ℝ) := zero_lt_one.trans_le (p.index hn)
  obtain ⟨h₁,h₂⟩ := p.sum_bounds hn
  have hl := p.lo
  have hh := hl.trans_le p.hi
  unfold avg
  refine ⟨?_,(div_le_iff₀ hn').mpr (by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hh.le]),
    div_nonneg ((mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hn)) hl.le).trans h₁) hn'.le⟩
  field_simp
  linarith

theorem discrete :
    ∃ C > 0, ∀ n ≥ j, |(e (n*T))⁻¹ - T*total a j n| ≤ C*Real.sqrt n := by
  obtain ⟨K,hk,hs⟩ := p.step
  have ht := p.time
  have he := p.pos (j*T) (by positivity)
  let C := (e (j*T))⁻¹ + 3*K
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base =>
    have hj : 1 ≤ Real.sqrt j := (Real.le_sqrt zero_le_one (by positivity)).mpr
      (by simpa using p.index le_rfl)
    simp only [total,Finset.Ico_self,Finset.sum_empty,mul_zero,sub_zero,abs_of_pos (inv_pos.mpr he)]
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_mul_of_one_le_right hc.le hj)
  | succ n hn ih =>
    have hn' := p.index hn
    have hp : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
    have hd : K/Real.sqrt n ≤ C*(Real.sqrt ((n:ℝ)+1)-Real.sqrt n) := by
      rw [div_le_iff₀ hp]
      linarith [mul_le_mul_of_nonneg_left (sqrt_increment _ hn') hc.le,
        show 3*K ≤ C from le_add_of_nonneg_left (by positivity)]
    rw [Nat.cast_succ,show total a j (n+1) = total a j n + a n from Finset.sum_Ico_succ_top hn a]
    have hh := hs n hn
    rw [Nat.cast_succ] at hh
    rw [abs_le] at hh ih ⊢
    constructor <;> linarith [hh.1,hh.2,ih.1,ih.2]

end Estimates

end Kdv.Proof.RecordMean
