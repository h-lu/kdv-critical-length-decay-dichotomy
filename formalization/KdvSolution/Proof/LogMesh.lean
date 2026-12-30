module

public import KdvSolution.Proof.EulerLog

/-!
# Linear interpolation on the logarithmic mesh including both endpoints
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.LogMesh


variable {N n : ℕ} {s t x C B L H : ℝ} {v : ℕ → Z N}

def step (x : ℝ) := Real.log (x+1) - Real.log x

theorem step_pos (hx : 0 < x) : 0 < step x :=
  sub_pos.mpr (Real.log_lt_log hx (lt_add_one _))

theorem inverse_step (hx : 0 < x) :
    x ≤ (step x)⁻¹ ∧ (step x)⁻¹ ≤ x+1 := by
  have hp := step_pos hx
  have ht := Real.log_le_sub_one_of_pos (by positivity : 0 < (x+1)/x)
  have hs := Real.log_le_sub_one_of_pos (by positivity : 0 < x/(x+1))
  rw [Real.log_div (by positivity) hx.ne'] at ht
  rw [Real.log_div hx.ne' (by positivity)] at hs
  rw [le_inv_comm₀ hx hp,inv_le_comm₀ hp (by positivity)]
  unfold step
  constructor
  · exact ht.trans_eq (by field_simp; ring)
  · have h : (x+1)⁻¹ = 1-x/(x+1) := by field_simp; ring
    rw [h]
    linarith

def slope (v : ℕ → Z N) (n : ℕ) := (step n)⁻¹ • (v (n+1)-v n)
def segment (v : ℕ → Z N) (n : ℕ) (s : ℝ) :=
  v n + (s - Real.log n) • slope v n
def interp (v : ℕ → Z N) (s : ℝ) := segment v ⌊Real.exp s⌋₊ s

theorem locate (hs : 0 ≤ s) :
    ∃ n : ℕ, 1 ≤ n ∧ s ∈ Ico (Real.log n) (Real.log (n+1)) := by
  have h : 1 ≤ ⌊Real.exp s⌋₊ := Nat.le_floor (by simp [Real.one_le_exp_iff,hs])
  have hp : 0 < (⌊Real.exp s⌋₊:ℝ) := by exact_mod_cast h
  exact ⟨_,h,(Real.log_le_iff_le_exp hp).mpr (Nat.floor_le (Real.exp_pos _).le),
    (Real.lt_log_iff_exp_lt (by positivity)).mpr (Nat.lt_floor_add_one _)⟩

theorem eval (v : ℕ → Z N) (hn : 1 ≤ n)
    (hs : s ∈ Icc (Real.log n) (Real.log (n+1))) : interp v s = segment v n s := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rcases hs.2.eq_or_lt with h|h
  · subst s
    rw [interp,Real.exp_log (by positivity),← Nat.cast_succ,Nat.floor_natCast,segment,sub_self,
      zero_smul,add_zero,segment,Nat.cast_succ,slope,← step,smul_inv_smul₀ (step_pos hp).ne']
    abel
  rw [interp,(Nat.floor_eq_iff (Real.exp_pos _).le).mpr
    ⟨(Real.log_le_iff_le_exp hp).mp hs.1,(Real.lt_log_iff_exp_lt (by positivity)).mp h⟩]

theorem interpolates (v : ℕ → Z N) : Interpolates v (interp v) := by
  intro n hn t ht
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd := step_pos hp
  have ha : (1-t)*Real.log n + t*Real.log (n+1) ∈ Icc (Real.log n) (Real.log (n+1)) := by
    unfold step at hd
    constructor <;> nlinarith [ht.1,ht.2]
  rw [eval v hn ha,segment,slope,show (1-t)*Real.log n+t*Real.log (n+1)-Real.log n =
    t * step n by unfold step; ring,← smul_smul,smul_inv_smul₀ hd.ne']
  module

theorem deriv (v : ℕ → Z N) (hn : 1 ≤ n)
    (hs : s ∈ Ioo (Real.log n) (Real.log (n+1))) :
    HasDerivAt (interp v) (slope v n) s := by
  have h := (((hasDerivAt_id' s).sub_const (Real.log n)).smul_const (slope v n)).const_add (v n)
  rw [one_smul] at h
  exact h.congr_of_eventuallyEq ((eventually_mem_set.mpr (Ioo_mem_nhds hs.1 hs.2)).mono fun _ ht =>
    eval v hn (Ioo_subset_Icc_self ht))

theorem ae_segment :
    ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))), ∃ n : ℕ, 1 ≤ n ∧
      s ∈ Ioo (Real.log n) (Real.log (n+1)) := by
  have h : ∀ᵐ s : ℝ, s ∉ range (fun n : ℕ => Real.log n) := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using
      (countable_range (fun n : ℕ => Real.log n)).measure_zero (volume : Measure ℝ)
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae h] with s hs h'
  obtain ⟨n,hn,ha,hb⟩ := locate (le_of_lt hs)
  exact ⟨n,hn,ha.lt_of_ne fun he => h' ⟨n,he⟩,hb⟩

end Kdv.Proof.LogMesh
