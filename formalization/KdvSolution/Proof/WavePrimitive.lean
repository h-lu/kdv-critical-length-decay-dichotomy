module

public import KdvSolution.Proof.SpatialJet

/-!
# The signed primitive of a mode and its differentiated solution
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {a b : Pair} {p σ : ℝ}

theorem jet3 (ha : a ∈ pairs N) (x : ℝ) :
    jet N a 3 x = Complex.I * freq N a * jet N a 0 x - jet N a 1 x :=
  (jet_deriv N a 2 x).unique (jet_third ha x)

theorem jet4 (ha : a ∈ pairs N) (x : ℝ) :
    jet N a 4 x = Complex.I * freq N a * jet N a 1 x - jet N a 2 x := by
  apply (jet_deriv N a 3 x).unique
  have he := ((jet_deriv N a 0 x).const_mul (Complex.I * freq N a)).sub (jet_deriv N a 1 x)
  rw [show jet N a 3 = _ from funext (jet3 ha)]
  exact he

def waveDx (N : ℕ) (a : Pair) : SpatialJet where
  u := jet N a 1
  v := jet N a 2
  w := jet N a 3
  r := jet N a 4
  du := jet_deriv _ _ _
  dv := jet_deriv _ _ _
  dw := jet_deriv _ _ _
  cr := jet_cont _ _ _

theorem waveDx_act (ha : a ∈ pairs N) (x : ℝ) : (waveDx N a).act (freq N a) x = 0 := by
  simp only [SpatialJet.act,waveDx,jet4 ha]
  ring

def waveV (ha : a ∈ signed N) : SpatialJet where
  u := fun t => (jet N a 2 t + jet N a 0 t) / freq N a
  v := fun t => Complex.I * jet N a 0 t
  w := fun t => Complex.I * jet N a 1 t
  r := fun t => Complex.I * jet N a 2 t
  du t := by
    have hp : (freq N a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (freq_ne ha)
    apply (((jet_third (Finset.mem_filter.mp ha).1 t).add (jet_deriv N a 0 t)).div_const _).congr_deriv
    simp only [Nat.zero_add,sub_add_cancel]
    field_simp
  dv t := (jet_deriv N a 0 t).const_mul _
  dw t := (jet_deriv N a 1 t).const_mul _
  cr := continuous_const.mul (jet_cont _ _ _)

theorem waveV_act (ha : a ∈ signed N) (x : ℝ) : (waveV ha).act (freq N a) x = 0 := by
  have hp : (freq N a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (freq_ne ha)
  simp only [SpatialJet.act,waveV]
  field_simp
  ring

theorem waveV_initial (ha : a ∈ signed N) : (waveV ha).u 0 = (d N a:ℂ) := by
  have hp : (freq N a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (freq_ne ha)
  simp only [waveV,(jet_initial N a).1,add_zero,second_initial (Finset.mem_filter.mp ha).1]
  rw [div_eq_iff hp]
  exact_mod_cast (d_gap ha).symm

theorem waveV_end (ha : a ∈ signed N) :
    (waveV ha).u (len N) = (d N a:ℂ) * phase N (freq N a) := by
  rw [← waveV_initial ha]
  simp only [waveV,jet_end (Finset.mem_filter.mp ha).1]
  ring

theorem diagonal_trig (hs : Stationary N) : Real.sin (len N) = 0 ∧ Real.cos (len N) = 1 := by
  obtain ⟨n,hn⟩ := stationary_pair hs
  rw [diagonal_len hn, mul_comm _ (n:ℝ)]
  have he := Real.cos_nat_mul_two_pi n
  exact ⟨by nlinarith [Real.sin_sq_add_cos_sq ((n:ℝ)*(2*π))],he⟩

end Kdv.Proof
