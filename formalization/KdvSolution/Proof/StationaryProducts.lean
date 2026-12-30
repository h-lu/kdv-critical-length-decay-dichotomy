module

public import KdvSolution.Proof.OscillatingProducts

/-!
# Forced zero and mixed harmonics via a differentiated mode
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {a b : Pair} {p σ : ℝ}

open SpatialJet

def statShape (x : ℝ) : ℂ := 1 - (Real.cos x:ℂ)
def statForce (x : ℝ) : ℂ := -(statShape x * Real.sin x)

def mixedForce (N : ℕ) (a : Pair) (x : ℝ) : ℂ :=
  -(statShape x * jet N a 1 x + jet N a 0 x * Real.sin x) +
    Complex.I * (3/2) * freq N a * jet N a 0 x

def mixedTrace (N : ℕ) (a : Pair) : ℂ :=
  (len N:ℂ) * Real.sqrt (4 - 27 * freq N a ^ 2) / 2

def steadyProfile (L : ℝ) : SpatialJet :=
  (((line L).mul sine).scale (1/2)).add ((sine.mul sine).scale (-1/6))

theorem steady_act (L x : ℝ) : (steadyProfile L).act 0 x = statForce x := by
  simp only [steadyProfile,act,add,SpatialJet.scale,mul,line,sine,statForce,statShape,Complex.ofReal_zero]
  ring

theorem steady_driven (h : Critical N) (hs : Stationary N) :
    Driven (len N) 0 statForce (-(len N:ℂ)/2) := by
  obtain ⟨h₀,h₁⟩ := diagonal_trig hs
  apply (steadyProfile (len N)).driven (len_pos h) (steady_act _)
  all_goals
    simp only [steadyProfile,add,mul,line,sine,SpatialJet.scale,h₀,h₁,Real.sin_zero,Real.cos_zero,
      Complex.ofReal_zero,Complex.ofReal_one]
    ring

/-- The resonant part of (4.5) is (x-L)ψ'/2 modulo a homogeneous mode.
Using the cubic dispersion identity avoids division by the derivative of the cubic. -/
def mixedProfile (ha : a ∈ signed N) : SpatialJet :=
  (((line (len N)).mul (waveDx N a)).scale (1/2)).add
    ((sine.mul (waveV ha)).scale (-Complex.I/3))

theorem mixed_act (ha : a ∈ signed N) (x : ℝ) :
    (mixedProfile ha).act (freq N a) x = mixedForce N a x := by
  have hm := (Finset.mem_filter.mp ha).1
  rw [mixedProfile,add_act,scale_act,scale_act]
  have hi (X Y : SpatialJet) :
      (X.mul Y).act (freq N a) x = X.act 0 x * Y.u x + X.u x * Y.act (freq N a) x +
        3*(X.w x * Y.v x + X.v x * Y.w x) := by
    simpa only [zero_add] using X.mul_act Y 0 (freq N a) x
  rw [hi,hi,waveDx_act hm,waveV_act]
  simp only [act,line,waveDx,waveV,sine,mixedForce,statShape,jet3 hm,Complex.ofReal_zero]
  linear_combination ((Real.sin x:ℂ)*jet N a 0 x - (Real.cos x:ℂ)*jet N a 1 x) * Complex.I_sq

theorem shift_system (ha : a ∈ pairs N) :
    System (len N) (freq N a) (jet N a 1) (jet N a 2) (jet N a 3) := by
  intro x _
  exact ⟨(jet_deriv _ _ _ _).hasDerivWithinAt,(jet_deriv _ _ _ _).hasDerivWithinAt,
    (jet_deriv N a 3 x).hasDerivWithinAt.congr_deriv (jet4 ha x)⟩

theorem mixed_driven (hs : Stationary N) (ha : a ∈ signed N) :
    Driven (len N) (freq N a) (mixedForce N a) (mixedTrace N a) := by
  have hm := (Finset.mem_filter.mp ha).1
  have hc : Critical N := ⟨a,hm⟩
  obtain ⟨h₀,h₁⟩ := diagonal_trig hs
  have h₂ : jet N a 2 (len N) = -(gapProduct N a : ℂ) := by
    rw [jet_end hm,second_initial hm,phase_stationary hs hm,mul_one]
  let k := -Complex.I * d N a / (3*(gapProduct N a:ℂ))
  have hk : k * -(gapProduct N a:ℂ) = Complex.I * d N a / 3 := by
    have hh := Complex.ofReal_ne_zero.mpr (gapProduct_pos hm).ne'
    unfold k
    field_simp
  have hv₁ : (waveV ha).v (len N) = 0 := by simp [waveV,(jet_ends hm).1]
  have hv₂ : (waveV ha).v 0 = 0 := by simp [waveV,(jet_initial N a).1]
  apply (mixedProfile ha).correct (len_pos hc) (mixed_act ha) (shift_system hm) k
  all_goals
    simp only [mixedProfile,add,mul,SpatialJet.scale,line,waveDx,sine,h₀,h₁,Real.sin_zero,Real.cos_zero,
      (jet_initial N a).2,(jet_ends hm).2,second_initial hm,h₂,hv₁,hv₂,waveV_initial,
      waveV_end,phase_stationary hs hm,Complex.ofReal_zero,Complex.ofReal_one,mixedTrace,sqrt_disc hm,hk]
    ring

end Kdv.Proof
