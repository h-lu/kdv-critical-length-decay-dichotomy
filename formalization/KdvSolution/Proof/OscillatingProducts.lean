module

public import KdvSolution.Proof.GammaBoundary
public import KdvSolution.Proof.DrivenGraph

/-!
# All ordered quadratic products of nonzero signed modes
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {a b : Pair} {p σ : ℝ}

def pairForce (N : ℕ) (a b : Pair) (x : ℝ) : ℂ :=
  -(jet N a 0 x * jet N b 1 x + jet N b 0 x * jet N a 1 x) / 2

def pairTrace (N : ℕ) (a b : Pair) : ℂ :=
  (d N a : ℂ)*d N b / 6 * Γ N (freq N a + freq N b)

def particular (ha : a ∈ signed N) (hb : b ∈ signed N) :=
  ((waveV ha).mul (waveV hb)).scale (6:ℂ)⁻¹

theorem particular_act (ha : a ∈ signed N) (hb : b ∈ signed N) (x : ℝ) :
    (particular ha hb).act (freq N a + freq N b) x = pairForce N a b x := by
  rw [particular,SpatialJet.scale_act,SpatialJet.mul_act,waveV_act,waveV_act]
  simp only [waveV,pairForce,zero_mul,mul_zero,zero_add]
  linear_combination (jet N a 1 x * jet N b 0 x + jet N b 1 x * jet N a 0 x) / 2 * Complex.I_sq

theorem pair_driven (ha : a ∈ signed N) (hb : b ∈ signed N) :
    Driven (len N) (freq N a + freq N b) (pairForce N a b) (pairTrace N a b) := by
  have ha' := (Finset.mem_filter.mp ha).1
  have hb' := (Finset.mem_filter.mp hb).1
  have hc : Critical N := ⟨a,ha'⟩
  obtain ⟨u,v,w,⟨hu,hu',hv,hs⟩,he⟩ := gamma_boundary hc (sum_mem ha hb)
  apply (particular ha hb).correct (len_pos hc) (particular_act ha hb) hs
    ((d N a:ℂ)*d N b / 6)
  · simp only [particular,SpatialJet.scale,SpatialJet.mul,waveV_initial,hu]
    ring
  · simp only [particular,SpatialJet.scale,SpatialJet.mul,waveV_end,hu',phase_add]
    ring
  · simp [particular,SpatialJet.scale,SpatialJet.mul,waveV,hv,(jet_ends ha').1,(jet_ends hb').1]
  · simp only [particular,SpatialJet.scale,SpatialJet.mul,waveV,(jet_initial N a).1,
      (jet_initial N b).1,he,pairTrace]
    ring

end Kdv.Proof
