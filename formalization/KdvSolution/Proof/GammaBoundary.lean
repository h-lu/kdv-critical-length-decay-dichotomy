module

public import KdvSolution.Proof.WavePrimitive
public import KdvSolution.Proof.Repeated
public import KdvSolution.Proof.Nonsplit

/-!
# Boundary correctors at all interaction frequencies, including resonance and zero
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {a b : Pair} {p σ : ℝ}

theorem off_response (h : Critical N) (hs : σ ∈ sums N) (hn : σ ≠ 0) (ho : σ ∉ Ω N) :
    UniqueBoundary N σ (phase N σ) (Γ N σ) := by
  by_cases hc : SplitsAt N σ
  · exact (repeated_solution h hs hn hc ho).2
  exact nonsplit_response h hs hn hc

theorem jet5 (ha : a ∈ pairs N) (x : ℝ) :
    jet N a 5 x = Complex.I * freq N a * jet N a 2 x - jet N a 3 x := by
  apply (jet_deriv N a 4 x).unique
  rw [show jet N a 4 = _ from funext (jet4 ha)]
  exact ((jet_deriv N a 1 x).const_mul (Complex.I * freq N a)).sub (jet_deriv N a 2 x)

theorem at_mode_response (ha : a ∈ pairs N) :
    ∃ u v w, Boundary N (freq N a) (phase N (freq N a)) u v w ∧ v 0 = 0 := by
  let k := (gapProduct N a : ℂ)⁻¹
  have hk : (gapProduct N a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (gapProduct_pos ha).ne'
  have hv : jet N a 3 0 = 0 := by
    rw [jet3 ha,(jet_initial _ _).1,(jet_initial _ _).2,mul_zero,sub_zero]
  refine ⟨fun x => k*jet N a 2 x,fun x => k*jet N a 3 x,fun x => k*jet N a 4 x,
    ⟨?_,?_,?_,?_⟩,by simp [hv]⟩
  · simp [k,second_initial ha,hk]
  · simp [jet_end ha 2,k,second_initial ha,hk]
  · simp [jet_end ha 3,hv]
  intro x _
  exact ⟨((jet_deriv N a 2 x).const_mul k).hasDerivWithinAt,
    ((jet_deriv N a 3 x).const_mul k).hasDerivWithinAt,
    ((jet_deriv N a 4 x).const_mul k).hasDerivWithinAt.congr_deriv (by
      change k * jet N a 5 x = _
      rw [jet5 ha]; ring)⟩

theorem gamma_boundary (h : Critical N) (hs : σ ∈ sums N) :
    ∃ u v w, Boundary N σ (phase N σ) u v w ∧ v 0 = Γ N σ := by
  by_cases h₀ : σ = 0
  · subst σ
    rw [zero_response (.inl rfl)]
    refine ⟨fun _ => -1,fun _ => 0,fun _ => 0,⟨rfl,by simp [phase],rfl,?_⟩,rfl⟩
    intro x _
    simp only [Complex.ofReal_zero,mul_zero,zero_mul,sub_zero]
    exact ⟨hasDerivWithinAt_const _ _ _,hasDerivWithinAt_const _ _ _,hasDerivWithinAt_const _ _ _⟩
  by_cases ho : σ ∈ Ω N
  · rw [zero_response (.inr ho)]
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ho
    exact at_mode_response ha
  obtain ⟨u,v,w,hb,he,_⟩ := off_response h hs h₀ ho
  exact ⟨u,v,w,hb,he⟩

theorem sum_mem (ha : a ∈ signed N) (hb : b ∈ signed N) :
    freq N a + freq N b ∈ sums N :=
  Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩

end Kdv.Proof
