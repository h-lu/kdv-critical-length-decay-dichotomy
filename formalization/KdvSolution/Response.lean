module

public import KdvSolution.Proof.Repeated
public import KdvSolution.Proof.Nonsplit
public import KdvSolution.Proof.Harmonics
public import KdvSolution.Proof.SexticInput

/-!
# Rational obstruction and unconditional response identities
The signatures are frozen. See the per-declaration proof inventory for verification status.
Haibo Lu, A sharp decay dichotomy for the Korteweg–de Vries equation at critical lengths.
Source revision 59d85fd7f6fe5fdc0cce71a5ebc0c2f0d336cfde.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv

/-- Proposition A.1. The coefficient A is shared. No distinct-root hypothesis. -/
theorem simultaneous_splitting (A B : ℚ) (h : ℕ) (hh : h = 2 ∨ h = 3)
    (s : SplitCubic A B) (sh : SplitCubic A (h * B)) : B = 0 := by
  by_contra hn
  obtain ⟨a,b,c,d,ht⟩ := Proof.Kummer.primitive_triples s sh hn
  exact ht.impossible hh

/-- Proposition 4.2, first part. Both signs, and both excluded harmonics. -/
theorem harmonic_exclusion (N : ℕ) (hN : Critical N) :
    ∀ p ∈ Ω N, p ≠ 0 → ¬SplitsAt N (2*p) ∧ ¬SplitsAt N (3*p) ∧
      2*p ∉ Ω N ∧ 3*p ∉ Ω N := by
  intro p hp hn
  have hd : ¬SplitsAt N (2*p) := by
    simpa using Proof.exclude_multiple simultaneous_splitting hN hp hn 2 (.inl rfl)
  have ht : ¬SplitsAt N (3*p) := by
    simpa using Proof.exclude_multiple simultaneous_splitting hN hp hn 3 (.inr rfl)
  exact ⟨hd,ht,fun h => hd (Proof.omega_split hN h),fun h => ht (Proof.omega_split hN h)⟩

/-- (4.2) and the zero convention, restricted to the defined interaction domain. -/
theorem response_unique (N : ℕ) (hN : Critical N) :
    ∀ σ ∈ sums N, Responds N σ (Γ N σ) ∧
      (∀ g, Responds N σ g → g = Γ N σ) ∧
      (σ ≠ 0 → σ ∉ Ω N → UniqueBoundary N σ (phase N σ) (Γ N σ)) := by
  intro σ hs
  by_cases h : σ = 0 ∨ σ ∈ Ω N
  · rw [Proof.zero_response h]
    refine ⟨by simp [Responds,h],?_,?_⟩
    · intro g hg
      simpa [Responds,h] using hg
    · intro hn ho
      exact (h.elim hn ho).elim
  obtain ⟨hn,ho⟩ := not_or.mp h
  have hu : UniqueBoundary N σ (phase N σ) (Γ N σ) := by
    by_cases hc : SplitsAt N σ
    · exact (Proof.repeated_solution hN hs hn hc ho).2
    · exact Proof.nonsplit_response hN hs hn hc
  refine ⟨?_,?_,fun _ _ => hu⟩
  · obtain ⟨u,v,w,hb,he,-⟩ := hu
    exact (show Responds N σ (Γ N σ) from by
      rw [Responds,ite_eq_right h]
      exact ⟨u,v,w,hb,he⟩)
  · intro g hg
    obtain ⟨u,v,w,hb,he,hun⟩ := hu
    rw [Responds,ite_eq_right h] at hg
    obtain ⟨u',v',w',hb',rfl⟩ := hg
    exact ((hun _ _ _ hb').2.1 (left_mem_Icc.mpr (Proof.len_pos hN).le)).trans he

/-- The doubled boundary problem of §1.1 agrees with §4.1 and tests precisely Γ ≠ 0. -/
theorem test_equivalence (N : ℕ) (hN : Critical N) :
    (∀ a ∈ positive N,
      UniqueBoundary N (2 * freq N a)
        (Complex.exp ((4 * π * ((a.1 : ℝ) - a.2) / 3 : ℝ) * Complex.I))
        (Γ N (2 * freq N a))) ∧
    (DoubleTest N ↔ ∀ p ∈ Ω N, 0 < p → Γ N (2*p) ≠ 0) := by
  have hu : ∀ a ∈ positive N,
      UniqueBoundary N (2 * freq N a)
        (Complex.exp ((4 * π * ((a.1 : ℝ) - a.2) / 3 : ℝ) * Complex.I))
        (Γ N (2 * freq N a)) := by
    intro a ha
    have hs := Proof.pos_signed ha
    have hn := Proof.freq_ne hs
    have hp := (Finset.mem_filter.mp ha).1
    have ho := (harmonic_exclusion N hN _ (Finset.mem_image_of_mem _ hp) hn).2.2.1
    rw [Proof.phase_double hN hp]
    exact (response_unique N hN _ (Proof.double_mem hs)).2.2 (mul_ne_zero two_ne_zero hn) ho
  refine ⟨hu,?_,?_⟩
  · intro test p hp hpos
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    have hpa : a ∈ positive N := Finset.mem_filter.mpr
      ⟨ha,(Proof.freq_pos_iff ha).mp hpos⟩
    obtain ⟨u,v,w,hb,hv⟩ := test a hpa
    obtain ⟨f,g,k,-,he,hun⟩ := hu a hpa
    norm_num only [Nat.cast_ofNat] at hb
    rw [← he,← (hun _ _ _ hb).2.1 (left_mem_Icc.mpr (Proof.len_pos hN).le)]
    exact hv
  · intro hg a ha
    obtain ⟨u,v,w,hb,he,-⟩ := hu a ha
    obtain ⟨hp,hlt⟩ := Finset.mem_filter.mp ha
    refine ⟨u,v,w,by simpa using hb,?_⟩
    rw [he]
    exact hg _ (Finset.mem_image_of_mem _ hp) ((Proof.freq_pos_iff hp).mpr hlt)

/-- Unconditional implication in Proposition 4.2 and determinant identity (4.4). -/
theorem split_and_determinant (N : ℕ) (hN : Critical N)
    (σ : ℝ) (hs : σ ∈ sums N) (hn : σ ≠ 0) :
    (SplitsAt N σ → Γ N σ = 0) ∧
    (¬SplitsAt N σ → ∀ r, RootList N σ r →
      let x := rootPhase N σ r 1
      let den := detD r (fun j => (x j)⁻¹)
      Function.Injective r ∧ den ≠ 0 ∧ detD r x ≠ 0 ∧
      Γ N σ = -Complex.I * detB r x / (ρ N * den) ∧
      ((ρ N ^ 2 * ‖Γ N σ‖ ^ 2 : ℝ) : ℂ) = (detB r x)^2 / (detD r x * den)) := by
  refine ⟨Proof.gamma_split hN hs hn,?_⟩
  intro hns r hr
  have hi := Proof.roots_injective hN hs hn hr hns
  have hd := Proof.dets_ne hN hs hn hr hns rfl
  have hg := (Proof.nonsplit_solution hN hs hn hr hns).2
  exact ⟨hi,hd.1,hd.2,hg,Proof.norm_det hr hi rfl hg (Proof.rho_pos hN).ne'⟩

end Kdv
