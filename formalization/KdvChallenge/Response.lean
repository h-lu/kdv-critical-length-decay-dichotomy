module

public import Mathlib

/-!
# Rational obstruction and unconditional response identities
Statement for independent review. All theorem bodies are open.
Haibo Lu, A sharp decay dichotomy for the Korteweg–de Vries equation at critical lengths.
Source revision 59d85fd7f6fe5fdc0cce71a5ebc0c2f0d336cfde.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv

/-- Ordered pair of positive integers when in the set below. -/
abbrev Pair := ℕ × ℕ

/-- All ordered representations in (1.2). Both entries are bounded by N. -/
def pairs (N : ℕ) : Finset Pair :=
  ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun a =>
    a.1 ^ 2 + a.1 * a.2 + a.2 ^ 2 = N

/-- A critical index, hence not zero. -/
def Critical (N : ℕ) : Prop := (pairs N).Nonempty

/-- The length in (1.2). -/
def len (N : ℕ) : ℝ := 2 * π * Real.sqrt ((N : ℝ) / 3)

/-- Spectral scale in (2.6). -/
def ρ (N : ℕ) : ℝ := Real.sqrt (3 * (N : ℝ))

/-- One representative of each oscillatory plane, k > l. -/
def positive (N : ℕ) := (pairs N).filter fun a => a.2 < a.1

/-- Both orientations of the nonstationary modes. -/
def signed (N : ℕ) := (pairs N).filter fun a => a.1 ≠ a.2

/-- Signed integer numerator. In particular the subtraction is in ℤ. -/
def numerator (a : Pair) : ℤ :=
  let k : ℤ := a.1
  let l : ℤ := a.2
  (2 * k + l) * (k - l) * (k + 2 * l)

/-- Signed temporal frequency p of (2.6). -/
def freq (N : ℕ) (a : Pair) : ℝ := (numerator a : ℝ) / ρ N ^ 3

/-- Full signed frequency set, including zero exactly at stationary lengths. -/
def Ω (N : ℕ) := (pairs N).image (freq N)

/-- Increasing spatial wavenumbers in (2.6), indexed cyclically from zero. -/
def wave (N : ℕ) (a : Pair) (j : Fin 3) : ℝ :=
  let k : ℝ := a.1
  let l : ℝ := a.2
  ![-2*k-l, k-l, k+2*l] j / ρ N

/-- Coefficient aⱼ in (2.7). Fin 3 addition is cyclic. -/
def weight (N : ℕ) (a : Pair) (j : Fin 3) : ℝ :=
  wave N a (j+2) - wave N a (j+1)

/-- Boundary problem (4.2) as a first-order system, with one-sided endpoint derivatives.
The unknowns are the function, its derivative, and its second derivative. -/
def Boundary (N : ℕ) (σ : ℝ) (α : ℂ) (h v w : ℝ → ℂ) : Prop :=
  let L := len N
  h 0 = -1 ∧ h L = -α ∧ v L = 0 ∧ ∀ x ∈ Icc (0 : ℝ) L,
    HasDerivWithinAt h (v x) (Icc 0 L) x ∧ HasDerivWithinAt v (w x) (Icc 0 L) x ∧
    HasDerivWithinAt w (Complex.I * σ * h x - v x) (Icc 0 L) x

/-- Sufficient test (1.5), stated directly with the data in §1.1.
It asks for an actual solution at every double, even before any choice of Γ. -/
def DoubleTest (N : ℕ) : Prop :=
  ∀ a ∈ positive N, ∃ h v w,
    Boundary N (2 * freq N a)
      (Complex.exp ((((4 : ℕ) : ℝ) * π * ((a.1 : ℝ) - a.2) / 3 : ℝ) * Complex.I)) h v w ∧ v 0 ≠ 0

/-- Endpoint phase α_σ from (3.12). Its uses below are on the integer frequency lattice. -/
def phase (N : ℕ) (σ : ℝ) : ℂ :=
  Complex.exp ((-2 * π * ρ N ^ 3 * σ / 3 : ℝ) * Complex.I)

/-- Response at a sum of nonzero signed frequencies, using zero at resonances and at zero. -/
def Responds (N : ℕ) (σ : ℝ) (g : ℂ) : Prop :=
  if σ = 0 ∨ σ ∈ Ω N then g = 0
  else ∃ h v w, Boundary N σ (phase N σ) h v w ∧ v 0 = g

/-- Γ_σ from §4.1, used only on the interaction domain. The fallback is zero,
so a nonzero value always requires an actual, unique response. -/
def Γ (N : ℕ) (σ : ℝ) : ℂ :=
  if h : ∃! g, Responds N σ g then h.exists.choose else 0

/-- Ordered interactions. The summation at fixed frequency precedes the squared norm. -/
def interactions (N : ℕ) := (signed N) ×ˢ (signed N)

/-- Frequency of an ordered interaction. -/
def sumFreq (N : ℕ) (ij : Pair × Pair) : ℝ := freq N ij.1 + freq N ij.2

/-- Distinct interaction frequencies, possibly including zero. -/
def sums (N : ℕ) := (interactions N).image (sumFreq N)

/-- Splitting over ℚ, with multiplicities allowed. -/
def SplitCubic (A B : ℚ) : Prop :=
  (Polynomial.X ^ 3 - Polynomial.C A * Polynomial.X + Polynomial.C B).Splits

/-- Rational splitting of (4.1) at the actual frequency, with the same A = 3N. -/
def SplitsAt (N : ℕ) (σ : ℝ) : Prop :=
  ∃ B : ℚ, (B : ℝ) = ρ N ^ 3 * σ ∧ SplitCubic (3 * (N : ℚ)) B

/-- Unique solution on the physical interval, with the specified left derivative.
Functions away from [0,L] carry no information. -/
def UniqueBoundary (N : ℕ) (σ : ℝ) (α g : ℂ) : Prop :=
  ∃ h v w, Boundary N σ α h v w ∧ v 0 = g ∧
    ∀ h' v' w', Boundary N σ α h' v' w' →
      EqOn h' h (Icc 0 (len N)) ∧ EqOn v' v (Icc 0 (len N)) ∧
        EqOn w' w (Icc 0 (len N))

/-- A root list of the scaled polynomial C_σ, including multiplicities. -/
def RootList (N : ℕ) (σ : ℝ) (r : Fin 3 → ℂ) : Prop :=
  Polynomial.X ^ 3 - Polynomial.C (3 * (N : ℂ)) * Polynomial.X +
      Polynomial.C ((ρ N : ℂ)^3 * σ) =
    ∏ j : Fin 3, (Polynomial.X - Polynomial.C (r j))

/-- Normalized phases x_j. The power is one in (4.3a), three in the comparison after (4.4). -/
def rootPhase (N : ℕ) (σ : ℝ) (r : Fin 3 → ℂ) (k : ℕ) (j : Fin 3) : ℂ :=
  Complex.exp (2 * π * Complex.I * r j / 3) ^ k / phase N σ

/-- Cyclic difference A_j of the scaled roots. -/
def diffRoot (r : Fin 3 → ℂ) (j : Fin 3) := r (j+2) - r (j+1)

/-- B° in (4.3b). -/
def detB (r x : Fin 3 → ℂ) : ℂ :=
  ∑ j, r j * diffRoot r j * (x j + (x j)⁻¹)

/-- D° as a function of its phase vector. Use inverse phases for D°₋. -/
def detD (r x : Fin 3 → ℂ) : ℂ := ∑ j, diffRoot r j * x j

/-- Proposition A.1. The coefficient A is shared. No distinct-root hypothesis. -/
theorem simultaneous_splitting (A B : ℚ) (h : ℕ) (hh : h = 2 ∨ h = 3)
    (s : SplitCubic A B) (sh : SplitCubic A (h * B)) : B = 0 := by
  sorry

/-- Proposition 4.2, first part. Both signs, and both excluded harmonics. -/
theorem harmonic_exclusion (N : ℕ) (hN : Critical N) :
    ∀ p ∈ Ω N, p ≠ 0 → ¬SplitsAt N (2*p) ∧ ¬SplitsAt N (3*p) ∧
      2*p ∉ Ω N ∧ 3*p ∉ Ω N := by
  sorry

/-- (4.2) and the zero convention, restricted to the defined interaction domain. -/
theorem response_unique (N : ℕ) (hN : Critical N) :
    ∀ σ ∈ sums N, Responds N σ (Γ N σ) ∧
      (∀ g, Responds N σ g → g = Γ N σ) ∧
      (σ ≠ 0 → σ ∉ Ω N → UniqueBoundary N σ (phase N σ) (Γ N σ)) := by
  sorry

/-- The doubled boundary problem of §1.1 agrees with §4.1 and tests precisely Γ ≠ 0. -/
theorem test_equivalence (N : ℕ) (hN : Critical N) :
    (∀ a ∈ positive N,
      UniqueBoundary N (2 * freq N a)
        (Complex.exp ((4 * π * ((a.1 : ℝ) - a.2) / 3 : ℝ) * Complex.I))
        (Γ N (2 * freq N a))) ∧
    (DoubleTest N ↔ ∀ p ∈ Ω N, 0 < p → Γ N (2*p) ≠ 0) := by
  sorry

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
  sorry

end Kdv
