module

public import Mathlib

/-!
# External premise and the phase separation step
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

/-- d_p of (3.11) for nonstationary pairs. Reversing a changes its sign. -/
def d (N : ℕ) (a : Pair) : ℝ := ∑ j : Fin 3, weight N a j / wave N a j

/-- Coefficient of the isolated double. -/
def β (N : ℕ) (a : Pair) : ℂ := Γ N (2 * freq N a) * (d N a : ℂ) ^ 2 / ((6 : ℕ) : ℂ)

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

/-- External complex Schanuel premise in §4.1, in the independent-tuple form.
The entry at openai/math 0a7d702b quantifies over all n including zero. -/
def ComplexSchanuel : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      (Set.range z ∪ Set.range (Complex.exp ∘ z)))

/-- Algebraic numbers inside ℂ. -/
abbrev Alg := ↥(algebraicClosure ℚ ℂ)

/-- The phase e^(2πib). -/
def ePhase (b : ℂ) : ℂ := Complex.exp (2 * π * Complex.I * b)

/-- A rational constant and integral coefficients in an algebraic basis modulo ℚ. -/
def PhaseExpansion {n k : ℕ} (b : Fin n → ℂ) (t : Fin k → ℂ)
    (q : Fin n → ℚ) (m : Fin n → Fin k → ℤ) : Prop :=
  (∀ i, IsAlgebraic ℚ (t i)) ∧ LinearIndependent ℚ (Fin.cons (1 : ℂ) t) ∧
  ∀ j, b j = (q j : ℂ) + ∑ i, (m j i : ℂ) * t i

/-- Algebraic choice of coordinates at the start of Lemma 4.1. -/
theorem phase_basis (n : ℕ) (b : Fin n → ℂ) (hb : ∀ j, IsAlgebraic ℚ (b j)) :
    ∃ k t q m, PhaseExpansion (k := k) b t q m := by
  sorry

/-- Lemma 4.1 in the indicated coordinates, with Laurent exponents in ℤ. -/
theorem laurent_phases (schanuel : ComplexSchanuel) {n k : ℕ}
    (b : Fin n → ℂ) (t : Fin k → ℂ) (q : Fin n → ℚ) (m : Fin n → Fin k → ℤ)
    (h : PhaseExpansion b t q m) :
    AlgebraicIndependent Alg (Fin.cons (π : ℂ) (ePhase ∘ t)) ∧
    ∀ j, (∃ l : ℕ, 0 < l ∧ ePhase (q j) ^ l = 1) ∧
      ePhase (b j) = ePhase (q j) * ∏ i, ePhase (t i) ^ (m j i) := by
  sorry

/-- Lemma 4.1, independence for distinct rational cosets. -/
theorem separated_phases (schanuel : ComplexSchanuel)
    (n : ℕ) (b : Fin n → ℂ) (hb : ∀ j, IsAlgebraic ℚ (b j))
    (h : ∀ i j, i ≠ j → ∀ q : ℚ, b i - b j ≠ (q : ℂ)) :
    LinearIndependent Alg (ePhase ∘ b) := by
  sorry

/-- Proposition 4.2, converse only on nonzero sums of two nonzero signed frequencies. -/
theorem response_converse (schanuel : ComplexSchanuel) (N : ℕ) (hN : Critical N) :
    ∀ σ ∈ sums N, σ ≠ 0 → (Γ N σ = 0 ↔ SplitsAt N σ) := by
  sorry

/-- Proposition 4.2, conditional nonvanishing for all signed doubles, and the
alternative phase convention for nonzero modes at the end of §4.1. -/
theorem all_doubles (schanuel : ComplexSchanuel) (N : ℕ) (hN : Critical N) :
    DoubleTest N ∧ ∀ a ∈ signed N,
      let σ := 2 * freq N a
      Γ N σ ≠ 0 ∧ β N a ≠ 0 ∧
      ∀ r, RootList N σ r → (phase N σ)⁻¹ * detB r (rootPhase N σ r 3) ≠ 0 := by
  sorry

end Kdv
