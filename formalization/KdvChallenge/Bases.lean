module

public import Mathlib

/-!
# Prime multiples and the simultaneous response construction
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

/-- A diagonal representation and thus the presence of the stationary mode. -/
def Stationary (N : ℕ) : Prop := ∃ a ∈ pairs N, a.1 = a.2

/-- One representative of each oscillatory plane, k > l. -/
def positive (N : ℕ) := (pairs N).filter fun a => a.2 < a.1

/-- Signed integer numerator. In particular the subtraction is in ℤ. -/
def numerator (a : Pair) : ℤ :=
  let k : ℤ := a.1
  let l : ℤ := a.2
  (2 * k + l) * (k - l) * (k + 2 * l)

/-- Signed temporal frequency p of (2.6). -/
def freq (N : ℕ) (a : Pair) : ℝ := (numerator a : ℝ) / ρ N ^ 3

/-- Full signed frequency set, including zero exactly at stationary lengths. -/
def Ω (N : ℕ) := (pairs N).image (freq N)

/-- The even class N² of §1.1, equivalently critical N ≡ 1 mod 3. -/
def ClassTwo (N : ℕ) : Prop := Critical N ∧ N % 3 = 1

/-- Class three requires a nondiagonal pair. -/
def ClassThree (N : ℕ) : Prop := N % 3 = 0 ∧ (positive N).Nonempty

/-- Coexistence of the stationary mode and at least one plane. -/
def Mixed (N : ℕ) : Prop := ClassThree N ∧ Stationary N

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

/-- Mixed coefficient b_p from (4.6). -/
def b (N : ℕ) (a : Pair) : ℝ := (4 - 27 * freq N a ^ 2) / 36

/-- The Laurent coefficient F_k of (B.5) after the common change of variable in §B.2. -/
def laurent (k : ℕ) : RatFunc ℂ :=
  2 * (RatFunc.X ^ k - (RatFunc.X ^ k)⁻¹) / RatFunc.C Complex.I

/-- Discriminant factor F_k² − 4. -/
def discFactor (k : ℕ) := laurent k ^ 2 - 4

/-- The norm index of a base, scaled by an inert prime q. -/
def multiple (B q : ℕ) := q ^ 2 * B

/-- One base of type (e,n) and one inert-prime subsequence working simultaneously
for all its positive frequencies, as constructed in §§B.1–B.4. -/
def PrimeFamily (e n : ℕ) (kind : ℕ → Prop) (dimension : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p % 3 = 1 ∧
    let B := e * p^n
    Critical B ∧ kind B ∧ (pairs B).card = dimension ∧
    ∃ q : ℕ → ℕ, StrictMono q ∧
      (∀ j, (q j).Prime ∧ q j % 3 = 2 ∧
        let N := multiple B (q j)
        len N = q j * len B ∧
        pairs N = (pairs B).image (fun a => (q j * a.1, q j * a.2)) ∧
        Ω N = Ω B ∧ kind N ∧ (pairs N).card = dimension ∧ DoubleTest N) ∧
      ∀ a ∈ positive B, ∃ g > 0,
        Tendsto (fun j => ‖Γ (multiple B (q j)) (2 * freq B a)‖ ^ 2) atTop (𝓝 g)

/-- Lemma B.1 for both signs. The square classes are compared only for distinct k. -/
theorem laurent_cubics (j : ℕ) (hj : 0 < j) :
    let k := 3*j
    (∀ f ∈ ({laurent k, -laurent k} : Set (RatFunc ℂ)),
      Irreducible (Polynomial.X ^ 3 - 3 * Polynomial.X + Polynomial.C f)) ∧
    discFactor k ≠ 0 ∧ ¬IsSquare (discFactor k) ∧
    ∀ l : ℕ, 0 < l → l ≠ j → ¬IsSquare (discFactor k / discFactor (3*l)) := by
  sorry

/-- (B.2) and §B.4. Each base has its own simultaneous prime subsequence. -/
theorem prime_multiples (m : ℕ) (hm : 1 ≤ m) :
    PrimeFamily 1 (2*m-1) ClassTwo (2*m) ∧
    PrimeFamily 3 (2*m-1) (fun N => ClassThree N ∧ ¬Stationary N) (2*m) ∧
    PrimeFamily 3 (2*m) Mixed (2*m+1) := by
  sorry

end Kdv
