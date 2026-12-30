module

public import Mathlib

/-!
# Unconditional applications of the fixed-length criterion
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

/-- Increasing spatial wavenumbers in (2.6), indexed cyclically from zero. -/
def wave (N : ℕ) (a : Pair) (j : Fin 3) : ℝ :=
  let k : ℝ := a.1
  let l : ℝ := a.2
  ![-2*k-l, k-l, k+2*l] j / ρ N

/-- Coefficient aⱼ in (2.7). Fin 3 addition is cyclic. -/
def weight (N : ℕ) (a : Pair) (j : Fin 3) : ℝ :=
  wave N a (j+2) - wave N a (j+1)

/-- The even class N² of §1.1, equivalently critical N ≡ 1 mod 3. -/
def ClassTwo (N : ℕ) : Prop := Critical N ∧ N % 3 = 1

/-- Class three requires a nondiagonal pair. -/
def ClassThree (N : ℕ) : Prop := N % 3 = 0 ∧ (positive N).Nonempty

/-- Coexistence of the stationary mode and at least one plane. -/
def Mixed (N : ℕ) : Prop := ClassThree N ∧ Stationary N

/-- Lebesgue measure restricted to the open interval (0,L), for space or time. -/
def interval (L : ℝ) : Measure ℝ := volume.restrict (Ioo 0 L)

/-- The Hilbert space of equivalence classes on (0,L). -/
abbrev H (L : ℝ) (𝕜 : Type := ℝ) [RCLike 𝕜] := Lp 𝕜 2 (interval L)

/-- Coordinates for X_T and the observed trace. The first two entries are restricted
to the closed graph of the zero-Dirichlet derivative by the condition below. -/
abbrev Window (L T : ℝ) :=
  C(Icc (0 : ℝ) T, H L ℝ) × Lp (H L ℝ) 2 (interval T) × Lp ℝ 2 (interval T)

section
variable {L : ℝ} {𝕜 : Type} [RCLike 𝕜]

/-- The absolutely continuous representative of u starts at a and has weak derivative v. -/
def Primitive (u : H L 𝕜) (a : 𝕜) (v : H L 𝕜) : Prop :=
  ∀ᵐ x ∂interval L, u x = a + ∫ y in Ioo 0 x, v y

/-- Graph of the weak derivative on H¹₀. The integral fixes the second Dirichlet value. -/
def ZeroEnds (u v : H L 𝕜) : Prop :=
  Primitive u 0 v ∧ (∫ x in Ioo 0 L, v x) = 0

/-- Full H³ generator graph. v = u', w = u'', w' = -g-v, v(0) = τ, v(L) = 0. -/
def Graph (u g : H L 𝕜) (τ : 𝕜) : Prop :=
  ∃ (v w : H L 𝕜) (a : 𝕜), ZeroEnds u v ∧ Primitive v τ w ∧
    τ + (∫ x in Ioo 0 L, w x) = 0 ∧ Primitive w a (-g - v)

/-- A family of bounded linear operators, used only at nonnegative times. -/
abbrev LinearFamily (L : ℝ) (𝕜 : Type) [RCLike 𝕜] := ℝ → H L 𝕜 →L[𝕜] H L 𝕜

/-- Strongly continuous contraction semigroup with exactly the forward KdV generator. -/
def Generates (S : LinearFamily L 𝕜) : Prop :=
  (∀ u, S 0 u = u) ∧
  (∀ t ≥ 0, ∀ s ≥ 0, ∀ u, S (t + s) u = S t (S s u)) ∧
  (∀ t ≥ 0, ∀ u, ‖S t u‖ ≤ ‖u‖) ∧
  (∀ u, ContinuousOn (fun t => S t u) (Ici 0)) ∧
  ∀ u g : H L 𝕜, HasDerivWithinAt (fun t => S t u) g (Ici 0) 0 ↔ ∃ τ, Graph u g τ
end

/-- The real Hilbert space at critical index N. -/
abbrev State (N : ℕ) := H (len N) ℝ

/-- Canonical L² class of a continuous function on the bounded interval. -/
def sampled (N : ℕ) (f : ℝ → ℝ) (hf : Continuous f) : State N :=
  have hm : MemLp f 2 (interval (len N)) := by
    apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
    exact ((hf.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  hm.toLp f

/-- Complex spatial mode (2.7) for an oriented nondiagonal pair. -/
def ψ (N : ℕ) (a : Pair) (x : ℝ) : ℂ :=
  ∑ j : Fin 3, (weight N a j : ℂ) * Complex.exp (Complex.I * wave N a j * x)

/-- Real part of ψ as a vector of H. -/
def cosMode (N : ℕ) (a : Pair) : State N :=
  sampled N (fun x => (ψ N a x).re) (by unfold ψ; fun_prop)

/-- Imaginary part of ψ as a vector of H. -/
def sinMode (N : ℕ) (a : Pair) : State N :=
  sampled N (fun x => (ψ N a x).im) (by unfold ψ; fun_prop)

/-- The stationary vector φ = 1 − cos x, used only in the diagonal case. -/
def φ (N : ℕ) : State N := sampled N (fun x => 1 - Real.cos x) (by fun_prop)

/-- Real spanning list for the undamped subspace, with the zero mode included only if present. -/
def generators (N : ℕ) : Finset (State N) :=
  (positive N).image (cosMode N) ∪ (positive N).image (sinMode N) ∪
  (if Stationary N then {φ N} else ∅)

/-- Undamped real subspace in §2.2, as a subspace of the actual L² space. -/
def M (N : ℕ) : Submodule ℝ (State N) := Submodule.span ℝ (generators N : Set (State N))

/-- A finite spanning set suffices to form the orthogonal projections. -/
instance finiteM (N : ℕ) : FiniteDimensional ℝ (M N) :=
  FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet (generators N))

/-- Undamped states with their inherited L² norm. -/
abbrev Z (N : ℕ) := ↥(M N)

/-- Orthogonal complement with its inherited L² norm. -/
abbrev Stable (N : ℕ) := ↥(M N)ᗮ

/-- Orthogonal projection to M, with codomain M. -/
def P (N : ℕ) : State N →L[ℝ] Z N := (M N).orthogonalProjectionOnto

/-- Orthogonal projection to the stable complement, with that complement as codomain. -/
def Q (N : ℕ) : State N →L[ℝ] Stable N := (M N)ᗮ.orthogonalProjectionOnto

/-- Actual real dimension of the mode space. It is a target that it counts ordered pairs. -/
def dim (N : ℕ) := Module.finrank ℝ (Z N)

/-- Scalar multiplication in the undamped subspace with its inherited real structure. -/
def dilate {N : ℕ} (a : ℝ) (z : Z N) : Z N := a • z

section
variable {L : ℝ} {𝕜 : Type} [RCLike 𝕜]

/-- The forced linear mild equation on the closed time interval, including t = 0. -/
def Duhamel (S : LinearFamily L 𝕜) (T : ℝ) (u₀ : H L 𝕜) (u f : ℝ → H L 𝕜) : Prop :=
  Integrable f (interval T) ∧
  ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun s => S (t-s) (f s)) (interval t) ∧
    u t = S t u₀ + ∫ s, S (t-s) (f s) ∂interval t

/-- Membership in X_T. The second path gives the spatial weak derivatives a.e. in time. -/
def InX (T : ℝ) (u v : ℝ → H L 𝕜) : Prop :=
  ContinuousOn u (Icc 0 T) ∧ MemLp u 2 (interval T) ∧ MemLp v 2 (interval T) ∧
  ∀ᵐ t ∂interval T, ZeroEnds (u t) (v t)
end

/-- The real nonlinear forcing f = -u uₓ in L¹ of time with values in H. -/
def NonlinearOn {L : ℝ} (T : ℝ) (u v f : ℝ → H L ℝ) : Prop :=
  InX T u v ∧ Integrable f (interval T) ∧
  ∀ᵐ t ∂interval T, ∀ᵐ x ∂interval L, f t x = -(u t x * v t x)

/-- Real global energy solution of (1.1). No energy identity or decay is assumed. -/
def Solves {L : ℝ} (u₀ : H L ℝ) (u : ℝ → H L ℝ) : Prop :=
  u 0 = u₀ ∧ ∃ S : LinearFamily L ℝ, Generates S ∧
    ∀ T > 0, ∃ v f : ℝ → H L ℝ, NonlinearOn T u v f ∧ Duhamel S T u₀ u f

/-- Data-to-orbit map. No values at negative times are used. -/
abbrev Flow (L : ℝ) := H L ℝ → ℝ → H L ℝ

/-- Existence for all real data and uniqueness on the entire nonnegative time axis. -/
def Evolution {L : ℝ} (U : Flow L) : Prop :=
  ∀ u₀, Solves u₀ (U u₀) ∧ ∀ v, Solves u₀ v → EqOn v (U u₀) (Ici 0)

/-- Exponential norm decay for a single orbit. Both constants may depend on the datum. -/
def Fast {L : ℝ} (u : ℝ → H L ℝ) : Prop :=
  ∃ C > 0, ∃ ω > 0, ∀ t ≥ 0, ‖u t‖ ≤ C * Real.exp (-ω * t)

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

section
variable {N : ℕ}

/-- Graph equation for the fast initial data. -/
def OnGraph (γ : Stable N → Z N) (u : State N) : Prop := P N u = γ (Q N u)

/-- Transverse displacement r₀ of Theorem 1.1. -/
def gap (γ : Stable N → Z N) (u : State N) : ℝ := ‖P N u - γ (Q N u)‖

/-- Exact norm scale, including t = 0 and r = 0. -/
def scale (t r : ℝ) := r / Real.sqrt (1 + t * r ^ 2)

/-- Two-sided slow rates for a fixed orbit. No convergence of the scaled norm is implicit. -/
def SlowRates (u : ℝ → State N) : Prop :=
  ∃ a > 0, ∃ A > 0, ∀ᶠ t in atTop,
    (a ≤ Real.sqrt t * ‖u t‖ ∧ Real.sqrt t * ‖u t‖ ≤ A) ∧
    (a^2 ≤ t * ‖u t‖ ^ 2 ∧ t * ‖u t‖ ^ 2 ≤ A^2)

/-- The same analytic germ and constants work on the entire closed small ball.
The graph map is extended arbitrarily outside its open domain of analyticity. -/
def GraphBounds (U : Flow (len N)) (γ : Stable N → Z N) (ε c₀ C ω : ℝ) : Prop :=
  0 < ε ∧ 0 < c₀ ∧ 0 < C ∧ 0 < ω ∧
  (∃ r > ε, AnalyticOnNhd ℝ γ (Metric.ball 0 r)) ∧
  γ 0 = 0 ∧ HasFDerivAt γ (0 : Stable N →L[ℝ] Z N) 0 ∧
  ∀ u₀ : State N, ‖u₀‖ ≤ ε →
    (∀ t ≥ 0,
      ‖U u₀ t‖ ≤ C * scale t ‖u₀‖ ∧
      c₀ * scale t (gap γ u₀) ≤ ‖U u₀ t‖ ∧
      ‖U u₀ t‖ ≤ C * (scale t (gap γ u₀) + Real.exp (-ω * t) * ‖u₀‖)) ∧
    (OnGraph γ u₀ → ∀ t ≥ 0, ‖U u₀ t‖ ≤ ε ∧ OnGraph γ (U u₀ t)) ∧
    (OnGraph γ u₀ ↔ Fast (U u₀)) ∧
    (¬OnGraph γ u₀ → SlowRates (U u₀)) ∧
    (u₀ ∈ M N → u₀ ≠ 0 → ¬OnGraph γ u₀)
end

/-- Full nonlinear dichotomy, including global well-posedness and the graph codimension. -/
def Dichotomy (N : ℕ) : Prop :=
  dim N = (pairs N).card ∧
  ∃ U : Flow (len N), Evolution U ∧ ∃ (γ : Stable N → Z N) (ε c₀ C ω : ℝ),
    GraphBounds U γ ε c₀ C ω

/-- The twelve critical indices in Corollary 1.2(2). -/
def twelve : Finset ℕ :=
  {7, 21, 91, 93, 147, 273, 7203, 11419, 27979, 40719, 447811, 714717675}

/-- A single sequence, with one common signed frequency set in that sequence.
The constants, solution operators and graphs may depend on its member. -/
def Family (kind : ℕ → Prop) (dimension : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, StrictMono (len ∘ f) ∧
    ∀ j, Critical (f j) ∧ kind (f j) ∧ dim (f j) = dimension ∧
      Ω (f j) = Ω (f 0) ∧ DoubleTest (f j) ∧ Dichotomy (f j)

/-- Corollary 1.2(1). No positive frequency at a purely diagonal length. -/
theorem stationary_only (N : ℕ) (hN : Critical N) (h : ∀ a ∈ pairs N, a.1 = a.2) :
    positive N = ∅ ∧ dim N = 1 ∧ DoubleTest N ∧ Dichotomy N := by
  sorry

/-- Corollary 1.2(2). All twelve lengths, not a selection of modes. -/
theorem twelve_lengths :
    twelve.card = 12 ∧ (∑ N ∈ twelve, (positive N).card) = 33 ∧
    ∀ N ∈ twelve, Critical N ∧ DoubleTest N ∧ Dichotomy N := by
  sorry

/-- Corollary 1.2(3). The three sequences are chosen separately for each m. -/
theorem infinite_families (m : ℕ) (hm : 1 ≤ m) :
    Family ClassTwo (2*m) ∧
    Family (fun N => ClassThree N ∧ ¬Stationary N) (2*m) ∧
    Family Mixed (2*m+1) := by
  sorry

/-- Final sentence of Appendix B. Inert primes supply infinitely many one-dimensional cases. -/
theorem stationary_sequence :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∀ j, (q j).Prime ∧ q j % 3 = 2 ∧
      pairs (3 * (q j)^2) = {(q j, q j)} ∧ Dichotomy (3 * (q j)^2) := by
  sorry

end Kdv
