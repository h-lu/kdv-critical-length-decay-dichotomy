module

public import Mathlib

/-!
# Spectral endpoint evolution and stationary energy selection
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

/-- Increasing spatial wavenumbers in (2.6), indexed cyclically from zero. -/
def wave (N : ℕ) (a : Pair) (j : Fin 3) : ℝ :=
  let k : ℝ := a.1
  let l : ℝ := a.2
  ![-2*k-l, k-l, k+2*l] j / ρ N

/-- Coefficient aⱼ in (2.7). Fin 3 addition is cyclic. -/
def weight (N : ℕ) (a : Pair) (j : Fin 3) : ℝ :=
  wave N a (j+2) - wave N a (j+1)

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

/-- Orthogonal projection to M, with codomain M. -/
def P (N : ℕ) : State N →L[ℝ] Z N := (M N).orthogonalProjectionOnto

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

/-- Left trace in L² of time. Integrating the evolution first puts the state in D(A). -/
def TraceOn (T : ℝ) (u₀ : H L 𝕜) (u f : ℝ → H L 𝕜) (g : ℝ → 𝕜) : Prop :=
  MemLp g 2 (interval T) ∧ ∀ t ∈ Icc (0 : ℝ) T,
    Graph (∫ s, u s ∂interval t) (u t - u₀ - ∫ s, f s ∂interval t) (∫ s, g s ∂interval t)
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

/-- Trace of a real energy solution on every finite time interval, determined a.e. -/
def LeftTrace {L : ℝ} (u : ℝ → H L ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ T > 0, ∃ v f, NonlinearOn T u v f ∧ TraceOn T (u 0) u f g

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

/-- Stationary coefficient in (2.9), set to zero when there is no diagonal. -/
def c (z : Z N) : ℝ :=
  if Stationary N then 2 * inner ℝ (z : State N) (φ N) / (3 * len N) else 0

/-- Stationary modal energy. -/
def X (z : Z N) : ℝ := 3 * len N / 2 * c z ^ 2
end

/-- Ordinary derivative on the real line, used for scalar observations and optimization. -/
abbrev ScalarDerivAt (f : ℝ → ℝ) (d t : ℝ) : Prop := HasDerivAt f d t

section
variable {N : ℕ}

/-- Integrated Dirichlet equation (8.1), with initial derivative a.
It requires only the L² potential and avoids point evaluations of that potential. -/
def Sturm (u : State N) (a : ℝ) (f v : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 (len N)) ∧ ContinuousOn v (Icc 0 (len N)) ∧
  ∀ x ∈ Icc (0 : ℝ) (len N),
    f x = (∫ s in Ioo 0 x, v s) ∧
    v x = a - ∫ s in Ioo 0 x, (1/((4 : ℕ) : ℝ) + u s / ((6 : ℕ) : ℝ)) * f s

/-- The level 1/4 is a Dirichlet eigenvalue of -∂ₓ² − u/6. -/
def QuarterLevel (u : State N) : Prop :=
  ∃ a f v, Sturm u a f v ∧ f (len N) = 0 ∧ ∃ x ∈ Ioo (0 : ℝ) (len N), f x ≠ 0

/-- The normalized scalar endpoint at L = 2πn, defined on all of H. -/
def Endpoint (n : ℕ) (ℓ : State N → ℝ) : Prop :=
  ∀ u, ∃ f v, Sturm u 1 f v ∧ ℓ u = 2 * (-1 : ℝ)^n / len N * f (len N) ∧
    ∀ f' v', Sturm u 1 f' v' → EqOn f' f (Icc 0 (len N)) ∧ EqOn v' v (Icc 0 (len N))

/-- Limit value selected by the initial endpoint, not the initial orthogonal projection. -/
def selected (ℓ : State N → ℝ) (u₀ : State N) : ℝ :=
  if ℓ u₀ = 0 then 0 else ((9 : ℕ) : ℝ)
end

section
variable {N : ℕ}

/-- Equation (8.3) on both branches, and the logarithmic derivative only off the zero level. -/
def EndpointLaw (ℓ : State N → ℝ) (u : ℝ → State N) : Prop :=
  ∃ g, LeftTrace u g ∧
    (∀ t ≥ 0, ℓ (u t) = ℓ (u 0) * Real.exp ((∫ s, g s ∂interval t) / ((6 : ℕ) : ℝ))) ∧
    (∀ T > 0, AbsolutelyContinuousOnInterval (ℓ ∘ u) 0 T ∧
      ∀ᵐ t ∂interval T, ScalarDerivAt (ℓ ∘ u) (g t * ℓ (u t) / ((6 : ℕ) : ℝ)) t) ∧
    (ℓ (u 0) = 0 → ∀ t ≥ 0, ℓ (u t) = 0) ∧
    (ℓ (u 0) ≠ 0 → (∀ t ≥ 0, ℓ (u t) ≠ 0) ∧
      ∀ T > 0, ∀ᵐ t ∂interval T,
        ScalarDerivAt (fun s => Real.log |ℓ (u s)|) (g t / ((6 : ℕ) : ℝ)) t)

/-- Scaled stationary energy with its trajectory-dependent error in (8.6). -/
def SelectedEnergy (ℓ : State N → ℝ) (u : ℝ → State N) : Prop :=
  (Fast u → ℓ (u 0) = 0) ∧
  (∃ C > 0, ∀ᶠ t in atTop,
    |t * X (P N (u t)) - selected ℓ (u 0)| ≤ C / Real.sqrt t) ∧
  Tendsto (fun t => t * X (P N (u t))) atTop (𝓝 (selected ℓ (u 0)))
end

/-- (8.1)–(8.3) and Lemma 8.1. The cubic part is in stationary_cubic. -/
theorem endpoint_law (N n : ℕ) (hn : 1 ≤ n) (hN : N = 3*n^2) (test : DoubleTest N) :
    len N = 2 * π * n ∧
    ∃ ℓ : State N → ℝ, Endpoint n ℓ ∧ ℓ 0 = 0 ∧ AnalyticAt ℝ ℓ 0 ∧
      (∀ u, ℓ u = 0 ↔ QuarterLevel u) ∧
      (∃ l : State N →L[ℝ] ℝ, HasFDerivAt ℓ l 0 ∧
        ∀ u, l u = c (P N u) ∧ l u = 2 / (3 * len N) *
          ∫ x in Ioo 0 (len N), u x * (1 - Real.cos x)) ∧
      ∃ U : Flow (len N), Evolution U ∧
        ∃ ε > 0, ∀ u₀, ‖u₀‖ ≤ ε → EndpointLaw ℓ (U u₀) := by
  sorry

/-- Proposition 8.2. The same endpoint controls all small data, with constants per orbit. -/
theorem stationary_selection (N n : ℕ) (hn : 1 ≤ n) (hN : N = 3*n^2) (test : DoubleTest N) :
    ∃ ℓ : State N → ℝ, Endpoint n ℓ ∧
      ∃ U : Flow (len N), Evolution U ∧
        ∃ ε > 0, ∀ u₀, ‖u₀‖ ≤ ε → SelectedEnergy ℓ (U u₀) := by
  sorry

end Kdv
