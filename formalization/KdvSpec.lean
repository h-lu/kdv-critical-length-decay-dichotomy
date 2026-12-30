module

public import Mathlib

/-!
# Common definitions for the KdV statements

The Solution modules import this file. Each Challenge contains its own support in the
same declaration order and imports only Mathlib. There is no claim or proof of a
paper result in this file. See STATEMENT-MAP.tsv and SEMANTICS.md.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv

/-! ## Critical indices and oriented modes -/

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

/-- Basic common period, not required to be least. -/
def period (N : ℕ) : ℝ := 2 * π * ρ N ^ 3

/-- A diagonal representation and thus the presence of the stationary mode. -/
def Stationary (N : ℕ) : Prop := ∃ a ∈ pairs N, a.1 = a.2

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

/-! ## The three classes of lengths -/

/-- The even class N² of §1.1, equivalently critical N ≡ 1 mod 3. -/
def ClassTwo (N : ℕ) : Prop := Critical N ∧ N % 3 = 1

/-- Class three requires a nondiagonal pair. -/
def ClassThree (N : ℕ) : Prop := N % 3 = 0 ∧ (positive N).Nonempty

/-- Coexistence of the stationary mode and at least one plane. -/
def Mixed (N : ℕ) : Prop := ClassThree N ∧ Stationary N

/-! ## Interval representatives and the generator -/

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

/-- Symmetric forcing -∂ₓ(uv)/2 with zero Dirichlet data, as an L² class. -/
def Bilinear (u v f : H L 𝕜) : Prop :=
  ∃ du dv : H L 𝕜, ZeroEnds u du ∧ ZeroEnds v dv ∧
    ∀ᵐ x ∂interval L, f x = -(u x * dv x + v x * du x) / 2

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

/-! ## Real Hilbert subspaces and projections -/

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

/-! ## Linear forcing and global real energy solutions -/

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

/-! ## The doubled boundary problem -/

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

/-! ## Linear and nonlinear energy estimates -/

section
variable {L : ℝ} {𝕜 : Type} [RCLike 𝕜]

/-- The sum norm on X_T. The spatial H¹ norm includes both the value and its derivative. -/
def xNorm (T : ℝ) (u v : ℝ → H L 𝕜) : ℝ :=
  sSup ((fun t => ‖u t‖) '' Icc 0 T) +
    Real.sqrt (∫ t, (‖u t‖ ^ 2 + ‖v t‖ ^ 2) ∂interval T)

/-- The linear trace estimate (2.1) and the energy balance (2.2). -/
def ForcedEstimate (T C : ℝ) (u₀ : H L 𝕜) (u v f : ℝ → H L 𝕜) (g : ℝ → 𝕜) : Prop :=
  xNorm T u v + Real.sqrt (∫ s, ‖g s‖ ^ 2 ∂interval T) ≤
    C * (‖u₀‖ + ∫ s, ‖f s‖ ∂interval T) ∧
  ∀ t ∈ Icc (0 : ℝ) T, ‖u t‖ ^ 2 + (∫ s, ‖g s‖ ^ 2 ∂interval t) =
    ‖u₀‖ ^ 2 + 2 * (∫ s, RCLike.re (inner 𝕜 (u s) (f s)) ∂interval t)
end

/-- Lemma 2.1. One constant works for every positive T up to the chosen bound.
The forcing is arbitrary. The state, derivative and trace are outputs. -/
def Forced (L : ℝ) (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∃ S : LinearFamily L 𝕜, Generates S ∧
    (∀ S' : LinearFamily L 𝕜, Generates S' → EqOn S' S (Ici 0)) ∧
    ∀ B > 0, ∃ C > 0, ∀ T ∈ Ioc (0 : ℝ) B, ∀ u₀ : H L 𝕜,
    ∀ f : ℝ → H L 𝕜, Integrable f (interval T) →
      ∃ u v g, Duhamel S T u₀ u f ∧ InX T u v ∧ TraceOn T u₀ u f g ∧
        ForcedEstimate T C u₀ u v f g ∧
        ∀ g', TraceOn T u₀ u f g' → g' =ᵐ[interval T] g

/-- A fixed-time-window map representing the actual state, spatial derivative and left trace. -/
def Records {L T : ℝ} (U : Flow L) (A : H L ℝ → Window L T) : Prop :=
  ∀ u₀,
    (∀ t : Icc (0 : ℝ) T, (A u₀).1 t = U u₀ t) ∧
    ∃ f, NonlinearOn T (U u₀) (A u₀).2.1 f ∧
      TraceOn T u₀ (U u₀) f (A u₀).2.2

/-- Local dependence in the full intersection norm, with the trace measured in L². -/
def Dependence {L : ℝ} (U : Flow L) : Prop :=
  ∀ T > 0, ∃ A : H L ℝ → Window L T, Records U A ∧
    (∀ r > 0, ∃ k, LipschitzOnWith k A (Metric.closedBall 0 r)) ∧
    ∃ r > 0, AnalyticOnNhd ℝ A (Metric.ball 0 r)

/-- Exact nonlinear balance with the uniquely determined trace on each finite interval. -/
def Balance {L : ℝ} (U : Flow L) : Prop :=
  ∀ u₀, ∃ g, LeftTrace (U u₀) g ∧
    (∀ g', LeftTrace (U u₀) g' → ∀ T > 0, g' =ᵐ[interval T] g) ∧
    ∀ t ≥ 0, ‖U u₀ t‖ ^ 2 + (∫ s, |g s| ^ 2 ∂interval t) = ‖u₀‖ ^ 2

/-! ## The analytic graph and the three quantitative estimates -/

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

/-! ## Real coordinates and the fundamental period -/

section
variable {N : ℕ}

/-- Stationary coefficient in (2.9), set to zero when there is no diagonal. -/
def c (z : Z N) : ℝ :=
  if Stationary N then 2 * inner ℝ (z : State N) (φ N) / (3 * len N) else 0

/-- Complex amplitude of an oriented pair in (2.9), with first slot linear in the paper.
The two real inner products avoid a change of complex inner product convention. -/
def amplitude (z : Z N) (a : Pair) : ℂ :=
  ((inner ℝ (z : State N) (cosMode N a) : ℂ) -
    Complex.I * inner ℝ (z : State N) (sinMode N a)) / (6 * (len N : ℂ))

/-- Stationary modal energy. -/
def X (z : Z N) : ℝ := 3 * len N / 2 * c z ^ 2

/-- Energy in the real plane belonging to the positive pair a. -/
def Y (z : Z N) (a : Pair) : ℝ := 12 * len N * ‖amplitude z a‖ ^ 2

/-- Support on the a-plane, with the stationary direction allowed if present. -/
def OnPlane (a : Pair) (z : Z N) : Prop :=
  ∀ i ∈ positive N, i ≠ a → amplitude z i = 0

/-- Both conjugate modes with amplitudes q and its conjugate. -/
def planeVector (N : ℕ) (a : Pair) (q : ℂ) : State N :=
  (2 * q.re) • cosMode N a - (2 * q.im) • sinMode N a

/-- Real reconstruction after rotation by time s according to (2.9). -/
def synthesize (s : ℝ) (z : Z N) : State N :=
  c z • φ N + ∑ a ∈ positive N,
    planeVector N a (Complex.exp (-Complex.I * freq N a * s) * amplitude z a)

/-- The common rotation on M. P merely bundles the reconstructed vector in its subspace. -/
def R (s : ℝ) (z : Z N) : Z N := P N (synthesize s z)

/-- Generator of the rotation. -/
def AM (z : Z N) : Z N := deriv (fun t => R t z) 0
end

/-- A positive multiple of T_* with the contraction required in (2.8). -/
def GoodPeriod (N : ℕ) (T : ℝ) : Prop :=
  (∃ n : ℕ, 0 < n ∧ T = n * period N) ∧
  ∃ S : LinearFamily (len N) ℝ, Generates S ∧
    ∃ r ∈ Ico (0 : ℝ) (1 / ((4 : ℕ) : ℝ)), ∀ w : Stable N, ‖S T (w : State N)‖ ≤ r * ‖w‖

/-! ## Imaginary spectrum and stable complement -/

/-- Imaginary-axis eigenpair, including the boundary conditions in the graph. -/
def Eigen (N : ℕ) (p : ℝ) (u : H (len N) ℂ) : Prop :=
  ∃ τ, Graph u ((-Complex.I * p) • u) τ

/-- Complex eigenspace on the imaginary axis and simplicity, including no Jordan chains. -/
def Spectrum (N : ℕ) : Prop :=
  (∀ p, p ∈ Ω N ↔ ∃ u ≠ 0, Eigen N p u) ∧
  (∀ a ∈ pairs N, ∀ u, Eigen N (freq N a) u ↔
    ∃ α : ℂ, ∀ᵐ x ∂interval (len N),
      u x = α * (if a.1 = a.2 then (1 - Real.cos x : ℂ) else ψ N a x)) ∧
  ∀ p : ℝ, ∀ u v : H (len N) ℂ, Eigen N p v →
    (∃ τ, Graph u ((-Complex.I * p) • u + v) τ) → v = 0

/-- Periodic unitary part in real coordinates, reducing decomposition and stable estimate. -/
def LinearSplit (N : ℕ) (S : LinearFamily (len N) ℝ) : Prop :=
  (∀ t : ℝ, ∀ z : Z N, ‖R t z‖ = ‖z‖ ∧ R (t + period N) z = R t z) ∧
  (∀ t ≥ 0, ∀ z : Z N, S t (z : State N) = (R t z : State N)) ∧
  (∀ t ≥ 0, ∀ w : Stable N, S t (w : State N) ∈ (M N)ᗮ) ∧
  ∃ C > 0, ∃ ω > 0, ∀ t ≥ 0, ∀ w : Stable N,
    ‖S t (w : State N)‖ ≤ C * Real.exp (-ω * t) * ‖w‖

/-! ## Quadratic and cubic homological equations -/

/-- Coefficients of the two homological problems (3.1)–(3.4), including their left traces. -/
structure Model (N : ℕ) where
  /-- Resonant quadratic field. -/
  K₂ : Z N → Z N
  /-- Quadratic correction in the generator domain. -/
  H₂ : Z N → State N
  /-- Left derivative of the quadratic correction. -/
  τ₂ : Z N → ℝ
  /-- Resonant cubic field. -/
  K₃ : Z N → Z N
  /-- Cubic correction in the generator domain. -/
  H₃ : Z N → State N
  /-- Left derivative of the cubic correction. -/
  τ₃ : Z N → ℝ

section
variable {N : ℕ}

/-- Real form of the resonant projection in (3.1)–(3.2) over one full period. -/
def meanProjection (F : Z N → State N) (z : Z N) : Z N :=
  dilate (period N)⁻¹ (∫ s, R (-s) (P N (F (R s z))) ∂interval (period N))

/-- The harmonic inverse with kernel component removed. The second mean condition
sets every resonant component of H to zero, without discarding other M-components. -/
def Homological (F : Z N → State N) (K : Z N → Z N)
    (Hc : Z N → State N) (τ : Z N → ℝ) : Prop :=
  Continuous F ∧ Continuous K ∧ Differentiable ℝ Hc ∧ Continuous τ ∧
  ∀ z, K z = meanProjection F z ∧ meanProjection Hc z = 0 ∧
    Graph (Hc z) (fderiv ℝ Hc z (AM z) - F z + (K z : State N)) (τ z)

/-- Both homological equations with the original symmetric bilinear forcing.
In degree three the derivative correction is subtracted before projection. -/
def IsModel (m : Model N) : Prop :=
  ∃ F₂ F₃ : Z N → State N,
    (∀ z : Z N, Bilinear (z : State N) z (F₂ z) ∧
      ∃ g, Bilinear (z : State N) (m.H₂ z) g ∧
        F₃ z = (2 : ℝ) • g - fderiv ℝ m.H₂ z (m.K₂ z)) ∧
    Homological F₂ m.K₂ m.H₂ m.τ₂ ∧ Homological F₃ m.K₃ m.H₃ m.τ₃

/-- Require existence and uniqueness of the actual coefficients as part of the conclusion. -/
def WithModel (N : ℕ) (claim : Model N → Prop) : Prop :=
  ∃ m, IsModel m ∧ (∀ m', IsModel m' → m' = m) ∧ claim m

/-- Reconstructed state in (3.5) before adding the stable remainder. -/
def W (m : Model N) (z : Z N) : State N := (z : State N) + m.H₂ z + m.H₃ z

/-- Corrected coordinates, equivalently w = Qu − QW(z) and Pu = PW(z). -/
def Decomposes (m : Model N) (u : State N) (z : Z N) (w : Stable N) : Prop :=
  u = W m z + (w : State N)

/-- Leading boundary signal G in (3.7). -/
def G (m : Model N) (z : Z N) (s : ℝ) := m.τ₂ (R s z)

/-- Mean square of the actual quadratic boundary signal, not its proposed formula (4.6). -/
def D (m : Model N) (z : Z N) : ℝ :=
  (∫ s, (G m z s)^2 ∂interval (period N)) / period N

/-- Exact extremal values D₋ and D₊ over the unit sphere of M. -/
def Extrema (m : Model N) (lo hi : ℝ) : Prop :=
  let values := D m '' Metric.sphere 0 1
  0 < lo ∧ lo ≤ hi ∧ IsLeast values lo ∧ IsGreatest values hi
end

/-! ## Local coordinates -/

section
variable {N : ℕ}

/-- Existence and local uniqueness of corrected coordinates for every small state. -/
def Chart (m : Model N) (ε r : ℝ) : Prop :=
  ∀ u : State N, ‖u‖ ≤ ε →
    ∃ z w, ‖z‖ + ‖w‖ < r ∧ Decomposes m u z w ∧
      ∀ y v, ‖y‖ + ‖v‖ < r → Decomposes m u y v → y = z ∧ v = w
end

/-! ## Polynomial normalization -/

/-- Degree k homogeneous polynomial as the diagonal of a continuous k-linear map. -/
def Homogeneous {N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : Z N → E) : Prop :=
  ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin k => Z N) E, ∀ z, f z = A (fun _ => z)

section
variable {N : ℕ}

/-- Normalizations in §3.1, with the actual domain, trace and both resonant fields. -/
def PolynomialModel (m : Model N) : Prop :=
  Homogeneous 2 m.H₂ ∧ Homogeneous 2 m.K₂ ∧ Homogeneous 2 m.τ₂ ∧
  Homogeneous 3 m.H₃ ∧ Homogeneous 3 m.K₃ ∧ Homogeneous 3 m.τ₃ ∧
  Homogeneous 4 (D m) ∧
  (∀ t z, m.K₂ (R t z) = R t (m.K₂ z) ∧ m.K₃ (R t z) = R t (m.K₃ z) ∧
    D m (R t z) = D m z) ∧
  (∀ n : ℕ, 0 < n → ∀ z,
    let T := (n : ℝ) * period N
    (∫ s, (G m z s)^2 ∂interval T) / T = D m z) ∧
  HasFDerivAt (fun z => P N (W m z)) (ContinuousLinearMap.id ℝ (Z N)) 0 ∧
  ∃ ε > 0, ∃ r > 0, Chart m ε r
end

/-! ## The center equation before rotation -/

section
variable {N : ℕ}

/-- Actual finite-dimensional IVP (3.6), before removing its quadratic rotation. -/
def Approximation (m : Model N) (T : ℝ) (z : Z N) (y : ℝ → Z N) : Prop :=
  y 0 = z ∧ ∀ s ∈ Icc (0 : ℝ) T,
    HasDerivWithinAt y (AM (y s) + m.K₂ (y s) + m.K₃ (y s)) (Icc 0 T) s
end

/-! ## One-period comparison -/

section
variable {N : ℕ}

/-- First-period state error scale from Lemma 3.1. -/
def stepError (z : Z N) (w : Stable N) := ‖z‖ ^ 4 + (‖z‖ + ‖w‖) * ‖w‖

/-- State estimate (3.8) in the intersection norm. -/
def StateEstimate (m : Model N) (S : LinearFamily (len N) ℝ)
    (T C : ℝ) (z : Z N) (w : Stable N) (u : ℝ → State N) (y : ℝ → Z N) : Prop :=
  let e := fun s => u s - W m (y s) - S s (w : State N)
  ∃ v, InX T e v ∧ xNorm T e v ≤ C * stepError z w

/-- Trace estimate (3.9) in L² of time, using the linear trace of w. -/
def TraceEstimate (m : Model N) (S : LinearFamily (len N) ℝ)
    (T C : ℝ) (z : Z N) (w : Stable N) (u : ℝ → State N) : Prop :=
  ∃ g g₀, LeftTrace u g ∧ TraceOn T (w : State N) (fun s => S s (w : State N)) 0 g₀ ∧
    Real.sqrt (∫ s, (g s - g₀ s - G m z s)^2 ∂interval T) ≤
      C * (‖z‖ ^ 3 + (‖z‖ + ‖w‖) * ‖w‖)

/-- The two coordinate estimates (3.10) for the exact time-T step. -/
def StepEstimate (m : Model N) (S : LinearFamily (len N) ℝ)
    (T C : ℝ) (z : Z N) (w : Stable N) (u : ℝ → State N) (y : ℝ → Z N) : Prop :=
  ∃ z' w', Decomposes m (u T) z' w' ∧ ‖z' - y T‖ ≤ C * stepError z w ∧
    ‖(w' : State N) - S T (w : State N)‖ ≤ C * stepError z w

/-- The order-four residual in the ambient Hilbert space, (3.10a). -/
def Residual (m : Model N) : Prop :=
  ∃ r > 0, ∃ C > 0, ∀ z : Z N, ‖z‖ ≤ r →
    ∃ g τ f, Graph (W m z) g τ ∧ Bilinear (W m z) (W m z) f ∧
      ‖fderiv ℝ (W m) z (AM z + m.K₂ z + m.K₃ z) - g - f‖ ≤ C * ‖z‖ ^ 4
end

/-! ## Response at an interaction frequency -/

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

/-- Mixed coefficient b_p from (4.6). -/
def b (N : ℕ) (a : Pair) : ℝ := (4 - 27 * freq N a ^ 2) / 36

/-- Coefficient δ_p of (4.8) in the energy normalization (2.9). -/
def δ (N : ℕ) (a : Pair) : ℝ := ‖β N a‖ ^ 2 / (72 * len N ^ 2)

/-- Ordered interactions. The summation at fixed frequency precedes the squared norm. -/
def interactions (N : ℕ) := (signed N) ×ˢ (signed N)

/-- Frequency of an ordered interaction. -/
def sumFreq (N : ℕ) (ij : Pair × Pair) : ℝ := freq N ij.1 + freq N ij.2

/-- Distinct interaction frequencies, possibly including zero. -/
def sums (N : ℕ) := (interactions N).image (sumFreq N)

/-! ## Rational splitting and determinants -/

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

/-! ## Reconstruction of the boundary signal -/

section
variable {N : ℕ}

/-- Ordered interaction amplitude at one frequency, including collisions. -/
def signal (z : Z N) (σ : ℝ) : ℂ :=
  Γ N σ / 6 * ∑ ij ∈ (interactions N).filter (fun ij => sumFreq N ij = σ),
    (d N ij.1 : ℂ) * d N ij.2 * amplitude z ij.1 * amplitude z ij.2

/-- The full expression on the right of (4.6), with each positive sum counted once. -/
def quartic (z : Z N) : ℝ :=
  X z ^ 2 / ((9 : ℕ) : ℝ) + (∑ a ∈ positive N, b N a * X z * Y z a) +
    2 * ∑ σ ∈ (sums N).filter (fun σ => 0 < σ), ‖signal z σ‖ ^ 2

/-- Mixed stationary-oscillatory amplitude in (4.5), including c and z_p. -/
def mixedSignal (z : Z N) (a : Pair) : ℂ :=
  ((len N * Real.sqrt (4 - 27 * freq N a ^ 2) / 2 * c z : ℝ) : ℂ) * amplitude z a

/-- The leading real boundary signal reconstructed from all its positive harmonics. -/
def harmonics (z : Z N) (s : ℝ) : ℝ :=
  -(len N * c z ^ 2) / 2 +
    2 * (∑ a ∈ positive N,
      (mixedSignal z a * Complex.exp (-Complex.I * freq N a * s)).re) +
    2 * ∑ σ ∈ (sums N).filter (fun σ => 0 < σ),
      (signal z σ * Complex.exp (-Complex.I * σ * s)).re
end

/-! ## Direct quantitative tests -/

/-- Rows (index, number of positive tests, strict lower bound) in Table 1.
All literals denote exact reals. -/
def table : Finset (ℕ × ℕ × ℝ) :=
  {(7,1,0.97), (21,1,0.46), (91,2,0.058), (93,1,1.44), (147,1,1.90),
   (273,2,0.052), (7203,2,0.16), (11419,2,0.00016), (27979,3,0.013),
   (40719,3,0.0011), (447811,12,0.014), (714717675,3,0.10)}

/-- Squared response except at N = 11419, where Table 1 bounds δ_p. -/
def tested (N : ℕ) (a : Pair) : ℝ :=
  if N = 11419 then δ N a else ‖Γ N (2 * freq N a)‖ ^ 2

/-! ## Unconditional families -/

/-- The twelve critical indices in Corollary 1.2(2). -/
def twelve : Finset ℕ :=
  {7, 21, 91, 93, 147, 273, 7203, 11419, 27979, 40719, 447811, 714717675}

/-- A single sequence, with one common signed frequency set in that sequence.
The constants, solution operators and graphs may depend on its member. -/
def Family (kind : ℕ → Prop) (dimension : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, StrictMono (len ∘ f) ∧
    ∀ j, Critical (f j) ∧ kind (f j) ∧ dim (f j) = dimension ∧
      Ω (f j) = Ω (f 0) ∧ DoubleTest (f j) ∧ Dichotomy (f j)

/-! ## Prime multiples of a base -/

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

/-! ## Energy over two periods and the individual mean -/

section
variable {N : ℕ}

/-- Squared-norm decrement over two consecutive periods. -/
def decrement (T : ℝ) (u : ℝ → State N) := ‖u 0‖ ^ 2 - ‖u (2*T)‖ ^ 2

/-- (5.1) for the chart of (3.5), together with the full-norm bound and z = 0 case. -/
def LossBounds (m : Model N) (U : Flow (len N)) (T : ℝ) : Prop :=
  ∃ ε > 0, ∃ r > 0, Chart m ε r ∧ ∃ k > 0, ∃ k₁ > 0, ∃ k₂ > 0,
    ∀ u₀ : State N, ‖u₀‖ ≤ ε →
      let loss := decrement T (U u₀)
      k * ‖u₀‖ ^ 4 ≤ loss ∧
      ∀ z w, ‖z‖ + ‖w‖ < r → Decomposes m u₀ z w →
        k₁ * (‖z‖ ^ 4 + ‖w‖ ^ 2) ≤ loss ∧ loss ≤ k₂ * (‖z‖ ^ 4 + ‖w‖ ^ 2) ∧
        (z = 0 → k₁ * ‖u₀‖ ^ 2 ≤ loss ∧ loss ≤ k₂ * ‖u₀‖ ^ 2)

/-- Mean in (5.12). The denominator is the full sample count, not the tail length. -/
def directionMean (m : Model N) (z : ℕ → Z N) (n₀ j : ℕ) : ℝ :=
  (∑ n ∈ Finset.Ico n₀ j, D m (‖z n‖⁻¹ • z n)) / (j : ℝ)

/-- Individual slow-orbit coefficient test. Its cut-off and error constant may depend on u. -/
def IndividualMean (m : Model N) (T r lo hi : ℝ) (u : ℝ → State N) : Prop :=
  let E := fun t : ℝ => t * ‖u t‖ ^ 2
  ∃ (z : ℕ → Z N) (w : ℕ → Stable N) (n₀ : ℕ),
    (∀ n, ‖z n‖ + ‖w n‖ < r ∧ Decomposes m (u (n*T)) (z n) (w n)) ∧
    (∀ n ≥ n₀, z n ≠ 0) ∧
    (∃ C > 0, ∀ᶠ t in atTop, 0 < E t ∧
      |(E t)⁻¹ - directionMean m z n₀ ⌊t/T⌋₊| ≤ C / Real.sqrt t) ∧
    ((∃ a : ℝ, Tendsto E atTop (𝓝 a)) ↔
      ∃ b : ℝ, Tendsto (directionMean m z n₀) atTop (𝓝 b)) ∧
    liminf E atTop ∈ Icc hi⁻¹ lo⁻¹ ∧ limsup E atTop ∈ Icc hi⁻¹ lo⁻¹
end

/-! ## Cubic evolution and the sharp coefficient -/

/-- Solution operator on M, with time first. -/
abbrev CenterFlow (N : ℕ) := ℝ → Z N → Z N

section
variable {N : ℕ}

/-- Forward global cubic IVP (6.1), with uniqueness on the nonnegative time axis. -/
def Cubic (m : Model N) (Φ : CenterFlow N) : Prop :=
  ∀ a : Z N, Φ 0 a = a ∧
    (∀ s ≥ 0, HasDerivWithinAt (fun t => Φ t a) (m.K₃ (Φ s a)) (Ici 0) s) ∧
    ∀ y : ℝ → Z N, y 0 = a →
      (∀ s ≥ 0, HasDerivWithinAt y (m.K₃ (y s)) (Ici 0) s) →
      EqOn y (fun t => Φ t a) (Ici 0)

/-- Time-one radius supremum (6.7). IsLUB forces actual boundedness and optimality. -/
def Optimum (Φ : CenterFlow N) (C : ℝ) : Prop :=
  0 < C ∧ IsLUB (Set.range (fun a => ‖Φ 1 a‖)) C

/-- Compact candidate limit set in M. The relative boundary is taken inside M. -/
def K (Φ : CenterFlow N) : Set (Z N) := closure (Set.range (Φ 1))

/-- Vector field in logarithmic time (6.22). -/
def F (m : Model N) (v : Z N) := dilate (1/2 : ℝ) v + m.K₃ v

/-- Require a genuine model, forward flow and sharp coefficient for the same N. -/
def WithCubic (N : ℕ) (claim : Model N → CenterFlow N → ℝ → Prop) : Prop :=
  WithModel N fun m => ∃ Φ C, Cubic m Φ ∧ Optimum Φ C ∧ claim m Φ C
end

/-! ## Real scalar time derivatives -/

/-- Ordinary derivative on the real line, used for scalar observations and optimization. -/
abbrev ScalarDerivAt (f : ℝ → ℝ) (d t : ℝ) : Prop := HasDerivAt f d t

/-! ## The angular integral -/

section
variable {N : ℕ}

/-- Unit sphere of the real subspace M. -/
def sphereM (N : ℕ) : Set (Z N) := Metric.sphere 0 1

/-- Angular field U of (6.9). -/
def angularField (m : Model N) (x : Z N) := m.K₃ x + (D m x / 2) • x

/-- Complete angular evolution on that sphere, for all positive and negative times. -/
def Angular (m : Model N) (Ψ : CenterFlow N) : Prop :=
  ∀ x ∈ sphereM N, Ψ 0 x = x ∧
    ∀ t, Ψ t x ∈ sphereM N ∧
      HasDerivAt (fun s => Ψ s x) (angularField m (Ψ t x)) t

/-- Integrand for the squared outer radius at direction x. -/
def radialWeight (m : Model N) (Ψ : CenterFlow N) (x : Z N) (v : ℝ) : ℝ :=
  Real.exp (-(∫ s in Icc v 0, D m (Ψ s x)))

/-- Backward angular integral of (6.10). -/
def J (m : Model N) (Ψ : CenterFlow N) (x : Z N) : ℝ :=
  ∫ v in Iic (0 : ℝ), radialWeight m Ψ x v

/-- Integrability, uniform truncation, continuity, invariance and (6.11). -/
def RadiusLaw (m : Model N) (Ψ : CenterFlow N) (lo hi : ℝ) : Prop :=
  ContinuousOn (J m Ψ) (sphereM N) ∧
  ∀ x ∈ sphereM N, IntegrableOn (radialWeight m Ψ x) (Iic (0 : ℝ)) ∧
    J m Ψ x ∈ Icc hi⁻¹ lo⁻¹ ∧
    (∀ A ≥ 0, |J m Ψ x - ∫ v in Icc (-A) 0, radialWeight m Ψ x v| ≤
      Real.exp (-lo * A) / lo) ∧
    ∀ t, J m Ψ (R t x) = J m Ψ x ∧
      ScalarDerivAt (fun s => J m Ψ (Ψ s x)) (1 - D m (Ψ t x) * J m Ψ (Ψ t x)) t

/-- The half-open radial image and the closed comparison set in Lemma 6.2. -/
def ImageLaw (m : Model N) (Φ Ψ : CenterFlow N) (C lo : ℝ) : Prop :=
  IsCompact (K Φ) ∧ Set.range (Φ 1) = interior (K Φ) ∧
  K Φ = {y | ∃ x ∈ sphereM N, ∃ r ∈ Icc (0 : ℝ) (Real.sqrt (J m Ψ x)), y = r • x} ∧
  (∀ x ∈ sphereM N, ∀ r ≥ (0 : ℝ),
    r • x ∈ Set.range (Φ 1) ↔ r < Real.sqrt (J m Ψ x)) ∧
  (∀ a, ‖Φ 1 a‖ < C) ∧ IsGreatest (norm '' frontier (K Φ)) C ∧
  IsGreatest (J m Ψ '' sphereM N) (C ^ 2) ∧
  ∀ τ ∈ Ioo (0 : ℝ) 1,
    let inputs := Metric.closedBall (0 : Z N) (Real.sqrt ((1-τ) / (lo * τ)))
    (fun x => Real.sqrt (1-τ) • x) '' K Φ ⊆ Φ 1 '' inputs ∧ Φ 1 '' inputs ⊆ K Φ
end

/-! ## Rescaled images of data balls -/

section
variable {N : ℕ}

/-- Time-t image of the closed H-ball of radius r. -/
def reached {L : ℝ} (U : Flow L) (r t : ℝ) : Set (H L ℝ) :=
  (fun u₀ => U u₀ t) '' Metric.closedBall 0 r

/-- Rescaled states at the actual observation time, without quotienting by rotations. -/
def rescaled {L : ℝ} (U : Flow L) (r t : ℝ) : Set (H L ℝ) :=
  (fun u => Real.sqrt t • u) '' reached U r t

/-- The closed cubic time-one image embedded back into the real PDE Hilbert space. -/
def limitSet (Φ : CenterFlow N) : Set (State N) :=
  (fun z : Z N => (z : State N)) '' K Φ

/-- Exact supremum in (1.6). Nonemptiness and boundedness are required below. -/
def worst {L : ℝ} (U : Flow L) (r t : ℝ) : ℝ :=
  sSup (norm '' reached U r t)

/-- One exponent and constant for every sufficiently small fixed positive radius.
The threshold for large time can depend on r. Both sets have finite Hausdorff distance. -/
def Envelope (U : Flow (len N)) (Φ : CenterFlow N) (C : ℝ) : Prop :=
  (limitSet Φ).Nonempty ∧ IsCompact (limitSet Φ) ∧
  ∃ κ > 0, ∃ A > 0, ∃ ε > 0, ∀ r ∈ Ioc (0 : ℝ) ε,
    (∀ t ≥ 0, (reached U r t).Nonempty ∧ Bornology.IsBounded (reached U r t) ∧
      (rescaled U r t).Nonempty ∧ Bornology.IsBounded (rescaled U r t) ∧
      IsLUB (norm '' reached U r t) (worst U r t)) ∧
    (∀ᶠ t in atTop,
      Metric.hausdorffDist (rescaled U r t) (limitSet Φ) ≤ A * t ^ (-κ : ℝ)) ∧
    Tendsto (fun t => Real.sqrt t * worst U r t) atTop (𝓝 C)

/-- The m-dependent datum in the final sentence of Theorem 6.3, with a fixed input a. -/
def FixedInput (m : Model N) (U : Flow (len N)) (Φ : CenterFlow N) : Prop :=
  (∃ T, GoodPeriod N T) ∧ ∀ T, GoodPeriod N T → ∀ a : Z N,
    Tendsto (fun j : ℕ =>
      let t := (j : ℝ) * T
      Real.sqrt t * ‖U (W m ((Real.sqrt t)⁻¹ • a)) t‖) atTop (𝓝 ‖Φ 1 a‖)
end

/-! ## Factorization of the common rotation -/

section
variable {N : ℕ}

/-- The actual time shift in (6.2), retaining its integral and linear term. -/
def shift (Φ : CenterFlow N) (s : ℝ) (z : Z N) : ℝ :=
  s + (3/2 : ℝ) * ∫ v, c (Φ v z) ∂interval s

/-- Exact factorization over each finite interval and the fifth-order error in (6.3). -/
def Factorization (m : Model N) (Φ : CenterFlow N) : Prop :=
  (∀ t, ∀ s ≥ 0, ∀ z, Φ s (R t z) = R t (Φ s z)) ∧
  ∀ T > 0, ∃ r > 0, ∃ C > 0, ∀ z : Z N, ‖z‖ ≤ r →
    let y := fun s => R (shift Φ s z) (Φ s z)
    Approximation m T z y ∧
    (∀ y', Approximation m T z y' → EqOn y' y (Icc 0 T)) ∧
    (∀ s ∈ Icc (0 : ℝ) T, ‖y s - R s z‖ ≤ C * ‖z‖ ^ 2) ∧
    ‖Φ T z - z - T • m.K₃ z‖ ≤ C * ‖z‖ ^ 5
end

/-! ## Logarithmic time -/

section
variable {N : ℕ}

/-- Linear interpolation through the nodes (log n,vₙ), n ≥ 1, in §6.4. -/
def Interpolates (v : ℕ → Z N) (path : ℝ → Z N) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Icc (0 : ℝ) 1,
    path ((1-t) * Real.log n + t * Real.log ((n : ℝ)+1)) =
      (1-t) • v n + t • v (n+1)

/-- Logarithmic-time dynamics of a fixed slow trajectory.
The sampled coordinates and the phase are tied to the actual energy solution. -/
def LogPath (m : Model N) (Φ : CenterFlow N) (T r : ℝ) (u : ℝ → State N) : Prop :=
  ∃ (z : ℕ → Z N) (w : ℕ → Stable N) (θ : ℕ → ℝ) (v : ℕ → Z N) (path : ℝ → Z N),
    θ 0 = 0 ∧ (∀ n, ‖z n‖ + ‖w n‖ < r ∧ Decomposes m (u (n*T)) (z n) (w n) ∧
      θ (n+1) = θ n + shift Φ T (z n) ∧ v n = Real.sqrt (n*T) • R (-θ n) (z n)) ∧
    Interpolates v path ∧ ∃ C > 0,
      (∀ n : ℕ, 1 ≤ n →
        ‖v (n+1) - v n - (n : ℝ)⁻¹ • F m (v n)‖ ≤ C / (n * Real.sqrt n) ∧
        ∀ s ∈ Ico (0 : ℝ) T,
          let t := n*T+s
          ‖Real.sqrt t • u t - (R (s+θ n) (v n) : State N)‖ ≤ C / Real.sqrt n) ∧
      (∀ s ≥ 0, ‖path s‖ ≤ C) ∧
      ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∃ d,
        HasDerivAt path d s ∧ ‖d - F m (path s)‖ ≤ C * Real.exp (-s/2)
end

/-! ## Realization by rotating profiles -/

/-- Mathlib's exponential in the normed ring of bounded real endomorphisms. -/
def opExp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) : E →L[ℝ] E := NormedSpace.exp A

section
variable {N : ℕ}

/-- Infinitesimal generator of an orthogonal symmetry of F, with full equivariance. -/
def Symmetry (m : Model N) (A : Z N →L[ℝ] Z N) : Prop :=
  (∀ x y, inner ℝ (A x) y = -inner ℝ x (A y)) ∧
  ∀ s : ℝ, ∀ x, F m (opExp (s • A) x) = opExp (s • A) (F m x)

/-- The asymptotic profile (7.1), in the original Hilbert space and in continuous time. -/
def Rotating (A : Z N →L[ℝ] Z N) (h : Z N) (u : ℝ → State N) : Prop :=
  (∃ θ : ℝ → ℝ, Tendsto (fun t : ℝ =>
    Real.sqrt t • u t -
      (R (θ t) (opExp (Real.log t • A) h) : State N)) atTop (𝓝 0)) ∧
  Tendsto (fun t => Real.sqrt t * ‖u t‖) atTop (𝓝 ‖h‖)
end

/-! ## Dirichlet endpoint at one quarter -/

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

/-! ## Stationary energy selection -/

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

/-! ## Modal limits -/

/-- Oscillatory limit in (8.9). -/
def oscillatory (N : ℕ) (a : Pair) : ℝ := (Real.sqrt (δ N a))⁻¹

/-- Mixed limit in (8.9), used only in the presence of a stationary direction. -/
def mixedLimit (N : ℕ) (a : Pair) : ℝ :=
  Real.sqrt (9 + (1 - 9 * b N a) / δ N a)

/-- Nonzero scaled equilibria in (8.8). The last two require the stationary axis. -/
def levels (N : ℕ) (a : Pair) : Set (ℝ × ℝ) :=
  {(0, 1 / δ N a)} ∪
    (if Stationary N then {(9, 0), (9, (1 - 9 * b N a) / δ N a)} else ∅)

/-- Scaled norm limit of one fixed trajectory, including the possibility zero. -/
def NormLimit {L : ℝ} (u : ℝ → H L ℝ) (s : ℝ) : Prop :=
  Tendsto (fun t => Real.sqrt t * ‖u t‖) atTop (𝓝 s)

/-- Modal energy limits on the original PDE projections. Every other plane has zero limit. -/
def ModalLimit {N : ℕ} (u : ℝ → State N) (a : Pair) (x y : ℝ) : Prop :=
  Tendsto (fun t => t * X (P N (u t))) atTop (𝓝 x) ∧
  Tendsto (fun t => t * Y (P N (u t)) a) atTop (𝓝 y) ∧
  (∀ i ∈ positive N, i ≠ a → Tendsto (fun t => t * Y (P N (u t)) i) atTop (𝓝 0)) ∧
  NormLimit u (Real.sqrt (x + y))

/-! ## Classification up to dimension three -/

/-- Complete list of positive individual limits in dimensions one through three only. -/
def listed (N : ℕ) : Set ℝ :=
  if dim N = 1 then {3}
  else if dim N = 2 then {s | ∃ a ∈ positive N, s = oscillatory N a}
  else {s | ∃ a ∈ positive N, s ∈ ({3, oscillatory N a, mixedLimit N a} : Set ℝ)}

/-- Convergence, exclusion of all other values, and realization within every radius. -/
def Classification (N : ℕ) (U : Flow (len N)) : Prop :=
  (∃ ε > 0, ∀ u₀, ‖u₀‖ ≤ ε →
    (NormLimit (U u₀) 0 ↔ Fast (U u₀)) ∧
    (¬Fast (U u₀) → ∃ s ∈ listed N, 0 < s ∧ NormLimit (U u₀) s)) ∧
  ∀ s ∈ listed N, 0 < s ∧ ∀ r > 0, ∃ u₀,
    0 < ‖u₀‖ ∧ ‖u₀‖ < r ∧ ¬Fast (U u₀) ∧ NormLimit (U u₀) s

/-! ## Optimal radius in dimension three -/

/-- Objective in (8.10), including its prescribed value at the removable endpoint q = 0. -/
def objective (N : ℕ) (a : Pair) (q : ℝ) : ℝ :=
  let η := 9 * b N a
  if q = 0 then 1 / δ N a
  else 9*q + ((1-η)*q) / (δ N a * (1 - (1-q) ^ (1-η : ℝ)))

/-- The exact maximum in dimension three and the location of its optimizer, including equality. -/
def ThreeOptimum (N : ℕ) (a : Pair) (C : ℝ) : Prop :=
  let f := objective N a
  let I := Icc (0 : ℝ) 1
  b N a ∈ Ioo 0 (1/9) ∧ 0 < δ N a ∧
  ContinuousOn f I ∧ IsGreatest (f '' I) (C ^ 2) ∧
  (2 * δ N a ≤ b N a →
    C = oscillatory N a ∧ ∀ q ∈ I, f q = C ^ 2 ↔ q = 0) ∧
  (b N a < 2 * δ N a →
    ∃ q ∈ Ioo (0 : ℝ) 1, ScalarDerivAt f 0 q ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, ScalarDerivAt f 0 r → r = q) ∧
      ∀ r ∈ I, f r = C ^ 2 ↔ r = q)

/-! ## The first mixed length -/

/-- The nonstationary representative for N = 147. -/
def firstPair : Pair := (11, 2)

/-- Three distinct positive values in the first mixed case. -/
def firstValues : Set ℝ :=
  {3, mixedLimit 147 firstPair, oscillatory 147 firstPair}

/-- Assign the correct endpoint branch and modal energies to a positive limit at 14π. -/
def FirstProfile (ℓ : State 147 → ℝ) (u : ℝ → State 147) (s : ℝ) : Prop :=
  let a := firstPair
  ¬Fast u ∧ NormLimit u s ∧
  ((s = 3 ∧ ℓ (u 0) ≠ 0 ∧ ModalLimit (N := 147) u a 9 0) ∨
   (s = oscillatory 147 a ∧ ℓ (u 0) = 0 ∧ ModalLimit (N := 147) u a 0 (1 / δ 147 a)) ∨
   (s = mixedLimit 147 a ∧ ℓ (u 0) ≠ 0 ∧
     ModalLimit (N := 147) u a 9 ((1 - 9 * b 147 a) / δ 147 a)))

/-- Exact classification and attainability, including which branch has zero endpoint. -/
def FirstClassification (ℓ : State 147 → ℝ) (U : Flow (len 147)) : Prop :=
  (∃ ε > 0, ∀ u₀, ‖u₀‖ ≤ ε →
    (NormLimit (U u₀) 0 ↔ Fast (U u₀)) ∧ (Fast (U u₀) → ℓ u₀ = 0) ∧
    (¬Fast (U u₀) → ∃ s ∈ firstValues, FirstProfile ℓ (U u₀) s)) ∧
  ∀ s ∈ firstValues, ∀ r > 0, ∃ u₀, 0 < ‖u₀‖ ∧ ‖u₀‖ < r ∧ FirstProfile ℓ (U u₀) s

/-! ## External Schanuel proposition -/

/-- External complex Schanuel premise in §4.1, in the independent-tuple form.
The entry at openai/math 0a7d702b quantifies over all n including zero. -/
def ComplexSchanuel : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      (Set.range z ∪ Set.range (Complex.exp ∘ z)))

/-! ## Algebraic phase coordinates -/

/-- Algebraic numbers inside ℂ. -/
abbrev Alg := ↥(algebraicClosure ℚ ℂ)

/-- The phase e^(2πib). -/
def ePhase (b : ℂ) : ℂ := Complex.exp (2 * π * Complex.I * b)

/-- A rational constant and integral coefficients in an algebraic basis modulo ℚ. -/
def PhaseExpansion {n k : ℕ} (b : Fin n → ℂ) (t : Fin k → ℂ)
    (q : Fin n → ℚ) (m : Fin n → Fin k → ℤ) : Prop :=
  (∀ i, IsAlgebraic ℚ (t i)) ∧ LinearIndependent ℚ (Fin.cons (1 : ℂ) t) ∧
  ∀ j, b j = (q j : ℂ) + ∑ i, (m j i : ℂ) * t i

end Kdv
