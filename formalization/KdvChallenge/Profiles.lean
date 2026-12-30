module

public import Mathlib

/-!
# Realization of rotating profiles by exact PDE solutions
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

/-- Basic common period, not required to be least. -/
def period (N : ℕ) : ℝ := 2 * π * ρ N ^ 3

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

/-- Complex amplitude of an oriented pair in (2.9), with first slot linear in the paper.
The two real inner products avoid a change of complex inner product convention. -/
def amplitude (z : Z N) (a : Pair) : ℂ :=
  ((inner ℝ (z : State N) (cosMode N a) : ℂ) -
    Complex.I * inner ℝ (z : State N) (sinMode N a)) / (6 * (len N : ℂ))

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
end

section
variable {N : ℕ}

/-- Actual finite-dimensional IVP (3.6), before removing its quadratic rotation. -/
def Approximation (m : Model N) (T : ℝ) (z : Z N) (y : ℝ → Z N) : Prop :=
  y 0 = z ∧ ∀ s ∈ Icc (0 : ℝ) T,
    HasDerivWithinAt y (AM (y s) + m.K₂ (y s) + m.K₃ (y s)) (Icc 0 T) s
end

section
variable {N : ℕ}

/-- Vector field in logarithmic time (6.22). -/
def F (m : Model N) (v : Z N) := dilate (1/2 : ℝ) v + m.K₃ v
end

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

/-- Theorem 7.1, including neutral and unstable directions, with no spectral side condition. -/
theorem rotating_profiles (N : ℕ) (hN : Critical N) (test : DoubleTest N) :
    WithModel N fun m => ∃ U : Flow (len N), Evolution U ∧
      ∀ A, Symmetry m A → ∀ h : Z N, h ≠ 0 → F m h = A h →
        ∀ ε > 0, ∃ u₀ : State N, 0 < ‖u₀‖ ∧ ‖u₀‖ < ε ∧ Rotating A h (U u₀) := by
  sorry

end Kdv
