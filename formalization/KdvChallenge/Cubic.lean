module

public import Mathlib

/-!
# Cubic dissipation and the time-one image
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

section
variable {N : ℕ}

/-- Actual finite-dimensional IVP (3.6), before removing its quadratic rotation. -/
def Approximation (m : Model N) (T : ℝ) (z : Z N) (y : ℝ → Z N) : Prop :=
  y 0 = z ∧ ∀ s ∈ Icc (0 : ℝ) T,
    HasDerivWithinAt y (AM (y s) + m.K₂ (y s) + m.K₃ (y s)) (Icc 0 T) s
end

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

/-- Require a genuine model, forward flow and sharp coefficient for the same N. -/
def WithCubic (N : ℕ) (claim : Model N → CenterFlow N → ℝ → Prop) : Prop :=
  WithModel N fun m => ∃ Φ C, Cubic m Φ ∧ Optimum Φ C ∧ claim m Φ C
end

/-- Ordinary derivative on the real line, used for scalar observations and optimization. -/
abbrev ScalarDerivAt (f : ℝ → ℝ) (d t : ℝ) : Prop := HasDerivAt f d t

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

/-- Lemma 6.1 and (6.7)–(6.8), on the whole subspace and for arbitrarily large inputs. -/
theorem cubic_dissipation (N : ℕ) (hN : Critical N) (test : DoubleTest N) :
    WithCubic N fun m Φ C =>
      ∃ lo hi, Extrema m lo hi ∧ C ∈ Icc (Real.sqrt hi)⁻¹ (Real.sqrt lo)⁻¹ ∧
        (∀ z : Z N, 2 * inner ℝ z (m.K₃ z) = -D m z) ∧
        (∀ a : Z N, a ≠ 0 → ∀ s ≥ 0,
          1 / ((‖a‖ ^ 2)⁻¹ + hi * s) ≤ ‖Φ s a‖ ^ 2 ∧
          ‖Φ s a‖ ^ 2 ≤ 1 / ((‖a‖ ^ 2)⁻¹ + lo * s)) ∧
        (∀ s ≥ 0, ∀ α : ℝ, ∀ a, Φ s (α • a) = α • Φ (α ^ 2 * s) a) ∧
        ∀ s > 0, IsLUB (Set.range (fun a => ‖Φ s a‖)) (C / Real.sqrt s) := by
  sorry

/-- Lemma 6.2. The maximum is on the relative boundary, with the input cut-off (6.13). -/
theorem angular_maximum (N : ℕ) (hN : Critical N) (test : DoubleTest N) :
    WithCubic N fun m Φ C =>
      ∃ lo hi Ψ, Extrema m lo hi ∧ Angular m Ψ ∧
        RadiusLaw m Ψ lo hi ∧ ImageLaw m Φ Ψ C lo := by
  sorry

end Kdv
