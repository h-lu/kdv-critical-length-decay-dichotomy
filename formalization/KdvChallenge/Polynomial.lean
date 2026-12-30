module

public import Mathlib

/-!
# Homogeneous corrections, resonant projection and corrected coordinates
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

/-- Orthogonal complement with its inherited L² norm. -/
abbrev Stable (N : ℕ) := ↥(M N)ᗮ

/-- Orthogonal projection to M, with codomain M. -/
def P (N : ℕ) : State N →L[ℝ] Z N := (M N).orthogonalProjectionOnto

/-- Scalar multiplication in the undamped subspace with its inherited real structure. -/
def dilate {N : ℕ} (a : ℝ) (z : Z N) : Z N := a • z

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
end

section
variable {N : ℕ}

/-- Existence and local uniqueness of corrected coordinates for every small state. -/
def Chart (m : Model N) (ε r : ℝ) : Prop :=
  ∀ u : State N, ‖u‖ ≤ ε →
    ∃ z w, ‖z‖ + ‖w‖ < r ∧ Decomposes m u z w ∧
      ∀ y v, ‖y‖ + ‖v‖ < r → Decomposes m u y v → y = z ∧ v = w
end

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

/-- (3.1)–(3.7). The mean normalizes the correction, even in the presence of resonances. -/
theorem polynomial_model (N : ℕ) (hN : Critical N) :
    WithModel N PolynomialModel := by
  sorry

end Kdv
