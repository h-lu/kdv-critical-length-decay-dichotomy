module

public import Mathlib

/-!
# Linear estimate and global real energy solutions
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

/-- Lemma 2.1, real and complex, for all positive lengths. -/
theorem forced_linear (L : ℝ) (hL : 0 < L) : Forced L ℝ ∧ Forced L ℂ := by
  sorry

/-- Proposition 2.2, including (2.4) and the joint state and trace dependence. -/
theorem global_energy (L : ℝ) (hL : 0 < L) :
    ∃ U : Flow L, Evolution U ∧ Balance U ∧ Dependence U := by
  sorry

/-- The noncritical comparison in §1.1 for arbitrary positive lengths outside (1.2). -/
theorem noncritical (L : ℝ) (hL : 0 < L) (hout : ∀ N, Critical N → L ≠ len N) :
    (∃ S : LinearFamily L ℝ, Generates S ∧ ∃ t > 0, ‖S t‖ < 1) ∧
    ∃ U : Flow L, Evolution U ∧ ∃ ε > 0, ∃ C > 0, ∃ ω > 0,
      ∀ u₀, ‖u₀‖ ≤ ε → ∀ t ≥ 0, ‖U u₀ t‖ ≤ C * Real.exp (-ω*t) * ‖u₀‖ := by
  sorry

/-- §1.1 and (5.4). The linearized time map is the actual generator semigroup. -/
theorem time_map_derivative (L : ℝ) (hL : 0 < L) :
    ∃ U : Flow L, Evolution U ∧ ∃ S : LinearFamily L ℝ, Generates S ∧
      ∀ t ≥ 0, HasFDerivAt (fun u₀ => U u₀ t) (S t) 0 := by
  sorry

end Kdv
