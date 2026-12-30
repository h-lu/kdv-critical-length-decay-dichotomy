module

public import KdvSolution.Proof.UniqueCorrector
public import KdvSolution.Proof.JetPolynomial

/-!
# Both homological problems including the differentiated quadratic correction
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {t s T : ℝ}

/-- Verified coefficients and their first spatial derivatives. -/
structure NormalForm (N : ℕ) where
  crit : Critical N
  m : Model N
  v₁ : Z N → State N
  v₂ : Z N → State N
  v₃ : Z N → State N
  F₂ : Z N → State N
  F₃ : Z N → State N
  lin : Homogeneous 1 v₁
  dx₂ : Homogeneous 2 v₂
  dx₃ : Homogeneous 3 v₃
  h₂ : Homogeneous 2 m.H₂
  h₃ : Homogeneous 3 m.H₃
  k₂ : Homogeneous 2 m.K₂
  k₃ : Homogeneous 3 m.K₃
  t₂ : Homogeneous 2 m.τ₂
  t₃ : Homogeneous 3 m.τ₃
  eq₂ : ∀ z, F₂ z = symFlux (len_pos crit) (v₁ z) (v₁ z)
  eq₃ : ∀ z, F₃ z = (2:ℝ) • symFlux (len_pos crit) (v₁ z) (v₂ z) -
    fderiv ℝ m.H₂ z (m.K₂ z)
  hom₂ : Homological F₂ m.K₂ m.H₂ m.τ₂
  hom₃ : Homological F₃ m.K₃ m.H₃ m.τ₃
  j₁ : ∀ z : Z N, KJet (z:State N) (AM z:State N) (v₁ z) 0
  j₂ : ∀ z, KJet (m.H₂ z) (rhs F₂ m.H₂ z) (v₂ z) (m.τ₂ z)
  j₃ : ∀ z, KJet (m.H₃ z) (rhs F₃ m.H₃ z) (v₃ z) (m.τ₃ z)

theorem normal_exists (h : Critical N) : Nonempty (NormalForm N) := by
  let B := symFlux (len_pos h)
  have h₀ : Homogeneous 1 (fun z : Z N => (z:State N)) := Homogeneous.linear (M N).subtypeL
  have hA : Homogeneous 1 (fun z : Z N => (AM z:State N)) :=
    (Homogeneous.linear (generatorM h)).post (M N).subtypeL
  obtain ⟨v,a,hv,_,hj⟩ := poly_jet h h₀ hA (fun z => ⟨0,mode_graph h z⟩)
  have h₁ (z : Z N) : KJet (z:State N) (AM z:State N) (v z) 0 := by
    rw [← graph_trace (len_pos h) ((hj z).graph (len_pos h).le) (mode_graph h z)]
    exact hj z
  let F := fun z => B (v z) (v z)
  have hf : Homogeneous 2 F := hv.bilin hv B
  obtain ⟨K,H,w,b,hK,hH,hw,hb,hh,h₂⟩ := poly_solution h (k:=1) (by decide) hf
  let G := fun z => (2:ℝ) • B (v z) (w z) - fderiv ℝ H z (K z)
  have hg : Homogeneous 3 G :=
    ((hv.bilin hw B).smul 2).sub ((hH.derivative (k:=1) (by decide)).apply hK)
  obtain ⟨L,U,y,c,hL,hU,hy,hc,hg',h₃⟩ := poly_solution h (k:=2) (by decide) hg
  exact ⟨⟨h,⟨K,H,b,L,U,c⟩,v,w,y,F,G,hv,hw,hy,hH,hU,hK,hL,hb,hc,fun _ => rfl,
    fun _ => rfl,hh,hg',h₁,h₂,h₃⟩⟩

namespace NormalForm

variable (q : NormalForm N)

include q in
theorem length : 0 < len N := len_pos q.crit

theorem model : IsModel q.m := by
  refine ⟨q.F₂,q.F₃,?_,q.hom₂,q.hom₃⟩
  intro z
  have hv := (zero_iff_edge q.length.le).mpr (q.j₁ z).1
  have hw := (zero_iff_edge q.length.le).mpr (q.j₂ z).1
  rw [q.eq₂]
  exact ⟨produces q.length hv hv,_,produces q.length hv hw,q.eq₃ z⟩

theorem f₂ : Homogeneous 2 q.F₂ := by
  rw [funext q.eq₂]
  exact q.lin.bilin q.lin (symFlux q.length)

theorem f₃ : Homogeneous 3 q.F₃ := by
  rw [funext q.eq₃]
  exact ((q.lin.bilin q.dx₂ (symFlux q.length)).smul 2).sub
    ((q.h₂.derivative (k:=1) (by decide)).apply q.k₂)

theorem k₂_eq (z : Z N) : q.m.K₂ z = meanProjection q.F₂ z := (q.hom₂.2.2.2.2 z).1
theorem k₃_eq (z : Z N) : q.m.K₃ z = meanProjection q.F₃ z := (q.hom₃.2.2.2.2 z).1

theorem k₂_rotate (t : ℝ) (z : Z N) : q.m.K₂ (R t z) = R t (q.m.K₂ z) := by
  rw [q.k₂_eq,q.k₂_eq,mean_rotate q.crit q.f₂.cont]

theorem k₃_rotate (t : ℝ) (z : Z N) : q.m.K₃ (R t z) = R t (q.m.K₃ z) := by
  rw [q.k₃_eq,q.k₃_eq,mean_rotate q.crit q.f₃.cont]

end NormalForm

end Kdv.Proof
