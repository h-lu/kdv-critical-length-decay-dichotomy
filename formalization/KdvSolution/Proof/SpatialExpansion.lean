module

public import KdvSolution.Proof.SignedExpansion

/-!
# Identifying the signed derivative and full quadratic differential expression
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {a b : Pair} {p σ : ℝ}

theorem stateFn_primitive (z : Z N) :
    PrimitiveOn (len N) (stateFn z) (derivFn z) := by
  have hs (x : ℝ) : HasDerivAt statShape (Real.sin x:ℂ) x := by
    unfold statShape
    simpa only [Complex.ofReal_neg,neg_neg] using
      (Real.hasDerivAt_cos x).ofReal_comp.const_sub (1:ℂ)
  have hu (x : ℝ) : HasDerivAt (oscSeries z 0) (oscSeries z 1 x) x := by
    have h := HasDerivAt.sum (u:=signed N)
      (A:=fun a t => amplitude z a * jet N a 0 t)
      (A':=fun a => amplitude z a * jet N a 1 x)
      (fun a _ => (jet_deriv N a 0 x).const_mul (amplitude z a))
    have he : oscSeries z 0 = ∑ a ∈ signed N, (fun t => amplitude z a * jet N a 0 t) := by
      funext t; rw [Finset.sum_apply]; rfl
    rw [he]
    exact h
  have hc : Continuous (oscSeries z 1) := continuous_finsetSum _ (fun a _ =>
    continuous_const.mul (jet_cont _ _ _))
  exact primitive_of_within
    (fun x _ => (((hs x).const_mul (c z:ℂ)).add (hu x)).hasDerivWithinAt)
    ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).add hc).continuousOn

theorem derivFn_ae (q : NormalForm N) (z : Z N) :
    ∀ᵐ x ∂interval (len N), (q.v₁ z x:ℂ) = derivFn z x := by
  obtain ⟨r,hr,he,_⟩ := (q.j₁ z).1.post Complex.ofRealCLM
  have hx : r =ᵐ[interval (len N)] stateFn z :=
    he.symm.trans ((complexify_ae (z:State N)).trans (stateFn_ae q.crit z))
  exact (complexify_ae (q.v₁ z)).symm.trans
    (hr.unique q.length (stateFn_primitive z) hx).2

theorem F₂_ae (q : NormalForm N) (z : Z N) :
    ∀ᵐ x ∂interval (len N), (q.F₂ z x : ℂ) = -(stateFn z x * derivFn z x) := by
  have hd := (zero_iff_edge q.length.le).mpr (q.j₁ z).1
  rw [q.eq₂,symFlux_self]
  filter_upwards [flux_ae q.length hd (q.v₁ z),stateFn_ae q.crit z,derivFn_ae q z]
    with x hh hu hv
  rw [hh,Complex.ofReal_neg,Complex.ofReal_mul,hu,hv]

def rotationDrift (z : Z N) := (3/2 * c z) • AM z

def oscForce (z : Z N) (x : ℝ) :=
  ∑ ij ∈ interactions N, amplitude z ij.1 * amplitude z ij.2 * pairForce N ij.1 ij.2 x

def crossForce (z : Z N) (x : ℝ) :=
  ∑ a ∈ signed N, (c z:ℂ) * amplitude z a * mixedForce N a x

def fullForce (z : Z N) (x : ℝ) :=
  (c z:ℂ)^2 * statForce x + crossForce z x + oscForce z x

theorem oscForce_eq (z : Z N) (x : ℝ) :
    oscForce z x = -(oscSeries z 0 x * oscSeries z 1 x) := by
  let P (a b : Pair) := (amplitude z a * jet N a 0 x) * (amplitude z b * jet N b 1 x)
  have he (a b : Pair) : amplitude z a * amplitude z b * pairForce N a b x =
      -(P a b + P b a) / 2 := by unfold P pairForce; ring
  rw [oscForce,interactions,Finset.sum_product]
  simp only [he,← Finset.sum_div,Finset.sum_neg_distrib,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun a b => P b a)]
  unfold oscSeries
  rw [Finset.sum_mul_sum]
  unfold P
  ring

end Kdv.Proof
