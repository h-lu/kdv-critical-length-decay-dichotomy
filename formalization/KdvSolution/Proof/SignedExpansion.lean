module

public import KdvSolution.Proof.PeriodicForcing

/-!
# Real undamped states in signed complex coordinates
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {a b : Pair} {p σ : ℝ}

theorem signed_sum {E : Type} [AddCommMonoid E] (N : ℕ) (f : Pair → E) :
    ∑ a ∈ signed N, f a = ∑ a ∈ positive N, (f a + f a.swap) := by
  have hd : Disjoint (positive N) ((positive N).image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hj
    exact pos_not_swap hi hj he.symm
  rw [signed_union,Finset.sum_union hd,Finset.sum_image Prod.swap_injective.injOn,
    Finset.sum_add_distrib]

theorem amp_swap (z : Z N) (a : Pair) : amplitude z a.swap = conj (amplitude z a) := by
  simp only [amplitude,(swapped N a).1,(swapped N a).2,inner_neg_right,Complex.ofReal_neg,
    map_div₀,map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat]
  ring

theorem amp_R (ha : a ∈ signed N) (z : Z N) (t : ℝ) :
    amplitude (R t z) a = amplitude z a * osc (freq N a) t := by
  rcases signed_cases ha with ha|ha
  · rw [amp_rotate ha,mul_comm]; rfl
  have he := amp_rotate ha t z
  rw [amp_swap,amp_swap,turn,freq_swap] at he
  apply (starRingEnd ℂ).injective
  rw [he,map_mul,osc_conj,mul_comm]

theorem c_AM (h : Critical N) (z : Z N) : c (AM z) = 0 := by
  have hd := (standing N).hasFDerivAt.comp_hasDerivAt _ (R_deriv_zero z)
  change HasDerivAt (fun t => c (R t z)) (c (AM z)) 0 at hd
  simp only [c_rotate h] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem amp_AM (ha : a ∈ signed N) (z : Z N) :
    amplitude (AM z) a = amplitude z a * (-Complex.I*freq N a) := by
  have hd := (oscillating N a).hasFDerivAt.comp_hasDerivAt _ (R_deriv_zero z)
  change HasDerivAt (fun t => amplitude (R t z) a) (amplitude (AM z) a) 0 at hd
  simp only [amp_R ha] at hd
  simpa [osc] using hd.unique ((osc_deriv (freq N a) 0).const_mul (amplitude z a))

theorem state_sum_ae {ι : Type} (N : ℕ) (s : Finset ι)
    (f : ι → State N) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, ∀ᵐ x ∂interval (len N), (f i x:ℂ) = g i x) :
    ∀ᵐ x ∂interval (len N), ((∑ i ∈ s, f i) x:ℂ) = ∑ i ∈ s, g i x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 (interval (len N))] with x hx
    rw [hx,Pi.zero_apply,Complex.ofReal_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [hg i (Finset.mem_insert_self _ _),ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)),
      Lp.coeFn_add (f i) (∑ j ∈ s, f j)] with x h₁ h₂ h₃
    rw [h₃,Pi.add_apply,Complex.ofReal_add,h₁,h₂,Finset.sum_insert hi]

def oscSeries (z : Z N) (k : ℕ) (x : ℝ) :=
  ∑ a ∈ signed N, amplitude z a * jet N a k x

def stateFn (z : Z N) (x : ℝ) := (c z:ℂ) * statShape x + oscSeries z 0 x

def derivFn (z : Z N) (x : ℝ) := (c z:ℂ) * Real.sin x + oscSeries z 1 x

theorem plane_ae (N : ℕ) (a : Pair) (q : ℂ) :
    ∀ᵐ x ∂interval (len N), (planeVector N a q x:ℂ) =
      q * ψ N a x + conj (q * ψ N a x) := by
  have hc : ⇑(cosMode N a) =ᵐ[interval (len N)] fun x => (ψ N a x).re := sampled_ae _
  have hs : ⇑(sinMode N a) =ᵐ[interval (len N)] fun x => (ψ N a x).im := sampled_ae _
  unfold planeVector
  filter_upwards [hc,hs,Lp.coeFn_sub ((2*q.re) • cosMode N a) ((2*q.im) • sinMode N a),
    Lp.coeFn_smul (2*q.re) (cosMode N a),Lp.coeFn_smul (2*q.im) (sinMode N a)]
    with x h₁ h₂ h₃ h₄ h₅
  rw [h₃,Pi.sub_apply,h₄,h₅,Pi.smul_apply,Pi.smul_apply,h₁,h₂,Complex.add_conj]
  simp only [smul_eq_mul,Complex.mul_re]
  congr 1
  ring

theorem stateFn_ae (h : Critical N) (z : Z N) :
    ∀ᵐ x ∂interval (len N), ((z:State N) x:ℂ) = stateFn z x := by
  let f := fun a => planeVector N a (amplitude z a)
  have hh : c z • φ N + ∑ a ∈ positive N, f a = (z:State N) := by
    simpa [f,synthesize] using synth_zero h z
  have hs := state_sum_ae N (positive N) f
    (fun a x => amplitude z a * ψ N a x + conj (amplitude z a * ψ N a x))
    (fun a _ => plane_ae N a _)
  have hp : ⇑(φ N) =ᵐ[interval (len N)] fun t => 1 - Real.cos t := sampled_ae _
  filter_upwards [hs,hp,Lp.coeFn_add (c z • φ N) (∑ a ∈ positive N, f a),
    Lp.coeFn_smul (c z) (φ N)] with x h₁ h₂ h₃ h₄
  rw [← hh,h₃,Pi.add_apply,Complex.ofReal_add,h₁,h₄,Pi.smul_apply,h₂,stateFn,
    oscSeries,signed_sum]
  simp only [jet_base,psi_swap,amp_swap,map_mul,smul_eq_mul,Complex.ofReal_mul,
    Complex.ofReal_sub,Complex.ofReal_one,statShape]

end Kdv.Proof
