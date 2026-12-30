module

public import KdvSolution.Proof.EndpointPassage
public import KdvSolution.Proof.WindowError

/-!
# Exact transport of the signed Dirichlet endpoint on energy trajectories
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.SturmTheory


variable {L : ℝ} (hL : 0 < L) (n : ℕ)

theorem transport :
    ∃ ε > 0, ∀ x, ‖x‖ ≤ ε →
    ∀ T > 0, PrimitiveOn T (ell hL n ∘ flow hL x)
      (fun s => observed hL x s * ell hL n (flow hL x s) / 6) := by
  obtain ⟨ε,he,K,_,hb⟩ := ell_local hL n
  refine ⟨ε,he,fun x hx T hT => ⟨product hL hT x n _ (flow_cont hL x hT),?_⟩⟩
  intro t ht
  rcases ht.1.eq_or_lt with ht'|ht'
  · simp [← ht',integral_0]
  have ha := window_eq hL ht' x n (K:=K) (fun u hu => hb u (hu.trans hx))
  simp only [Function.comp_apply,ha.symm]
  ring

variable {N : ℕ} (hn : 0 < len N)

theorem law :
    ∃ ε > 0, ∀ x : State N, ‖x‖ ≤ ε → EndpointLaw (ell hn n) (flow hn x) := by
  obtain ⟨ε,he,h⟩ := transport hn n
  refine ⟨ε,he,fun x hx => ?_⟩
  let f := ell hn n ∘ flow hn x
  let g := observed hn x
  have ha (t : ℝ) (ht : 0 ≤ t) :
      f t = f 0 * Real.exp ((∫ s, g s ∂interval t) / 6) := by
    rcases ht.eq_or_lt with rfl|ht
    · simp [integral_0]
    exact primitive_exponential ht.le (observed_int hn ht x) (h x hx _ ht)
  have hd (T : ℝ) (hT : 0 < T) :
      ∀ᵐ t ∂interval T, HasDerivAt f (g t * f t / 6) t :=
    (h x hx T hT).ae_deriv hT.le
  simp only [Nat.cast_ofNat,ScalarDerivAt,EndpointLaw]
  refine ⟨g,observed_left hn x,ha,fun T hT => ⟨(h x hx T hT).ac hT.le,hd T hT⟩,
    fun hz t ht => (ha t ht).trans (by rw [show f 0 = 0 from hz,zero_mul]),?_⟩
  intro hz
  have hnz (t : ℝ) (ht : 0 ≤ t) : f t ≠ 0 := by
    rw [ha t ht]
    exact mul_ne_zero hz (Real.exp_pos _).ne'
  refine ⟨hnz,fun T hT => ?_⟩
  filter_upwards [ae_closed T,hd T hT] with t ht ht'
  have hh := ht'.log (hnz t ht.1)
  rw [show g t * f t / 6 / f t = g t / 6 by field_simp [hnz t ht.1]] at hh
  simp only [Real.log_abs]
  exact hh

end Kdv.Proof.SturmTheory
