module

public import KdvSolution.Proof.QuadraticTrace
public import KdvSolution.Proof.Harmonics

/-!
# Uniqueness of the left trace including resonance, and reflection of frequencies
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {a b : Pair} {p σ : ℝ}

theorem sums_neg (hs : σ ∈ sums N) : -σ ∈ sums N := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  simpa only [sumFreq,freq_swap,neg_add] using sum_mem (swap_signed ha) (swap_signed hb)

theorem boundary_value (h : Critical N) (hs : σ ∈ sums N) {u v w : ℝ → ℂ}
    (hb : Boundary N σ (phase N σ) u v w) : v 0 = Γ N σ := by
  obtain ⟨u',v',w',hb',he⟩ := gamma_boundary h hs
  have hg : System (len N) σ u v w := hb.2.2.2
  have hk := hg.sub (u':=u') (v':=v') (w':=w') hb'.2.2.2
  have hc : ContinuousOn (u-u') (Icc 0 (len N)) := fun x hx => (hk x hx).1.continuousWithinAt
  have ht := hk.graph (mem2_closed hc).coeFn_toLp
    (by rw [Pi.sub_apply,hb.1,hb'.1,sub_self])
    (by rw [Pi.sub_apply,hb.2.1,hb'.2.1,sub_self])
    (by rw [Pi.sub_apply,hb.2.2.1,hb'.2.2.1,sub_self]) (len_pos h)
  have hm := graph_trace (len_pos h) ht (Tone.graph (len_pos h) (p:=σ) ⟨_,ht⟩)
  rw [Pi.sub_apply,he] at hm
  exact sub_eq_zero.mp hm

theorem test_gamma (h : Critical N) (test : DoubleTest N) (ha : a ∈ positive N) :
    Γ N (2 * freq N a) ≠ 0 := by
  obtain ⟨u,v,w,hb,hv⟩ := test a ha
  norm_num only [Nat.cast_ofNat] at hb
  rw [phase_double h (Finset.mem_filter.mp ha).1] at hb
  have hs : 2 * freq N a ∈ sums N := by rw [two_mul]; exact sum_mem (pos_signed ha) (pos_signed ha)
  exact (boundary_value h hs hb) ▸ hv

theorem gamma_conj (h : Critical N) (hs : σ ∈ sums N) : Γ N (-σ) = conj (Γ N σ) := by
  obtain ⟨u,v,w,hb,he⟩ := gamma_boundary h hs
  rw [← he]
  symm
  apply boundary_value h (sums_neg hs) (u:=fun t => conj (u t))
    (v:=fun t => conj (v t)) (w:=fun t => conj (w t))
  refine ⟨by simp [hb.1],?_,by simp [hb.2.2.1],?_⟩
  · change conj (u (len N)) = _
    rw [hb.2.1,map_neg,phase,phase,← Complex.exp_conj]
    simp [map_ofNat]
    congr 1
    ring
  intro x hx
  obtain ⟨hu,hv,hw⟩ := hb.2.2.2 x hx
  have dc := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x:=w x)
  refine ⟨Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt _ hu,
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt _ hv,
    (dc.comp_hasDerivWithinAt _ hw).congr_deriv ?_⟩
  change conj (_ - _) = _
  simp

end Kdv.Proof
