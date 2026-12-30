module

public import KdvSolution.Proof.LeadingDouble

/-!
# Strict positivity and single-plane evaluation of the quartic
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {a i : Pair} {z : Z N} {σ : ℝ}

theorem X_nn (h : Critical N) (z : Z N) : 0 ≤ X z := by
  have hl := len_pos h
  unfold X
  positivity

theorem Y_nn (h : Critical N) (z : Z N) (a : Pair) : 0 ≤ Y z a := by
  have hl := len_pos h
  unfold Y
  positivity

theorem double_positive (ha : a ∈ positive N) : 2*freq N a ∈ positiveSums N :=
  Finset.mem_filter.mpr ⟨double_mem (pos_signed ha),mul_pos (by norm_num) (frequency_pos ha)⟩

theorem quartic_pos (h : Critical N) (test : DoubleTest N) (hz : z ≠ 0) : 0 < quartic z := by
  have hc : 0 ≤ ∑ i ∈ positive N, b N i * X z * Y z i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (mul_nonneg (b_range hi).1.le (X_nn h z)) (Y_nn h z i)
  let s := (positive N).filter (fun i => amplitude z i ≠ 0)
  by_cases hs : s.Nonempty
  · obtain ⟨i,hi,hm⟩ := Finset.exists_max_image s (freq N) hs
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hi
    have ha := active_top (z:=z) hp (fun j hj hn => hm j (Finset.mem_filter.mpr ⟨hj,hn⟩))
    have hh : 0 < ∑ σ ∈ positiveSums N, ‖signal z σ‖ ^ 2 := by
      refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨_,double_positive hp,?_⟩
      rw [active_double hp ha]
      exact sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (beta_ne h test hp) (pow_ne_zero _ he)))
    exact add_pos_of_nonneg_of_pos (add_nonneg (by positivity) hc) (mul_pos (by norm_num) hh)
  have hy : ∑ i ∈ positive N, Y z i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have he : amplitude z i = 0 := by
      by_contra hn
      exact hs ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩⟩
    simp [Y,he]
  have hx := modal_energy h z
  rw [hy,add_zero] at hx
  have hp : 0 < X z := hx ▸ sq_pos_of_pos (norm_pos_iff.mpr hz)
  unfold quartic
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by positivity) hc)
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem plane_active (hz : OnPlane a z) (hi : i ∈ signed N) (he : amplitude z i ≠ 0) :
    freq N i = freq N a ∨ freq N i = -freq N a := by
  rcases signed_cases hi with h|h
  · have ei : i = a := Classical.byContradiction fun hn => he (hz i h hn)
    exact Or.inl (congrArg _ ei)
  have ei : i.swap = a := by
    by_contra hn
    have hh := hz _ h hn
    rw [amp_swap,map_eq_zero] at hh
    exact he hh
  rw [← ei,freq_swap,neg_neg]
  exact Or.inr rfl

theorem plane_other (ha : a ∈ positive N) (hz : OnPlane a z)
    (hp : 0 < σ) (he : σ ≠ 2*freq N a) : signal z σ = 0 := by
  rw [signal]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ hij
  obtain ⟨hh,hf⟩ := Finset.mem_filter.mp hij
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hh
  change freq N i + freq N j = σ at hf
  by_cases hx : amplitude z i = 0
  · simp [hx]
  by_cases hy : amplitude z j = 0
  · simp [hy]
  have hpa := frequency_pos ha
  rcases plane_active hz hi hx with hi'|hi' <;> rcases plane_active hz hj hy with hj'|hj'
  · exact (he (by linarith)).elim
  all_goals exfalso; linarith

theorem plane_quartic (h : Critical N) (ha : a ∈ positive N) (hz : OnPlane a z) :
    quartic z = X z ^ 2 / 9 + b N a * X z * Y z a + δ N a * Y z a ^ 2 := by
  have hm : TopActive z a := active_top ha (fun i hi hn => by
    have he : i = a := Classical.byContradiction fun hne => hn (hz i hi hne)
    rw [he])
  have hy (i : Pair) (hi : i ∈ positive N) (he : i ≠ a) :
      b N i * X z * Y z i = 0 := by simp [Y,hz _ hi he]
  have hs (σ : ℝ) (hp : σ ∈ positiveSums N) (he : σ ≠ 2*freq N a) : ‖signal z σ‖ ^ 2 = 0 := by
    simp [plane_other ha hz (Finset.mem_filter.mp hp).2 he]
  rw [quartic,Finset.sum_eq_single_of_mem _ ha hy,Finset.sum_eq_single_of_mem _ (double_positive ha) hs,
    active_double ha hm,double_weight h]
  norm_num

end Kdv.Proof
