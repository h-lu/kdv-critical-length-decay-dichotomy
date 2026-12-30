module

public import KdvSolution.Proof.ResponseSymmetry

/-!
# Conjugate pairing and collection of all equal-frequency interactions
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {a b : Pair} {p σ : ℝ}

theorem cross_group (h : Critical N) (z : Z N) (s : ℝ) :
    (crossTerm (R s z)).re =
      2 * ∑ a ∈ positive N, (mixedSignal z a * osc (freq N a) s).re := by
  rw [crossTerm,signed_sum,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hm := pos_signed ha
  have he : (c (R s z):ℂ) * amplitude (R s z) a * mixedTrace N a =
      mixedSignal z a * osc (freq N a) s := by
    rw [mixedSignal,amp_R hm,c_rotate h,mixedTrace]
    push_cast
    ring
  have hs : (c (R s z):ℂ) * amplitude (R s z) a.swap * mixedTrace N a.swap =
      conj ((c (R s z):ℂ) * amplitude (R s z) a * mixedTrace N a) := by
    simp [amp_swap,mixedTrace,freq_swap,map_ofNat]
  rw [hs,he,Complex.add_re,Complex.conj_re,two_mul]

theorem osc_group (z : Z N) (s : ℝ) :
    oscTerm (R s z) = ∑ σ ∈ sums N, signal z σ * osc σ s := by
  rw [oscTerm,← Finset.sum_fiberwise_of_maps_to
    (s:=interactions N) (t:=sums N) (g:=sumFreq N) (fun i hi => Finset.mem_image_of_mem _ hi)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [signal,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ h
  obtain ⟨hi,rfl⟩ := Finset.mem_filter.mp h
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hi
  simp only [amp_R ha,amp_R hb,sumFreq,pairTrace,osc_add]
  ring

def reversePair (i : Pair × Pair) : Pair × Pair := (i.1.swap,i.2.swap)

theorem reverse_mem {i : Pair × Pair}
    (hi : i ∈ (interactions N).filter (fun i => sumFreq N i = σ)) :
    reversePair i ∈ (interactions N).filter (fun i => sumFreq N i = -σ) := by
  obtain ⟨hj,rfl⟩ := Finset.mem_filter.mp hi
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨swap_signed ha,swap_signed hb⟩,
    by simp [reversePair,sumFreq,freq_swap,add_comm]⟩

theorem signal_conj (h : Critical N) (z : Z N) (hs : σ ∈ sums N) :
    signal z (-σ) = conj (signal z σ) := by
  rw [signal,signal,gamma_conj h hs,map_mul,map_div₀,map_ofNat,map_sum]
  congr 1
  symm
  apply Finset.sum_bij' (fun i _ => reversePair i) (fun i _ => reversePair i)
    (fun _ hi => reverse_mem hi) (fun _ hi => by simpa only [neg_neg] using reverse_mem hi)
    (fun _ _ => rfl) (fun _ _ => rfl)
  rintro ⟨a,b⟩ hi
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hi).1
  simp [reversePair,amp_swap,d_swap ha,d_swap hb]

theorem sum_both_signs (N : ℕ) (f : ℝ → ℝ)
    (h0 : f 0 = 0) (hs : ∀ σ ∈ sums N, f (-σ) = f σ) :
    ∑ σ ∈ sums N, f σ = 2 * ∑ σ ∈ sums N with 0 < σ, f σ := by
  rw [← Finset.sum_filter_add_sum_filter_not (sums N) (fun p => 0 < p),two_mul]
  congr 1
  let t := (sums N).filter (fun p => p < 0)
  have ht : ∑ p ∈ t, f p = ∑ p ∈ sums N with ¬0 < p, f p := by
    apply Finset.sum_subset
    · intro p hp
      exact Finset.mem_filter.mpr ((Finset.mem_filter.mp hp).imp_right (fun h => not_lt.mpr h.le))
    intro p hp hn
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hp
    have he := le_antisymm (not_lt.mp hb)
      (not_lt.mp (fun he => hn (Finset.mem_filter.mpr ⟨ha,he⟩)))
    rw [he,h0]
  rw [← ht]
  exact Finset.sum_bij' (fun p _ => -p) (fun p _ => -p)
    (fun p hp => by
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨sums_neg ha,neg_pos.mpr hb⟩)
    (fun p hp => by
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨sums_neg ha,neg_lt_zero.mpr hb⟩)
    (fun p _ => neg_neg p) (fun p _ => neg_neg p)
    (fun p hp => (hs p (Finset.mem_filter.mp hp).1).symm)

theorem NormalForm.harmonics_eq (q : NormalForm N) (z : Z N) (s : ℝ) :
    G q.m z s = harmonics z s := by
  have h := q.crit
  have hc : (statTerm (R s z)).re = -(len N * c z ^ 2) / 2 := by
    rw [statTerm,c_rotate h]
    simp [sq]
    ring
  have he := sum_both_signs N (fun p => (signal z p * osc p s).re)
    (by simp [signal,zero_response (N:=N) (.inl rfl)])
    (fun p hp => by
      rw [signal_conj h z hp,← osc_conj,← map_mul,Complex.conj_re])
  rw [G,(q.trace_formula _).2,fullTerm,Complex.add_re,Complex.add_re,hc,cross_group h,
    osc_group,Complex.re_sum,he]
  rfl

end Kdv.Proof
