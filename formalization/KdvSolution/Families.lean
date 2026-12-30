module

public import KdvSpec
public import KdvSolution.Proof.InertPrimes
public import KdvSolution.Main
public import KdvSolution.Direct
public import KdvSolution.Bases

/-!
# Unconditional applications of the fixed-length criterion
Haibo Lu, A sharp decay dichotomy for the Korteweg–de Vries equation at critical lengths.
Source revision 59d85fd7f6fe5fdc0cce71a5ebc0c2f0d336cfde.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv

/-- Corollary 1.2(1). No positive frequency at a purely diagonal length. -/
theorem stationary_only (N : ℕ) (hN : Critical N) (h : ∀ a ∈ pairs N, a.1 = a.2) :
    positive N = ∅ ∧ dim N = 1 ∧ DoubleTest N ∧ Dichotomy N := by
  have hp : positive N = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨ha',hlt⟩ := Finset.mem_filter.mp ha
    exact hlt.ne (h a ha').symm
  have ht : DoubleTest N := by simp [DoubleTest,hp]
  refine ⟨hp,?_,ht,fixed_length N hN ht⟩
  rw [Proof.dim_eq,Finset.card_eq_one]
  obtain ⟨a,ha⟩ := hN
  refine ⟨a,Finset.ext fun b => ?_⟩
  rw [Finset.mem_singleton]
  exact ⟨fun hb => Proof.diagonal_unique hb ha (h _ hb) (h _ ha),fun h => h.symm ▸ ha⟩

/-- Corollary 1.2(2). All twelve lengths, not a selection of modes. -/
theorem twelve_lengths :
    twelve.card = 12 ∧ (∑ N ∈ twelve, (positive N).card) = 33 ∧
    ∀ N ∈ twelve, Critical N ∧ DoubleTest N ∧ Dichotomy N := by
  have he : twelve = table.image Prod.fst := by
    simp only [twelve,table,Finset.image_insert,Finset.image_singleton]
  obtain ⟨hc,hs,hr⟩ := table_bounds
  rw [he]
  refine ⟨hc,?_,?_⟩
  · have hi : Set.InjOn Prod.fst (table : Set (ℕ × ℕ × ℝ)) := by
      apply Finset.card_image_iff.mp
      rw [hc]
      norm_num [table,Finset.card_insert_of_notMem]
    rw [Finset.sum_image hi,← hs]
    exact Finset.sum_congr rfl fun r h => (hr r h).2.1
  rintro N hN
  obtain ⟨r,h,rfl⟩ := Finset.mem_image.mp hN
  obtain ⟨hN',-,ht,-⟩ := hr r h
  exact ⟨hN',ht,fixed_length _ hN' ht⟩

/-- Corollary 1.2(3). The three sequences are chosen separately for each m. -/
theorem infinite_families (m : ℕ) (hm : 1 ≤ m) :
    Family ClassTwo (2*m) ∧
    Family (fun N => ClassThree N ∧ ¬Stationary N) (2*m) ∧
    Family Mixed (2*m+1) := by
  have lift {e n k : ℕ} {kind : ℕ → Prop} (h : PrimeFamily e n kind k) : Family kind k := by
    obtain ⟨p,_,_,hB,_,_,q,hq,hj,-⟩ := h
    let B := e*p^n
    refine ⟨fun j => multiple B (q j),?_,fun j => ?_⟩
    · intro i j hij
      change len (multiple B (q i)) < len (multiple B (q j))
      rw [(hj i).2.2.1,(hj j).2.2.1]
      exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (hq hij)) (Proof.len_pos hB)
    obtain ⟨_,_,_,hp,hΩ,hk,hd,ht⟩ := hj j
    have hc : Critical (multiple B (q j)) := by
      rw [Critical,hp]
      exact Finset.Nonempty.image hB _
    exact ⟨hc,hk,(Proof.dim_eq _).trans hd,hΩ.trans (hj 0).2.2.2.2.1.symm,
      ht,fixed_length _ hc ht⟩
  obtain ⟨h₁,h₂,h₃⟩ := prime_multiples m hm
  exact ⟨lift h₁,lift h₂,lift h₃⟩

/-- Final sentence of Appendix B. Inert primes supply infinitely many one-dimensional cases. -/
theorem stationary_sequence :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∀ j, (q j).Prime ∧ q j % 3 = 2 ∧
      pairs (3 * (q j)^2) = {(q j, q j)} ∧ Dichotomy (3 * (q j)^2) := by
  obtain ⟨q,hq,h⟩ := Proof.inert_sequence
  refine ⟨q,hq,fun j => ?_⟩
  obtain ⟨hp,hm⟩ := h j
  have he : pairs (3 * (q j)^2) = {(q j,q j)} := by
    rw [mul_comm,← multiple,Proof.inert_pairs 3 hp hm,show pairs 3 = {(1,1)} by decide]
    simp [Proof.dilate]
  have hc : Critical (3 * (q j)^2) := by simp [Critical,he]
  refine ⟨hp,hm,he,(stationary_only _ hc ?_).2.2.2⟩
  simp [he]

end Kdv
