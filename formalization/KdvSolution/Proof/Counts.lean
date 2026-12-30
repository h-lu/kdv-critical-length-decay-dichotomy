module

public import KdvSolution.Proof.Dimension

/-!
# Parity, the diagonal representation, and minimality of the mixed index
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N n : ℕ} {a : Pair}

theorem signed_cases (ha : a ∈ signed N) : a ∈ positive N ∨ a.swap ∈ positive N := by
  obtain ⟨hp,hne⟩ := Finset.mem_filter.mp ha
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inr (Finset.mem_filter.mpr ⟨swap_mem hp,h⟩)
  · exact Or.inl (Finset.mem_filter.mpr ⟨hp,h⟩)

theorem swap_signed (ha : a ∈ signed N) : a.swap ∈ signed N := by
  obtain ⟨hp,hne⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨swap_mem hp,hne.symm⟩

theorem signed_union (N : ℕ) : signed N = positive N ∪ (positive N).image Prod.swap := by
  ext a
  rw [Finset.mem_union,Finset.mem_image]
  constructor
  · intro ha
    exact (signed_cases ha).imp_right (fun h => ⟨_,h,Prod.swap_swap _⟩)
  rintro (h|⟨b,h,rfl⟩)
  · exact pos_signed h
  · exact swap_signed (pos_signed h)

theorem card_signed (N : ℕ) : (signed N).card = 2*(positive N).card := by
  have hd : Disjoint (positive N) ((positive N).image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp hb
    exact pos_not_swap ha hb he.symm
  rw [signed_union,Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _
    Prod.swap_injective,two_mul]

theorem card_pairs (N : ℕ) :
    (pairs N).card = 2*(positive N).card + if Stationary N then 1 else 0 := by
  let s := (pairs N).filter (fun a => a.1=a.2)
  have hc : s.card + (signed N).card = (pairs N).card :=
    Finset.card_filter_add_card_filter_not (fun a : Pair => a.1=a.2)
  have h1 : s.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨ha,ea⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,eb⟩ := Finset.mem_filter.mp hb
    exact diagonal_unique ha hb ea eb
  have hp : 0 < s.card ↔ Stationary N := by
    simp only [Finset.card_pos,s,Finset.Nonempty,Finset.mem_filter,Stationary]
  rw [← hc,card_signed,add_comm]
  split <;> grind

theorem dim_formula (N : ℕ) :
    dim N = 2*(positive N).card + if Stationary N then 1 else 0 := by
  rw [dim_eq,card_pairs]

theorem station_pos_of_odd (ho : Odd (dim N)) (hl : 1 < dim N) :
    Stationary N ∧ (positive N).Nonempty := by
  obtain ⟨k,hk⟩ := ho
  have h := dim_formula N
  rw [← Finset.card_pos]
  split at h <;> grind

theorem pairs_of_single (hn : (n,n) ∈ pairs N) (ha : positive N = {a}) :
    pairs N = {(n,n),a,a.swap} := by
  ext b
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hb
    by_cases h : b.1=b.2
    · exact Or.inl (diagonal_unique hb hn h rfl)
    have hs : b ∈ signed N := Finset.mem_filter.mpr ⟨hb,h⟩
    rw [signed_union,ha,Finset.image_singleton,Finset.mem_union,
      Finset.mem_singleton,Finset.mem_singleton] at hs
    exact Or.inr hs
  have hm : a ∈ positive N := ha.symm ▸ Finset.mem_singleton_self _
  rintro (rfl|rfl|rfl)
  · exact hn
  · exact pos_pair hm
  · exact swap_mem (pos_pair hm)

theorem len_strict : StrictMono len := by
  intro n m h
  unfold len
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity)
    (div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num))) (by positivity)

theorem minimum_mixed (hs : Stationary N) (hp : (positive N).Nonempty) : 147 ≤ N := by
  by_contra! h
  obtain ⟨n,hn,he⟩ := stationary_iff.mp hs
  obtain ⟨⟨k,l⟩,ha⟩ := hp
  have hl : l < k := (Finset.mem_filter.mp ha).2
  obtain ⟨_,hy,h0⟩ := pair_iff.mp (pos_pair ha)
  change k^2 + k*l + l^2 = N at h0
  change 1 ≤ l at hy
  have h1 : n < 7 := by nlinarith
  have h2 : k < 13 := by nlinarith
  have hc : ∀ i : Fin 7, ∀ x y : Fin 13, 1 ≤ y.val → y.val < x.val →
      x.val^2+x.val*y.val+y.val^2 ≠ 3*i.val^2 := by decide +kernel
  exact hc ⟨n,h1⟩ ⟨k,h2⟩ ⟨l,by omega⟩ hy hl (h0.trans he)


theorem one_plane_mixed (hn : 1 ≤ n) (he : N = 3*n^2)
    (ha : positive N = {a}) :
    pairs N = {(n,n),a,a.swap} ∧ Mixed N ∧ dim N = 3 := by
  have hd := (diagonal_mem (N:=N) (n:=n)).mpr ⟨hn,he⟩
  have hs : Stationary N := ⟨(n,n),hd,rfl⟩
  refine ⟨pairs_of_single hd ha,⟨⟨by omega,by rw [ha]; simp⟩,hs⟩,?_⟩
  rw [dim_formula,ite_eq_left hs,ha,Finset.card_singleton]

end Kdv.Proof
