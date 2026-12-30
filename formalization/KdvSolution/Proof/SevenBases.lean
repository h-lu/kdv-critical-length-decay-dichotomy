module

public import KdvSolution.Proof.SevenSector
public import KdvSolution.Proof.Counts

/-!
# Exact counts, classes and stationarity from the norm indices
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Bases

variable {e m n N B q : ℕ} {a : Pair} {r : Fin 3 → ℂ} {σ : ℝ}

lemma off_odd (hn : Odd n) : OffEdges (1*7^n) := by
  obtain ⟨k,rfl⟩ := hn
  intro a ha
  have ht := congrArg (Int.castRingHom (ZMod 4)) ha
  simp only [Int.coe_castRingHom] at ht
  push_cast at ht
  rw [one_mul,pow_succ (7:ZMod 4),pow_mul,show (7:ZMod 4)^2=1 by decide,one_pow,one_mul] at ht
  exact (by decide : ∀ x : ZMod 4, x^2 ≠ 7) a ht

lemma off_three (n : ℕ) : OffEdges (3*7^n) := by
  intro a ha
  have ht := congrArg (Int.castRingHom (ZMod 9)) ha
  simp only [Int.coe_castRingHom] at ht
  push_cast at ht
  have he : (3:ZMod 9)*7^n=3 := by
    clear ha ht
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,← mul_assoc,ih]; decide
  rw [he] at ht
  exact (by decide : ∀ x : ZMod 9, x^2 ≠ 3) a ht

lemma base_mod (e n : ℕ) : (e*7^n)%3=e%3 := by
  have h : 7^n%3=1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ,Nat.mul_mod,ih]
  rw [Nat.mul_mod,h,mul_one,Nat.mod_mod]

def KindByCount (e n : ℕ) (kind : ℕ → Prop) :=
  ∀ N, N%3=e%3 → (pairs N).card=n+1 → kind N

lemma kind_two (n : ℕ) : KindByCount 1 n ClassTwo := by
  intro N h hc
  exact ⟨Finset.card_pos.mp (by omega),h⟩

lemma kind_even (hm : 1 ≤ m) :
    KindByCount 3 (2*m-1) (fun N => ClassThree N ∧ ¬Stationary N) := by
  intro N h hc
  rw [card_pairs] at hc
  split at hc
  · omega
  · rename_i hs
    exact ⟨⟨h,Finset.card_pos.mp (by omega)⟩,hs⟩

lemma kind_mixed (hm : 1 ≤ m) : KindByCount 3 (2*m) Mixed := by
  intro N h hc
  rw [card_pairs] at hc
  split at hc
  · rename_i hs
    exact ⟨⟨h,Finset.card_pos.mp (by omega)⟩,hs⟩
  · omega

end Kdv.Proof.Bases
