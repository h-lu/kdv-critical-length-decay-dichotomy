module

public import KdvSolution.Proof.Delta

/-!
# Combining the exhaustion and lower bounds in each row
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Ball


variable {N : ℕ} {a : Pair} {l u : ℤ} {b : ℝ}

def Pass (N : ℕ) (b : ℝ) (a : Pair) : Prop :=
  (∃ l u, Verified N a l u) ∧ b < tested N a

def Row (N m : ℕ) (b : ℝ) : Prop :=
  Critical N ∧ (positive N).card = m ∧ DoubleTest N ∧ ∀ a ∈ positive N, b < tested N a

theorem Verified.pass (h : Verified N a l u) (hne : N ≠ 11419)
    (hl : b*T < (l:ℝ)) : Pass N b a := by
  refine ⟨⟨l,u,h⟩,?_⟩
  rw [tested, ite_eq_right hne]
  apply lt_of_mul_lt_mul_right _ Tpos.le
  rw [mul_comm _ (T:ℝ)] at hl
  rw [mul_comm,mul_comm _ (T:ℝ)]
  exact hl.trans h.lower

theorem pass_exc (h : Verified 11419 a l u) {c : ℝ}
    (he : δ 11419 a ∈ Ioo b c) (hb : (0.00016:ℝ) < b) :
    Pass 11419 0.00016 a :=
  ⟨⟨_,_,h⟩,by rw [tested,ite_eq_left rfl]; exact hb.trans he.1⟩

theorem row_of {s : Finset Pair} {m : ℕ} (hs : positive N ⊆ s)
    (hc : s.card = m) (hm : 0 < m) (hw : ∀ a ∈ s, Pass N b a) : Row N m b := by
  have he : positive N = s := by
    refine Finset.Subset.antisymm hs ?_
    intro a ha
    obtain ⟨l,u,h⟩ := (hw a ha).1
    exact h.mem
  have hpos : (positive N).card = m := by rw [he,hc]
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (positive N).card by rw [hpos]; exact hm)
  refine ⟨⟨a,(Finset.mem_filter.mp ha).1⟩,hpos,?_,fun c h => (hw c (hs h)).2⟩
  intro c h
  obtain ⟨l,u,hv⟩ := (hw c (hs h)).1
  exact hv.passes

end Kdv.Proof.Ball
