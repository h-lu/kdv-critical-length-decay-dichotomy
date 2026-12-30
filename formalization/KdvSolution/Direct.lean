module

public import KdvSolution.Proof.AllRows

/-!
# Direct estimates for every positive double
The signatures are frozen. See the per-declaration proof inventory for verification status.
Haibo Lu, A sharp decay dichotomy for the Korteweg–de Vries equation at critical lengths.
Source revision 59d85fd7f6fe5fdc0cce71a5ebc0c2f0d336cfde.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv

/-- Table 1 and §9, including the change of observable on the exceptional row. -/
theorem table_bounds :
    (table.image Prod.fst).card = 12 ∧ (∑ r ∈ table, r.2.1) = 33 ∧
    ∀ r ∈ table, Critical r.1 ∧ (positive r.1).card = r.2.1 ∧ DoubleTest r.1 ∧
      ∀ a ∈ positive r.1, r.2.2 < tested r.1 a := by
  refine ⟨?_,?_,?_⟩
  · simp only [table,Finset.image_insert,Finset.image_singleton]
    decide
  · norm_num [table,Finset.sum_insert]
  · intro r hr
    simp only [table,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Proof.Ball.row_7
    · exact Proof.Ball.row_21
    · exact Proof.Ball.row_91
    · exact Proof.Ball.row_93
    · exact Proof.Ball.row_147
    · exact Proof.Ball.row_273
    · exact Proof.Ball.row_7203
    · exact Proof.Ball.row_11419
    · exact Proof.Ball.row_27979
    · exact Proof.Ball.row_40719
    · exact Proof.Ball.row_447811
    · exact Proof.Ball.row_714717675

/-- The two strict enclosures in the paragraph following Method M. -/
theorem exceptional_delta :
    positive 11419 = {(70,53), (77,45)} ∧
    δ 11419 (70,53) ∈ Ioo 0.00016023 0.00016024 ∧
    δ 11419 (77,45) ∈ Ioo 0.00053014 0.00053015 := by
  exact ⟨Proof.Ball.except_positive,Proof.Ball.delta70,Proof.Ball.delta77⟩

end Kdv
