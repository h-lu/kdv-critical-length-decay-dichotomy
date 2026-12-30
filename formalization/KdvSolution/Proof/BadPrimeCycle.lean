module

public import KdvSolution.Proof.BadPrimeRows

/-!
# Exact indices for stationary and periodic local transitions
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

variable {U : Lift}

lemma codeB2 (h : Row 3 1 0 0 U) : Code 3 B2 U 6 := by
  refine cycle_code (R := fun V t => Row 3 1 0 0 V ∧ t = 6) (B := 6) ⟨h,rfl⟩ ?_ ?_
  · rintro V t ⟨hv,rfl⟩
    exact ⟨hv.prim,le_rfl⟩
  · rintro V t ⟨hv,rfl⟩
    obtain ⟨q,W,hq,hw,he⟩ := rowB2 hv
    exact ⟨2,6,rfl,q,W,hq,⟨hw,rfl⟩,he⟩

lemma codeA3 (h : Row 2 2 2 1 U) : Code 2 A3 U 24 := by
  refine cycle_code (R := fun V t => Row 2 2 2 1 V ∧ t = 24) (B := 24) ⟨h,rfl⟩ ?_ ?_
  · rintro V t ⟨hv,rfl⟩
    exact ⟨hv.prim,le_rfl⟩
  · rintro V t ⟨hv,rfl⟩
    obtain ⟨q,W,hq,hw,he⟩ := rowA3 hv
    exact ⟨8,24,rfl,q,W,hq,⟨hw,rfl⟩,he⟩

lemma codeB3 {t : ℕ} (h : (Row 2 3 0 0 U ∧ t = 26) ∨ (Row 2 4 0 0 U ∧ t = 32) ∨
    (Row 2 5 2 (-1) U ∧ t = 38)) : Code 2 B3 U t := by
  refine cycle_code (R := fun V j => (Row 2 3 0 0 V ∧ j = 26) ∨
    (Row 2 4 0 0 V ∧ j = 32) ∨ (Row 2 5 2 (-1) V ∧ j = 38)) (B := 38) h ?_ ?_
  · rintro V t (⟨hv,rfl⟩|⟨hv,rfl⟩|⟨hv,rfl⟩) <;> exact ⟨hv.prim,by decide⟩
  · rintro V t (⟨hv,rfl⟩|⟨hv,rfl⟩|⟨hv,rfl⟩)
    · obtain ⟨q,W,hq,hw,he⟩ := rowB33 hv
      exact ⟨8,32,rfl,q,W,hq,.inr (.inl ⟨hw,rfl⟩),he⟩
    · obtain ⟨q,W,hq,hw,he⟩ := rowB34 hv
      exact ⟨10,38,rfl,q,W,hq,.inr (.inr ⟨hw,rfl⟩),he⟩
    · obtain ⟨q,W,hq,hw,he⟩ := rowB35 hv
      exact ⟨14,26,rfl,q,W,hq,.inl ⟨hw,rfl⟩,he⟩

lemma two_first {E : Curve} (h : Integral E) (he : E.b^2-4*E.a*E.c=0)
    (hx : PU 2 U.1) (hz : Reg 2 U.2) : Code 2 E U 0 := by
  have hg := h 2 (by decide)
  have h2 : High 2 1 2 := (Val.prime 2).high
  refine unit_first hg (h2.right hg.b) ?_ he hx hz
  rw [show (8:ℚ)=2*4 by norm_num]
  exact (h2.right (by solve_reg)).right hg.c

lemma threeA2 (hx : PU 3 U.1) (hz : Reg 3 U.2) : Code 3 A2 U 0 := by
  have ht : High 3 1 3 := (Val.prime 3).high
  apply unit_first (intA2 3 (by decide)) _ _ (by norm_num [A2]) hx hz
  · convert ht.right (show Reg 3 36 by solve_reg) using 1; norm_num [A2]
  · convert ht.right (show Reg 3 (-72) by solve_reg) using 1; norm_num [A2]

lemma threeA3 (hx : PU 3 U.1) (hz : Reg 3 U.2) : Code 3 A3 U 0 := by
  have ht : High 3 1 3 := (Val.prime 3).high
  apply unit_first (intA3 3 (by decide)) _ _ (by norm_num [A3]) hx hz
  · convert ht.right (show Reg 3 1296 by solve_reg) using 1; norm_num [A3]
  · convert ht.right (show Reg 3 (-10368) by solve_reg) using 1; norm_num [A3]

lemma threeB3 (hx : PU 3 U.1) (hz : Reg 3 U.2) : Code 3 B3 U 0 := by
  have ht : High 3 1 3 := (Val.prime 3).high
  apply unit_first (intB3 3 (by decide)) _ _ (by norm_num [B3]) hx hz
  · convert ht.right (show Reg 3 1152 by solve_reg) using 1; norm_num [B3]
  · convert ht.right (show Reg 3 24576 by solve_reg) using 1; norm_num [B3]

end Kdv.Proof.Kummer
