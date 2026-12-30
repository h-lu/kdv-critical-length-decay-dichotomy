module

public import KdvSolution.Proof.ReferenceComputations

/-!
# Local conditions for both pairs of reference points
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

structure Ref (E : Curve) (U : Lift) (C n : ℚ) : Prop where
  whole : Whole U
  x : PU 5 (E.N U).1
  z : Val 5 2 (E.N U).2
  res : Near 5 2 (nine E U C).b n

variable {E : Curve} {U : Lift} {x z C n : ℚ}

lemma make_ref (h : Whole U) (hc : PU 5 C) (hu : PU 5 x) (hv : Val 5 2 z)
    (he : Close 3 (E.N U) (x,z)) (hr : Near 5 2 (x^36) (n*C^81)) : Ref E U C n := by
  have hx := he.x.unit hu (by decide)
  have hz := hv.near he.z (by decide)
  refine ⟨h,hx,hz,?_⟩
  have hh := (he.x.pow hx.reg hu.reg 36).down (by decide : (2:ℤ)≤3)
  have hn := (hh.trans hr).divide (hc.pow 81)
  rwa [mul_div_cancel_right₀ _ (hc.pow 81).ne] at hn

lemma dataA2 : Ref A2 ra2 (cost 0 0) 11 := by
  apply make_ref _ (cost_unit ..) _ _ refA2 nearA2
  · exact ⟨Reg.one _,Reg.one _⟩
  · exact PU.of_nat (n := 14) (by decide)
  · have h := five_sq.right (show PU 5 4 from PU.of_nat (n := 4) (by decide))
    norm_num at h
    exact h

lemma dataB2 : Ref B2 rb2 (cost 0 6) 6 :=
  make_ref ⟨unit3.neg.reg,Reg.num _ 4⟩ (cost_unit ..)
    (PU.of_nat (n := 14) (by decide)) five_sq refB2 nearB2

lemma dataA3 : Ref A3 ra3 (cost 24 0) 11 :=
  make_ref ⟨Reg.num _ 4,Reg.one _⟩ (cost_unit ..)
    (PU.of_nat (n := 21) (by decide)) five_sq refA3 nearA3

lemma dataB3 : Ref B3 rb3 (cost 26 0) 6 :=
  make_ref ⟨(Reg.num _ 8).neg,Reg.one _⟩ (cost_unit ..)
    (PU.of_nat (n := 104) (by decide)) five_sq refB3 nearB3

lemma Ref.chart (h : Ref E U C n) : Val 5 2 (nine E U C).u := h.z.divide h.x

lemma Ref.first (h : Ref E U C 11) : Val 5 1 ((nine E U C).b-1) := by
  have hv : Val 5 1 (11-1) := by
    convert (Val.prime 5).right unit2 using 1
    norm_num
  exact h.res.sub_val hv (by decide)

lemma Ref.second (h : Ref E U C 6) : Val 5 1 ((nine E U C).b-1) := by
  have hv : Val 5 1 (6-1) := by
    convert (Val.prime 5) using 1
    norm_num
  exact h.res.sub_val hv (by decide)

lemma Ref.at_nine [E.W.IsElliptic] {P : E.Pt} {a b : ℕ} (h : Ref E U (cost a b) n)
    (he : Integral E) (hr : Rep P U) (hc : Correction E U (cost a b)) :
    At (9 • P) (nine E U (cost a b)) := hc.nine he hr h.x (cost_near a b)

end Kdv.Proof.Kummer
