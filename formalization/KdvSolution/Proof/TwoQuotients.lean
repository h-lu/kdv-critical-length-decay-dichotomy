module

public import KdvSolution.Proof.CorrectionBalance

/-!
# Application of the residue disk argument to each pair of quotients
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

lemma Dependent.mul {E : Curve} {P R : E.Pt} (h : Dependent P R) (n : ℕ) :
    Dependent (n • P) (n • R) := by
  obtain ⟨k,j,hk,he⟩ := h
  exact ⟨k,j,hk,he.mul n⟩

lemma exclude_from_table {E F : Curve} [E.W.IsElliptic] [F.W.IsElliptic]
    {P R : E.Pt} {Q S : F.Pt} {U V A B : Lift} {a : ℚ} {f : ℤ}
    {c d r s i j k l : ℕ} (he : Integral E) (hf : Integral F)
    (hp : Rep P U) (hq : Rep Q V) (hr : Rep R A) (hs : Rep S B)
    (h₁ : Dependent P R) (h₂ : Dependent Q S)
    (ha : PU 5 a) (hd : 2 ≤ f) (hu : Close f U (a • origin)) (hz : Val 5 f U.2)
    (hv : Close f V (a • B)) (hj : High 5 1 (F.J (F.T B)))
    (hA : Ref E A (cost r s) 11) (hB : Ref F B (cost k l) 6)
    (hc : Correction E U (cost c d)) (hi : Correction F V (cost i j))
    (hR : Correction E A (cost r s)) (hS : Correction F B (cost k l))
    (hlink : (cost i j)^81 = (cost c d)^81*(cost k l)^81*1 ∨
      Near 5 2 ((cost i j)^81)
        ((cost c d)^81*(cost k l)^81*(nine E A (cost r s)).b^2)) : False := by
  obtain ⟨hx,hx',hvx⟩ := first_nine he.good (by omega) ha hu hz hp
  obtain ⟨hy,hy',hvy⟩ := second_nine hf.good (by omega) ha hv hB hj
  refine Disk.exclude (d := 2) (f := f) ?_ he hf (hc.nine he hp hx (cost_near ..)) (hA.at_nine he hr hR)
    (hi.nine hf hq hy (cost_near ..)) (hB.at_nine hf hs hS) (h₁.mul 9) (h₂.mul 9)
  refine ⟨le_rfl,hd,hvx,hA.chart,hB.chart,hvy,hA.first,hB.second,?_⟩
  rcases hlink with h|h
  · exact .inl (balance (by omega : 0 < f) (ha.pow 81) hx' hy' hB.x
      ((cost_unit c d).pow 81) ((cost_unit i j).pow 81) ((cost_unit k l).pow 81)
      (by rw [h]; exact .refl ..))
  · exact .inr (balance (by decide : (0:ℤ) < 2) (ha.pow 81) (hx'.down hd) (hy'.down hd) hB.x
      ((cost_unit c d).pow 81) ((cost_unit i j).pow 81) ((cost_unit k l).pow 81) h)

variable {m n : ℚ} {e : ℤ}

lemma Input.exclude2 (h : Input m n e) {P R : A2.Pt} {Q S : B2.Pt}
    (hp : Rep P (ua2 m n)) (hq : Rep Q (ub2 m n)) (hr : Rep R ra2) (hs : Rep S rb2)
    (h₁ : Dependent P R) (h₂ : Dependent Q S) : False := by
  obtain ⟨hu,hv,_⟩ := input_close h
  have hn : Val 5 (2*e) (n^2) := by simpa using h.val.pow 2
  exact exclude_from_table intA2 intB2 hp hq hr hs h₁ h₂ (h.five.pow 2)
    (by have := h.depth; omega) hu (hn.left (four_p (by decide))) hv refB2_J
    dataA2 dataB2 (h.ua2_corr hp) (h.ub2_corr hq) (ra2_corr hr) (rb2_corr hs) (.inl (costs_two _))

lemma Input.exclude3 (h : Input m n e) (hpar : Parity m n) {P R : A3.Pt} {Q S : B3.Pt}
    (hp : Rep P (ua3 m n)) (hq : Rep Q (ub3 m n)) (hr : Rep R ra3) (hs : Rep S rb3)
    (h₁ : Dependent P R) (h₂ : Dependent Q S) : False := by
  obtain ⟨_,_,hu,hv⟩ := input_close h
  have hn : Val 5 (2*e) (n^2) := by simpa using h.val.pow 2
  obtain ⟨a,b,hc,hi,hcase⟩ := h.corr3 hpar hp hq
  refine exclude_from_table intA3 intB3 hp hq hr hs h₁ h₂ (h.five.pow 2)
    (by have := h.depth; omega) hu hn hv refB3_J
    dataA3 dataB3 hc hi (ra3_corr hr) (rb3_corr hs) ?_
  rcases hcase with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl costs_three
  · exact .inr (odd_balance dataA3.res)

end Kdv.Proof.Kummer
