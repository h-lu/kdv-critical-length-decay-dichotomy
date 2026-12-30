module

public import KdvSolution.Proof.ReferenceData

/-!
# The gain of one additional order for the second elliptic coordinate
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

variable {E : Curve} {U V S : Lift} {i : ℤ} {a C : ℚ}

lemma Curve.J_scale (E : Curve) (W : Lift) (x : ℚ) : E.J (x • W) = x^4*E.J W := by
  simp [Curve.J,Curve.F,Curve.Fx]
  ring

lemma Close.extra (h : Close i U V) (hi : 0 < i) (hv : Whole V) (hg : Good 5 E)
    (hj : High 5 1 (E.J V)) : Near 5 (i+1) (E.T U).2 (E.T V).2 := by
  have he := (h.eval hi.le hv hg).2.2
  have hj' := approx_high (he.down (by omega : (1:ℤ) ≤ i)) hj
  have hs : Near 5 (i+1) (E.J U^2) (E.J V^2) := by
    rw [pow_two,pow_two]
    exact he.mul_gain he hj hj'
  have hh : Near 5 (i+1) (U.2*E.J U^2) (V.2*E.J U^2) := by
    rw [Near,← sub_mul]
    exact h.z.high.mul ((hj'.pow 2).down (by decide))
  exact hh.trans (hs.left hv.z)

lemma near_chart (hx : PU 5 U.1) (hy : PU 5 V.1) (hz : High 5 1 V.2)
    (h : Near 5 i U.1 V.1) (he : Near 5 (i+1) U.2 V.2) :
    Near 5 (i+1) (chart U) (chart V) := by
  rw [Near,chart,chart,div_sub_div _ _ hx.ne hy.ne,
    show U.2*V.1-U.1*V.2=(U.2-V.2)*V.1-(U.1-V.1)*V.2 by ring]
  exact ((he.high.right hy.reg).sub (h.high.mul hz)).div (hx.mul hy)

lemma second_nine (he : Good 5 E) (hi : 0 < i) (ha : PU 5 a) (h : Close i V (a • S))
    (hs : Ref E S C 6) (hj : High 5 1 (E.J (E.T S))) :
    PU 5 (E.N V).1 ∧ Near 5 i (E.N V).1 (a^81*(E.N S).1) ∧
    Near 5 (i+1) (chart (E.N V)) (chart (E.N S)) := by
  have hw := hs.whole.scale ha.reg
  have ht := h.T hi.le hw he
  have hJ : High 5 1 (E.J (E.T (a • S))) := by
    rw [E.T_scale,E.J_scale]
    exact hj.left ((ha.reg.pow _).pow _)
  have hz : Near 5 (i+1) (E.N V).2 (E.N (a • S)).2 := ht.extra hi (hw.T he) he hJ
  have hx := (h.N hi.le hw he).x
  rw [E.N_scale] at hx hz
  have hy : PU 5 ((a^81) • E.N S).1 := (ha.pow 81).mul hs.x
  have hz' : High 5 1 ((a^81) • E.N S).2 := (hs.z.high.down (by decide)).left (ha.reg.pow 81)
  have hu := hx.unit hy hi
  exact ⟨hu,hx,by simpa [chart_scale (ha.pow 81).ne] using near_chart hu hy hz' hx hz⟩

lemma first_nine {P : E.Pt} (he : Good 5 E) (hi : 0 < i) (ha : PU 5 a)
    (h : Close i U (a • origin)) (hz : Val 5 i U.2) (hr : Rep P U) :
    PU 5 (E.N U).1 ∧ Near 5 i (E.N U).1 (a^81) ∧ Val 5 i (chart (E.N U)) := by
  have hh : Whole origin := ⟨Reg.one _,Reg.zero _⟩
  have hx := (h.N hi.le (hh.scale ha.reg) he).x
  rw [E.N_scale,E.N_origin] at hx
  simp only [origin,Prod.smul_fst,smul_eq_mul,mul_one] at hx
  refine ⟨hx.unit (ha.pow _) hi,hx,?_⟩
  have hu : PU 5 U.1 := h.x.unit (ha.mul (PU.one _)) hi
  have hv : Val 5 i (chart U) := hz.divide hu
  obtain ⟨m,hm⟩ := hr.orbit
  have hh' := hm.formula he hi hu hv.high 3
  have hx' := hm.unit he hi hu hv.high 3
  rw [hm.three] at hh' hx'
  have ht : Val 5 i (chart (E.T U)) := hh'.2.symm ▸ he.three_val hi hv
  obtain ⟨m',hm'⟩ := hr.tri.orbit
  have hf := (hm'.formula he hi hx' ht.high 3).2
  rw [hm'.three] at hf
  rw [Curve.N,hf]
  exact he.three_val hi ht

end Kdv.Proof.Kummer
