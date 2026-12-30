module

public import KdvSolution.Proof.LocalCongruence

/-!
# Expansion of the addition-and-subtraction map at infinity
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

scoped instance five_prime : Fact (Nat.Prime 5) := ⟨by decide⟩

def Curve.L₁ (E : Curve) (s u : ℚ) : ℚ :=
  -2*E.b - 4*E.c*(s+u)+(E.b^2-4*E.a*E.c)*(s*u)
def Curve.H₁ (E : Curve) (s u : ℚ) : ℚ :=
  4*E.a + 2*E.b*(s+u)+4*E.c*(s*u)
def Curve.L (E : Curve) (s u : ℚ) : ℚ := 1+s*u*E.L₁ s u
def Curve.H (E : Curve) (s u : ℚ) : ℚ := 2*(s+u)+s*u*E.H₁ s u
def Curve.Z (E : Curve) (s u : ℚ) : ℚ :=
  (E.H₁ s u-2*(s+u)*E.L₁ s u)/E.L s u

variable {E : Curve} {s t u v x y : ℚ} {d i j : ℤ}

lemma Curve.quotient (h : E.L s u ≠ 0) :
    E.H s u/E.L s u = 2*(s+u)+s*u*E.Z s u := by
  unfold Curve.Z Curve.H
  field_simp
  unfold Curve.L
  ring

lemma Good.regL₁ (h : Good 5 E) (hs : Reg 5 s) (hu : Reg 5 u) : Reg 5 (E.L₁ s u) := by
  obtain ⟨ha,hb,hc⟩ := h
  unfold Curve.L₁
  solve_reg

lemma Good.regH₁ (h : Good 5 E) (hs : Reg 5 s) (hu : Reg 5 u) : Reg 5 (E.H₁ s u) := by
  obtain ⟨ha,hb,hc⟩ := h
  unfold Curve.H₁
  solve_reg

lemma Good.nearL₁ (h : Good 5 E) (hs : Reg 5 s) (hv : Reg 5 v)
    (hst : Near 5 i s t) (huv : Near 5 i u v) : Near 5 i (E.L₁ s u) (E.L₁ t v) := by
  obtain ⟨ha,hb,hc⟩ := h
  unfold Curve.L₁
  have hm : Near 5 i (s*u) (t*v) := (hst.symm.mul huv.symm hs hv).symm
  exact ((Near.refl ..).sub ((hst.add huv).left (by solve_reg))).add (hm.left (by solve_reg))

lemma Good.nearH₁ (h : Good 5 E) (hs : Reg 5 s) (hv : Reg 5 v)
    (hst : Near 5 i s t) (huv : Near 5 i u v) : Near 5 i (E.H₁ s u) (E.H₁ t v) := by
  obtain ⟨ha,hb,hc⟩ := h
  unfold Curve.H₁
  have hm : Near 5 i (s*u) (t*v) := (hst.symm.mul huv.symm hs hv).symm
  exact ((Near.refl ..).add ((hst.add huv).left (by solve_reg))).add (hm.left (by solve_reg))

lemma Good.closeL (h : Good 5 E) (hd : 0 < d) (hs : High 5 d s) (hu : High 5 d u) :
    Near 5 (d+d) (E.L s u) 1 := by
  exact (Near.refl ..).plus ((hs.mul hu).right (h.regL₁ (hs.reg hd.le) (hu.reg hd.le)))

lemma Good.unitL (h : Good 5 E) (hd : 0 < d) (hs : High 5 d s) (hu : High 5 d u) :
    PU 5 (E.L s u) := (h.closeL hd hs hu).one (by omega)

lemma Good.nearL (h : Good 5 E) (hd : 0 < d)
    (hs : High 5 d s) (hu : High 5 d u) (ht : High 5 d t) (hv : High 5 d v)
    (hst : Near 5 i s t) (huv : Near 5 i u v) : Near 5 (i+d) (E.L s u) (E.L t v) := by
  have hm := hst.mul_gain huv ht hu
  have hl := h.nearL₁ (hs.reg hd.le) (hv.reg hd.le) hst huv
  unfold Curve.L
  apply (Near.refl ..).add
  refine (hm.right (h.regL₁ (hs.reg hd.le) (hu.reg hd.le))).trans ?_
  rw [Near,← mul_sub,mul_comm]
  exact hl.high.mul ((ht.mul hv).down (by omega))

lemma Good.nearZ (h : Good 5 E) (hd : 0 < d)
    (hs : High 5 d s) (hu : High 5 d u) (ht : High 5 d t) (hv : High 5 d v)
    (hst : Near 5 i s t) (huv : Near 5 i u v) : Near 5 i (E.Z s u) (E.Z t v) := by
  have ht' := ht.reg hd.le
  have hv' := hv.reg hd.le
  have hL := h.regL₁ (hs.reg hd.le) (hu.reg hd.le)
  have hL' := h.regL₁ ht' hv'
  have hH' := h.regH₁ ht' hv'
  have hl := h.nearL₁ (hs.reg hd.le) hv' hst huv
  have hh := h.nearH₁ (hs.reg hd.le) hv' hst huv
  have hn := ((hst.add huv).left (show Reg 5 2 by solve_reg)).mul hl (by solve_reg) hL
  exact (hh.sub hn).div ((h.nearL hd hs hu ht hv hst huv).down (by omega))
    (by solve_reg) (h.unitL hd hs hu) (h.unitL hd ht hv)

lemma Good.closeZ (h : Good 5 E) (hd : 0 < d) (hs : High 5 d s) (hu : High 5 d u) :
    Near 5 d (E.Z s u) (4*E.a) := by
  have he := h.nearZ hd hs hu (.zero ..) (.zero ..) hs.near hu.near
  simpa [Curve.Z,Curve.H₁,Curve.L] using he

lemma Good.regZ (h : Good 5 E) (hd : 0 < d) (hs : High 5 d s) (hu : High 5 d u) :
    Reg 5 (E.Z s u) := (h.closeZ hd hs hu).reg ((Reg.num 5 4).mul h.a) hd.le

end Kdv.Proof.Kummer
