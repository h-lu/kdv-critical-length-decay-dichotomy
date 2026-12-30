module

public import KdvSolution.Proof.CorrectionThree

/-!
# Ninth multiples in homogeneous coordinates and congruences of the inputs
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

def Curve.N (E : Curve) (U : Lift) := E.T (E.T U)
def nine (E : Curve) (U : Lift) (C : ℚ) := coord (E.N U) (C^81)

structure Close (i : ℤ) (U V : Lift) : Prop where
  x : Near 5 i U.1 V.1
  z : Near 5 i U.2 V.2

structure Whole (U : Lift) : Prop where
  x : Reg 5 U.1
  z : Reg 5 U.2

variable {E : Curve} {P : E.Pt} {U V : Lift} {i : ℤ} {a : ℚ}

lemma Rep.nine (h : Rep P U) : Rep (9 • P) (E.N U) := by
  have he := h.tri.tri
  rw [← mul_smul] at he
  exact he

lemma Correction.nine [E.W.IsElliptic] (h : Correction E U a) (hi : Integral E)
    (hr : Rep P U) (hx : PU 5 (E.N U).1) (ha : Near 5 1 a 1) :
    At (9 • P) (Kummer.nine E U a) := by
  have hh := (h.tri hi hr).tri hi hr.tri
  rw [← pow_mul] at hh
  exact ⟨_,_,hr.nine,hh,hx,ha.pow_one (by decide) 81,rfl⟩

lemma Curve.N_origin (E : Curve) : E.N origin = origin := by
  have h : E.T origin = origin := by
    ext <;> simp [Curve.T,Curve.J,Curve.F,Curve.Fx,origin]; ring
  rw [Curve.N,h,h]

lemma Curve.T_scale (E : Curve) (U : Lift) (a : ℚ) : E.T (a • U) = (a^9) • E.T U := by
  have hf : E.F (a • U) = a^3*E.F U := by simp [Curve.F]; ring
  have hd : E.Fx (a • U) = a^2*E.Fx U := by simp [Curve.Fx]; ring
  have hj : E.J (a • U) = a^4*E.J U := by simp [Curve.J,hf,hd]; ring
  ext <;> simp [Curve.T,hf,hd,hj] <;> ring

lemma Curve.N_scale (E : Curve) (U : Lift) (a : ℚ) : E.N (a • U) = (a^81) • E.N U := by
  rw [Curve.N,Curve.T_scale,Curve.T_scale,← pow_mul]
  rfl

lemma Whole.scale (h : Whole U) (ha : Reg 5 a) : Whole (a • U) :=
  ⟨ha.mul h.x,ha.mul h.z⟩

lemma Close.whole (h : Close i U V) (hi : 0 ≤ i) (hv : Whole V) : Whole U :=
  ⟨h.x.reg hv.x hi,h.z.reg hv.z hi⟩

lemma Whole.eval (h : Whole U) (hg : Good 5 E) :
    Reg 5 (E.F U) ∧ Reg 5 (E.Fx U) ∧ Reg 5 (E.J U) := by
  obtain ⟨hx,hz⟩ := h
  obtain ⟨ha,hb,hc⟩ := hg
  have hf : Reg 5 (E.F U) := by unfold Curve.F; solve_reg
  have hd : Reg 5 (E.Fx U) := by unfold Curve.Fx; solve_reg
  exact ⟨hf,hd,by unfold Curve.J; solve_reg⟩

lemma Whole.T (h : Whole U) (hg : Good 5 E) : Whole (E.T U) := by
  obtain ⟨hf,hd,hj⟩ := h.eval hg
  obtain ⟨hx,hz⟩ := h
  constructor <;> dsimp [Curve.T] <;> solve_reg

scoped macro "near_poly" : tactic => `(tactic|
  (repeat' with_reducible (first
    | assumption
    | apply Near.refl
    | apply Near.add
    | apply Near.sub
    | apply Near.mul
    | apply Near.pow
    | apply Near.neg)) <;> solve_reg)

lemma Close.eval (h : Close i U V) (hi : 0 ≤ i) (hv : Whole V) (hg : Good 5 E) :
    Near 5 i (E.F U) (E.F V) ∧ Near 5 i (E.Fx U) (E.Fx V) ∧ Near 5 i (E.J U) (E.J V) := by
  obtain ⟨hu,hu'⟩ := h.whole hi hv
  obtain ⟨huF,huD,_⟩ := (h.whole hi hv).eval hg
  obtain ⟨hvF,hvD,_⟩ := hv.eval hg
  obtain ⟨hx,hz⟩ := h
  obtain ⟨hv,hv'⟩ := hv
  obtain ⟨ha,hb,hc⟩ := hg
  have hf : Near 5 i (E.F U) (E.F V) := by unfold Curve.F; near_poly
  have hd : Near 5 i (E.Fx U) (E.Fx V) := by unfold Curve.Fx; near_poly
  exact ⟨hf,hd,by unfold Curve.J; near_poly⟩

lemma Close.T (h : Close i U V) (hi : 0 ≤ i) (hv : Whole V) (hg : Good 5 E) :
    Close i (E.T U) (E.T V) := by
  obtain ⟨hf,hd,hj⟩ := h.eval hi hv hg
  obtain ⟨huF,huD,huJ⟩ := (h.whole hi hv).eval hg
  obtain ⟨hvF,hvD,hvJ⟩ := hv.eval hg
  obtain ⟨hu,hu'⟩ := h.whole hi hv
  obtain ⟨hv,hv'⟩ := hv
  obtain ⟨hx,hz⟩ := h
  constructor <;> dsimp [Curve.T] <;> near_poly

lemma Close.N (h : Close i U V) (hi : 0 ≤ i) (hv : Whole V) (hg : Good 5 E) :
    Close i (E.N U) (E.N V) :=
  (h.T hi hv hg).T hi (hv.T hg) hg

end Kdv.Proof.Kummer
