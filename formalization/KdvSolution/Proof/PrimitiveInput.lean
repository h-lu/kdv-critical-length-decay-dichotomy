module

public import KdvSolution.Proof.BadPrimeCycle

/-!
# Primitive input to the two maps from the discriminant equation
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

structure Input (m n : ℚ) (e : ℤ) : Prop where
  prim : ∀ p : ℕ, p.Prime → Prim p (m,n)
  three : PU 3 m
  five : PU 5 m
  depth : 1 ≤ e
  val : Val 5 e n

def Parity (m n : ℚ) : Prop :=
  (PU 2 m ∧ High 2 1 n) ∨ (PU 2 m ∧ PU 2 n ∧ Near 2 4 (m^2) (n^2))

variable {p : ℕ} [hp : Fact p.Prime] {x y m n : ℚ} {e : ℤ}

lemma Reg.nonunit (h : Reg p x) (hn : ¬PU p x) : High p 1 x := by
  rcases eq_or_ne x 0 with rfl|hx
  · exact .zero ..
  have hh := (reg_iff hx).mp h
  have he : padicValRat p x ≠ 0 := fun h => hn (Val.unit ⟨hx,h⟩)
  exact (high_iff hx).mpr (by omega)

lemma PU.plus (h : PU p x) (hy : High p 1 y) : PU p (x+y) :=
  h.add_small (hy.lt (by decide))

lemma Reg.D (h : Reg p m) (h' : Reg p n) : Reg p (Dmn m n) := by
  unfold Dmn
  solve_reg

lemma PU.D_left (hm : PU p m) (hn : High p 1 n) : PU p (Dmn m n) := by
  exact (hm.pow 2).plus (((hn.pow 2).down (by decide)).left (by solve_reg))

lemma PU.D_right (h3 : PU p 3) (hn : PU p n) (hm : High p 1 m) : PU p (Dmn m n) := by
  rw [Dmn,add_comm]
  exact (h3.mul (hn.pow 2)).plus ((hm.pow 2).down (by decide))

lemma Input.D_three (h : Input m n e) : PU 3 (Dmn m n) := by
  have hu : Reg 3 n := (h.prim _ (by decide : Nat.Prime 3)).snd
  exact (h.three.pow 2).plus ((show High 3 1 3 from (Val.prime 3).high).right (hu.pow 2))

lemma Input.D_five (h : Input m n e) : PU 5 (Dmn m n) :=
  h.five.D_left (h.val.high.down h.depth)

lemma four_val : Val 2 2 4 := by
  have h := (Val.prime 2).pow 2
  norm_num at h
  exact h

lemma PU.odd_sq (h : PU 2 x) : Near 2 3 (x^2) 1 := by
  obtain ⟨j,hj,he⟩ := h.odd.high.exists_mul
  norm_num at he
  rw [sub_eq_iff_eq_add] at he
  have hq : High 2 1 (j*(j+1)) := by
    by_cases hx : PU 2 j
    · have h2 : High 2 1 2 := (Val.prime 2).high
      have he' := hx.odd.high.add h2
      rw [show j-1+2 = j+1 by ring] at he'
      exact he'.left hj
    · exact (hj.nonunit hx).right (hj.add (Reg.one _))
  have h₂ := four_val.high
  rw [he,Near,show (2*j+1)^2-1 = 4*(j*(j+1)) by ring]
  have h₃ := h₂.mul hq
  rw [show (2:ℤ)+1=3 by decide] at h₃
  exact h₃

lemma PU.D_odd (hm : PU 2 m) (hn : PU 2 n) : PU 2 (Dmn m n/4) := by
  have he : Near 2 3 (Dmn m n) 4 := by
    simpa [Dmn,show (1:ℚ)+3=4 by norm_num] using
      hm.odd_sq.add (hn.odd_sq.left (show Reg 2 3 by solve_reg))
  have hv := four_val
  exact (show Val 2 0 (Dmn m n/4) from (hv.near he (by decide)).div hv).unit

lemma PU.D_even (h : Prim 2 (m,n)) (hn : ¬(PU 2 m ∧ PU 2 n)) : PU 2 (Dmn m n) := by
  rcases h.unit with hm|hb
  · exact hm.D_left (h.snd.nonunit (fun he => hn ⟨hm,he⟩))
  · exact PU.D_right (PU.of_nat (n := 3) (by decide)) hb
      (h.fst.nonunit (fun he => hn ⟨he,hb⟩))

lemma Input.clean (h : Input m n e) {a b : ℚ} (ha : PU p a) (hb : PU p b) :
    Prim p (a*Dmn m n,b*n^2) := by
  have hm : Reg p m := (h.prim p hp.out).fst
  have hn : Reg p n := (h.prim p hp.out).snd
  refine ⟨ha.reg.mul (hm.D hn),hb.reg.mul (hn.pow _),?_⟩
  by_cases hu : PU p n
  · exact .inr (hb.mul (hu.pow _))
  have hu' : PU p m := (h.prim p hp.out).unit.resolve_right hu
  exact .inl (ha.mul (hu'.D_left (hn.nonunit hu)))

lemma Input.clean' (h : Input m n e) {a b : ℚ} (ha : PU p a) (hb : PU p b) (h3 : PU p 3) :
    Prim p (a*Dmn m n,b*m^2) := by
  have hm : Reg p m := (h.prim p hp.out).fst
  have hn : Reg p n := (h.prim p hp.out).snd
  refine ⟨ha.reg.mul (hm.D hn),hb.reg.mul (hm.pow _),?_⟩
  by_cases hu : PU p m
  · exact .inr (hb.mul (hu.pow _))
  have hu' : PU p n := (h.prim p hp.out).unit.resolve_left hu
  exact .inl (ha.mul (h3.D_right hu' (hm.nonunit hu)))

end Kdv.Proof.Kummer
