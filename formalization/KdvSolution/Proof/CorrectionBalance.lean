module

public import KdvSolution.Proof.NinthCongruence

/-!
# Cancellation of the common scaling and the exceptional residue
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

variable {U V S : Lift} {C D H q a : ℚ} {i : ℤ}

lemma balance (hi : 0 < i) (ha : PU 5 a)
    (hu : Near 5 i U.1 a) (hv : Near 5 i V.1 (a*S.1)) (hs : PU 5 S.1)
    (hc : PU 5 C) (hd : PU 5 D) (hh : PU 5 H)
    (he : Near 5 i D (C*H*q)) : Near 5 i (adj U C*adj S H) (adj V D*q) := by
  have hx := hu.unit ha hi
  have hy := hv.unit (ha.mul hs) hi
  have hxy := (hu.right hs.reg).trans hv.symm
  have hn := hxy.pow (hx.mul hs).reg hy.reg 36
  have hm := (hn.right hd.reg).trans (he.left (hy.reg.pow 36))
  have ht := hm.divide ((hc.mul hh).mul hd)
  unfold adj
  have := hc.ne
  have := hd.ne
  have := hh.ne
  convert ht using 1 <;> field_simp

lemma odd_balance {X : Coordinates} (hx : Near 5 2 X.b 11) :
    Near 5 2 ((cost 38 0)^81) (((cost 24 0)^81*(cost 26 0)^81)*X.b^2) := by
  have hu : PU 5 11 := PU.of_nat (n := 11) (by decide)
  have he := hx.symm.pow hu.reg (hx.reg hu.reg (by decide)) 2
  exact odd_ref.trans (he.left (((cost_unit 24 0).reg.pow _).mul ((cost_unit 26 0).reg.pow _)))

lemma costs_two (s : ℕ) : (cost s 6)^81 = (cost s 0)^81*(cost 0 6)^81*1 := by
  simp [cost,mul_pow]

lemma costs_three : (cost 26 0)^81 = (cost 0 0)^81*(cost 26 0)^81*1 := by
  simp [cost]

lemma input_close {m n : ℚ} {e : ℤ} (h : Input m n e) :
    Close (2*e) (ua2 m n) (m^2 • origin) ∧ Close (2*e) (ub2 m n) (m^2 • rb2) ∧
    Close (2*e) (ua3 m n) (m^2 • origin) ∧ Close (2*e) (ub3 m n) (m^2 • rb3) := by
  have hn : High 5 (2*e) (n^2) := by simpa using h.val.high.pow 2
  have hd : Near 5 (2*e) (Dmn m n) (m^2) := (Near.refl ..).plus (hn.left unit3.reg)
  have h₃ := hd.left unit3.neg.reg
  have h₈ := hd.left (eight_p (by decide)).neg.reg
  have h₄ := (hn.left (Reg.num 5 4)).near
  rw [mul_comm (-3) (m^2)] at h₃
  rw [mul_comm (-8) (m^2)] at h₈
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · simpa [ua2,origin] using hd
  · simpa [ua2,origin] using h₄
  · exact h₃
  · simp only [ub2,rb2,Prod.smul_snd,smul_eq_mul,mul_comm (4:ℚ)]; exact .refl ..
  · simpa [ua3,origin] using hd
  · simpa [ua3,origin] using hn.near
  · exact h₈
  · simp only [ub3,rb3,Prod.smul_snd,smul_eq_mul,mul_one]; exact .refl ..

end Kdv.Proof.Kummer
