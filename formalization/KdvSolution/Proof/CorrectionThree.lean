module

public import KdvSolution.Proof.CorrectionTwo

/-!
# The complete correction table for h = 3
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

variable {m n x z : ℚ} {e : ℤ}

lemma ra3_corr {P : A3.Pt} (h : Rep P ra3) : Correction A3 ra3 (cost 24 0) := by
  refine Correction.of_table intA3 h discA3 ?_ ?_ ?_
  · apply codeA3
    exact row_of (U := ra3) (PU.one 2) (PU.one 2) (Near.refl ..) (by norm_num [ra3])
  · exact threeA3 (four_p (by decide)) (Reg.one _)
  · intro p hp _ _
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨Reg.num _ 4,Reg.one _,.inr (PU.one _)⟩

lemma rb3_corr {P : B3.Pt} (h : Rep P rb3) : Correction B3 rb3 (cost 26 0) := by
  refine Correction.of_table intB3 h discB3 ?_ ?_ ?_
  · apply codeB3
    exact .inl ⟨row_of (U := rb3) (PU.one 2) (PU.one 2).neg (Reg.one 2).neg.high.near
      (by norm_num [rb3]),rfl⟩
  · exact threeB3 (eight_p (by decide)).neg (Reg.one _)
  · intro p hp _ _
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨(Reg.num _ 8).neg,Reg.one _,.inr (PU.one _)⟩

lemma near_div_four (hz : PU 2 z) (hx : Near 2 4 x (4*z)) :
    Near 2 2 (x/(4*z)) 1 := by
  have hv := four_val.right hz
  have he := hx.high.div_val hv
  rw [sub_div,div_self hv.1,show (4:ℤ)-2 = 2 by decide] at he
  exact he

lemma odd_rows (hm : PU 2 m) (hn : PU 2 n) (he : Near 2 4 (m^2) (n^2)) :
    Code 2 A3 (ua3 m n) 24 ∧ Code 2 B3 (ub3 m n) 38 := by
  have ha : Near 2 2 (Dmn m n/(4*n^2)) 1 := by
    apply near_div_four (hn.pow 2)
    rw [Near,Dmn,show m^2 + 3*n^2 - 4*n^2 = m^2-n^2 by ring]
    exact he
  have hb : Near 2 2 (Dmn m n/(4*m^2)) 1 := by
    apply near_div_four (hm.pow 2)
    rw [Near,Dmn,show m^2 + 3*n^2 - 4*m^2 = 3*(n^2-m^2) by ring]
    exact he.symm.high.left (by solve_reg)
  have hm' := hm.ne
  have hn' := hn.ne
  constructor
  · apply codeA3
    exact row_of (U := ua3 m n) (hn.pow 2) (ha.one (by decide)) ha (by
      dsimp [ua3]; field_simp; ring)
  · apply codeB3
    refine .inr (.inr ⟨?_,rfl⟩)
    exact row_of (U := ub3 m n) (hm.pow 2) (hb.one (by decide)).neg hb.neg (by
      dsimp [ub3]; field_simp; ring)

lemma even_rows (hm : PU 2 m) (hn : High 2 1 n) :
    Code 2 A3 (ua3 m n) 0 ∧ Code 2 B3 (ub3 m n) 26 := by
  have hx := hm.D_left hn
  refine ⟨two_first intA3 (by norm_num [A3]) hx ((hn.reg (by decide)).pow _),?_⟩
  have hv := hx.neg.div (hm.pow 2)
  apply codeB3
  have hm' := hm.ne
  exact .inl ⟨row_of (U := ub3 m n) (hm.pow 2) hv hv.reg.high.near
    (by dsimp [ub3]; field_simp; ring),rfl⟩

lemma Input.corr3 {P : A3.Pt} {Q : B3.Pt} (h : Input m n e) (hpar : Parity m n)
    (hp : Rep P (ua3 m n)) (hq : Rep Q (ub3 m n)) :
    ∃ a b : ℕ, Correction A3 (ua3 m n) (cost a 0) ∧ Correction B3 (ub3 m n) (cost b 0) ∧
      ((a = 0 ∧ b = 26) ∨ (a = 24 ∧ b = 38)) := by
  have h₃ := h.prim 3 (by decide)
  have aux : ∃ a b : ℕ, Code 2 A3 (ua3 m n) a ∧ Code 2 B3 (ub3 m n) b ∧
      ((a = 0 ∧ b = 26) ∨ (a = 24 ∧ b = 38)) := by
    rcases hpar with ⟨hm,hn⟩|⟨hm,hn,he⟩
    · exact ⟨0,26,(even_rows hm hn).1,(even_rows hm hn).2,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨24,38,(odd_rows hm hn he).1,(odd_rows hm hn he).2,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨a,b,ha,hb,he⟩ := aux
  refine ⟨a,b,Correction.of_table intA3 hp discA3 ha
    (threeA3 h.D_three (h₃.snd.pow 2)) ?_,
    Correction.of_table intB3 hq discB3 hb
    (threeB3 ((eight_p (by decide)).neg.mul h.D_three) (h₃.fst.pow 2)) ?_,he⟩
  · intro p hp _ _
    have : Fact p.Prime := ⟨hp⟩
    simpa [ua3] using h.clean (PU.one p) (PU.one p)
  · intro p hp hp₂ hp₃
    have : Fact p.Prime := ⟨hp⟩
    simpa [ub3] using h.clean' (eight_p hp₂).neg (PU.one p) (three_p hp₃)

end Kdv.Proof.Kummer
