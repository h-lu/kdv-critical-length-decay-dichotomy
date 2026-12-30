module

public import KdvSolution.Proof.PrimitiveInput

/-!
# The complete correction table for h = 2
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

variable {p : ℕ} [hp : Fact p.Prime] {m n : ℚ} {e : ℤ}

lemma two_p (hp₂ : p ≠ 2) : PU p 2 := padicNorm.padicNorm_of_prime_of_ne (q := 2) hp₂
lemma three_p (hp₃ : p ≠ 3) : PU p 3 := padicNorm.padicNorm_of_prime_of_ne (q := 3) hp₃
lemma four_p (hp₂ : p ≠ 2) : PU p 4 := by
  rw [show (4:ℚ) = 2^2 by norm_num]
  exact (two_p hp₂).pow 2
lemma eight_p (hp₂ : p ≠ 2) : PU p 8 := by
  rw [show (8:ℚ) = 2^3 by norm_num]
  exact (two_p hp₂).pow 3

lemma Rep.smul {E : Curve} {P : E.Pt} {U : Lift} (h : Rep P U) {x : ℚ} (hx : x ≠ 0) :
    Rep P (x • U) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨_,mul_ne_zero hx ha,(smul_smul ..)⟩

lemma four_scale {E : Curve} {P : E.Pt} {U W : Lift} (h : Rep P U) (he : U = (4:ℚ) • W)
    (hc : Code 2 E W 0) : Code 2 E U 18 := by
  rw [he] at h ⊢
  have hw := h.smul (show (4:ℚ)⁻¹ ≠ 0 by norm_num)
  rw [inv_smul_smul₀ (by norm_num : (4:ℚ) ≠ 0)] at hw
  exact hc.scale hw four_val.1 (by rw [four_val.2]; norm_num)

lemma threeB2 {x z : ℚ} (hx : PU 3 x) (hz : PU 3 z) : Code 3 B2 (-3*x,z) 6 := by
  apply codeB2
  have hw := hx.neg.div hz
  exact row_of (U := (-3*x,z)) hz hw hw.reg.high.near (by
    change -3*x = z*((↑(3:ℕ):ℚ)^1*(-x/z))
    have := hz.ne
    push_cast
    field_simp)

lemma ra2_corr {P : A2.Pt} (h : Rep P ra2) : Correction A2 ra2 (cost 0 0) := by
  refine Correction.of_table intA2 h discA2 ?_ ?_ (fun p _ _ _ =>
    ⟨Reg.one _,Reg.one _,.inl (PU.one _)⟩)
  · exact two_first intA2 (by norm_num [A2]) (PU.one _) (Reg.one _)
  · exact threeA2 (PU.one _) (Reg.one _)

lemma rb2_corr {P : B2.Pt} (h : Rep P rb2) : Correction B2 rb2 (cost 0 6) := by
  refine Correction.of_table intB2 h discB2 ?_ ?_ ?_
  · exact two_first intB2 (by norm_num [B2]) (three_p (by decide)).neg (by
      change Reg 2 4
      solve_reg)
  · simpa [rb2] using threeB2 (PU.one 3) (four_p (by decide))
  · intro p hp hp₂ hp₃
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨(three_p hp₃).neg.reg,(four_p hp₂).reg,.inr (four_p hp₂)⟩

def s2 (m n : ℚ) : ℕ := if PU 2 m ∧ PU 2 n then 18 else 0

lemma Input.ua2_corr {P : A2.Pt} (h : Input m n e) (hp : Rep P (ua2 m n)) :
    Correction A2 (ua2 m n) (cost (s2 m n) 0) := by
  refine Correction.of_table intA2 hp discA2 ?_ ?_ ?_
  · have h₂ := h.prim 2 (by decide)
    have hn : Reg 2 n := h₂.snd
    unfold s2
    split <;> rename_i hc
    · apply four_scale (W := (Dmn m n/4,n^2)) hp (by ext <;> simp [ua2]; ring)
      exact two_first intA2 (by norm_num [A2]) (hc.1.D_odd hc.2) (hn.pow 2)
    · exact two_first intA2 (by norm_num [A2]) (PU.D_even h₂ hc)
        ((Reg.num 2 4).mul (hn.pow 2))
  · have hn : Reg 3 n := (h.prim 3 (by decide)).snd
    exact threeA2 h.D_three ((Reg.num 3 4).mul (hn.pow 2))
  · intro p hp hp₂ _
    have : Fact p.Prime := ⟨hp⟩
    simpa [ua2] using h.clean (PU.one p) (four_p hp₂)

lemma Input.ub2_corr {P : B2.Pt} (h : Input m n e) (hp : Rep P (ub2 m n)) :
    Correction B2 (ub2 m n) (cost (s2 m n) 6) := by
  refine Correction.of_table intB2 hp discB2 ?_ ?_ ?_
  · have h₂ := h.prim 2 (by decide)
    have hm : Reg 2 m := h₂.fst
    have hu := (three_p (p := 2) (by decide)).neg
    unfold s2
    split <;> rename_i hc
    · apply four_scale (W := (-3*(Dmn m n/4),m^2)) hp (by ext <;> simp [ub2]; ring)
      exact two_first intB2 (by norm_num [B2]) (hu.mul (hc.1.D_odd hc.2)) (hm.pow 2)
    · exact two_first intB2 (by norm_num [B2]) (hu.mul (PU.D_even h₂ hc))
        ((Reg.num 2 4).mul (hm.pow 2))
  · exact threeB2 h.D_three ((four_p (by decide)).mul (h.three.pow 2))
  · intro p hp hp₂ hp₃
    have : Fact p.Prime := ⟨hp⟩
    exact h.clean' (three_p hp₃).neg (four_p hp₂) (three_p hp₃)

end Kdv.Proof.Kummer
