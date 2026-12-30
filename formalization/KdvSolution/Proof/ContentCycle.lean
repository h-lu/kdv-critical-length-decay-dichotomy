module

public import KdvSolution.Proof.FourModels

/-!
# Finite transitions for the local correction table
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

variable {E : Curve} {p : ℕ} [hp : Fact p.Prime] {U : Lift} {t : ℕ}

def Moves (p : ℕ) (E : Curve) (U : Lift) (i : ℕ) (R : Lift → Prop) :=
  ∃ (q : ℚ) (V : Lift), Val p i q ∧ R V ∧ E.D U = q • V

lemma cycle_code {R : Lift → ℕ → Prop} {B : ℕ} (hR : R U t)
    (h₀ : ∀ {V j}, R V j → Prim p V ∧ j ≤ B)
    (hD : ∀ {V j}, R V j → ∃ r k : ℕ, 4*j = 9*r+k ∧ Moves p E V r (fun W => R W k)) :
    Code p E U t := by
  have aux (n : ℕ) {V j} (h : R V j) :
      E.D^[n] V ≠ 0 ∧ |9*ord p (E.D^[n] V) - (4:ℤ)^n*j| ≤ (B:ℤ) := by
    induction n generalizing V j with
    | zero =>
      obtain ⟨h₁,h₂⟩ := h₀ h
      exact ⟨h₁.ne,by simpa [h₁.ord] using h₂⟩
    | succ n ih =>
      obtain ⟨r,k,he,q,W,hq,hW,hV⟩ := hD h
      obtain ⟨hw,hh⟩ := ih hW
      rw [Function.iterate_succ_apply,hV,E.iter_scale]
      refine ⟨smul_ne_zero (pow_ne_zero _ hq.1) hw,?_⟩
      rw [ord_scale (pow_ne_zero _ hq.1) hw,padicValRat.pow,hq.2,pow_succ]
      push_cast
      have hk : 4*(j:ℤ) = 9*r+k := by exact_mod_cast he
      convert hh using 2
      linear_combination -(4:ℤ)^n*hk
  exact ⟨B,fun n => (aux n hR).2⟩

lemma unit_first (h : Good p E) (hb : High p 1 (2*E.b)) (hc : High p 1 (8*E.c))
    (he : E.b^2-4*E.a*E.c = 0) (hx : PU p U.1) (hz : Reg p U.2) : Code p E U 0 := by
  have step (V : Lift) (hx : PU p V.1) (hz : Reg p V.2) :
      PU p (E.D V).1 ∧ Reg p (E.D V).2 := by
    obtain ⟨ha,hb',hc'⟩ := h
    have hx' := hx.reg
    constructor
    · simp only [Curve.D,he,zero_mul,add_zero]
      apply Near.unit _ (hx.pow 4) (by decide : (0:ℤ)<1)
      exact ((Near.refl ..).minus ((hb.right (hx'.pow 2)).right (hz.pow 2))).minus
        ((hc.right hx').right (hz.pow 3))
    · dsimp [Curve.D,Curve.F]
      solve_reg
  refine ⟨0,fun n => ?_⟩
  have hn : PU p (E.D^[n] U).1 ∧ Reg p (E.D^[n] U).2 := by
    induction n with
    | zero => exact ⟨hx,hz⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact step _ ih.1 ih.2
  have hpr : Prim p (E.D^[n] U) := ⟨hn.1.reg,hn.2,.inl hn.1⟩
  simp [hpr.ord]

def Row (p i : ℕ) (k : ℤ) (c : ℚ) (U : Lift) :=
  ∃ z w : ℚ, PU p z ∧ PU p w ∧ Near p k w c ∧ U = z • (((p:ℚ)^i*w,1) : Lift)

lemma Row.prim {i : ℕ} {k : ℤ} {c : ℚ} (h : Row p i k c U) : Prim p U := by
  obtain ⟨z,w,hz,hw,_,rfl⟩ := h
  have h₁ : PU p (z*1) := by simpa using hz
  exact ⟨hz.reg.mul (((Reg.of_nat p p).pow _).mul hw.reg),h₁.reg,.inr h₁⟩

lemma Row.moves {i j r : ℕ} {k l : ℤ} {c a : ℚ} (h : Row p i k c U)
    (hD : ∀ w, PU p w → Near p k w c →
      ∃ x y : ℚ, PU p x ∧ PU p y ∧ Near p l (x/y) a ∧
        E.D ((p:ℚ)^i*w,1) = ((p:ℚ)^(r+j)*x,(p:ℚ)^r*y)) :
    Moves p E U r (Row p j l a) := by
  obtain ⟨z,w,hz,hw,hc,rfl⟩ := h
  obtain ⟨x,y,hx,hy,ha,he⟩ := hD w hw hc
  have hv : Val p (↑r) ((p:ℚ)^r) := by simpa using (Val.prime p).pow r
  refine ⟨_,_,(hv.left (hz.pow 4)).right hy,⟨1,x/y,PU.one _,hx.div hy,ha,rfl⟩,?_⟩
  rw [E.D_scale,he,one_smul,pow_add]
  have := hy.ne
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp

omit hp in
lemma row_of {i : ℕ} {k : ℤ} {c w : ℚ} (hz : PU p U.2) (hw : PU p w) (hc : Near p k w c)
    (hx : U.1 = U.2*((p:ℚ)^i*w)) : Row p i k c U := by
  exact ⟨U.2,w,hz,hw,hc,Prod.ext hx (mul_one _).symm⟩

end Kdv.Proof.Kummer
