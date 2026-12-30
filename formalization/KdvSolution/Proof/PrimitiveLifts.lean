module

public import KdvSolution.Proof.LocalRational

/-!
# Local content of a lift and of its symmetric square
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

structure Prim (p : ℕ) (U : Lift) : Prop where
  fst : Reg p U.1
  snd : Reg p U.2
  unit : PU p U.1 ∨ PU p U.2

structure Prim3 (p : ℕ) (s : Triple) : Prop where
  reg : ∀ i, Reg p (s i)
  unit : ∃ i, PU p (s i)

def ord (p : ℕ) (U : Lift) : ℤ :=
  if padicNorm p U.1 < padicNorm p U.2 then padicValRat p U.2 else padicValRat p U.1

variable {p : ℕ} [hp : Fact p.Prime] {U V : Lift} {x y : ℚ}

omit hp in
lemma Prim.origin (p : ℕ) : Prim p Kummer.origin := ⟨Reg.one p,Reg.zero p,.inl (PU.one p)⟩

omit hp in
lemma Prim.ne (h : Prim p U) : U ≠ 0 := by
  intro he
  rcases h.unit with h|h
  · exact h.ne (congrArg Prod.fst he)
  · exact h.ne (congrArg Prod.snd he)

lemma Prim.ord (h : Prim p U) : Kummer.ord p U = 0 := by
  unfold Kummer.ord
  have hx := h.fst
  have hy := h.snd
  unfold Reg at *
  split <;> rename_i hc
  · exact (show PU p U.2 from h.unit.resolve_left (fun hu => (hc.trans_le hy).ne hu)).val
  · refine PU.val ?_
    rcases h.unit with hu|hu
    · exact hu
    · exact le_antisymm hx (le_trans (le_of_eq hu.symm) (le_of_not_gt hc))

lemma ord_scale (hx : x ≠ 0) (hu : U ≠ 0) :
    ord p (x • U) = padicValRat p x + ord p U := by
  simp only [ord,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,padicNorm.mul,
    mul_lt_mul_iff_right₀ (pnorm_pos p hx)]
  split <;> rename_i hc
  · apply padicValRat.mul hx
    rintro h
    rw [h,padicNorm.zero] at hc
    exact (padicNorm.nonneg _).not_gt hc
  · apply padicValRat.mul hx
    intro he
    rw [he,padicNorm.zero] at hc
    exact hu (Prod.ext he (padicNorm.zero_of_padicNorm_eq_zero
      (le_antisymm (le_of_not_gt hc) (padicNorm.nonneg _))))

lemma normalized (p : ℕ) [Fact p.Prime] (hu : U ≠ 0) :
    ∃ x : ℚ, ∃ V, x ≠ 0 ∧ Prim p V ∧ U = x • V ∧ ord p U = padicValRat p x := by
  unfold ord
  split <;> rename_i hc
  · have hy : U.2 ≠ 0 := fun he => by
      rw [he,padicNorm.zero] at hc
      exact (padicNorm.nonneg _).not_gt hc
    refine ⟨U.2,(U.1/U.2,1),hy,⟨?_,Reg.one _,.inr (PU.one _)⟩,?_,rfl⟩
    · exact show padicNorm p (U.1/U.2) ≤ 1 from by
        rw [padicNorm.div]
        exact (div_le_one (pnorm_pos p hy)).mpr hc.le
    · ext <;> simp [mul_div_cancel₀ _ hy]
  · have hx : U.1 ≠ 0 := fun he => by
      rw [he,padicNorm.zero] at hc
      exact hu (Prod.ext he (padicNorm.zero_of_padicNorm_eq_zero
        (le_antisymm (le_of_not_gt hc) (padicNorm.nonneg _))))
    refine ⟨U.1,(1,U.2/U.1),hx,⟨Reg.one _,?_,.inl (PU.one _)⟩,?_,rfl⟩
    · exact show padicNorm p (U.2/U.1) ≤ 1 from by
        rw [padicNorm.div]
        exact (div_le_one (pnorm_pos p hx)).mpr (le_of_not_gt hc)
    · ext <;> simp [mul_div_cancel₀ _ hx]

lemma Prim.sym (h : Prim p U) (h' : Prim p V) : Prim3 p (Kummer.sym U V) := by
  constructor
  · intro i
    fin_cases i
    · exact h.fst.mul h'.fst
    · exact (h.fst.mul h'.snd).add (h.snd.mul h'.fst)
    · exact h.snd.mul h'.snd
  by_cases hx : PU p U.1 ∧ PU p V.1
  · exact ⟨0,hx.1.mul hx.2⟩
  by_cases hy : PU p U.2 ∧ PU p V.2
  · exact ⟨2,hy.1.mul hy.2⟩
  refine ⟨1,?_⟩
  change PU p (U.1*V.2+U.2*V.1)
  rcases h.unit with h₁|h₂
  · have hv := h'.unit.resolve_left (fun hv => hx ⟨h₁,hv⟩)
    apply (h₁.mul hv).add_small
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) h.snd).trans_lt
      (lt_of_le_of_ne h'.fst fun he => hx ⟨h₁,he⟩)
  · have hv := h'.unit.resolve_right (fun hv => hy ⟨h₂,hv⟩)
    rw [add_comm]
    apply (h₂.mul hv).add_small
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) h.fst).trans_lt
      (lt_of_le_of_ne h'.snd fun he => hy ⟨h₂,he⟩)

end Kdv.Proof.Kummer
