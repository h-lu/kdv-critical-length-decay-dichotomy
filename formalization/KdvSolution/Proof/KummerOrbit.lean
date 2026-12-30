module

public import KdvSolution.Proof.KummerIdentities

/-!
# Compatible representatives for all nonnegative multiples
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

variable {E : Curve} {P Q : E.Pt} {U V : Lift}

structure Orbit (P : E.Pt) (U : Lift) (m : ℕ → Lift) : Prop where
  zero : m 0 = origin
  one : m 1 = U
  rep (n : ℕ) : Rep (n • P) (m n)
  step (n : ℕ) : sym (m (n+2)) (m n) = E.A (sym (m (n+1)) U)

private def advance (E : Curve) (U V W : Lift) : Lift :=
  if h : ∃ R, sym R V = E.A (sym W U) then h.choose else 0

private def series (E : Curve) (U : Lift) : ℕ → Lift
  | 0 => origin
  | 1 => U
  | n+2 => advance E U (series E U n) (series E U (n+1))

lemma Rep.orbit (h : Rep P U) : ∃ m, Orbit P U m := by
  let m := series E U
  have aux (n : ℕ) (h₀ : Rep (n • P) (m n)) (h₁ : Rep ((n+1) • P) (m (n+1))) :
      Rep ((n+2) • P) (m (n+2)) ∧ sym (m (n+2)) (m n) = E.A (sym (m (n+1)) U) := by
    have hd : Rep ((n+1) • P - P) (m n) := by simpa [add_smul] using h₀
    obtain ⟨R,hR,he⟩ := sym_step h₁ h hd
    have hn : ∃ S, sym S (m n) = E.A (sym (m (n+1)) U) := ⟨R,he⟩
    have eq : m (n+2) = R := by
      change advance E U (m n) (m (n+1)) = R
      rw [advance,dite_eq_left hn]
      exact sym_inj h₀.ne (hn.choose_spec.trans he.symm)
    rw [eq,show (n+2) • P = (n+1) • P + P from succ_nsmul P (n+1)]
    exact ⟨hR,he⟩
  have hm (n : ℕ) : Rep (n • P) (m n) := by
    induction n using Nat.twoStepInduction with
    | zero => rw [zero_nsmul]; exact rep_zero E
    | one => rw [one_smul]; exact h
    | more n ih₀ ih₁ => exact (aux n ih₀ ih₁).1
  exact ⟨m,rfl,rfl,hm,fun n => (aux n (hm n) (hm _)).2⟩

variable {m : ℕ → Lift}

lemma Orbit.two (h : Orbit P U m) : m 2 = E.D U := by
  have he := h.step 0
  rw [h.zero,h.one] at he
  exact sym_inj (rep_zero E).ne (he.trans (E.D_sym U).symm)

lemma Orbit.three (h : Orbit P U m) : m 3 = E.T U := by
  have he := h.step 1
  rw [h.one,h.two] at he
  apply sym_inj (V := U) (h.one ▸ (h.rep 1).ne)
  exact he.trans (E.T_sym U).symm

lemma Rep.dup (h : Rep P U) : Rep (2 • P) (E.D U) := by
  obtain ⟨m,hm⟩ := h.orbit
  rw [← hm.two]
  exact hm.rep 2

lemma Rep.tri (h : Rep P U) : Rep (3 • P) (E.T U) := by
  obtain ⟨m,hm⟩ := h.orbit
  rw [← hm.three]
  exact hm.rep 3

lemma Orbit.dup (h : Orbit P U m) : Orbit (2 • P) (E.D U) (fun n => E.D (m n)) := by
  refine ⟨by simp [h.zero],by simp [h.one],fun n => ?_,fun n => ?_⟩
  · rw [smul_comm]
    exact (h.rep n).dup
  · rw [← E.A_twice,← E.A_twice,h.step]

lemma Orbit.iter (h : Orbit P U m) (r : ℕ) :
    Orbit ((2^r : ℕ) • P) (E.D^[r] U) (fun n => E.D^[r] (m n)) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ',mul_smul,Function.iterate_succ']
    exact ih.dup

lemma Rep.iter (h : Rep P U) (r : ℕ) : Rep ((2^r : ℕ) • P) (E.D^[r] U) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ',mul_smul,Function.iterate_succ']
    exact ih.dup

end Kdv.Proof.Kummer
