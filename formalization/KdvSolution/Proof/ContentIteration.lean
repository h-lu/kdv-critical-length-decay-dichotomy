module

public import KdvSolution.Proof.LocalContent

/-!
# Bounded discrepancy for a fixed multiple and the factor 9μ
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

/-- The values used in the table are rational with denominator dividing nine.
This bounded-error condition expresses their defining limit. -/
def Code (p : ℕ) (E : Curve) (U : Lift) (t : ℕ) : Prop :=
  ∃ C : ℤ, ∀ r : ℕ, |9*ord p (E.D^[r] U) - (4:ℤ)^r*t| ≤ C

variable {p : ℕ} [hp : Fact p.Prime] {E : Curve} [E.W.IsElliptic]
  {P Q : E.Pt} {U V : Lift} {m : ℕ → Lift} {t t' : ℕ}

lemma Good.orbit_bound (h : Good p E) (n : ℕ) :
    ∃ C : ℤ, ∀ {P : E.Pt} {U : Lift} {m : ℕ → Lift}, Orbit P U m →
      |ord p (m n) - (n:ℤ)^2*ord p U| ≤ C := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨0,fun {P U m} hm => ?_⟩
    simp [hm.zero,(Prim.origin p).ord]
  | one =>
    refine ⟨0,fun {P U m} hm => ?_⟩
    simp [hm.one]
  | more n ih₀ ih₁ =>
    obtain ⟨C,hC⟩ := ih₀
    obtain ⟨B,hB⟩ := ih₁
    refine ⟨2*B+C+padicValRat p E.W.Δ,fun {P U m} hm => ?_⟩
    have hu : U ≠ 0 := hm.one ▸ (hm.rep 1).ne
    have he := h.content (hm.rep (n+1)).ne hu (hm.rep (n+2)).ne (hm.rep n).ne (hm.step n)
    have h₀ := abs_le.mp (hC hm)
    have h₁ := abs_le.mp (hB hm)
    apply abs_le.mpr
    push_cast at *
    constructor <;> linarith

omit hp [E.W.IsElliptic] in
lemma Curve.iter_scale (E : Curve) (U : Lift) (x : ℚ) (r : ℕ) :
    E.D^[r] (x • U) = (x^(4^r)) • E.D^[r] U := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply',ih,E.D_scale,← pow_mul,← pow_succ,Function.iterate_succ_apply']

lemma Good.unramified (h : Good p E) (hd : PU p E.W.Δ) (hu : Rep P U) (hU : Prim p U) :
    Code p E U 0 := by
  refine ⟨0,fun r => ?_⟩
  have he : ord p (E.D^[r] U) = 0 := by
    induction r with
    | zero => exact hU.ord
    | succ r ih => rw [Function.iterate_succ_apply',h.dup hd (hu.iter r),ih,mul_zero]
  simp [he]

lemma Code.multiple (hc : Code p E U t) (h : Good p E) (hm : Orbit P U m) (n : ℕ) :
    Code p E (m n) (n^2*t) := by
  obtain ⟨C,hC⟩ := hc
  obtain ⟨B,hB⟩ := h.orbit_bound n
  refine ⟨9*B+(n:ℤ)^2*C,fun r => ?_⟩
  specialize hB (hm.iter r)
  have he := (abs_le.mp hB)
  have hh := abs_le.mp (hC r)
  push_cast
  apply abs_le.mpr
  constructor
  · linarith only [he.1,mul_le_mul_of_nonneg_left hh.1 (sq_nonneg (n:ℤ))]
  · linarith only [he.2,mul_le_mul_of_nonneg_left hh.2 (sq_nonneg (n:ℤ))]

lemma Code.tri (hc : Code p E U t) (h : Good p E) (hu : Rep P U) :
    Code p E (E.T U) (9*t) := by
  obtain ⟨m,hm⟩ := hu.orbit
  rw [← hm.three]
  exact hc.multiple h hm 3

omit [E.W.IsElliptic] in
lemma ord_iter_scale (hu : Rep P U) {x : ℚ} (hx : x ≠ 0) (r : ℕ) :
    ord p (E.D^[r] (x • U)) = (4:ℤ)^r * padicValRat p x + ord p (E.D^[r] U) := by
  rw [E.iter_scale,ord_scale (pow_ne_zero _ hx) (hu.iter r).ne,padicValRat.pow]
  push_cast
  rfl

omit [E.W.IsElliptic] in
lemma Code.scale (hc : Code p E U t) (hu : Rep P U) {x : ℚ} (hx : x ≠ 0)
    (he : (t':ℤ) = 9*padicValRat p x+t) : Code p E (x • U) t' := by
  obtain ⟨C,hC⟩ := hc
  refine ⟨C,fun r => ?_⟩
  rw [ord_iter_scale hu hx,he]
  convert hC r using 2
  ring

omit hp [E.W.IsElliptic] in
lemma four_growth {z C : ℤ} (h : ∀ r : ℕ, |(4:ℤ)^r*z| ≤ C) : z = 0 := by
  by_contra hz
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt C (show (1:ℤ) < 4 by decide)
  have h₁ : 1 ≤ |z| := abs_pos.mpr hz
  specialize h r
  rw [abs_mul,abs_of_pos (show (0:ℤ)<4^r by positivity)] at h
  exact hr.not_ge (le_trans (le_mul_of_one_le_right (by positivity) h₁) h)

omit [E.W.IsElliptic] in
lemma Code.recover (hc : Code p E U t) (hc' : Code p E V t') (hv : Rep Q V)
    {x : ℚ} (hx : x ≠ 0) (he : U = x • V) :
    (t:ℤ) - t' = 9*padicValRat p x := by
  obtain ⟨C,hC⟩ := hc
  obtain ⟨B,hB⟩ := hc'
  apply sub_eq_zero.mp
  apply four_growth (C := C+B)
  intro r
  specialize hC r
  rw [he,ord_iter_scale hv hx] at hC
  have hl := abs_le.mp hC
  have hr := abs_le.mp (hB r)
  apply abs_le.mpr
  constructor <;> linarith

end Kdv.Proof.Kummer
