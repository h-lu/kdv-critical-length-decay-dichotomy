module

public import KdvSolution.Proof.ContentIteration

/-!
# Matching the nonarchimedean factors of proportional lifts
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

/-- The rational correction stores 36 times each local exponent.
The contribution at five is zero for all the lifts used below. -/
structure Correction (E : Curve) (U : Lift) (C : ℚ) : Prop where
  pos : 0 < C
  code : ∀ p : ℕ, p.Prime → ∃ t : ℕ, Code p E U t ∧ padicValRat p C = 4*t

def cost (a b : ℕ) : ℚ := 2^(4*a)*3^(4*b)
def adj (U : Lift) (C : ℚ) := U.1^36/C

def Integral (E : Curve) := ∀ p : ℕ, p.Prime → Good p E

lemma one_of_val_zero {x : ℚ} (hx : 0 < x)
    (hv : ∀ p : ℕ, p.Prime → padicValRat p x = 0) : x = 1 := by
  have hn : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx.ne')
  have he : x.num.natAbs = x.den := by
    refine Nat.eq_of_factorization_eq hn x.den_nz (fun p => ?_)
    by_cases hp : p.Prime
    · specialize hv p hp
      rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp]
      simpa [padicValRat,padicValInt,sub_eq_zero] using hv
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hq : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have he' : x.num = (x.den:ℤ) := by
    rw [← he,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hx.le)]
  calc
    x = (x.num:ℚ)/x.den := (Rat.num_div_den x).symm
    _ = 1 := by rw [he',Int.cast_natCast,div_self hq]

variable {E : Curve} {P Q : E.Pt} {U V : Lift} {m : ℕ → Lift} {C B : ℚ}

lemma correction {a b : ℕ} (h₂ : Code 2 E U a) (h₃ : Code 3 E U b)
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → Code p E U 0) : Correction E U (cost a b) := by
  refine ⟨by unfold cost; positivity,fun p hp => ?_⟩
  let : Fact p.Prime := ⟨hp⟩
  have hv (q : ℕ) [Fact q.Prime] (hn : p ≠ q) : padicValRat p q = 0 :=
    (show PU p q from padicNorm.padicNorm_of_prime_of_ne hn).val
  unfold cost
  rw [padicValRat.mul (by positivity) (by positivity),padicValRat.pow,padicValRat.pow]
  rcases eq_or_ne p 2 with rfl|hp₂
  · refine ⟨a,h₂,?_⟩
    have h2 : padicValRat 2 2 = 1 := padicValRat.self (p := 2) (by decide)
    have h3 : padicValRat 2 3 = 0 := hv 3 (by decide)
    simp [h2,h3]
  rcases eq_or_ne p 3 with rfl|hp₃
  · refine ⟨b,h₃,?_⟩
    have h3 : padicValRat 3 3 = 1 := padicValRat.self (p := 3) (by decide)
    have h2 : padicValRat 3 2 = 0 := hv 2 (by decide)
    simp [h2,h3]
  refine ⟨0,h p hp hp₂ hp₃,?_⟩
  have h2 : padicValRat p 2 = 0 := hv 2 hp₂
  have h3 : padicValRat p 3 = 0 := hv 3 hp₃
  simp [h2,h3]

lemma Correction.multiple [E.W.IsElliptic] (hc : Correction E U C) (hi : Integral E)
    (hm : Orbit P U m) (n : ℕ) : Correction E (m n) (C^(n^2)) := by
  refine ⟨pow_pos hc.pos _,fun p hp => ?_⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,ht,he⟩ := hc.code p hp
  refine ⟨n^2*t,ht.multiple (hi p hp) hm n,?_⟩
  rw [padicValRat.pow,he]
  push_cast
  ring

lemma Correction.tri [E.W.IsElliptic] (hc : Correction E U C) (hi : Integral E)
    (hu : Rep P U) : Correction E (E.T U) (C^9) := by
  obtain ⟨m,hm⟩ := hu.orbit
  rw [← hm.three]
  exact hc.multiple hi hm 3

lemma Correction.match (hc : Correction E U C) (hb : Correction E V B)
    (hu : Rep P U) (hv : Rep P V) : adj U C = adj V B := by
  obtain ⟨x,hx,he⟩ := hu.scale hv
  have hx' : 0 < x^36 := (Even.pow_pos (by decide : Even 36) hx)
  have ha := hc.pos
  have hb' := hb.pos
  have hf : C/(x^36*B) = 1 := by
    apply one_of_val_zero (by positivity)
    intro p hp
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨t,ht,h₁⟩ := hc.code p hp
    obtain ⟨v,hv',h₂⟩ := hb.code p hp
    have hr := ht.recover hv' hv hx he
    rw [padicValRat.div ha.ne' (by positivity),padicValRat.mul hx'.ne' hb'.ne',
      padicValRat.pow,h₁,h₂]
    norm_num
    linarith
  rw [div_eq_one_iff_eq (by positivity)] at hf
  simp only [adj,he,Prod.smul_fst,smul_eq_mul,hf,mul_pow]
  exact mul_div_mul_left _ _ hx'.ne'

end Kdv.Proof.Kummer
