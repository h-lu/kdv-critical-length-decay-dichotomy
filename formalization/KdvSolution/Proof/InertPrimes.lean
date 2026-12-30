module

public import KdvSolution.Proof.Indices

/-!
# Inert prime multiples preserve all ordered representations
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {q B : ℕ}

theorem inert_sequence :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ j, (f j).Prime ∧ f j % 3 = 2 := by
  let p := fun r : ℕ => r.Prime ∧ r ≡ 2 [MOD 3]
  have h : (Set.ofPred p).Infinite :=
    Nat.infinite_setOfPred_prime_and_modEq (by decide : 3 ≠ 0) (by decide : Nat.Coprime 2 3)
  exact ⟨Nat.nth p,Nat.nth_strictMono h,Nat.nth_mem_of_infinite h⟩

theorem inert_zero (hp : q.Prime) (hq : q % 3 = 2) (a b : ZMod q)
    (h : a^2 + a*b + b^2 = 0) : a = 0 ∧ b = 0 := by
  let _ : Fact q.Prime := ⟨hp⟩
  have hc : a^3 = b^3 := by
    rw [← sub_eq_zero,show a^3-b^3=(a-b)*(a^2+a*b+b^2) by ring,h,mul_zero]
  have hf (x : ZMod q) : (x^3)^(2*(q/3)+1) = x := by
    rw [← pow_mul,show 3*(2*(q/3)+1) = q-1+(q-1)+1 by omega,pow_succ,pow_add]
    by_cases hx : x = 0
    · rw [hx,mul_zero]
    rw [ZMod.pow_card_sub_one_eq_one hx,one_mul,one_mul]
  have he := congrArg (fun x => x^(2*(q/3)+1)) hc
  rw [hf,hf] at he
  have h3 : (3:ZMod q) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using hz)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with hd|hd <;> omega
  rw [he,show b^2+b*b+b^2=3*b^2 by ring] at h
  have hb := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left h3)
  exact ⟨he.trans hb,hb⟩

def dilate (q : ℕ) (a : Pair) : Pair := (q*a.1,q*a.2)

theorem inert_pairs (B : ℕ) (hp : q.Prime) (hq : q % 3 = 2) :
    pairs (multiple B q) = (pairs B).image (dilate q) := by
  have h := hp.pos
  ext ⟨a,b⟩
  rw [Finset.mem_image,pair_iff,multiple]
  simp only
  constructor
  · rintro ⟨ha,hb,he⟩
    have hz : (a:ZMod q)^2 + a*b + b^2 = 0 := by
      have hh := congrArg (fun n : ℕ => (n:ZMod q)) he
      push_cast at hh
      simpa using hh
    obtain ⟨h1,h2⟩ := inert_zero hp hq _ _ hz
    obtain ⟨x,rfl⟩ := (ZMod.natCast_eq_zero_iff a q).mp h1
    obtain ⟨y,rfl⟩ := (ZMod.natCast_eq_zero_iff b q).mp h2
    refine ⟨(x,y),pair_iff.mpr ⟨?_,?_,?_⟩,rfl⟩
    · change 1 ≤ x
      by_contra! hx
      simp [show x = 0 by omega] at ha
    · change 1 ≤ y
      by_contra! hy
      simp [show y = 0 by omega] at hb
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < q^2)
    exact Eq.trans (by dsimp; ring) he
  rintro ⟨⟨x,y⟩,hx,hxy⟩
  obtain ⟨h1,h2,h3⟩ := pair_iff.mp hx
  simp only [dilate,Prod.mk.injEq] at hxy
  simp only at h1 h2 h3
  rw [← hxy.1,← hxy.2,← h3]
  exact ⟨Nat.mul_pos h h1,Nat.mul_pos h h2,by ring⟩

end Kdv.Proof
