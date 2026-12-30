module

public import KdvSolution.Proof.InertPrimes
public import KdvSolution.Proof.SevenBases
public import KdvSolution.Proof.InertAverage

/-!
# Scaling identities for the inert-prime multiples
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Bases

variable {e m n N B q : ℕ} {a : Pair} {r : Fin 3 → ℂ} {σ : ℝ}

lemma rho_dilate (B q : ℕ) : ρ (multiple B q) = q * ρ B := by
  unfold ρ multiple
  push_cast
  rw [show 3*((q:ℝ)^2*B)=q^2*(3*(B:ℝ)) by ring,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity)]

lemma len_dilate (B q : ℕ) : len (multiple B q) = q * len B := by
  rw [len_eq,len_eq,rho_dilate]
  ring

lemma freq_dilate (B : ℕ) (hq : 0 < q) (a : Pair) :
    freq (multiple B q) (dilate q a) = freq B a := by
  have he : numerator (dilate q a) = (q:ℤ)^3 * numerator a := by
    simp only [numerator,dilate,Nat.cast_mul]
    ring
  rw [freq,rho_dilate,mul_pow,he,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    mul_div_mul_left _ _ (by positivity)]
  rfl

lemma dilate_inj (hq : 0 < q) : Function.Injective (dilate q) := by
  intro a b h
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left hq (congrArg Prod.fst h))
    (Nat.eq_of_mul_eq_mul_left hq (congrArg Prod.snd h))

lemma omega_dilate (B : ℕ) (hq : inert q) : Ω (multiple B q) = Ω B := by
  rw [Ω,inert_pairs _ hq.1 hq.2,Finset.image_image]
  exact Finset.image_congr (fun a _ => freq_dilate _ hq.1.pos a)

lemma card_dilate (B : ℕ) (hq : inert q) : (pairs (multiple B q)).card=(pairs B).card := by
  rw [inert_pairs _ hq.1 hq.2,Finset.card_image_of_injective _ (dilate_inj hq.1.pos)]

lemma critical_dilate (h : Critical B) (hq : inert q) : Critical (multiple B q) := by
  rw [Critical,← Finset.card_pos,card_dilate _ hq]
  exact Finset.card_pos.mpr h

lemma mod_dilate (B : ℕ) (hq : inert q) : multiple B q % 3 = B%3 := by
  rw [multiple,Nat.mul_mod,sq,Nat.mul_mod q q,hq.2,show 2*2%3=1 by decide,
    one_mul,Nat.mod_mod]

lemma pos_dilate (ha : a ∈ positive B) (hq : inert q) :
    dilate q a ∈ positive (multiple B q) := by
  obtain ⟨hp,hl⟩ := Finset.mem_filter.mp ha
  rw [positive,inert_pairs _ hq.1 hq.2]
  exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,Nat.mul_lt_mul_of_pos_left hl hq.1.pos⟩

lemma sum_dilate (ha : a ∈ positive B) (hq : inert q) :
    2*freq B a ∈ sums (multiple B q) := by
  rw [← freq_dilate B hq.1.pos]
  exact double_mem (pos_signed (pos_dilate ha hq))

lemma phase_dilate (h : Critical B) (hs : σ ∈ sums B) (hq : inert q) :
    phase (multiple B q) σ = phase B σ ^ 2 := by
  have he : phase (multiple B q) σ = phase B σ ^ (q^3) := by
    rw [phase,phase,rho_dilate,← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  have hm : q^3%3=2 := by
    rw [pow_succ,Nat.mul_mod,show q^2%3=1 by rw [sq,Nat.mul_mod,hq.2],hq.2]
  rw [he,← Nat.mod_add_div (q^3) 3,pow_add,pow_mul,phase_cube h hs,one_pow,mul_one,hm]

end Kdv.Proof.Bases
