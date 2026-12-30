module

public import KdvSolution.Proof.RootBoxes

/-!
# Reduction of phase arguments without changing their imaginary parts
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Ball


def piI : Box := ⟨0,3141592653589793238460000000000000000,10000000000000000⟩
def angle (z : Box) (k : ℤ) : Box :=
  let t := prod piI (plus z (reInt k))
  quot (plus t t) 3

def phaseOK (b : ℤ) (z : Box) (k : ℤ) : Prop :=
  3 ∣ k-b ∧ upper (shrink (angle z k)) ≤ S

instance (b : ℤ) (z : Box) (k : ℤ) : Decidable (phaseOK b z k) := by
  unfold phaseOK; infer_instance

theorem covers_pi : Covers piI ((π:ℂ)*Complex.I) := by
  apply imaginary
  apply cover_real
  · norm_num [S]; linarith [Real.pi_gt_d20]
  · norm_num [S]; linarith [Real.pi_lt_d20]

variable {N : ℕ} {b : ℤ} {σ : ℝ}

theorem covers_angle {a : Fin 3 → ℂ} (hb : ρ N^3 * σ = b) (i : Fin 3)
    {z : Box} (hz : Covers z (a i)) {k : ℤ} (hk : phaseOK b z k) :
    Covers (expo (angle z k)) (rootPhase N σ a 1 i) := by
  have hp := covers_pi.prod (hz.plus (covers_int k))
  have ha : Covers (angle z k) (2*π*Complex.I*((a i)+(k:ℂ))/3) := by
    have ht := (hp.plus hp).quot (show 0 < 3 by decide)
    rw [Nat.cast_ofNat] at ht
    convert ht using 1
    · rfl
    ring
  have he : Complex.exp (2*π*Complex.I*(a i+(k:ℂ))/3) = rootPhase N σ a 1 i := by
    obtain ⟨d,hd⟩ := hk.1
    have hd' : (k:ℂ)-b=3*d := by exact_mod_cast hd
    have hv : (ρ N:ℂ)^3 * σ = b := by exact_mod_cast hb
    rw [rootPhase,pow_one,phase_form,ePhase,neg_mul,hv,← Complex.exp_sub]
    rw [show (2:ℂ)*π*Complex.I*(a i+(k:ℂ))/3 =
      2*π*Complex.I*a i/3 - 2*π*Complex.I*(-(b:ℂ)/3) + d*(2*π*Complex.I) by
        linear_combination (2*π*Complex.I/3)*hd',
      Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  rw [← he]
  exact ha.expo hk.2

end Kdv.Proof.Ball
