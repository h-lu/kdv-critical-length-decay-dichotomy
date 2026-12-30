module

public import KdvSolution.Proof.UnitPowers

/-!
# Incompatibility of the two comparisons modulo powers of five
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

/-- Here k and j denote the *squares* of the two multipliers. -/
structure Comparison (d : ℤ) (k j : ℕ) (u r b c : ℚ) : Prop where
  chart : Near 5 (d+d) (k*u) (j*r)
  height : Near 5 (d+d) (b^k) (c^j)

variable {d f : ℤ} {k j : ℕ} {u r b c : ℚ}

lemma Comparison.second (h : Comparison d k j u r b c) (hk : k ≠ 0)
    (hd : 2 ≤ d) (hb : Near 5 1 b 1)
    (hr : Val 5 d r) (hc : Val 5 (d-1) (c-1)) (hu : Near 5 (f+1) u r)
    (hle : f+1+padicValRat 5 k ≤ d+d) : Near 5 f b c := by
  have hv : Val 5 (padicValRat 5 k) (k:ℚ) := ⟨by exact_mod_cast hk,rfl⟩
  have hc' : Near 5 1 c 1 := hc.high.down (by omega)
  have hm : Near 5 (f+1+padicValRat 5 k) (k*u) (k*r) := by
    rw [Near,← mul_sub,mul_comm]
    exact hu.high.mul hv.high
  have hg := (hm.symm.trans (h.chart.down hle)).high
  rw [← sub_mul] at hg
  have hl := hg.cancel hr
  have he := (power_distance hc (by omega) k j).mpr hl
  apply pull_power (hb.trans hc'.symm) (hc'.one (by decide)) hk
  exact (h.height.down (by omega)).trans (he.symm.down (by omega))

lemma Comparison.first (h : Comparison d k j u r b c) (hk : k ≠ 0)
    (hd : 2 ≤ d) (hf : d ≤ f) (hr : Val 5 d r)
    (hc : Val 5 (d-1) (c-1)) (hu : Val 5 f u)
    (hle : f+1+padicValRat 5 k ≤ d+d) : ¬Near 5 f b 1 := by
  intro hb
  have he := hb.power_gain (by decide) (PU.one _) (by omega) hk
  have hg := (h.height.symm.down (by omega : f+padicValRat 5 k ≤ d+d)).trans he
  rw [one_pow] at hg
  have hz := (power_distance (i := f+padicValRat 5 k-(d-1)) hc (by omega) j 0).mp (by
    rw [pow_zero,add_sub_cancel]
    exact hg)
  rw [Nat.cast_zero,sub_zero] at hz
  have hi := hz.mul hr.high
  have hk' : Val 5 (padicValRat 5 k) (k:ℚ) := ⟨by exact_mod_cast hk,rfl⟩
  have hh := (hk'.mul hu).le (approx_high (h.chart.down (by omega)) hi)
  omega

lemma Comparison.exceptional (h : Comparison d (k^2) (j^2) u r b c) (hk : k ≠ 0)
    (hd : 2 ≤ d) (hc : Val 5 (d-1) (c-1))
    (hle : d + padicValRat 5 (↑(k^2 : ℕ):ℚ) ≤ d+d) : ¬ Near 5 d b (c^2) := by
  intro hb
  have hc' : PU 5 c := (show Near 5 (d-1) c 1 from hc.high).one (by omega)
  have he := hb.power_gain (by decide) (hc'.pow _) (by omega) (pow_ne_zero 2 hk)
  rw [← pow_mul] at he
  have hh := he.symm.trans (h.height.down hle)
  have hz := (power_distance (i := padicValRat 5 (↑(k^2 : ℕ):ℚ)+1) hc (by omega)
      (2*k^2) (j^2)).mp (by
    rw [show d-1+(padicValRat 5 (↑(k^2 : ℕ):ℚ)+1) = d+padicValRat 5 (↑(k^2 : ℕ):ℚ) by ring]
    exact hh)
  push_cast at hz
  exact two_squares (show Val 5 _ ((k:ℚ)^2) from ⟨pow_ne_zero _ (by exact_mod_cast hk),rfl⟩) hz

lemma cancel_second {b' c' z : ℚ} {i : ℤ} (hc : PU 5 c')
    (hs : Near 5 i b' c') (ht : Near 5 i (b*c') (b'*z)) (hz : Reg 5 z) :
    Near 5 i b z := by
  have he := ht.trans (hs.right hz)
  rw [mul_comm c' z] at he
  exact he.cancel hc

end Kdv.Proof.Kummer
