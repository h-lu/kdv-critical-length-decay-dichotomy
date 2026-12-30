module

public import KdvSolution.Proof.GeneratorSpin
public import KdvSolution.Proof.PlaneActions

/-!
# Characterization of rotating equilibria by stationary action coordinates
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

open Variation ProfileLift
variable {N : ℕ} {a i : Pair} {z v : Z N} {t s x y : ℝ} {q : NormalForm N}

theorem tangent_complex {z w : ℂ} (hz : z ≠ 0) (hw : inner ℝ z w = 0)
    {p : ℝ} (hp : p ≠ 0) :
    ∃ s : ℝ, w = s • (z * (-Complex.I * p)) := by
  change (w * conj z).re = 0 at hw
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,mul_neg,sub_neg_eq_add] at hw
  have h1 : (w/z).re = 0 := by rw [Complex.div_re,← add_div,hw,zero_div]
  have h2 := Complex.re_add_im (w/z)
  rw [h1,Complex.ofReal_zero,zero_add] at h2
  refine ⟨-(w/z).im/p,?_⟩
  rw [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_neg]
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast hp
  calc
    _ = (w/z).im * Complex.I * z := by rw [h2, div_mul_cancel₀ _ hz]
    _ = _ := by field_simp

theorem c_spin (hN : Critical N) (s : ℝ) (z : Z N) : c (spinGen hN s z) = 0 := by
  change standing N (s • AM z) = 0
  rw [map_smul,show standing N (AM z) = _ from c_AM hN z,smul_zero]

theorem amp_spin (hN : Critical N) (ha : a ∈ positive N) (s : ℝ) (z : Z N) :
    amplitude (spinGen hN s z) a = s • (amplitude z a * (-Complex.I * freq N a)) := by
  change oscillating N a (s • AM z) = _
  rw [map_smul,show oscillating N a (AM z) = _ from amp_AM (pos_signed ha) z]

namespace NormalForm

theorem standing_F_zero (q : NormalForm N) (hx : X z = 0 ∨ X z = 9) : c (F q.m z) = 0 := by
  rw [q.c_F]
  unfold X at hx
  rcases hx with hx | hx
  · have hp := q.length
    have he : c z = 0 := sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hx).resolve_left (by positivity))
    rw [he]; ring
  · linear_combination -c z/18 * hx

theorem fixed_F (q : NormalForm N) (hx : X z = 0 ∨ X z = 9)
    (hz : ∀ i ∈ positive N, amplitude z i = 0) : F q.m z = 0 := by
  have hr (t : ℝ) : R t z = z :=
    coord_ext q.crit (c_rotate q.crit _ _) fun i hi => by rw [amp_rotate hi,hz i hi,mul_zero]
  have hd : AM (F q.m z) = 0 := by
    apply (R_deriv_zero (F q.m z)).unique
    simp only [← q.F_rotate,hr]
    exact hasDerivAt_const _ _
  apply coord_ext q.crit
  · rw [q.standing_F_zero hx]
    exact (map_zero (standing N)).symm
  intro i hi
  have ht := amp_AM (pos_signed hi) (F q.m z)
  have h0 : amplitude (0 : Z N) i = 0 := map_zero (oscillating N i)
  rw [hd,h0] at ht
  have he : (freq N i:ℂ) ≠ 0 := by exact_mod_cast (frequency_pos hi).ne'
  rw [h0]
  exact (mul_eq_zero.mp ht.symm).resolve_right (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) he)

theorem amp_orthogonal (q : NormalForm N) (ha : a ∈ positive N) (hs : separated N a)
    (hz : OnPlane a z) (hy : Y z a * (1-b N a*X z-δ N a*Y z a) = 0) :
    inner ℝ (amplitude z a) (amplitude (F q.m z) a) = 0 := by
  have hd : HasDerivAt (fun t : ℝ => amplitude (z+t • F q.m z) a)
      (amplitude (F q.m z) a) 0 :=
    (oscillating N a).hasFDerivAt.comp_hasDerivAt _ (q.line_F z)
  have he := (hd.norm_sq.const_mul (12*len N)).unique (q.F_Y ha hs hz)
  simp only [zero_smul,add_zero,hy] at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (by norm_num) q.length.ne'))).resolve_left (by norm_num)

theorem tangent_F (q : NormalForm N) (ha : a ∈ positive N) (hs : separated N a)
    (hz : OnPlane a z) (hx : X z = 0 ∨ X z = 9)
    (hy : Y z a * (1-b N a*X z-δ N a*Y z a) = 0) :
    ∃ s, F q.m z = spinGen q.crit s z := by
  by_cases he : amplitude z a = 0
  · have h0 (i) (hi : i ∈ positive N) : amplitude z i = 0 :=
      if h : i = a then h.symm ▸ he else hz i hi h
    exact ⟨0,by simp [q.fixed_F hx h0,spinGen]⟩
  obtain ⟨s,h⟩ := tangent_complex he (q.amp_orthogonal ha hs hz hy) (frequency_pos ha).ne'
  refine ⟨s,coord_ext q.crit (by rw [q.standing_F_zero hx,c_spin]) fun i hi => ?_⟩
  rw [amp_spin _ hi]
  by_cases hia : i = a
  · exact hia.symm ▸ h
  rw [q.F_plane ha hs hz i hi hia,hz i hi hia,zero_mul,smul_zero]

end NormalForm

end Kdv.Proof
