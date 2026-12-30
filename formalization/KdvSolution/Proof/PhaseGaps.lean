module

public import KdvSolution.Proof.SpatialCubic

/-!
# The four endpoint conditions force two positive integral gaps
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {L p : ℝ} {x y z : ℂ} {r s w : ℝ → ℂ}

namespace Standing

theorem phase (hL : 0 < L) (h : Standing L p r s w) (q : Vieta3 p x y z) :
    w L = Complex.exp (Complex.I * x * L) * w 0 := by
  simpa only [h.left',mul_zero,add_zero] using
    h.sys.endpoint hL q.exponent h.left h.right h.right'

theorem distinct (hL : 0 < L) (h : Standing L p r s w) (hw : w 0 ≠ 0)
    (q : Vieta3 p x y z) : x ≠ y := by
  rintro rfl
  have hd : 3*(Complex.I*x)^2+1 = 0 := by
    rw [mul_pow,Complex.I_sq]
    linear_combination q.pair - 2*x*q.sum
  have he := h.sys.repeated hL q.exponent hd L (right_mem_Icc.mpr hL.le)
  simp only [h.left,h.left',h.right,h.right',moment,mul_zero,add_zero,zero_sub,neg_eq_zero] at he
  have hn := (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr hL.ne')
  rw [h.phase hL q] at hn
  exact mul_ne_zero (Complex.exp_ne_zero _) hw hn

theorem gap_int (hL : 0 < L) (h : Standing L p r s w) (hw : w 0 ≠ 0)
    (q : Vieta3 p x y z) : ∃ n : ℤ, y * L = x * L + 2 * (π:ℂ) * n := by
  have he := mul_right_cancel₀ hw ((h.phase hL q.cycle).symm.trans (h.phase hL q))
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  refine ⟨n,mul_left_cancel₀ Complex.I_ne_zero ?_⟩
  linear_combination hn

end Standing

def OrderedGaps (L p : ℝ) := ∃ (x y z : ℂ) (k l : ℕ), Vieta3 p x y z ∧ 0 < k ∧ 0 < l ∧
  y * L = x * L + 2 * (π:ℂ) * k ∧ z * L = y * L + 2 * (π:ℂ) * l

theorem make_gaps {a : ℂ} {i j m : ℤ} (q : Vieta3 p x y z)
    (hx : x * L = a + 2 * (π:ℂ) * i) (hy : y * L = a + 2 * (π:ℂ) * j)
    (hz : z * L = a + 2 * (π:ℂ) * m) (h1 : i < j) (h2 : j < m) : OrderedGaps L p := by
  have he1 : (((j-i).toNat : ℕ):ℂ) = (j:ℂ)-i := by
    rw [← Int.cast_sub,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  have he2 : (((m-j).toNat : ℕ):ℂ) = (m:ℂ)-j := by
    rw [← Int.cast_sub,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  refine ⟨x,y,z,(j-i).toNat,(m-j).toNat,q,by omega,by omega,?_,?_⟩
  · rw [he1,hx,hy]; ring
  · rw [he2,hy,hz]; ring

theorem Standing.gaps (hL : 0 < L) (h : Standing L p r s w) (hw : w 0 ≠ 0) :
    OrderedGaps L p := by
  obtain ⟨x,y,z,q⟩ := spatial_roots p
  obtain ⟨j,hy⟩ := h.gap_int hL hw q
  obtain ⟨m,hz⟩ := h.gap_int hL hw q.cycle.cycle.swap
  have hx : x * (L:ℂ) = x * L + 2 * (π:ℂ) * ((0:ℤ):ℂ) := by simp
  have hn := Complex.ofReal_ne_zero.mpr hL.ne'
  have hj : j ≠ 0 := by
    rintro rfl
    exact h.distinct hL hw q (mul_right_cancel₀ hn (by simpa using hy.symm))
  have hm : m ≠ 0 := by
    rintro rfl
    exact h.distinct hL hw q.cycle.cycle (mul_right_cancel₀ hn (by simpa using hz))
  have hjm : j ≠ m := by
    rintro rfl
    exact h.distinct hL hw q.cycle (mul_right_cancel₀ hn (hy.trans hz.symm))
  have ord : 0 < j ∧ j < m ∨ 0 < m ∧ m < j ∨ j < 0 ∧ 0 < m ∨ j < m ∧ m < 0 ∨
      m < 0 ∧ 0 < j ∨ m < j ∧ j < 0 := by omega
  rcases ord with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact make_gaps q hx hy hz a b
  · exact make_gaps q.cycle.cycle.swap hx hz hy a b
  · exact make_gaps q.swap hy hx hz a b
  · exact make_gaps q.cycle hy hz hx a b
  · exact make_gaps q.cycle.cycle hz hx hy a b
  · exact make_gaps q.cycle.swap hz hy hx a b

end Kdv.Proof
