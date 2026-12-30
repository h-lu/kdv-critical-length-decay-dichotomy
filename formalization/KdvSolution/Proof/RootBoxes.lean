module

public import KdvSolution.Proof.BallExp
public import KdvSolution.Proof.Harmonics

/-!
# Integer isolation of a real root and the remaining quadratic factor
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Ball


structure Cert where
  u : ℤ
  v : ℤ
  d : ℤ
  imag : Bool
  i : ℤ
  j : ℤ

def rootsOK (N : ℕ) (b : ℤ) (r : Cert) : Prop :=
  0 ≤ r.u ∧ 0 ≤ r.v ∧ 0 ≤ r.d ∧
  r.u^3 - 3*N*r.u*S^2 ≤ b*S^3 ∧ b*S^3 ≤ (r.u+1)^3 - 3*N*(r.u+1)*S^2 ∧
  (if r.imag then
    r.v^2 ≤ 3*r.u^2-12*N*S^2 ∧ 3*(r.u+1)^2-12*N*S^2 ≤ (r.v+r.d)^2
  else
    r.v^2 ≤ 12*N*S^2-3*(r.u+1)^2 ∧ 12*N*S^2-3*r.u^2 ≤ (r.v+r.d)^2)

instance (N : ℕ) (b : ℤ) (r : Cert) : Decidable (rootsOK N b r) := by
  unfold rootsOK
  split <;> infer_instance

def posBox (r : Cert) : Box := ⟨r.u,0,1⟩
def radBox (r : Cert) : Box :=
  if r.imag then ⟨0,r.v,r.d⟩ else ⟨r.v,0,r.d⟩

def left (r : Cert) := minus (posBox r)
def mid (r : Cert) := quot (plus (posBox r) (radBox r)) 2
def last (r : Cert) := quot (diff (posBox r) (radBox r)) 2

variable {N : ℕ} {b : ℤ} {r : Cert}

theorem first_root (h : rootsOK N b r) :
    ∃ x : ℝ, (r.u:ℝ) ≤ S*x ∧ S*x ≤ (r.u:ℝ)+1 ∧ x^3-3*N*x = b := by
  let f := fun z : ℝ => z^3 - 3*N*z*(S:ℝ)^2
  have hf : Continuous f := by unfold f; fun_prop
  have ht : (b:ℝ)*S^3 ∈ Icc (f r.u) (f (r.u+1)) := by
    constructor
    · unfold f; exact_mod_cast h.2.2.2.1
    · unfold f; exact_mod_cast h.2.2.2.2.1
  obtain ⟨z,hz,hv⟩ := intermediate_value_Icc (by linarith : (r.u:ℝ) ≤ r.u+1)
    hf.continuousOn ht
  refine ⟨z/S,?_,?_,?_⟩
  · rw [mul_div_cancel₀ _ SposR.ne']; exact hz.1
  · rw [mul_div_cancel₀ _ SposR.ne']; exact hz.2
  · unfold f at hv
    have := SposR.ne'
    field_simp
    linear_combination hv

theorem cover_real {u d : ℤ} {x : ℝ}
    (h : (u:ℝ) ≤ S*x) (h' : S*x ≤ (u:ℝ)+d) : Covers ⟨u,0,d⟩ x := by
  have he : |(S:ℝ)*x-u| ≤ (d:ℝ) := abs_le.mpr (by constructor <;> linarith)
  simp only [Covers,pt,Int.cast_zero,zero_mul,add_zero]
  simpa using (show ‖(((S:ℝ)*x-u:ℝ):ℂ)‖ ≤ (d:ℝ) by rw [Complex.norm_real,Real.norm_eq_abs]; exact he)

theorem imaginary {u d : ℤ} {x : ℝ} (h : Covers ⟨u,0,d⟩ x) :
    Covers ⟨0,u,d⟩ ((x:ℂ)*Complex.I) := by
  simp only [Covers,pt,Int.cast_zero,zero_mul,add_zero,zero_add] at h ⊢
  rw [← mul_assoc,← sub_mul,norm_mul,Complex.norm_I,mul_one]
  exact h

theorem real_radical {z : ℝ} (h : rootsOK N b r) (hl : (r.v:ℝ)^2 ≤ S^2*z)
    (hu : (S:ℝ)^2*z ≤ ((r.v:ℝ)+r.d)^2) :
    ∃ y : ℝ, y^2 = z ∧ Covers ⟨r.v,0,r.d⟩ y := by
  let w := Real.sqrt ((S:ℝ)^2*z)
  have hw : w^2 = (S:ℝ)^2*z := Real.sq_sqrt ((sq_nonneg _).trans hl)
  refine ⟨w/S,?_,cover_real ?_ ?_⟩
  · have := SposR.ne'
    field_simp
    linear_combination hw
  · rw [mul_div_cancel₀ _ SposR.ne']; exact Real.le_sqrt_of_sq_le hl
  · rw [mul_div_cancel₀ _ SposR.ne']
    exact Real.sqrt_le_iff.mpr ⟨add_nonneg (by exact_mod_cast h.2.1)
      (by exact_mod_cast h.2.2.1),hu⟩

theorem second_factor (h : rootsOK N b r) {x : ℝ}
    (hl : (r.u:ℝ) ≤ S*x) (hu : S*x ≤ (r.u:ℝ)+1) :
    ∃ y : ℂ, y^2 = 12*N-3*(x:ℂ)^2 ∧ Covers (radBox r) y := by
  have hv : (0:ℝ) ≤ r.u := by exact_mod_cast h.1
  have h1 := pow_le_pow_left₀ hv hl 2
  have h2 := pow_le_pow_left₀ (hv.trans hl) hu 2
  have ht := h.2.2.2.2.2
  rw [mul_pow] at h1 h2
  by_cases hi : r.imag = true
  · rw [ite_eq_left hi] at ht
    have e : (r.v:ℝ)^2 ≤ 3*r.u^2-12*N*S^2 := by exact_mod_cast ht.1
    have f : 3*((r.u:ℝ)+1)^2-12*N*S^2 ≤ ((r.v:ℝ)+r.d)^2 := by exact_mod_cast ht.2
    obtain ⟨y,hy,hb⟩ := real_radical (z:=3*x^2-12*N) h (by nlinarith) (by nlinarith)
    refine ⟨(y:ℂ)*Complex.I,?_,by rw [radBox,ite_eq_left hi]; exact imaginary hb⟩
    rw [mul_pow,Complex.I_sq]
    have hy' : (y:ℂ)^2 = 3*(x:ℂ)^2-12*N := by exact_mod_cast hy
    rw [hy']; ring
  · rw [ite_eq_right hi] at ht
    have e : (r.v:ℝ)^2 ≤ 12*N*S^2-3*((r.u:ℝ)+1)^2 := by exact_mod_cast ht.1
    have f : 12*N*(S:ℝ)^2-3*r.u^2 ≤ ((r.v:ℝ)+r.d)^2 := by exact_mod_cast ht.2
    obtain ⟨y,hy,hb⟩ := real_radical (z:=12*N-3*x^2) h (by nlinarith) (by nlinarith)
    refine ⟨y,by exact_mod_cast hy,by rw [radBox,ite_eq_right hi]; exact hb⟩


theorem covered_roots {σ : ℝ} (hb : ρ N ^ 3 * σ = b) (h : rootsOK N b r) :
    ∃ a : Fin 3 → ℂ, RootList N σ a ∧ Covers (left r) (a 0) ∧
      Covers (mid r) (a 1) ∧ Covers (last r) (a 2) := by
  obtain ⟨x,hx,hx',he⟩ := first_root h
  obtain ⟨y,hy,hc⟩ := second_factor h hx hx'
  have hp : Covers (posBox r) x := cover_real hx (by simpa only [Int.cast_one] using hx')
  have hh : (x:ℂ)^3 - 3*N*(x:ℂ) = (ρ N : ℂ)^3 * σ := by exact_mod_cast he.trans hb.symm
  refine ⟨![-(x:ℂ),(x+y)/2,(x-y)/2],?_,hp.minus,?_,?_⟩
  · rw [RootList,Fin.prod_univ_three]
    apply factor_of_vieta
    · simp; ring
    · simp; linear_combination -hy/4
    · simp; linear_combination hh - (x:ℂ)*hy/4
  · simpa [mid] using (hp.plus hc).quot (show 0 < 2 by decide)
  · simpa [last] using (hp.diff hc).quot (show 0 < 2 by decide)

end Kdv.Proof.Ball
