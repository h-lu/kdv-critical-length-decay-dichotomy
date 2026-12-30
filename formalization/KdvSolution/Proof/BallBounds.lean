module

public import KdvSolution.Proof.Balls

/-!
# Soundness of the scaled integer disk arithmetic
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Ball


variable {x y : ℂ} {A B : Box}

def pt (a b : ℤ) : ℂ := (a:ℂ) + b * Complex.I
def Covers (A : Box) (x : ℂ) := ‖(S:ℂ)*x - pt A.a A.b‖ ≤ (A.t : ℝ)
theorem Spos : 0 < S := by decide
theorem SposR : (0:ℝ) < S := by exact_mod_cast Spos
theorem Snorm : ‖(S:ℂ)‖ = (S:ℝ) := by rw [Complex.norm_intCast,abs_of_pos SposR]

theorem pt_bound (a b : ℤ) : ‖pt a b‖ ≤ ((|a|+|b|:ℤ) : ℝ) := by
  refine (norm_add_le _ _).trans ?_
  simp

theorem Covers.radius (h : Covers A x) : 0 ≤ (A.t:ℝ) := (norm_nonneg _).trans h

theorem Covers.bound (h : Covers A x) : ‖(S:ℂ)*x‖ ≤ (upper A:ℝ) := by
  have ht := (norm_sub_norm_le _ _).trans h
  unfold upper mag
  rw [Int.cast_add]
  linarith only [ht, pt_bound A.a A.b]

theorem Covers.sq (h : Covers A x) :
    (lo A : ℝ) ≤ (S:ℝ)^2 * ‖x‖^2 ∧ (S:ℝ)^2 * ‖x‖^2 ≤ (hi A : ℝ) := by
  have hb := abs_norm_sub_norm_le _ _ |>.trans h
  have ht := mul_le_mul hb
    (show |‖(S:ℂ)*x‖ + ‖pt A.a A.b‖| ≤ (2:ℝ)*mag A + A.t by
      rw [abs_of_nonneg (by positivity)]
      have hk := h.bound
      rw [upper,Int.cast_add] at hk
      have hd : ‖pt A.a A.b‖ ≤ (mag A:ℝ) := pt_bound _ _
      linarith) (abs_nonneg _) h.radius
  rw [← abs_mul,mul_comm (_-_) (_+_),← sq_sub_sq, norm_mul,Snorm,mul_pow] at ht
  have he : ‖pt A.a A.b‖^2 = (A.a:ℝ)*A.a + (A.b:ℝ)*A.b := by
    simp [Complex.sq_norm,Complex.normSq_apply,pt]
  rw [he] at ht
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  unfold lo hi err
  push_cast
  constructor <;> linarith

theorem Covers.plus (h : Covers A x) (g : Covers B y) : Covers (plus A B) (x+y) := by
  have ht := norm_add_le_of_le h g
  unfold Covers Ball.plus
  simp only [pt,Int.cast_add] at ht ⊢
  convert ht using 2
  ring

theorem Covers.minus (h : Covers A x) : Covers (minus A) (-x) := by
  have ht := h
  unfold Covers Ball.minus
  simp only [pt,Int.cast_neg]
  rw [show (S:ℂ)*(-x) - (-↑A.a + -↑A.b * Complex.I) = -((S:ℂ)*x-pt A.a A.b) by
    rw [pt]; ring,norm_neg]
  exact ht

theorem Covers.diff (h : Covers A x) (g : Covers B y) : Covers (diff A B) (x-y) :=
  h.plus g.minus

theorem covers_one : Covers one 1 := by simp [Covers,one,pt]
theorem covers_int (n : ℤ) : Covers (reInt n) n := by simp [Covers,reInt,pt]

theorem round_bound (z : ℂ) (a b t n : ℤ) (hn : 0 < n)
    (h : ‖z-pt a b‖ ≤ (t:ℝ)) :
    ‖z/(n:ℂ)-pt (a/n) (b/n)‖ ≤ ((t/n+3:ℤ):ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc (v : ℤ) : ((v%n:ℤ):ℂ) + (n:ℂ) * ((v/n:ℤ):ℂ) = v := by
    exact_mod_cast Int.emod_add_mul_ediv v n
  have he : (n:ℂ)*(z/(n:ℂ)-pt (a/n) (b/n)) = (z-pt a b) + pt (a%n) (b%n) := by
    rw [mul_sub,mul_div_cancel₀ _ hne]
    unfold pt
    linear_combination -(hc a) - Complex.I*(hc b)
  apply le_of_mul_le_mul_left _ hn'
  rw [← abs_of_pos hn',← Complex.norm_intCast,← norm_mul,he,Complex.norm_intCast,abs_of_pos hn']
  refine (norm_add_le_of_le h (pt_bound _ _)).trans ?_
  norm_cast
  have hi (v : ℤ) : |v%n| ≤ n := by
    rw [abs_of_nonneg (Int.emod_nonneg _ hn.ne')]
    exact (Int.emod_lt_of_pos _ hn).le
  linarith only [hi a,hi b,Int.emod_lt_of_pos t hn, Int.emod_add_mul_ediv t n]

theorem Covers.quot (h : Covers A x) {n : ℕ} (hn : 0 < n) :
    Covers (quot A n) (x/n) := by
  have ht := round_bound _ _ _ _ (n:ℤ) (by omega) h
  rw [Int.cast_natCast,mul_div_assoc] at ht
  exact ht

theorem Covers.prod (h : Covers A x) (g : Covers B y) : Covers (prod A B) (x*y) := by
  have e := norm_add_le_of_le
    (show ‖((S:ℂ)*x) * (S*y-pt B.a B.b)‖ ≤ (upper A:ℝ) * B.t by
      rw [norm_mul]; exact mul_le_mul h.bound g (norm_nonneg _) ((norm_nonneg _).trans h.bound))
    (show ‖((S:ℂ)*x-pt A.a A.b) * pt B.a B.b‖ ≤ (A.t:ℝ) * mag B by
      rw [norm_mul]; exact mul_le_mul h (pt_bound _ _) (norm_nonneg _) h.radius)
  have he : (S:ℂ)*((S:ℂ)*(x*y))-pt (A.a*B.a-A.b*B.b) (A.a*B.b+A.b*B.a) =
      S*x*(S*y-pt B.a B.b) + (S*x-pt A.a A.b)*pt B.a B.b := by
    unfold pt
    push_cast
    linear_combination (A.b:ℂ)*B.b * Complex.I_sq
  rw [← he,← Int.cast_mul,← Int.cast_mul,← Int.cast_add] at e
  have ht := round_bound _ _ _ _ S Spos e
  rw [mul_div_cancel_left₀ _ (show (S:ℂ) ≠ 0 by exact_mod_cast Spos.ne')] at ht
  exact ht

end Kdv.Proof.Ball
