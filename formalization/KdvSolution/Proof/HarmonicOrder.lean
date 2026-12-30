module

public import KdvSolution.Proof.TimeOrthogonal

/-!
# Orthogonality of a pure frequency to cubic products of one oscillatory pair
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {p q x y z : ℝ} {k m : ℤ} {a i : Pair} {u : Z N}

structure HarmonicOrder (N : ℕ) (p : ℝ) (k : ℤ) (x : ℝ) : Prop where
  harmonic : HarmonicAt N x
  mul : ∃ m : ℤ, -k ≤ m ∧ m ≤ k ∧ x = m*p

namespace HarmonicOrder

theorem zero (N : ℕ) (p : ℝ) : HarmonicOrder N p 1 0 :=
  ⟨osc_zero _,0,by norm_num,by norm_num,by simp⟩

theorem one (hp : HarmonicAt N p) : HarmonicOrder N p 1 p :=
  ⟨hp,1,by norm_num,le_rfl,by simp⟩

theorem add (hx : HarmonicOrder N p k x) (hy : HarmonicOrder N p m y) :
    HarmonicOrder N p (k+m) (x+y) := by
  obtain ⟨i,hi,hj,rfl⟩ := hx.mul
  obtain ⟨j,hk,hl,rfl⟩ := hy.mul
  exact ⟨hx.harmonic.add hy.harmonic,i+j,by omega,by omega,by push_cast; ring⟩

theorem neg (hx : HarmonicOrder N p k x) : HarmonicOrder N p k (-x) := by
  obtain ⟨i,hi,hj,rfl⟩ := hx.mul
  exact ⟨hx.harmonic.neg,-i,by omega,by omega,by push_cast; ring⟩

def Outside (p q : ℝ) := q ≠ p ∧ q ≠ 2*p ∧ q ≠ 3*p

theorem excludes (hx : HarmonicOrder N p 3 x) (hp : 0 < p) (hq : 0 < q)
    (he : Outside p q) : x ≠ q := by
  obtain ⟨j,hl,hu,rfl⟩ := hx.mul
  obtain ⟨a,b,c⟩ := he
  intro hh
  interval_cases j <;> norm_num at hh <;> first | exact a hh.symm | exact b hh.symm | exact c hh.symm | linarith

variable (hc : Critical N) (hp : 0 < p) (hq : 0 < q) (hf : HarmonicAt N q) (he : Outside p q)
include hc hp hq hf he

theorem orthogonal (hx : HarmonicOrder N p 3 x) (a b : ℂ) :
    (∫ t, lineWave a x t * lineWave b q t ∂interval (period N)) = 0 := by
  have h1 : x+q ≠ 0 := by
    intro h
    exact (hx.neg.excludes hp hq he) (by linarith)
  have h2 : x + -q ≠ 0 := by
    intro h
    exact (hx.excludes hp hq he) (by linarith)
  simp_rw [line_product]
  rw [integral_div,integral_add (cont_int (line_cont _ _) _) (cont_int (line_cont _ _) _),
    line_int hc (hx.harmonic.add hf),line_int hc (hx.harmonic.add hf.neg),
    ite_eq_right h1,ite_eq_right h2,add_zero,zero_div]

omit hc hp hq hf he in
theorem lin_expand (a b : ℂ) (x y t : ℝ) (c : ℝ) :
    lineWave a x t * lineWave b y t * c =
      (lineWave (a*b) (x+y) t * c + lineWave (a*conj b) (x + -y) t * c)/2 := by
  rw [line_product]; ring

theorem two (hx : HarmonicOrder N p 2 x) (hy : HarmonicOrder N p 1 y) (a b c : ℂ) :
    (∫ t, lineWave a x t * lineWave b y t * lineWave c q t ∂interval (period N)) = 0 := by
  simp_rw [lin_expand]
  rw [integral_div,integral_add,
    orthogonal hc hp hq hf he (hx.add hy),orthogonal hc hp hq hf he (hx.add hy.neg),
    add_zero,zero_div]
  all_goals exact cont_int ((line_cont _ _).mul (line_cont _ _)) _

theorem three (hx : HarmonicOrder N p 1 x) (hy : HarmonicOrder N p 1 y)
    (hz : HarmonicOrder N p 1 z) (a b c d : ℂ) :
    (∫ t, lineWave a x t * lineWave b y t * lineWave c z t * lineWave d q t
      ∂interval (period N)) = 0 := by
  have hs (t : ℝ) : lineWave a x t * lineWave b y t * lineWave c z t * lineWave d q t =
      (lineWave (a*b) (x+y) t * lineWave c z t * lineWave d q t +
        lineWave (a*conj b) (x + -y) t * lineWave c z t * lineWave d q t) / 2 := by
    rw [lin_expand a b]; ring
  simp_rw [hs]
  rw [integral_div,integral_add,two hc hp hq hf he (hx.add hy) hz,
    two hc hp hq hf he (hx.add hy.neg) hz,add_zero,zero_div]
  all_goals exact cont_int (((line_cont _ _).mul (line_cont _ _)).mul (line_cont _ _)) _

end HarmonicOrder

end Kdv.Proof
