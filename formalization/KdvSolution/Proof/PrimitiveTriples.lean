module

public import KdvSolution.Proof.SexticExclusion
public import KdvSolution.Proof.CubicRoots

/-!
# Common integral triples from splitting, allowing repeated roots
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

def form {R : Type} [CommRing R] (a b : R) := a^2+a*b+b^2
def prod3 {R : Type} [CommRing R] (a b : R) := a*b*(a+b)

structure Triples (h : ℕ) (a b c d : ℤ) : Prop where
  prim : IsCoprime a b
  nz : prod3 a b ≠ 0
  norm : form c d = form a b
  product : prod3 c d = h*prod3 a b

lemma split_ab {A B : ℚ} (hs : SplitCubic A B) : ∃ a b : ℚ, A=form a b ∧ B=prod3 a b := by
  obtain ⟨r,hr⟩ := factor_triple (A := A) (B := B) hs
  obtain ⟨h₀,h₁,h₂⟩ := vieta hr
  rw [show r 2= -(r 0+r 1) by linarith] at h₁ h₂
  exact ⟨r 0,r 1,by unfold form; linear_combination h₁,by unfold prod3; linear_combination h₂⟩

lemma integral_root_general {A B : ℤ} {q : ℚ} (h : q^3-A*q+B=0) :
    ∃ x : ℤ, (x:ℚ) = q := by
  apply (IsIntegrallyClosed.isIntegral_iff (R := ℤ)).mp
  refine ⟨_,(poly_degree A B).1,?_⟩
  change Polynomial.aeval q (poly A B) = 0
  simp only [poly,map_add,map_sub,map_pow,map_mul,Polynomial.aeval_X,Polynomial.aeval_C]
  simpa using h

lemma primitive_triples {A B : ℚ} {h : ℕ} (hs : SplitCubic A B)
    (ht : SplitCubic A (h*B)) (hn : B ≠ 0) : ∃ a b c d, Triples h a b c d := by
  obtain ⟨x,y,hx,hy⟩ := split_ab hs
  obtain ⟨u,v,hu,hv⟩ := split_ab ht
  have hY : y ≠ 0 := fun he => hn (by simp [hy,prod3,he])
  let a := (x/y).num
  let b : ℤ := (x/y).den
  have hb : (b:ℚ) ≠ 0 := by unfold b; exact_mod_cast (x/y).den_nz
  have ha : (a:ℚ)/b=x/y := by simpa [a,b] using Rat.num_div_den (x/y)
  let t := (b:ℚ)/y
  have ht : t ≠ 0 := div_ne_zero hb hY
  have he : t*x=(a:ℚ) := by
    unfold t
    rw [div_mul_eq_mul_div]
    exact (div_eq_iff hY).mpr (by rw [mul_comm]; exact ((div_eq_div_iff hb hY).mp ha).symm)
  have hf : t*y=(b:ℚ) := div_mul_cancel₀ _ hY
  have h₁ : (form a b:ℤ) = t^2*A := by
    unfold form; push_cast; rw [← he,← hf,hx]; unfold form; ring
  have h₂ : (prod3 a b:ℤ) = t^3*B := by
    unfold prod3; push_cast; rw [← he,← hf,hy]; unfold prod3; ring
  have hu' : (form a b:ℤ) = form (t*u) (t*v) := by
    rw [h₁,hu]; unfold form; ring
  have hv' : ((h*prod3 a b:ℤ):ℚ) = prod3 (t*u) (t*v) := by
    rw [Int.cast_mul,Int.cast_natCast,h₂,← mul_assoc,mul_comm (h:ℚ),mul_assoc,hv]
    unfold prod3
    ring
  obtain ⟨c,hc⟩ := integral_root_general (A := form a b) (B := h*prod3 a b)
    (q := t*u) (by rw [hu',hv']; unfold form prod3; ring)
  obtain ⟨d,hd⟩ := integral_root_general (A := form a b) (B := h*prod3 a b)
    (q := t*v) (by rw [hu',hv']; unfold form prod3; ring)
  rw [← hc,← hd] at hu' hv'
  refine ⟨a,b,c,d,Int.isCoprime_iff_nat_coprime.mpr (by simpa [a,b] using (x/y).reduced),?_,?_,?_⟩
  · have hq : (↑(prod3 a b):ℚ) ≠ 0 := h₂.symm ▸ mul_ne_zero (pow_ne_zero _ ht) hn
    exact_mod_cast hq
  · unfold form at *
    exact_mod_cast hu'.symm
  · unfold prod3 at *
    exact_mod_cast hv'.symm

end Kdv.Proof.Kummer
