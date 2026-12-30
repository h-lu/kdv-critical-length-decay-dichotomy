module

public import KdvSolution.Proof.Imaginary
public import KdvSolution.Proof.CubicRoots

/-!
# Simplicity of the spatial initial-value problem at every real frequency
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {L p : ℝ} {x y z : ℂ} {r s w a b c : ℝ → ℂ}

structure Vieta3 (p : ℝ) (x y z : ℂ) : Prop where
  sum : x+y+z = 0
  pair : x*y+x*z+y*z = -1
  prod : x*y*z = -p

theorem spatial_roots (p : ℝ) : ∃ x y z, Vieta3 p x y z := by
  obtain ⟨r,h⟩ := factor_triple (A:=(1:ℂ)) (B:=(p:ℂ)) (IsAlgClosed.splits _)
  obtain ⟨ha,hb,hc⟩ := vieta h
  exact ⟨_,_,_,ha,hb,hc⟩

namespace Vieta3

theorem cycle (h : Vieta3 p x y z) : Vieta3 p y z x :=
  ⟨by linear_combination h.sum,by linear_combination h.pair,by linear_combination h.prod⟩

theorem swap (h : Vieta3 p x y z) : Vieta3 p y x z :=
  ⟨by linear_combination h.sum,by linear_combination h.pair,by linear_combination h.prod⟩

theorem root (h : Vieta3 p x y z) : x - x^3 = p := by
  linear_combination -x^2 * h.sum + x * h.pair - h.prod

theorem exponent (h : Vieta3 p x y z) :
    (Complex.I*x)^3 + Complex.I*x = Complex.I * p := by
  rw [mul_pow,show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq,neg_one_mul],← h.root]
  ring

theorem two (h : Vieta3 p x y z) : x ≠ y ∨ x ≠ z := by
  by_contra! hh
  obtain ⟨rfl,rfl⟩ := hh
  have hx : x = 0 := by linear_combination h.sum / 3
  have he := h.pair
  rw [hx] at he
  norm_num at he

theorem initial (h : Vieta3 p x y z) (hL : 0 < L) (q : System L p r s w)
    (h0 : r 0 = 0) (h1 : s 0 = 0) (h2 : w 0 = 0) :
    ∀ t ∈ Icc 0 L, r t = 0 ∧ s t = 0 ∧ w t = 0 := by
  rcases h.two with he|he
  · exact q.zero_initial hL h.exponent h.cycle.exponent
      (fun hxy => he (mul_left_cancel₀ Complex.I_ne_zero hxy)) h0 h1 h2
  · exact q.zero_initial hL h.exponent h.cycle.cycle.exponent
      (fun hxz => he (mul_left_cancel₀ Complex.I_ne_zero hxz)) h0 h1 h2

end Vieta3

theorem Standing.trivial (hL : 0 < L) (h : Standing L p r s w) (hw : w 0 = 0) :
    ∀ t ∈ Icc 0 L, r t = 0 := by
  obtain ⟨_,_,_,q⟩ := spatial_roots p
  exact fun t ht => (q.initial hL h.sys h.left h.left' hw _ ht).1

theorem Standing.w_ne (hL : 0 < L) {u : H L ℂ} (h : Standing L p r s w)
    (hu : u ≠ 0) (he : ⇑u =ᵐ[interval L] r) : w 0 ≠ 0 := by
  intro hw
  apply hu
  apply Lp.ext
  filter_upwards [he,ae_closed L,Lp.coeFn_zero ℂ 2 (interval L)] with t ht hm hz
  exact (ht.trans (h.trivial hL hw _ hm)).trans hz.symm

theorem System.scale (h : System L p r s w) (d : ℂ) :
    System L p (fun t => d*r t) (fun t => d*s t) (fun t => d*w t) := by
  intro t ht
  obtain ⟨h1,h2,h3⟩ := h t ht
  exact ⟨h1.const_mul d,h2.const_mul d,(h3.const_mul d).congr_deriv (by ring)⟩

theorem Standing.proportional (hL : 0 < L) (h : Standing L p r s w)
    (k : Standing L p a b c) (hc : c 0 ≠ 0) :
    ∃ d : ℂ, ∀ t ∈ Icc 0 L, r t = d*a t := by
  let d := w 0 / c 0
  have hk : Standing L p (r - fun t => d*a t) (s - fun t => d*b t) (w - fun t => d*c t) := by
    refine ⟨h.sys.sub (k.sys.scale d),?_,?_,?_,?_⟩ <;>
      simp [h.left,h.left',h.right,h.right',k.left,k.left',k.right,k.right']
  have he := hk.trivial hL (by simp [d,div_mul_cancel₀ _ hc])
  exact ⟨d,fun t ht => sub_eq_zero.mp (he t ht)⟩

end Kdv.Proof
