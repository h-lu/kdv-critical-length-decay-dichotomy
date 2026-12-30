module

public import KdvSolution.Proof.Append

/-!
# Uniform continuation on bounded sets of data
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {L T t R : ℝ} {hL : 0 < L} {u v f p q k : ℝ → H L ℝ} {g r : ℝ → ℝ}
  {x y : H L ℝ}

structure WindowControl (hL : 0 < L) (T R C : ℝ) : Prop where
  nonneg : 0 ≤ C
  exists_solution : ∀ x : H L ℝ, ‖x‖ ≤ R → ∃ u f, Semi hL T x u f
  compare : ∀ {x y : H L ℝ} {u p f k}, ‖x‖ ≤ R → ‖y‖ ≤ R →
    Semi hL T x u f → Semi hL T y p k →
      (∫ s, ‖f s - k s‖ ∂interval T) ≤ C * ‖x-y‖

theorem control_short (hT : 0 < T) (hR : 0 < R) (hs : Short hL R T) :
    WindowControl hL T R 1 := by
  refine ⟨zero_le_one,fun _ hx => short_existence hL hT hx hs,?_⟩
  intro x y u p f k hx hy h j
  rw [one_mul]
  exact h.short_compare j hT hR hx hy hs

theorem WindowControl.append {S C D : ℝ} (hT : 0 < T) (hS : 0 < S)
    (a : WindowControl hL T R C) (b : WindowControl hL S R D) :
    WindowControl hL (T+S) R (C+D*(1+C)) := by
  refine ⟨add_nonneg a.nonneg (mul_nonneg b.nonneg (add_nonneg zero_le_one a.nonneg)),?_,?_⟩
  · intro x hx
    obtain ⟨u,f,h⟩ := a.exists_solution x hx
    have ht := (h.dissipates hT (right_mem_Icc.mpr hT.le)).trans hx
    obtain ⟨p,k,j⟩ := b.exists_solution (u T) ht
    exact ⟨_,_,h.paste hT.le hS.le j⟩
  intro x y u p f k hx hy h j
  have hm := le_add_of_nonneg_right (a:=T) hS.le
  have hu := ((h.mono hm).dissipates hT (right_mem_Icc.mpr hT.le)).trans hx
  have hp := ((j.mono hm).dissipates hT (right_mem_Icc.mpr hT.le)).trans hy
  exact h.compare_append hT.le hS.le j (a.compare hx hy (h.mono hm) (j.mono hm))
    (b.compare hu hp (h.restart hT.le hS.le) (j.restart hT.le hS.le)) b.nonneg

theorem finite_control (hL : 0 < L) (hR : 0 < R) (hT : 0 < T) :
    ∃ C, WindowControl hL T R C := by
  obtain ⟨δ,hδ,hs⟩ := short_exists hL hR
  obtain ⟨n,hn⟩ := exists_nat_gt (T/δ)
  have hb := ((div_lt_iff₀ hδ).mp hn).le
  clear hn
  induction n generalizing T with
  | zero => simp [hT.not_ge] at hb
  | succ n ih =>
    rcases le_or_gt T δ with ht|ht
    · exact ⟨1,control_short hT hR (hs.mono ht)⟩
    have hp : 0 < T-δ := sub_pos.mpr ht
    have he : T-δ ≤ (n:ℝ)*δ := by push_cast at hb; linarith
    obtain ⟨C,hC⟩ := ih hp he
    have h := hC.append hp hδ (control_short hδ hR hs)
    rw [sub_add_cancel] at h
    exact ⟨_,h⟩

theorem finite_exists (hL : 0 < L) (hT : 0 < T) (x : H L ℝ) : ∃ u f, Semi hL T x u f := by
  obtain ⟨_,h⟩ := finite_control hL (show 0 < ‖x‖ + 1 by positivity) hT
  exact h.exists_solution x (by linarith)

theorem Semi.unique (h : Semi hL T x u f) (j : Semi hL T x p k) (hT : 0 < T) :
    EqOn u p (Icc 0 T) ∧ f =ᵐ[interval T] k := by
  obtain ⟨C,hC⟩ := finite_control hL (show 0 < ‖x‖ + 1 by positivity) hT
  have hh := hC.compare (by linarith) (by linarith) h j
  rw [sub_self,norm_zero,mul_zero,← h.diff_cost j] at hh
  have he := sub_eq_zero.mp (norm_eq_zero.mp (hh.antisymm (norm_nonneg _)))
  have he' : f =ᵐ[interval T] k := by
    refine h.eqn.1.coeFn_toL1.symm.trans ?_
    change ⇑h.data.2 =ᵐ[interval T] k
    rw [he]
    exact j.eqn.1.coeFn_toL1
  exact ⟨h.eqn.unique j.eqn he',he'⟩

theorem Semi.agree {S : ℝ} (h : Semi hL T x u f) (j : Semi hL S x p k)
    (hT : 0 < T) (hS : 0 < S) : EqOn u p (Icc 0 (min T S)) :=
  ((h.mono (min_le_left _ _)).unique (j.mono (min_le_right _ _)) (lt_min hT hS)).1

end Kdv.Proof
