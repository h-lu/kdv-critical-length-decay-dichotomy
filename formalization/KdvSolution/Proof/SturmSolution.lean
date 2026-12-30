module

public import KdvSolution.Proof.SturmEquation

/-!
# Existence and uniqueness in the integrated Dirichlet formulation
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.SturmTheory


variable {L a b s t x : ℝ} {u p v : H L ℝ} {f g r w : ℝ → ℝ}

theorem replace_primitive (hL : 0 < L) (h : PrimitiveOn L f g) (he : EqOn r f (Icc 0 L)) :
    PrimitiveOn L r g := by
  refine ⟨h.int,fun t ht => ?_⟩
  rw [he ht,he (left_mem_Icc.mpr hL.le),h.val t ht]

theorem Driven.pack (h : Driven u a r f g) (hL : 0 < L) :
    Driven u a r (read (bundle h.first.cont)) (read (bundle h.second.cont)) := by
  have hx := read_bundle h.first.cont
  have hy := read_bundle h.second.cont
  have hz := left_mem_Icc.mpr hL.le
  refine ⟨h.source,(hx hz).trans h.left,(hy hz).trans h.slope,
    (replace_primitive hL h.first hx).congr (read_ae h.second.cont).symm,
    (replace_primitive hL h.second hy).congr ?_⟩
  filter_upwards [ae_closed L] with t ht
  rw [hx ht]

theorem unit_A (hL : 0 < L) (u : H L ℝ) : IsUnit (1-A hL u) :=
  coupled_unit hL _ _

theorem Driven.compare (h : Driven u a r f g) (hL : 0 < L) {y : PairPath L}
    (k : Driven u a r (read y.1) (read y.2)) :
    EqOn f (read y.1) (Icc 0 L) ∧ EqOn g (read y.2) (Icc 0 L) := by
  let z : PairPath L := (bundle h.first.cont,bundle h.second.cont)
  have hh (x : PairPath L) (hx : Driven u a r (read x.1) (read x.2)) :
      x = solve (A hL) (start L a + SturmTheory.source hL h.source) u :=
    (solve_iff _ _ _ (unit_A hL _) _).mpr ((driven_iff hL h.source).mp hx)
  have he : z = y := (hh z (h.pack hL)).trans (hh y k).symm
  rw [← he]
  exact ⟨(read_bundle h.first.cont).symm,(read_bundle h.second.cont).symm⟩

def solution (hL : 0 < L) (a : ℝ) := solve (A hL) (start L a)

theorem solution_analytic (hL : 0 < L) (a : ℝ) (u : H L ℝ) :
    AnalyticAt ℝ (solution hL a) u :=
  solve_analytic _ _ _ _ (unit_A hL _) (pencil hL)

theorem driven_solution (hL : 0 < L) (a : ℝ) (u : H L ℝ) :
    Driven u a (fun _ => 0) (read (solution hL a u).1) (read (solution hL a u).2) := by
  have h : Integrable (fun _ => (0:ℝ)) (interval L) := integrable_const _
  have he : source hL h = 0 := by
    apply Prod.ext
    · rfl
    ext t
    change (∫ _s, (0:ℝ) ∂interval t) = 0
    simp
  rw [driven_iff hL h,he,add_zero]
  exact (solve_iff (A hL) _ u (unit_A hL u) _).mp rfl

variable {N : ℕ} {z : State N}

theorem sturm_iff (hL : 0 < len N) :
    Sturm z a f g ↔ Driven z a (fun _ => 0) f g := by
  constructor
  · rintro ⟨hf,hg,h⟩
    obtain ⟨h₁,h₂⟩ := h 0 (left_mem_Icc.mpr hL.le)
    rw [show (∫ s in Ioo (0:ℝ) 0, g s) = 0 by simp] at h₁
    simp only [Ioo_self,setIntegral_empty,sub_zero] at h₂
    refine ⟨integrable_const _,h₁,h₂,⟨integral_closed hg,fun t ht => ?_⟩,
      ⟨(integrable_const _).sub (potential_int z hf),fun t ht => ?_⟩⟩
    · rw [h₁,zero_add]
      exact (h t ht).1
    rw [h₂,integral_sub (integrable_const _) ((potential_int z hf).mono_measure (small_interval ht.2)),
      integral_zero,zero_sub,← sub_eq_add_neg]
    exact (h t ht).2
  intro h
  refine ⟨h.first.cont,h.second.cont,fun t ht => ⟨?_,?_⟩⟩
  · rw [h.first.val t ht,h.left,zero_add]
    rfl
  rw [h.second.val t ht,h.slope,integral_sub (integrable_const _)
    ((potential_int z h.first.cont).mono_measure (small_interval ht.2)),
      integral_zero,zero_sub,← sub_eq_add_neg]
  rfl

end Kdv.Proof.SturmTheory
