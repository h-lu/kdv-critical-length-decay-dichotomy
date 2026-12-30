module

public import KdvSolution.Proof.VolterraParameter

/-!
# First-order integral equation with an inhomogeneous variation term
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.SturmTheory


variable {L a b s t x : ℝ} {u p v : H L ℝ} {f g r w : ℝ → ℝ}

variable (hL : 0 < L)

def potential (u : H L ℝ) (x : ℝ) := 1/4 + u x/6

structure Driven (u : H L ℝ) (a : ℝ) (r f g : ℝ → ℝ) : Prop where
  source : Integrable r (interval L)
  left : f 0 = 0
  slope : g 0 = a
  first : PrimitiveOn L f g
  second : PrimitiveOn L g (fun x => r x - potential u x * f x)

theorem V_values (p : H L ℝ) (y : Path L) {r : ℝ → ℝ}
    (hp : ⇑p =ᵐ[interval L] r) (hy : read y =ᵐ[interval L] f) (t : Icc (0:ℝ) L) :
    V hL p y t = ∫ s, r s * f s ∂interval t := by
  rw [V_apply]
  exact integral_congr_ae ((hp.mul hy).filter_mono (ae_mono (small_interval t.2.2)))

theorem potential_int (u : H L ℝ) (h : ContinuousOn f (Icc 0 L)) :
    Integrable (fun s => potential u s * f s) (interval L) := by
  apply (coeff_int (pot u) h).neg.congr
  filter_upwards [pot_ae u] with x hx
  simp only [Pi.neg_apply,hx,potential,neg_mul,neg_neg]

theorem V_one (y : Path L) (t : Icc (0:ℝ) L) :
    V hL (constant L 1) y t = ∫ s, read y s ∂interval t := by
  simpa only [one_mul] using V_values hL (constant L 1) y (constant_ae L 1)
    (Filter.EventuallyEq.rfl) t

theorem V_pot (u : H L ℝ) (y : Path L) (t : Icc (0:ℝ) L) :
    V hL (pot u) y t = -(∫ s, potential u s * read y s ∂interval t) := by
  simpa only [potential,neg_mul,integral_neg] using
    V_values hL (pot u) y (pot_ae u) (Filter.EventuallyEq.rfl) t

def start (L a : ℝ) : PairPath L := (0,ContinuousMap.const _ a)
def source (hL : 0 < L) {r : ℝ → ℝ} (hr : Integrable r (interval L)) : PairPath L :=
  (0,bundle (primitive_cont hr hL.le))

theorem driven_iff {y : PairPath L} (hr : Integrable r (interval L)) :
    Driven u a r (read y.1) (read y.2) ↔
      y = start L a + source hL hr + A hL u y := by
  have hi := potential_int u (read_cont y.1)
  have he : y = start L a + source hL hr + A hL u y ↔
      ∀ t ∈ Icc 0 L, read y.1 t = (∫ s, read y.2 s ∂interval t) ∧
        read y.2 t = a + ∫ s, r s - potential u s * read y.1 s ∂interval t := by
    have hx (t : Icc (0:ℝ) L) :
        (start L a + source hL hr + A hL u y).1 t =
          (∫ s, read y.2 s ∂interval t) ∧
        (start L a + source hL hr + A hL u y).2 t =
          a + ∫ s, r s - potential u s * read y.1 s ∂interval t := by
      change 0+0+V hL (constant L 1) y.2 t = _ ∧
        a + (∫ s, r s ∂interval t) + V hL (pot u) y.1 t = _
      rw [V_one,V_pot,integral_sub (hr.mono_measure (small_interval t.2.2))
        (hi.mono_measure (small_interval t.2.2))]
      constructor <;> ring
    constructor
    · intro h t ht
      rw [read_apply _ ht,read_apply _ ht]
      exact ⟨(congrArg (fun w : PairPath L => w.1 ⟨t,ht⟩) h).trans (hx ⟨t,ht⟩).1,
        (congrArg (fun w : PairPath L => w.2 ⟨t,ht⟩) h).trans (hx ⟨t,ht⟩).2⟩
    intro h
    apply Prod.ext
    · ext t
      exact (read_apply _ t.2).symm.trans ((h t t.2).1.trans (hx t).1.symm)
    · ext t
      exact (read_apply _ t.2).symm.trans ((h t t.2).2.trans (hx t).2.symm)
  rw [he]
  constructor
  · intro h t ht
    exact ⟨by rw [h.first.val t ht,h.left,zero_add],by rw [h.second.val t ht,h.slope]⟩
  intro h
  obtain ⟨hf,hg⟩ := h 0 (left_mem_Icc.mpr hL.le)
  rw [integral_0] at hf
  rw [integral_0,add_zero] at hg
  refine ⟨hr,hf,hg,⟨integral_closed (read_cont _),fun t ht => ?_⟩,
    ⟨hr.sub hi,fun t ht => ?_⟩⟩
  · rw [hf,zero_add]; exact (h t ht).1
  rw [hg]; exact (h t ht).2

end Kdv.Proof.SturmTheory
