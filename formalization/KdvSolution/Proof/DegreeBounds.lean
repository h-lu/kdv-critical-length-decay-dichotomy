module

public import KdvSolution.Proof.Remainders

/-!
# Bounds on the unit ball for the residual and the reconstructed path
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N k j : ℕ} {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : Z N → E} {g : Z N → F}

def DegreeBound (k : ℕ) (f : Z N → E) :=
  ∃ C > 0, ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ C * ‖z‖ ^ k

omit [NormedSpace ℝ E] in
theorem DegreeBound.mono (h : DegreeBound k f) (hj : j ≤ k) : DegreeBound j f := by
  obtain ⟨C,hC,hb⟩ := h
  exact ⟨C,hC,fun z hz => (hb z hz).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hz hj) hC.le)⟩

theorem of_degree (h : Homogeneous k f) (hj : j ≤ k) : DegreeBound j f := by
  obtain ⟨C,hC,hb⟩ := h.bound
  exact (show DegreeBound k f from ⟨C,hC,fun z _ => hb z⟩).mono hj

omit [NormedSpace ℝ E] in
theorem DegreeBound.add (h : DegreeBound k f) {g : Z N → E} (l : DegreeBound k g) :
    DegreeBound k (fun z => f z + g z) := by
  obtain ⟨C,hC,hb⟩ := h
  obtain ⟨D,hD,hd⟩ := l
  exact ⟨C+D,by positivity,fun z hz => by
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hb z hz) (hd z hz))⟩

theorem DegreeBound.bilin (h : DegreeBound k f) (l : DegreeBound j g) (B : E →L[ℝ] F →L[ℝ] G) :
    DegreeBound (k+j) (fun z => B (f z) (g z)) := by
  obtain ⟨C,hC,hb⟩ := h
  obtain ⟨D,hD,hd⟩ := l
  refine ⟨(‖B‖+1)*C*D,by positivity,fun z hz => ?_⟩
  calc
    _ ≤ (‖B‖+1)*(C*‖z‖^k)*(D*‖z‖^j) :=
      (B.le_opNorm₂ _ _).trans (mul_le_mul
        (mul_le_mul (by linarith) (hb z hz) (norm_nonneg _) (by positivity)) (hd z hz)
        (norm_nonneg _) (by positivity))
    _ = _ := by rw [pow_add]; ring

namespace NormalForm

variable (q : NormalForm N)

theorem defect_bound : DegreeBound 4 q.defect :=
  ((of_degree q.hom₄ le_rfl).add (of_degree q.hom₅ (by decide))).add
    (of_degree q.hom₆ (by decide))

theorem residual : Residual q.m := by
  obtain ⟨C,hC,h⟩ := q.defect_bound
  refine ⟨1,zero_lt_one,C,hC,fun z hz => ⟨_,_,_,(q.jetW z).graph q.length.le,q.forceW_spec z,?_⟩⟩
  change ‖fderiv ℝ (Kdv.W q.m) z (q.field z) - q.AW z - q.forceW z‖ ≤ _
  rw [q.cancels]
  exact h z hz

theorem rem_bound : DegreeBound 2 q.remW :=
  (of_degree q.h₂ le_rfl).add (of_degree q.h₃ (by decide))

theorem W_bound : DegreeBound 1 (Kdv.W q.m) :=
  (of_degree (Homogeneous.linear (M N).subtypeL) le_rfl |>.add
    (of_degree q.h₂ (by decide))).add (of_degree q.h₃ (by decide))

theorem velocity_bound : DegreeBound 1 q.velocityW :=
  ((of_degree q.lin le_rfl).add (of_degree q.dx₂ (by decide))).add (of_degree q.dx₃ (by decide))

theorem force_bound : DegreeBound 2 q.forceW :=
  q.velocity_bound.bilin q.velocity_bound (flux q.length)

theorem force_defect_bound : DegreeBound 2 (fun z => q.forceW z + q.defect z) :=
  q.force_bound.add (q.defect_bound.mono (by decide))

def slowField (z : Z N) := q.m.K₂ z + q.m.K₃ z

theorem slow_bound : DegreeBound 2 q.slowField :=
  (of_degree q.k₂ le_rfl).add (of_degree q.k₃ (by decide))

end NormalForm

end Kdv.Proof
