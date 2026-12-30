module

public import KdvSolution.Proof.Intervals

/-!
# Lebesgue integration on consecutive time intervals
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {T R : ℝ}

def shift {E : Type} (T : ℝ) (u : ℝ → E) (s : ℝ) := u (T+s)

theorem shift_emb (T : ℝ) : MeasurableEmbedding (fun s : ℝ => T + s) :=
  (MeasurableEquiv.addLeft T).measurableEmbedding

theorem shift_measure (T R : ℝ) :
    Measure.map (fun s => T+s) (interval R) = volume.restrict (Ioc T (T+R)) := by
  have he : (fun s => T+s) ⁻¹' Ioc T (T+R) = Ioc 0 R := by ext; simp
  have hm := Measure.restrict_map (μ:=volume) (shift_emb T).measurable
    (measurableSet_Ioc (a:=T) (b:=T+R))
  rw [(measurePreserving_add_left volume T).map_eq,he] at hm
  rw [interval_ioc,← hm]

theorem interval_add (hT : 0 ≤ T) (hR : 0 ≤ R) :
    interval (T+R) = interval T + Measure.map (fun s => T+s) (interval R) := by
  rw [shift_measure,interval_ioc,interval_ioc,← Measure.restrict_union _ measurableSet_Ioc,
    Ioc_union_Ioc_eq_Ioc hT (le_add_of_nonneg_right hR)]
  exact Ioc_disjoint_Ioc_of_le le_rfl

theorem ae_append {p : ℝ → Prop} (hT : 0 ≤ T) (hR : 0 ≤ R) :
    (∀ᵐ s ∂interval (T+R), p s) ↔
      (∀ᵐ s ∂interval T, p s) ∧ (∀ᵐ s ∂interval R, p (T+s)) := by
  rw [interval_add hT hR,ae_add_measure_iff,(shift_emb T).ae_map_iff]

variable {E : Type} [NormedAddCommGroup E] {f : ℝ → E}

theorem int_append (hT : 0 ≤ T) (hR : 0 ≤ R) :
    Integrable f (interval (T+R)) ↔ Integrable f (interval T) ∧ Integrable (shift T f) (interval R) := by
  rw [interval_add hT hR,integrable_add_measure,(shift_emb T).integrable_map_iff]
  rfl

theorem lp_append {p : ENNReal} (hT : 0 ≤ T) (hR : 0 ≤ R) :
    MemLp f p (interval (T+R)) ↔ MemLp f p (interval T) ∧ MemLp (shift T f) p (interval R) := by
  rw [interval_add hT hR]
  constructor
  · intro h
    exact ⟨h.mono_measure (Measure.le_add_right le_rfl),
      (shift_emb T).memLp_map_measure_iff.mp (h.mono_measure (Measure.le_add_left le_rfl))⟩
  rintro ⟨h1,h2⟩
  exact h1.add_measure ((shift_emb T).memLp_map_measure_iff.mpr h2)

theorem integral_append [NormedSpace ℝ E] (hT : 0 ≤ T) (hR : 0 ≤ R)
    (h : Integrable f (interval (T+R))) :
    (∫ s, f s ∂interval (T+R)) =
    (∫ s, f s ∂interval T) + (∫ s, f (T+s) ∂interval R) := by
  rw [interval_add hT hR] at h ⊢
  obtain ⟨h1,h2⟩ := integrable_add_measure.mp h
  rw [integral_add_measure h1 h2]
  exact congrArg (_ + ·) (integral_map_equiv (MeasurableEquiv.addLeft T) f)

/-- Only the state uses the join value. All derivative, forcing and trace paths
are compared almost everywhere. -/
def splice {E : Type} (T : ℝ) (u v : ℝ → E) (s : ℝ) := if s ≤ T then u s else v (s-T)

theorem splice_left {F : Type} (u v : ℝ → F) (T : ℝ) :
    EqOn u (splice T u v) (Icc 0 T) := fun _ ht => (ite_eq_left ht.2).symm

theorem splice_right {F : Type} (u v : ℝ → F) (h : u T = v 0) :
    EqOn v (shift T (splice T u v)) (Icc 0 R) := by
  intro s hs
  rcases hs.1.eq_or_lt with he|he
  · subst s
    simp [shift,splice,h]
  simp [shift,splice,he.not_ge]

omit [NormedAddCommGroup E] in
theorem splice_right_ae (u v : ℝ → E) (T R : ℝ) :
    v =ᵐ[interval R] shift T (splice T u v) := by
  filter_upwards [ae_open R] with s hs
  simp [shift,splice,hs.1.not_ge]

end Kdv.Proof
