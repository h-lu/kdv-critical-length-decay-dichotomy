module

public import KdvSolution.Proof.PhaseOrder

/-!
# Finite sums supported strictly after the selected exponent
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Bases

variable {L : Direction} {z z' c : ℂ} {w u : ℕ → ℂ}

inductive Later (L : Direction) : (ℕ → ℂ) → Prop where
  | zero : Later L 0
  | term (a : ℂ) {b : ℂ} (ha : IsAlgebraic ℚ b) (hp : 0 < key L b) :
      Later L (a • χ b)
  | add {f g : ℕ → ℂ} (hf : Later L f) (hg : Later L g) : Later L (f+g)

lemma Later.smul (hw : Later L w) (c : ℂ) : Later L (c • w) := by
  induction hw with
  | zero => rw [smul_zero]; exact .zero
  | term a ha hp => rw [smul_smul]; exact .term _ ha hp
  | add _ _ h k => rw [smul_add]; exact h.add k

lemma Later.mul_term (hw : Later L w) (c : ℂ) (hz : IsAlgebraic ℚ z) (hp : 0 < key L z) :
    Later L (w * (c • χ z)) := by
  induction hw with
  | zero => rw [zero_mul]; exact .zero
  | @term a b ha hb =>
    rw [show a • χ b * (c • χ z) = (a*c) • χ (b+z) by
      funext n
      simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,chi_add]
      ring]
    exact .term _ (ha.add hz) (by rw [key_add]; exact add_pos hb hp)
  | add _ _ h k => rw [add_mul]; exact h.add k

lemma Later.mul (hw : Later L w) (hu : Later L u) : Later L (w*u) := by
  induction hu with
  | zero => rw [mul_zero]; exact .zero
  | term a ha hp => exact hw.mul_term a ha hp
  | add _ _ h k => rw [mul_add]; exact h.add k

lemma Later.sum {ι : Type} {s : Finset ι} {f : ι → ℕ → ℂ}
    (hf : ∀ i ∈ s, Later L (f i)) : Later L (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hf a (by simp)).add (ih fun i hi => hf i (by simp [hi]))

lemma Later.avg_zero (hw : Later L w) : Tendsto (avg w) atTop (𝓝 0) := by
  induction hw with
  | zero => exact avg_const 0
  | term a ha hp =>
    have h := (avg_key hp ha).const_mul a
    rw [mul_zero] at h
    exact h.congr (fun k => (avg_mul _ _ _).symm)
  | add _ _ hw hu =>
    have h := hw.add hu
    rw [add_zero] at h
    exact h.congr (fun k => (avg_add _ _ _).symm)

lemma Later.bounded (hw : Later L w) : ∃ C : ℝ, ∀ n, ‖w n‖ ≤ C := by
  induction hw with
  | zero => exact ⟨0,by simp⟩
  | @term a b ha hp =>
    have hh : 0 ≤ b.im := (key_cases hp).elim le_of_lt (fun h => h.1.ge)
    refine ⟨‖a‖,fun n => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,norm_mul,chi_norm]
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [Real.exp_le_one_iff,neg_mul,neg_mul,neg_mul]
    exact neg_nonpos.mpr (by positivity)
  | add _ _ hw hu =>
    obtain ⟨C,hC⟩ := hw
    obtain ⟨D,hD⟩ := hu
    exact ⟨C+D,fun n => (norm_add_le _ _).trans (add_le_add (hC n) (hD n))⟩

end Kdv.Proof.Bases
