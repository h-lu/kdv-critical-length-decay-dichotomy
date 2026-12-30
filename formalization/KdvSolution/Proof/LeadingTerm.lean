module

public import KdvSolution.Proof.LaterTerms

/-!
# Nonzero leading coefficients under products and phase normalization
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Bases

variable {L : Direction} {z z' c : ℂ} {w u : ℕ → ℂ}

def Leading (L : Direction) (w : ℕ → ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∃ u, Later L u ∧ w = (fun _ => c) + u

lemma Leading.one (L : Direction) : Leading L 1 :=
  ⟨1,one_ne_zero,0,.zero,(add_zero _).symm⟩

lemma Leading.mul (hw : Leading L w) (hu : Leading L u) : Leading L (w*u) := by
  obtain ⟨a,ha,f,hf,rfl⟩ := hw
  obtain ⟨b,hb,g,hg,rfl⟩ := hu
  refine ⟨a*b,mul_ne_zero ha hb,_,((hg.smul a).add (hf.smul b)).add (hf.mul hg),?_⟩
  funext n
  simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma Leading.product {ι : Type} {s : Finset ι} {f : ι → ℕ → ℂ}
    (hf : ∀ i ∈ s, Leading L (f i)) : Leading L (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact .one _
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    exact (hf a (by simp)).mul (ih fun i hi => hf i (by simp [hi]))

lemma Leading.average (hw : Leading L w) : ∃ c : ℂ, c ≠ 0 ∧ Tendsto (avg w) atTop (𝓝 c) := by
  obtain ⟨c,hc,f,hf,rfl⟩ := hw
  have h := (avg_const c).add hf.avg_zero
  rw [add_zero] at h
  exact ⟨c,hc,h.congr (fun k => (avg_add _ _ _).symm)⟩

lemma Leading.bounded (hw : Leading L w) : ∃ C : ℝ, ∀ n, ‖w n‖ ≤ C := by
  obtain ⟨c,_,f,hf,rfl⟩ := hw
  obtain ⟨C,hC⟩ := hf.bounded
  exact ⟨‖c‖+C,fun n => (norm_add_le c _).trans (add_le_add le_rfl (hC n))⟩

def waves {ι : Type} [Fintype ι] (b a : ι → ℂ) (n : ℕ) :=
  ∑ i, a i * χ (b i) n

lemma leading_waves {ι : Type} [Fintype ι] [Nonempty ι] (b a : ι → ℂ)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, IsAlgebraic ℚ (b i))
    (hi : Function.Injective (key L ∘ b)) :
    ∃ i : ι, (∀ j, (b i).im ≤ (b j).im) ∧ ∃ w : ℕ → ℂ,
      Leading L w ∧ ∀ n, waves b a n = χ (b i) n * w n := by
  obtain ⟨i,_,hm⟩ := Finset.exists_min_image Finset.univ (key L ∘ b) Finset.univ_nonempty
  let f (j) := a j • χ (b j-b i)
  have hl : Later L (∑ j ∈ Finset.univ.erase i, f j) := by
    apply Later.sum
    intro j hj
    obtain ⟨hji,hj⟩ := Finset.mem_erase.mp hj
    exact .term _ ((hb j).sub (hb i)) (by
      rw [key_sub,sub_pos]
      exact lt_of_le_of_ne (hm j hj) (hi.ne hji.symm))
  refine ⟨i,fun j => key_le (hm j (Finset.mem_univ _)),∑ j, f j,
    ⟨a i,ha i,_,hl,?_⟩,fun n => ?_⟩
  · have he : f i = (fun _ => a i) := by funext; simp [f]
    exact (Finset.add_sum_erase _ f (Finset.mem_univ i)).symm.trans (by rw [he])
  · rw [Finset.sum_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [f,Pi.smul_apply,smul_eq_mul,chi_sub]
    field_simp [chi_ne]

end Kdv.Proof.Bases
