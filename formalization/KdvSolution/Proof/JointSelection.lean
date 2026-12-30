module

public import KdvSolution.Proof.LeadingTerm

/-!
# One prime subsequence for every member of a finite family
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Bases

variable {L : Direction} {z z' c : ℂ} {w u : ℕ → ℂ}

/-- A single nonzero leading coefficient for the product suffices.  No independence
between the frequency lists of different factors is needed. -/
lemma joint {ι : Type} [Fintype ι] {f : ι → ℕ → ℂ} (hf : ∀ i, Leading L (f i)) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ (∀ j, inert (q j)) ∧
    ∀ i, (∀ j, f i (q j) ≠ 0) ∧ ∃ a, a ≠ 0 ∧ Tendsto (f i ∘ q) atTop (𝓝 a) := by
  obtain ⟨z,hz,h⟩ := (Leading.product (s := Finset.univ) (f := f)
    (fun i _ => hf i)).average
  obtain ⟨c,hc,p,hp,hl⟩ := avg_large h hz
  have h₀ (j) : c ≤ ‖∏ i, f i (p j)‖ := by rw [← Finset.prod_apply]; exact (hl j).2
  choose C hC using fun i => (hf i).bounded
  have hk : IsCompact {x : ι → ℂ | ∀ i, x i ∈ Metric.closedBall 0 (C i)} :=
    isCompact_pi_infinite (s := fun i => Metric.closedBall (0:ℂ) (C i))
      fun _ => isCompact_closedBall _ _
  obtain ⟨a,_,r,hr,ht⟩ := hk.tendsto_subseq (x := fun n i => f i (p n))
    (fun n i => by simpa [Metric.mem_closedBall] using hC i (p n))
  have ha (i) : Tendsto (fun j => f i (p (r j))) atTop (𝓝 (a i)) := tendsto_pi_nhds.mp ht i
  have hn : ∏ i, a i ≠ 0 := by
    have he := (tendsto_finsetProd (f := fun i j => f i (p (r j)))
      (fun i _ => ha i) (s := Finset.univ)).norm
    exact norm_pos_iff.mp (hc.trans_le (ge_of_tendsto he (.of_forall fun j => h₀ (r j))))
  refine ⟨p ∘ r,hp.comp hr,fun j => (hl (r j)).1,fun i =>
    ⟨fun j => ?_,a i,Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ _),ha i⟩⟩
  exact Finset.prod_ne_zero_iff.mp (norm_pos_iff.mp (hc.trans_le (h₀ (r j))))
    i (Finset.mem_univ _)

end Kdv.Proof.Bases
