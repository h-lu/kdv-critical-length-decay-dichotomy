module

public import KdvSolution.Proof.Preimages

/-!
# Transporting dependence through the degree-three map
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

variable {E A B : Curve} {P Q : E.Pt} {U V : Lift} {m b c x y : ℚ}

variable {P₁ R₁ : A.Pt} {P₂ R₂ S₂ : B.Pt} {k j : ℕ}

lemma Isogenies.transfer (h : Isogenies A B m b c) (hr : Rep P₁ (phi m b (base P₂)))
    (n : ℕ) : Rep (n • P₁) (phi m b (base (n • P₂))) := by
  obtain ⟨f,hf⟩ := (rep_base P₂).orbit
  obtain ⟨g,hg⟩ := hr.orbit
  have he (t : ℕ) : g t = phi m b (f t) := by
    induction t using Nat.twoStepInduction with
    | zero => rw [hf.zero,hg.zero,phi_origin]
    | one => rw [hf.one,hg.one]
    | more t ih₀ ih₁ =>
      apply sym_inj (V := g t) (hg.rep t).ne
      have hh (U V : Lift) : sym (phi m b U) (phi m b V) = phiSym m b (sym U V) :=
        map_sym .. 
      dsimp only
      rw [hg.step,ih₀,ih₁,hh,hh,hf.step,h.commute]
  have hn := hg.rep n
  obtain ⟨a,ha,ha'⟩ := hf.rep n
  rw [he,ha',phi_scale] at hn
  have ht := hn.smul (inv_ne_zero (pow_ne_zero 3 ha))
  rwa [inv_smul_smul₀ (pow_ne_zero 3 ha)] at ht

lemma Isogenies.related (h : Isogenies A B m b c) (hp : Rep P₁ (phi m b (base P₂)))
    (hr : Rep R₁ (phi m b (base R₂))) (he : Related P₂ R₂ k j) : Related P₁ R₁ k j := by
  have h₁ := h.transfer hp k
  have h₂ := h.transfer hr j
  have hx : base (k • P₂) = base (j • R₂) := by
    rcases he with he|he <;> simp [he,base]
  rw [hx] at h₁
  exact h₁.eq_or_neg h₂

def InfiniteOrder (P : E.Pt) := ∀ n : ℕ, n ≠ 0 → n • P ≠ 0

lemma Isogenies.depend (h : Isogenies A B m b c) (hc : Covers A B m b)
    (hn : InfiniteOrder R₁) (hd : ∀ T : B.Pt, Dependent T S₂) (P₁ : A.Pt) :
    Dependent P₁ R₁ := by
  obtain ⟨P₂,hp⟩ := hc P₁
  obtain ⟨R₂,hr⟩ := hc R₁
  obtain ⟨a,r,ha,h₁⟩ := hd P₂
  obtain ⟨d,s,hd,h₂⟩ := hd R₂
  have hs : s ≠ 0 := by
    intro he
    have hh := h.related hr hr (k := d) (j := 0) (by
      have hz : d • R₂ = 0 := by simpa [Related,he] using h₂
      simp [Related,hz])
    exact hn d hd (by simpa [Related] using hh)
  refine ⟨s*a,r*d,mul_ne_zero hs ha,h.related hp hr ?_⟩
  have hu := h₁.mul s
  have hv := h₂.mul r
  unfold Related at hu hv ⊢
  rw [← mul_smul,← mul_smul,mul_comm a s] at hu
  rw [← mul_smul,← mul_smul,mul_comm d r,mul_comm s r] at hv
  rcases hu with hu|hu <;> rcases hv with hv|hv <;> simp [hu,hv]

lemma Ref.infinite [E.W.IsElliptic] {a b : ℕ} {u : ℚ} (h : Ref E U (cost a b) u)
    (hi : Integral E) (hr : Rep P U) (hc : Correction E U (cost a b)) : InfiniteOrder P := by
  intro n hn he
  apply (h.at_nine hi hr hc).nontorsion hi h.chart hn
  rw [smul_comm,he,nsmul_zero]

end Kdv.Proof.Kummer
