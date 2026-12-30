module

public import KdvSolution.Proof.NormalForm

/-!
# Uniqueness of the actual degree-two and degree-three data
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof

variable {N : ℕ} {t s T : ℝ}

theorem model_unique (h : Critical N) {m m' : Model N} (hu : IsModel m) (hv : IsModel m') :
    m = m' := by
  obtain ⟨K,H,a,L,U,b⟩ := m
  obtain ⟨K',H',a',L',U',b'⟩ := m'
  obtain ⟨F,G,h₁,h₂,h₃⟩ := hu
  obtain ⟨F',G',k₁,k₂,k₃⟩ := hv
  have hf : F = F' := funext fun z => bilin_unique (len_pos h) (h₁ z).1 (k₁ z).1
  subst F'
  obtain ⟨hk,hh,ha⟩ := hom_unique h h₂ k₂
  change K = K' at hk
  change H = H' at hh
  change a = a' at ha
  subst K' H' a'
  have hg : G = G' := by
    funext z
    obtain ⟨u,hu,he⟩ := (h₁ z).2
    obtain ⟨v,hv,hf⟩ := (k₁ z).2
    obtain rfl := bilin_unique (len_pos h) hu hv
    exact he.trans hf.symm
  subst G'
  obtain ⟨hl,hu,hb⟩ := hom_unique h h₃ k₃
  change L = L' at hl
  change U = U' at hu
  change b = b' at hb
  subst L' U' b'
  rfl

theorem with_normal (h : Critical N) {claim : Model N → Prop}
    (hc : ∀ q : NormalForm N, claim q.m) : WithModel N claim := by
  obtain ⟨q⟩ := normal_exists h
  exact ⟨q.m,q.model,fun _ hu => model_unique h hu q.model,hc q⟩

theorem NormalForm.use (q : NormalForm N) {claim : Model N → Prop} (hc : WithModel N claim) :
    claim q.m := by
  obtain ⟨m,_,hu,h⟩ := hc
  rwa [hu q.m q.model]

end Kdv.Proof
