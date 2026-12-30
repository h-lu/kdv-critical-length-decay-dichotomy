module

public import KdvSolution.Proof.Intervals

/-!
# The discrete scalar crossing argument on a vanishing mesh
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.ScalarAsymptotic

variable {u : ℕ → ℝ} {f : ℝ → ℝ} {x y a b : ℝ}

theorem crossings {p : ℕ → Prop} (hp : ∃ᶠ n in atTop, p n) (hn : ∃ᶠ n in atTop, ¬p n) :
    ∃ᶠ n in atTop, p n ∧ ¬p (n+1) := by
  intro h
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  obtain ⟨k,hk,hp⟩ := frequently_atTop.mp hp m
  apply hn
  refine eventually_atTop.mpr ⟨k,fun n hkn => not_not.mpr ?_⟩
  induction n, hkn using Nat.le_induction with
  | base => exact hp
  | succ n he ih => exact by_contra fun h => hm n (hk.trans he) ⟨ih,h⟩

def drift (u : ℕ → ℝ) (n : ℕ) : ℝ := n * (u (n+1) - u n)

def Follows (u : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ l : Filter ℕ, l ≤ atTop → ∀ x, Tendsto u l (𝓝 x) → Tendsto (drift u) l (𝓝 (f x))

theorem zero_between (hd : Follows u f)
    (he : Tendsto (fun n => u (n+1) - u n) atTop (𝓝 0))
    (hl : ∃ᶠ n in atTop, u n < x) (hu : ∃ᶠ n in atTop, x < u n) : f x = 0 := by
  apply le_antisymm
  · let l := atTop ⊓ 𝓟 {n : ℕ | x < u n ∧ ¬ x < u (n+1)}
    have hb : l.NeBot := frequently_iff_neBot.mp
      (crossings hu (hl.mono fun _ h => not_lt.mpr h.le))
    have hs : ∀ᶠ n in l, x < u n ∧ ¬ x < u (n+1) :=
      eventually_inf_principal.mpr (.of_forall fun _ h => h)
    have ht : Tendsto u l (𝓝 x) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (.of_forall fun n => norm_nonneg _) ?_
        (tendsto_zero_iff_norm_tendsto_zero.mp (he.mono_left inf_le_left))
      filter_upwards [hs] with n h
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr h.1),]
      exact le_trans (by linarith [not_lt.mp h.2]) (neg_le_abs _)
    apply le_of_tendsto (hd _ inf_le_left x ht)
    filter_upwards [hs] with n h
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr
      ((not_lt.mp h.2).trans h.1.le))
  · let l := atTop ⊓ 𝓟 {n : ℕ | u n < x ∧ ¬ u (n+1) < x}
    have hb : l.NeBot := frequently_iff_neBot.mp
      (crossings hl (hu.mono fun _ h => not_lt.mpr h.le))
    have hs : ∀ᶠ n in l, u n < x ∧ ¬ u (n+1) < x :=
      eventually_inf_principal.mpr (.of_forall fun _ h => h)
    have ht : Tendsto u l (𝓝 x) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (.of_forall fun n => norm_nonneg _) ?_
        (tendsto_zero_iff_norm_tendsto_zero.mp (he.mono_left inf_le_left))
      filter_upwards [hs] with n h
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr h.1)]
      exact le_trans (by linarith [not_lt.mp h.2]) (le_abs_self _)
    apply ge_of_tendsto (hd _ inf_le_left x ht)
    filter_upwards [hs] with n h
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr
      (h.1.le.trans (not_lt.mp h.2)))

theorem convergence (h₀ : ∀ n, a ≤ u n) (h₁ : ∀ n, u n ≤ b)
    (hd : Follows u f) (he : Tendsto (fun n => u (n+1) - u n) atTop (𝓝 0))
    (hf : {x | f x = 0}.Finite) : ∃ x, Tendsto u atTop (𝓝 x) := by
  have hl := isBoundedUnder_of_eventually_ge (f := atTop) (.of_forall h₀)
  have hu := isBoundedUnder_of_eventually_le (f := atTop) (.of_forall h₁)
  have eq : liminf u atTop = limsup u atTop := by
    by_contra h
    obtain ⟨s,⟨hs,ht⟩,hn⟩ := (Ioo_infinite ((liminf_le_limsup hu hl).lt_of_ne h)).exists_notMem_finite hf
    exact hn (zero_between hd he
      (frequently_lt_of_liminf_lt hu.isCoboundedUnder_ge hs)
      (frequently_lt_of_lt_limsup hl.isCoboundedUnder_le ht))
  exact ⟨_,tendsto_of_liminf_eq_limsup eq rfl hu hl⟩

end Kdv.Proof.ScalarAsymptotic
