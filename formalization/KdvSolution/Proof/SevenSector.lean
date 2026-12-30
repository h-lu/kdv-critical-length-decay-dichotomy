module

public import KdvSolution.Proof.SevenPrime

/-!
# Open-sector representatives of nonsquare norm
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Bases

open OAI.CubicFirstMoment OAI.CubicFirstMoment.HeckeTheta Eis

variable {z w : Zω} {e n i j k l : ℕ}

def point (p : Pair) := ofCoords p.1 (-(p.2:ℤ))

lemma point_norm {p : Pair} (hp : p ∈ pairs n) : normNat (point p) = n := by
  apply Nat.cast_injective (R := ℤ)
  rw [point,norm_coords,← (pair_iff.mp hp).2.2]
  push_cast
  ring

lemma point_unique {p q : Pair} (hp : p ∈ pairs n) (hq : q ∈ pairs n)
    (h : Associated (point p) (point q)) : p=q := by
  obtain ⟨hp₁,hp₂,_⟩ := pair_iff.mp hp
  obtain ⟨hq₁,hq₂,_⟩ := pair_iff.mp hq
  obtain ⟨u,hu⟩ := h
  obtain ⟨⟨x,y⟩,he⟩ := ofCoords_surjective (u:Zω)
  change ofCoords x y = _ at he
  have hm : (x,y) ∈ sixUnitCoords := by
    rw [mem_sixUnitCoords,← norm_ofCoords_eq_one_iff,he]
    exact norm_of_isUnit u.isUnit
  unfold point at hu
  rw [← he,ofCoords_mul] at hu
  obtain ⟨h₁,h₂⟩ := coords_inj hu
  simp only [sixUnitCoords,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hm
  rcases hm with h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl⟩ <;>
    apply Prod.ext <;> omega

def OffEdges (n : ℕ) := ∀ k : ℤ, k^2 ≠ n

lemma unit_to_sector (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ∃ u v : ℤ, u^2-u*v+v^2=1 ∧ 0 < a*u-b*v ∧ a*v+b*u-b*v < 0 := by
  rcases lt_or_gt_of_ne ha with ha|ha <;> rcases lt_or_gt_of_ne hb with hb|hb <;>
    rcases lt_or_gt_of_ne hab with hab|hab <;>
    first
    | omega
    | exact ⟨1,0,by norm_num,by omega,by omega⟩
    | exact ⟨-1,0,by norm_num,by omega,by omega⟩
    | exact ⟨0,1,by norm_num,by omega,by omega⟩
    | exact ⟨0,-1,by norm_num,by omega,by omega⟩
    | exact ⟨1,1,by norm_num,by omega,by omega⟩
    | exact ⟨-1,-1,by norm_num,by omega,by omega⟩

lemma point_exists (hn : OffEdges n) (h : normNat z = n) :
    ∃ p ∈ pairs n, Associated z (point p) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := ofCoords_surjective z
  have he : a^2-a*b+b^2=(n:ℤ) := by rw [← norm_coords,h]
  have ha : a ≠ 0 := fun ha => hn b (by simpa [ha] using he)
  have hb : b ≠ 0 := fun hb => hn a (by simpa [hb] using he)
  have hab : a ≠ b := fun hab => hn b (by rw [hab] at he; linear_combination he)
  obtain ⟨u,v,huv,hx,hy⟩ := unit_to_sector a b ha hb hab
  let x := a*u-b*v
  let y := a*v+b*u-b*v
  let p := (x.toNat,(-y).toNat)
  have hx' : (p.1:ℤ) = x := Int.toNat_of_nonneg hx.le
  have hy' : (p.2:ℤ) = -y := Int.toNat_of_nonneg (neg_nonneg.mpr hy.le)
  have hu := norm_one_isUnit ((norm_ofCoords_eq_one_iff u v).mpr huv)
  have hs : Associated (ofCoords a b) (point p) := by
    refine ⟨hu.unit,?_⟩
    rw [hu.unit_spec,ofCoords_mul,point,hx',hy',neg_neg]
  have he' := associated_normNat hs.symm
  rw [h] at he'
  refine ⟨p,pair_iff.mpr ⟨?_,?_,?_⟩,hs⟩
  · change 0 < x.toNat
    unfold x
    omega
  · change 0 < (-y).toNat
    unfold y
    omega
  · apply Nat.cast_injective (R := ℤ)
    rw [← he',point,norm_coords]
    push_cast
    ring

lemma count (he : e=1 ∨ e=3) (hn : OffEdges (e*7^n)) : (pairs (e*7^n)).card=n+1 := by
  have hx (i) (hi : i ∈ Finset.range (n+1)) :
      ∃ p ∈ pairs (e*7^n), Associated (model e i (n-i)) (point p) := by
    apply point_exists hn
    rw [norm_model he,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  choose f hf hmodel using hx
  rw [← Finset.card_range (n+1)]
  symm
  apply Finset.card_bij f hf
  · intro i hi j hj hij
    exact model_inj he ((hmodel i hi).trans (by rw [hij]; exact (hmodel j hj).symm))
  · intro p hp
    obtain ⟨i,j,hij,ha⟩ := model_factor he (point_norm hp)
    have hi : i ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    rw [show j=n-i by omega] at ha
    exact ⟨i,hi,point_unique (hf _ _) hp ((hmodel i hi).symm.trans ha.symm)⟩

end Kdv.Proof.Bases
