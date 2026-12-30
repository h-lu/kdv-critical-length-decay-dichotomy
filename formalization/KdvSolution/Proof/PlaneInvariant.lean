module

public import KdvSolution.Proof.PlaneFrequency
public import KdvSolution.Proof.CubicFlow
public import KdvSolution.Proof.Quartic

/-!
# Invariance of a modal plane with the stationary axis included
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {a i : Pair} {z v : Z N} {t : ℝ}

def separated (N : ℕ) (a : Pair) : Prop :=
  ∀ i ∈ positive N, i ≠ a → HarmonicOrder.Outside (freq N a) (freq N i)

theorem separated_of_exclusion (ha : a ∈ positive N)
    (hd : 2*freq N a ∉ Ω N) (ht : 3*freq N a ∉ Ω N) : separated N a := by
  intro i hi hn
  have hm : freq N i ∈ Ω N := Finset.mem_image_of_mem _ (Finset.mem_filter.mp hi).1
  exact ⟨fun he => hn (freq_inj N (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp ha).1 he),
    fun he => hd (he ▸ hm),fun he => ht (he ▸ hm)⟩

theorem separated_singleton (h : positive N = {a}) : separated N a := by
  intro i hi hn
  exact (hn (by simpa only [h,Finset.mem_singleton] using hi)).elim

def modalPlane (N : ℕ) (a : Pair) : Submodule ℝ (Z N) where
  carrier := {x | OnPlane a x}
  zero_mem' := fun i _ _ => map_zero (oscillating N i)
  add_mem' := by
    intro x y hx hy i hi hn
    have hx' : oscillating N i x = 0 := hx i hi hn
    have hy' : oscillating N i y = 0 := hy i hi hn
    change oscillating N i (x+y) = 0
    rw [map_add,hx',hy',add_zero]
  smul_mem' := by
    intro r x hx i hi hn
    have hx' : oscillating N i x = 0 := hx i hi hn
    change oscillating N i (r • x) = 0
    rw [map_smul,hx',smul_zero]

theorem plane_energy (ha : a ∈ positive N) (hz : OnPlane a z) : ‖z‖^2 = X z + Y z a := by
  have hc : Critical N := ⟨_,(Finset.mem_filter.mp ha).1⟩
  rw [modal_energy hc,Finset.sum_eq_single_of_mem _ ha]
  intro i hi hn
  simp [Y,hz i hi hn]

namespace NormalForm

variable (q : NormalForm N)

theorem k₃_plane (ha : a ∈ positive N) (h : separated N a) (hz : OnPlane a z) :
    OnPlane a (q.m.K₃ z) :=
  fun i hi hn => plane_preserved ha hz hi (h i hi hn) q.k₃ (fun t => q.k₃_rotate t z)

theorem F_plane (ha : a ∈ positive N) (h : separated N a) (hz : OnPlane a z) :
    OnPlane a (F q.m z) :=
  (modalPlane N a).add_mem ((modalPlane N a).smul_mem (1/2:ℝ) hz) (q.k₃_plane ha h hz)

theorem Φ_invariant (V : Submodule ℝ (Z N)) (hv : ∀ y ∈ V, q.m.K₃ y ∈ V)
    (hz : z ∈ V) (ht : 0 ≤ t) : q.Φ t z ∈ V := by
  let B := V.orthogonalProjectionOnto
  let f : V → V := B ∘ q.m.K₃ ∘ V.subtypeL
  have hf : ContDiff ℝ 1 f := by
    have hk := q.k₃_smooth
    unfold f
    fun_prop
  have he (y : V) : V.subtypeL (f y) = q.m.K₃ (y:Z N) :=
    congrArg Subtype.val
      (V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_,hv y y.2⟩)
  have hd : RadialDecrease f := by
    intro y
    change ⟪(y:Z N),V.subtypeL (f y)⟫_ℝ ≤ 0
    rw [he]
    exact q.k₃_inward _
  obtain ⟨y,h0,hy⟩ := complete_ivp hf hd ⟨z,hz⟩
  have h : Tracks q.m.K₃ (V.subtypeL ∘ y) (Ici 0) := by
    intro s hs
    have hh := V.subtypeL.hasFDerivAt.comp_hasDerivWithinAt s (hy s hs)
    rw [he] at hh
    exact hh
  have heq : (y t:Z N) = q.Φ t z :=
    (q.cubic z).2.2 _ (by rw [Function.comp_apply,h0]; rfl) h ht
  rw [← heq]
  exact (y t).2

theorem Φ_plane (ha : a ∈ positive N) (h : separated N a) (hz : OnPlane a z) (ht : 0 ≤ t) :
    OnPlane a (q.Φ t z) :=
  q.Φ_invariant (modalPlane N a) (fun _ hy => q.k₃_plane ha h hy) hz ht

end NormalForm

end Kdv.Proof
