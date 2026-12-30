module

public import KdvSolution.Proof.PlaneInvariant

/-!
# Constructing real initial states with prescribed stationary and single-plane energies
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {a i : Pair} {z v : Z N} {t : ℝ}

theorem dim_pos (hN : Critical N) : 1 ≤ dim N := by
  rw [dim_eq]
  exact Finset.card_pos.mpr hN

theorem dim_one (h : dim N = 1) : Stationary N ∧ positive N = ∅ := by
  have hh := dim_formula N
  rw [← Finset.card_eq_zero]
  split at hh <;> grind

theorem dim_two (h : dim N = 2) : ¬Stationary N ∧ (positive N).card = 1 := by
  have hh := dim_formula N
  split at hh <;> grind

theorem dim_three (h : dim N = 3) : Stationary N ∧ (positive N).card = 1 := by
  have hh := dim_formula N
  split at hh <;> grind

theorem only_mode (h : positive N = {a}) : a ∈ positive N := by simp [h]

theorem only_support (h : positive N = {a}) (z : Z N) : OnPlane a z :=
  fun i hi hn => (hn (by simpa only [h,Finset.mem_singleton] using hi)).elim

theorem modal_vector (ha : a ∈ positive N) (r : ℝ) (hr : r = 0 ∨ Stationary N) (w : ℂ) :
    ∃ z : Z N, OnPlane a z ∧ c z = r ∧ amplitude z a = w := by
  have h : Critical N := ⟨a,pos_pair ha⟩
  have hl := len_pos h
  have hm : r • φ N ∈ M N := by
    rcases hr with h0|hs
    · rw [h0,zero_smul]; exact (M N).zero_mem
    exact (M N).smul_mem _ (phi_mem hs)
  let z : Z N := ⟨r • φ N + planeVector N a w,(M N).add_mem hm (plane_mem ha w)⟩
  have hc : c z = r := by
    by_cases hs : Stationary N
    · have he := c_phi hs z
      change ⟪r • φ N + planeVector N a w,φ N⟫_ℝ = _ at he
      rw [inner_add_left,real_inner_smul_left,phi_self hs,plane_phi hs ha,add_zero,mul_comm r] at he
      exact (mul_left_cancel₀ (by positivity : 3*len N/2 ≠ 0) he).symm
    rw [c_zero_of hs,hr.resolve_right hs]
  have hh (i : Pair) (hi : i ∈ positive N) : amplitude z i = if a=i then w else 0 := by
    have ec : ⟪r • φ N,cosMode N i⟫_ℝ = 0 := by
      rcases hr with h0|hs
      · rw [h0,zero_smul,inner_zero_left]
      rw [real_inner_smul_left,phi_cos hs hi,mul_zero]
    have es : ⟪r • φ N,sinMode N i⟫_ℝ = 0 := by
      rcases hr with h0|hs
      · rw [h0,zero_smul,inner_zero_left]
      rw [real_inner_smul_left,phi_sin hs hi,mul_zero]
    have he : (z:State N) = r • φ N + planeVector N a w := rfl
    apply Complex.ext
    · apply mul_left_cancel₀ (show 6*len N ≠ 0 by positivity)
      rw [← amp_cos h,he,inner_add_left,ec,zero_add,plane_cos ha hi]
      split <;> simp
    apply mul_left_cancel₀ (show 6*len N ≠ 0 by positivity)
    apply neg_injective
    rw [← amp_sin h,he,inner_add_left,es,zero_add,plane_sin ha hi]
    split <;> simp
  refine ⟨z,fun i hi hn => ?_,hc,by rw [hh _ ha,ite_eq_left rfl]⟩
  rw [hh _ hi,ite_eq_right hn.symm]

theorem modal_seed (ha : a ∈ positive N) {x y : ℝ} (hx : 0 ≤ x)
    (hs : x = 0 ∨ Stationary N) (hy : 0 ≤ y) :
    ∃ z : Z N, OnPlane a z ∧ X z = x ∧ Y z a = y := by
  have hl := len_pos (N:=N) ⟨a,pos_pair ha⟩
  let r := Real.sqrt (x/(3*len N/2))
  let w := Real.sqrt (y/(12*len N))
  have hr : r = 0 ∨ Stationary N := hs.imp_left (fun h => by simp [r,h])
  obtain ⟨z,hz,hc,hw⟩ := modal_vector ha r hr (w:ℂ)
  refine ⟨z,hz,?_,?_⟩
  · rw [X,hc,show r^2 = x/(3*len N/2) from Real.sq_sqrt (by positivity),
      mul_div_cancel₀ _ (by positivity)]
  rw [Y,hw,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    show w^2 = y/(12*len N) from Real.sq_sqrt (by positivity),
    mul_div_cancel₀ _ (by positivity)]

end Kdv.Proof
