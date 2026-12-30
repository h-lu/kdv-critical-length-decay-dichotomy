module

public import KdvSolution.Proof.Saturation
public import KdvSolution.Proof.PropagateModes

/-!
# The reducing complement in the real and complex Hilbert spaces
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N : ℕ} {L p t : ℝ} {a : Pair}

def complement (L : ℝ) : Submodule ℂ (H L ℂ) where
  carrier := {x | ∀ p : ℝ, ∀ y, Tone p y → inner ℂ y x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy p z hz
    rw [inner_add_right,hx p z hz,hy p z hz,add_zero]
  smul_mem' := by
    intro c x hx p y hy
    rw [inner_smul_right,hx p y hy,mul_zero]

theorem complement_closed (L : ℝ) : IsClosed (complement L : Set (H L ℂ)) := by
  change IsClosed {x : H L ℂ | ∀ p : ℝ, ∀ y, Tone p y → inner ℂ y x = 0}
  simp only [ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_eq (continuous_const.inner continuous_id) continuous_const

theorem complement_no_tone {x : H L ℂ} (hx : x ∈ complement L) (h : Tone p x) : x = 0 :=
  inner_self_eq_zero.mp (hx p x h)

theorem complement_invariant (hL : 0 < L) : (maximal hL ℂ).Invariant (complement L) := by
  intro t ht x hx p y hy
  let A := maximal hL ℂ
  have hn : ‖A.S t y‖ = ‖y‖ := by
    rw [hy.propagate hL ht,norm_smul,Complex.norm_exp]
    simp
  have he := contraction_inner (A.S_contract t) hn x
  rw [hx p y hy,hy.propagate hL ht,inner_smul_left] at he
  exact (mul_eq_zero.mp he).resolve_left (by simp [Complex.exp_ne_zero])

theorem complementary_noncritical (hL : 0 < L)
    (hout : ∀ N, Critical N → L ≠ len N) (x : H L ℂ) : x ∈ complement L := by
  intro p y hy
  by_cases h : y = 0
  · rw [h,inner_zero_left]
  obtain ⟨N,hN,he,_⟩ := hy.critical hL h
  exact (hout N hN he).elim

theorem swapped (N : ℕ) (a : Pair) :
    cosMode N a.swap = cosMode N a ∧ sinMode N a.swap = -sinMode N a := by
  constructor
  · rw [← cos_as_real,← cos_as_real]
    apply Lp.ext
    filter_upwards [realPart_ae (psiH N a.swap),realPart_ae (psiH N a),psiH_ae N a.swap,
      psiH_ae N a] with t h1 h2 h3 h4
    rw [h1,h2,h3,h4,psi_swap,Complex.conj_re]
  · rw [← sin_as_imag,← sin_as_imag]
    apply Lp.ext
    filter_upwards [imagPart_ae (psiH N a.swap),imagPart_ae (psiH N a),psiH_ae N a.swap,
      psiH_ae N a,Lp.coeFn_neg (imagPart (len N) (psiH N a))] with t h1 h2 h3 h4 h5
    rw [h5,Pi.neg_apply,h1,h2,h3,h4,psi_swap,Complex.conj_im]

theorem both_mem (ha : a ∈ pairs N) : cosMode N a ∈ M N ∧ sinMode N a ∈ M N := by
  rcases axis_cases ha with ⟨h,_⟩|⟨h,_⟩|⟨h,hs,_⟩
  · exact ⟨cos_mem h,sin_mem h⟩
  · have h1 := cos_mem h
    have h2 := sin_mem h
    rw [(swapped N a).1] at h1
    rw [(swapped N a).2] at h2
    exact ⟨h1,(M N).neg_mem_iff.mp h2⟩
  obtain ⟨k,l⟩ := a
  change k = l at h
  subst l
  rw [diagonal_cos ha]
  have hz : sinMode N (k,k) = 0 := by
    have he : sinMode N (k,k) = -sinMode N (k,k) := (swapped N (k,k)).2
    apply smul_right_injective (State N) (show (2:ℝ) ≠ 0 by norm_num)
    simp only [two_smul,smul_zero]
    exact eq_neg_iff_add_eq_zero.mp he
  rw [hz]
  exact ⟨(M N).smul_mem _ (phi_mem hs),(M N).zero_mem⟩

theorem complementary_stable (h : Critical N) (w : Stable N) :
    complexify (len N) (w:State N) ∈ complement (len N) := by
  intro p y hy
  by_cases hn : y = 0
  · rw [hn,inner_zero_left]
  obtain ⟨K,_,he,hp⟩ := hy.critical (len_pos h) hn
  obtain rfl := len_inj he
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨d,rfl⟩ := (tone_iff ha).mp hy
  have hw := ((M N).mem_orthogonal' (w:State N)).mp w.2
  rw [inner_smul_left,← inner_conj_symm,mixed_inner,cos_as_real,sin_as_imag,
    hw _ (both_mem ha).1,hw _ (both_mem ha).2]
  simp

theorem S_stable (h : Critical N) (ht : 0 ≤ t) (w : Stable N) :
    semi h t (w:State N) ∈ (M N)ᗮ := by
  apply ((M N).mem_orthogonal _).mpr
  intro z hz
  let y := R (-t) (⟨z,hz⟩ : Z N)
  have he : semi h t (y:State N) = z := by
    rw [S_mode h ht]
    unfold y
    rw [← rotate_add h,add_neg_cancel,rotate_zero h]
  have hn : ‖semi h t (y:State N)‖ = ‖(y:State N)‖ := by
    rw [S_mode h ht]
    exact norm_rotate h t y
  rw [← he,contraction_inner ((maximal (len_pos h) ℝ).S_contract t) hn]
  exact ((M N).mem_orthogonal _).mp w.2 _ y.2

end Kdv.Proof
