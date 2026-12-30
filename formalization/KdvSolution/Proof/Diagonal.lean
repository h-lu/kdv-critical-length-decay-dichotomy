module

public import KdvSolution.Proof.RealGram

/-!
# The zero eigenmode and its normalization
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


variable {N n : ℕ} {a : Pair}

theorem diagonal_mem : (n,n) ∈ pairs N ↔ 1 ≤ n ∧ N=3*n^2 := by
  rw [pair_iff]
  simp only [and_self_left]
  constructor <;> rintro ⟨h,he⟩ <;> exact ⟨h,by nlinarith⟩

theorem stationary_iff : Stationary N ↔ ∃ n, 1 ≤ n ∧ N=3*n^2 := by
  constructor
  · rintro ⟨⟨k,l⟩,h,rfl'⟩
    change k=l at rfl'
    subst l
    exact ⟨_,diagonal_mem.mp h⟩
  rintro ⟨n,h⟩
  exact ⟨(n,n),diagonal_mem.mpr h,rfl⟩

theorem stationary_pair (hs : Stationary N) : ∃ n, (n,n) ∈ pairs N := by
  obtain ⟨n,h⟩ := stationary_iff.mp hs
  exact ⟨n,diagonal_mem.mpr h⟩

theorem diagonal_rho (hn : (n,n) ∈ pairs N) : ρ N = 3*n := by
  obtain ⟨_,he⟩ := diagonal_mem.mp hn
  have h := rho_sq N
  rw [he] at h ⊢
  push_cast at h
  nlinarith [rho_pos (N:=3*n^2) ⟨(n,n),he ▸ hn⟩,Nat.cast_nonneg (α:=ℝ) n]

theorem diagonal_len (hn : (n,n) ∈ pairs N) : len N = 2*π*n := by
  rw [len_eq,diagonal_rho hn]
  ring

theorem diagonal_psi (hn : (n,n) ∈ pairs N) (x : ℝ) :
    ψ N (n,n) x = (-2:ℂ) * (1 - Real.cos x) := by
  have hr := (rho_pos (N:=N) ⟨_,hn⟩).ne'
  have h0 : wave N (n,n) 0 = -1 := by
    simp [wave]
    rw [div_eq_iff hr,diagonal_rho hn]
    ring
  have h1 : wave N (n,n) 1 = 0 := by simp [wave]
  have h2 : wave N (n,n) 2 = 1 := by
    simp [wave]
    rw [div_eq_iff hr,diagonal_rho hn]
    ring
  simp [ψ,weight,Fin.sum_univ_three,h0,h1,h2,Complex.ofReal_cos]
  have hc := Complex.two_cos x
  rw [neg_mul, mul_comm (x:ℂ) Complex.I] at hc
  linear_combination -hc

theorem diagonal_cos (hn : (n,n) ∈ pairs N) : cosMode N (n,n) = (-2:ℝ) • φ N := by
  apply Lp.ext
  unfold cosMode φ
  filter_upwards [sampled_ae (N:=N) (show Continuous (fun x => (ψ N (n,n) x).re) by
    unfold ψ; fun_prop), Lp.coeFn_smul (-2:ℝ) (φ N),
    sampled_ae (N:=N) (show Continuous (fun x => 1-Real.cos x) by fun_prop)] with x h h' he
  change (φ N : ℝ → ℝ) x = 1-Real.cos x at he
  change (cosMode N (n,n) : ℝ → ℝ) x = ((-2:ℝ) • φ N : State N) x
  change (cosMode N (n,n) : ℝ → ℝ) x = (ψ N (n,n) x).re at h
  rw [h,h',Pi.smul_apply,he,diagonal_psi hn]
  simp [Complex.cos_ofReal_re]

theorem phi_self (hs : Stationary N) : ⟪φ N,φ N⟫_ℝ = 3*len N/2 := by
  obtain ⟨n,hn⟩ := stationary_pair hs
  have he := (real_gram hn hn).1
  rw [diagonal_cos hn,real_inner_smul_left,real_inner_smul_right] at he
  simp at he
  rw [real_inner_self_eq_norm_sq]
  linarith

theorem phi_cos (hs : Stationary N) (ha : a ∈ positive N) :
    ⟪φ N,cosMode N a⟫_ℝ = 0 := by
  obtain ⟨n,hn⟩ := stationary_pair hs
  have he := (real_gram hn (pos_pair ha)).1
  have ht := (Finset.mem_filter.mp ha).2
  have h : (n,n) ≠ a := by rintro rfl; omega
  have h' : (n,n) ≠ a.swap := by
    intro h
    have hi : n=a.2 := congrArg Prod.fst h
    have hj : n=a.1 := congrArg Prod.snd h
    omega
  rw [diagonal_cos hn,real_inner_smul_left,ite_eq_right h,ite_eq_right h'] at he
  linarith

theorem phi_sin (hs : Stationary N) (ha : a ∈ positive N) :
    ⟪φ N,sinMode N a⟫_ℝ = 0 := by
  obtain ⟨n,hn⟩ := stationary_pair hs
  have he := (real_gram hn (pos_pair ha)).2.2
  rw [diagonal_cos hn,real_inner_smul_left] at he
  linarith

end Kdv.Proof
