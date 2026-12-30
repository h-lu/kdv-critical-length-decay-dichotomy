module

public import KdvSolution.Proof.Indices

/-!
# Verifiable exhaustion of the positive pairs
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


/-- At each step check the integer square root supplied by the witness and
test the unique possible second coordinate. The last step also checks exhaustion. -/
def cover (N step : ℕ) (s : Finset Pair) : ℕ → List ℕ → Bool
  | k, [] => decide (N < k^2)
  | k, z :: zs =>
    let l := (z-k)/2
    decide (z^2+3*k^2 ≤ 4*N ∧ 4*N < (z+1)^2+3*k^2 ∧
      (1 ≤ l → l < k → k^2+k*l+l^2=N → (k,l) ∈ s)) && cover N step s (k+step) zs

variable {N step : ℕ} {s : Finset Pair}

theorem cover_sound {k u v : ℕ} (hu : 1 ≤ v) (hv : v < u)
    (he : u^2+u*v+v^2=N) (hk : k ≤ u) (hd : step ∣ u-k) {w : List ℕ}
    (hw : cover N step s k w = true) : (u,v) ∈ s := by
  induction w generalizing k with
  | nil =>
    rw [cover,decide_eq_true_eq] at hw
    nlinarith
  | cons z zs ih =>
    rw [cover,Bool.and_eq_true,decide_eq_true_eq] at hw
    obtain ⟨⟨h1,h2,h3⟩,hw⟩ := hw
    rcases hk.eq_or_lt with rfl | lt
    · have hz : z = k+2*v := by
        rcases lt_trichotomy z (k+2*v) with hl|hl|hl
        · nlinarith [show z+1 ≤ k+2*v by omega]
        · exact hl
        · nlinarith
      rw [show (z-k)/2 = v by omega] at h3
      exact h3 hu hv he
    have hstep := Nat.le_of_dvd (by omega : 0 < u-k) hd
    refine ih (by omega) ?_ hw
    rw [show u-(k+step) = u-k-step by omega]
    exact Nat.dvd_sub hd (dvd_refl _)

theorem positive_subset (_h : 0 < step) (hd : ∀ a ∈ positive N, step ∣ a.1)
    {w : List ℕ} (hw : cover N step s step w = true) : positive N ⊆ s := by
  rintro ⟨u,v⟩ ha
  have hd' := hd _ ha
  obtain ⟨hp,hv⟩ := Finset.mem_filter.mp ha
  obtain ⟨hu,hl,he⟩ := pair_iff.mp hp
  exact cover_sound hl hv he (Nat.le_of_dvd hu hd') (Nat.dvd_sub hd' (dvd_refl _)) hw

theorem subset_step_one {w : List ℕ} (hw : cover N 1 s 1 w = true) : positive N ⊆ s :=
  positive_subset (by decide : 0 < 1) (fun _ _ => one_dvd _) hw

theorem div3sq {x y : ℕ} (h : 9 ∣ x^2+x*y+y^2) : 3 ∣ x ∧ 3 ∣ y := by
  have ht : ∀ a b : Fin 9, (a.val^2+a.val*b.val+b.val^2)%9=0 →
      a.val%3=0 ∧ b.val%3=0 := by decide +kernel
  have he : ((x%9)^2+(x%9)*(y%9)+(y%9)^2)%9=0 := by
    simpa only [Nat.pow_mod,Nat.mul_mod,Nat.add_mod,Nat.mod_mod] using Nat.mod_eq_zero_of_dvd h
  have hh := ht ⟨x%9,by omega⟩ ⟨y%9,by omega⟩ he
  simp only at hh
  omega

theorem div5 {x y : ℕ} (h : 5 ∣ x^2+x*y+y^2) : 5 ∣ x := by
  have ht : ∀ a b : Fin 5, (a.val^2+a.val*b.val+b.val^2)%5=0 → a.val=0 :=
    by decide +kernel
  have he : ((x%5)^2+(x%5)*(y%5)+(y%5)^2)%5=0 := by
    simpa only [Nat.pow_mod,Nat.mul_mod,Nat.add_mod,Nat.mod_mod] using Nat.mod_eq_zero_of_dvd h
  exact Nat.dvd_of_mod_eq_zero (ht ⟨x%5,by omega⟩ ⟨y%5,by omega⟩ he)

theorem positive_eq {a : Pair} (ha : a ∈ positive N) : a.1^2+a.1*a.2+a.2^2=N :=
  (pair_iff.mp (Finset.mem_filter.mp ha).1).2.2

theorem large_step (hN : N = 714717675) (a : Pair) (ha : a ∈ positive N) : 45 ∣ a.1 := by
  have he := (positive_eq ha).trans hN
  have d5 := div5 (x:=a.1) (y:=a.2) (by rw [he]; decide)
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := div3sq (x:=a.1) (y:=a.2) (by rw [he]; decide)
  rw [hx,hy] at he
  have e : x^2+x*y+y^2=79413075 := by nlinarith
  have d := (div3sq (x:=x) (y:=y) (by rw [e]; decide)).1
  omega

end Kdv.Proof
