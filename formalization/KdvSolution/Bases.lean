module

public import KdvSolution.Proof.DiscRoots
public import KdvSolution.Proof.CommonPrimes

/-!
# Prime multiples and the simultaneous response construction
The signatures are frozen. See the per-declaration proof inventory for verification status.
Haibo Lu, A sharp decay dichotomy for the Korteweg–de Vries equation at critical lengths.
Source revision 59d85fd7f6fe5fdc0cce71a5ebc0c2f0d336cfde.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv

/-- Lemma B.1 for both signs. The square classes are compared only for distinct k. -/
theorem laurent_cubics (j : ℕ) (hj : 0 < j) :
    let k := 3*j
    (∀ f ∈ ({laurent k, -laurent k} : Set (RatFunc ℂ)),
      Irreducible (Polynomial.X ^ 3 - 3 * Polynomial.X + Polynomial.C f)) ∧
    discFactor k ≠ 0 ∧ ¬IsSquare (discFactor k) ∧
    ∀ l : ℕ, 0 < l → l ≠ j → ¬IsSquare (discFactor k / discFactor (3*l)) := by
  dsimp only
  refine ⟨?_,Proof.disc_ne (by omega),Proof.disc_nonsquare (by omega),?_⟩
  · intro f hf
    obtain ⟨c,hc,rfl⟩ := Proof.laurent_forms _ _ hf
    exact Proof.irreducible_laurent hc hj
  · intro l hl hne
    exact Proof.distinct_disc (by omega) (by omega)

/-- (B.2) and §B.4. Each base has its own simultaneous prime subsequence. -/
theorem prime_multiples (m : ℕ) (hm : 1 ≤ m) :
    PrimeFamily 1 (2*m-1) ClassTwo (2*m) ∧
    PrimeFamily 3 (2*m-1) (fun N => ClassThree N ∧ ¬Stationary N) (2*m) ∧
    PrimeFamily 3 (2*m) Mixed (2*m+1) := by
  have hn : Odd (2*m-1) := ⟨m-1,by omega⟩
  have he : 2*m-1+1=2*m := by omega
  refine ⟨?_,?_,Proof.Bases.prime_family (.inr rfl) (Proof.Bases.off_three _) (Proof.Bases.kind_mixed hm)⟩
  · simpa only [he] using Proof.Bases.prime_family (.inl rfl) (Proof.Bases.off_odd hn)
      (Proof.Bases.kind_two _)
  · simpa only [he] using Proof.Bases.prime_family (.inr rfl) (Proof.Bases.off_three _)
      (Proof.Bases.kind_even hm)

end Kdv
