module

public import KdvSpec

/-!
# Integer enclosures for the finite complex exponentials
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof


namespace Ball

/-- All three coordinates are in units of S⁻¹. The third bounds the norm error. -/
structure Box where
  a : ℤ
  b : ℤ
  t : ℤ
  deriving Repr

def S : ℤ := 1000000000000000000000000000000000000

def mag (A : Box) := |A.a|+|A.b|
def upper (A : Box) := mag A + A.t
def err (A : Box) := A.t * (2 * mag A + A.t)
def lo (A : Box) := A.a*A.a + A.b*A.b - err A
def hi (A : Box) := A.a*A.a + A.b*A.b + err A

def plus (A B : Box) : Box := ⟨A.a+B.a, A.b+B.b, A.t+B.t⟩
def minus (A : Box) : Box := ⟨-A.a,-A.b,A.t⟩
def diff (A B : Box) := plus A (minus B)
def prod (A B : Box) : Box :=
  ⟨(A.a*B.a-A.b*B.b)/S,(A.a*B.b+A.b*B.a)/S,(upper A * B.t + A.t * mag B)/S + 3⟩
def quot (A : Box) (n : ℕ) : Box := ⟨A.a/n,A.b/n,A.t/n+3⟩
def one : Box := ⟨S,0,0⟩
def reInt (n : ℤ) : Box := ⟨S*n,0,0⟩

def series (x : Box) : ℕ → ℕ → Box
  | 0, _ => one
  | n+1, k => plus one (quot (prod x (series x n (k+1))) (k+1))

def sqrs : ℕ → Box → Box
  | 0, x => x
  | n+1, x => let a := sqrs n x; prod a a

def expand (x : Box) : Box := ⟨x.a,x.b,x.t+1⟩
def shrink (x : Box) : Box := quot x (2^18)
def expo (x : Box) : Box := sqrs 18 (expand (series (shrink x) 33 0))

end Ball
end Kdv.Proof
