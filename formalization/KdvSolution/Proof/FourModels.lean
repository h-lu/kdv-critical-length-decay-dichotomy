module

public import KdvSolution.Proof.DiskExclusion

/-!
# The two pairs of integral elliptic curves
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

def A2 : Curve := ⟨-27,54,-27⟩
def B2 : Curve := ⟨9,18,9⟩
def A3 : Curve := ⟨-243,1944,-3888⟩
def B3 : Curve := ⟨81,1728,9216⟩

lemma intA2 : Integral A2 := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  constructor <;> dsimp [A2] <;> solve_reg
lemma intB2 : Integral B2 := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  constructor <;> dsimp [B2] <;> solve_reg
lemma intA3 : Integral A3 := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  constructor <;> dsimp [A3] <;> solve_reg
lemma intB3 : Integral B3 := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  constructor <;> dsimp [B3] <;> solve_reg

lemma disc_eq (E : Curve) : E.W.Δ =
    -(4*E.a)^2*(4*E.a*E.c-E.b^2)-8*(2*E.b)^3-27*(4*E.c)^2+9*(4*E.a)*(2*E.b)*(4*E.c) := by
  simp [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

lemma discA2 : A2.W.Δ = 2^4*3^10 := by norm_num [disc_eq,A2]
lemma discB2 : B2.W.Δ = 2^4*3^6 := by norm_num [disc_eq,B2]
lemma discA3 : A3.W.Δ = 2^15*3^13 := by norm_num [disc_eq,A3]
lemma discB3 : B3.W.Δ = 2^21*3^7 := by norm_num [disc_eq,B3]

scoped instance elA2 : A2.W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by rw [discA2]; positivity)⟩
scoped instance elB2 : B2.W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by rw [discB2]; positivity)⟩
scoped instance elA3 : A3.W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by rw [discA3]; positivity)⟩
scoped instance elB3 : B3.W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by rw [discB3]; positivity)⟩

def ra2 : Lift := (1,1)
def rb2 : Lift := (-3,4)
def ra3 : Lift := (4,1)
def rb3 : Lift := (-8,1)

def Dmn (m n : ℚ) := m^2+3*n^2
def ua2 (m n : ℚ) : Lift := (Dmn m n,4*n^2)
def ub2 (m n : ℚ) : Lift := (-3*Dmn m n,4*m^2)
def ua3 (m n : ℚ) : Lift := (Dmn m n,n^2)
def ub3 (m n : ℚ) : Lift := (-8*Dmn m n,m^2)

lemma Correction.of_table {E : Curve} [E.W.IsElliptic] {P : E.Pt} {U : Lift}
    (h : Integral E) (hr : Rep P U) {a b r s : ℕ} (hd : E.W.Δ = 2^r*3^s)
    (h₂ : Code 2 E U a) (h₃ : Code 3 E U b)
    (hu : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → Prim p U) : Correction E U (cost a b) := by
  apply correction h₂ h₃
  intro p hp hp₂ hp₃
  have : Fact p.Prime := ⟨hp⟩
  have h2 : PU p 2 := padicNorm.padicNorm_of_prime_of_ne (q := 2) hp₂
  have h3 : PU p 3 := padicNorm.padicNorm_of_prime_of_ne (q := 3) hp₃
  exact (h p hp).unramified (by rw [hd]; exact (h2.pow _).mul (h3.pow _)) hr (hu _ hp hp₂ hp₃)

end Kdv.Proof.Kummer
