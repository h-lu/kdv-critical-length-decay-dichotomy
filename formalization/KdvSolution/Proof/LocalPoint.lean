module

public import KdvSolution.Proof.LocalIncompatibility

/-!
# Local coordinates of the adjusted height and comparison of multiples
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

structure Coordinates where
  u : ℚ
  b : ℚ

def coord (U : Lift) (C : ℚ) : Coordinates := ⟨chart U,adj U C⟩

def act (E : Curve) (X : Coordinates) (k : ℕ) : Coordinates :=
  ⟨E.G X.u k, X.b^(k^2)*E.B X.u k^36⟩

def timesFive (E : Curve) (X : Coordinates) : Coordinates := act E X 5

def At {E : Curve} (P : E.Pt) (X : Coordinates) : Prop :=
  ∃ U C, Rep P U ∧ Correction E U C ∧ PU 5 U.1 ∧ Near 5 1 C 1 ∧ X = coord U C

def Related {E : Curve} (P R : E.Pt) (k j : ℕ) := k • P = j • R ∨ k • P = -(j • R)

def Dependent {E : Curve} (P R : E.Pt) := ∃ k j : ℕ, k ≠ 0 ∧ Related P R k j

variable {E : Curve} {P Q : E.Pt} {X Y : Coordinates} {k j : ℕ} {d : ℤ}

lemma Related.mul (h : Related P Q k j) (n : ℕ) : Related (n • P) (n • Q) k j := by
  unfold Related
  rw [smul_comm k n,smul_comm j n]
  rcases h with he|he
  · exact Or.inl (congrArg (n • ·) he)
  · exact Or.inr (by rw [he,← natCast_zsmul (-(j • Q)) n,zsmul_neg,natCast_zsmul])

lemma At.near (h : At P X) : Near 5 1 X.b 1 := by
  obtain ⟨U,C,_,_,hx,hc,rfl⟩ := h
  exact adj_near hx hc

lemma At.unit (h : At P X) : PU 5 X.b := h.near.one (by decide)

lemma At.eq (h : At P X) (h' : At Q Y) (he : P = Q ∨ P = -Q) : X = Y := by
  obtain ⟨U,C,hu,hc,_,_,rfl⟩ := h
  obtain ⟨V,B,hv,hb,_,_,rfl⟩ := h'
  have hv' : Rep P V := by
    rcases he with he|he
    · rwa [he]
    · rw [he]; exact hv.neg
  simp only [coord,hu.chart hv',hc.match hb hu hv']

lemma Integral.good (h : Integral E) : Good 5 E := h 5 (by decide)

lemma At.mul [E.W.IsElliptic] (h : At P X) (hi : Integral E)
    (hu : High 5 2 X.u) (k : ℕ) : At (k • P) (act E X k) := by
  obtain ⟨U,C,hr,hc,hx,hb,rfl⟩ := h
  obtain ⟨m,hm⟩ := hr.orbit
  change High 5 2 (chart U) at hu
  refine ⟨m k,C^(k^2),hm.rep _,hc.multiple hi hm k,hm.unit hi.good (by decide) hx hu k,
    hb.pow_one (by decide) _,?_⟩
  simp only [act,coord,(hm.formula hi.good (by decide) hx hu k).2,
    hm.adjust hi.good (by decide) hx hu k C]

lemma At.estimate (h : At P X) (hi : Integral E) (hd : 0 < d) (hu : High 5 d X.u) (k : ℕ) :
    Near 5 (d+d) (act E X k).u ((↑(k^2:ℕ):ℚ)*X.u) ∧
    Near 5 (d+d) (act E X k).b (X.b^(k^2)) := by
  constructor
  · rw [Nat.cast_pow]
    exact hi.good.linearG hd hu k
  · simpa [act] using (((hi.good.closeB hd hu k).pow_one (by omega) 36).left
      (h.unit.reg.pow (k^2)))

lemma Related.compare [E.W.IsElliptic] (he : Related P Q k j) (hi : Integral E)
    (hx : At P X) (hy : At Q Y) (hd : 2 ≤ d) (hu : High 5 d X.u) (hr : High 5 d Y.u) :
    Comparison d (k^2) (j^2) X.u Y.u X.b Y.b := by
  have ha := (hx.mul hi (hu.down hd) k).eq (hy.mul hi (hr.down hd) j) he
  have hh := hx.estimate hi (by omega) hu k
  have hg := hy.estimate hi (by omega) hr j
  rw [ha] at hh
  exact ⟨hh.1.symm.trans hg.1,hh.2.symm.trans hg.2⟩

end Kdv.Proof.Kummer
