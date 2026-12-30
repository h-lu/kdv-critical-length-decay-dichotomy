module

public import KdvSolution.Proof.LocalPoint

/-!
# Iteration of the comparison at five, including the exceptional parity
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

def err (E : Curve) (X : Coordinates) := E.B X.u 5 ^ 36

variable {E F : Curve} {X R Y S : Coordinates} {d f : ℤ}

lemma timesFive_b (E : Curve) (X : Coordinates) : (timesFive E X).b = X.b^25 * err E X := rfl

lemma Good.small_err (h : Good 5 E) (hd : 2 ≤ d) (hx : High 5 d X.u) :
    Near 5 (d+2) (err E X) 1 :=
  ((h.closeB (by omega) hx 5).pow_one (by omega) 36).down (by omega)

lemma Good.precise (h : Good 5 E) (hd : 2 ≤ d) (hx : High 5 d X.u) (hb : PU 5 X.b) :
    Near 5 (d+2) (timesFive E X).b (X.b^25) := by
  simpa [timesFive_b] using (h.small_err hd hx).left (hb.reg.pow 25)

lemma Good.ref_step (h : Good 5 E) (hd : 2 ≤ d) (hx : High 5 d X.u)
    (hc : Val 5 (d-1) (X.b-1)) : Val 5 (d+2-1) ((timesFive E X).b-1) := by
  have hu := (show Near 5 (d-1) X.b 1 from hc.high).one (by omega)
  have hv := lte_one (by decide) hc (by omega) (show (25:ℕ) ≠ 0 by decide)
  rw [show (↑(25:ℕ):ℚ) = 25 by norm_num,five_sq.2,show d-1+2 = d+2-1 by ring] at hv
  exact (h.precise hd hx hu).sub_val hv (by omega)

lemma Good.link_step (h : Good 5 E) (h' : Good 5 F) (hd : 2 ≤ d)
    (hx : High 5 d X.u) (hy : High 5 2 Y.u) (hs : High 5 2 S.u)
    (hb : PU 5 X.b) (hc : PU 5 Y.b) (he : PU 5 S.b)
    (hg : Near 5 d Y.u S.u) {q q' : ℚ} (hq : PU 5 q) (hq' : Near 5 (d+2) q' (q^25))
    (ht : Near 5 d (X.b*S.b) (Y.b*q)) :
    Near 5 (d+2) ((timesFive E X).b*(timesFive F S).b) ((timesFive F Y).b*q') := by
  have h₁ := ht.pow25 (hc.mul hq) (by omega)
  have h₂ : Near 5 (d+2) (err F S) (err F Y) :=
    (h'.diffB (by decide) hs hy hg.symm 5).pow
      (h'.unitB (by decide) hs _).reg (h'.unitB (by decide) hy _).reg 36
  have hu := (h'.small_err (by decide) hs).one (by decide)
  have hv := (h'.small_err (by decide) hy).one (by decide)
  have h₃ := h₁.mul h₂ ((hc.mul hq).pow _).reg hu.reg
  have h₄ := (h.precise hd hx hb).right (((he.pow 25).mul hu).reg)
  have h₅ := hq'.symm.left (((hc.pow 25).mul hv).reg)
  rw [timesFive_b F,timesFive_b F]
  refine h₄.trans (Near.trans ?_ h₅)
  convert h₃ using 1 <;> ring

/-- Local conditions at depth d on the two reference points, with depth f on
the first unknown point. The second unknown point is close to its reference. -/
structure Disk (d f : ℤ) (X R Y S : Coordinates) : Prop where
  lower : 2 ≤ d
  depth : d ≤ f
  xu : Val 5 f X.u
  ru : Val 5 d R.u
  su : Val 5 d S.u
  yu : Near 5 (f+1) Y.u S.u
  rb : Val 5 (d-1) (R.b-1)
  sb : Val 5 (d-1) (S.b-1)
  link : Near 5 f (X.b*S.b) (Y.b*1) ∨ Near 5 d (X.b*S.b) (Y.b*R.b^2)

lemma Disk.y_high (h : Disk d f X R Y S) : High 5 d Y.u :=
  approx_high (h.yu.down (by have := h.depth; omega)) h.su.high

lemma Disk.step (h : Disk d f X R Y S) (he : Good 5 E) (hf : Good 5 F)
    (hx : PU 5 X.b) (hy : PU 5 Y.b) :
    Disk (d+2) (f+2) (timesFive E X) (timesFive E R) (timesFive F Y) (timesFive F S) := by
  have hd := h.lower
  have hdf := h.depth
  have hr := (show Near 5 (d-1) R.b 1 from h.rb.high).one (by omega)
  have hs := (show Near 5 (d-1) S.b 1 from h.sb.high).one (by omega)
  have hy' := h.y_high.down hd
  have hs' := h.su.high.down hd
  refine ⟨by omega,by omega,he.five_val (by omega) h.xu,he.five_val hd h.ru,
    hf.five_val hd h.su,?_,he.ref_step hd h.ru.high h.rb,hf.ref_step hd h.su.high h.sb,?_⟩
  · rw [show f+2+1 = f+1+2 by ring]
    exact hf.five_diff hy' hs' h.yu
  · rcases h.link with ht|ht
    · exact .inl (he.link_step hf (by omega) h.xu.high hy' hs' hx hy hs (h.yu.down (by omega))
        (PU.one _) (by rw [one_pow]; exact .refl ..) ht)
    · have hr' : Near 5 (d+2) ((timesFive E R).b^2) ((R.b^2)^25) := by
        rw [← pow_mul,Nat.mul_comm 2 25,pow_mul]
        have ha := he.precise hd h.ru.high hr
        exact ha.pow (ha.unit (hr.pow _) (by omega)).reg (hr.pow _).reg _
      exact .inr (he.link_step hf hd (h.xu.high.down hdf) hy' hs' hx hy hs (h.yu.down (by omega))
        (hr.pow _) hr' ht)

end Kdv.Proof.Kummer
