module

public import KdvSolution.Proof.FiveIteration

/-!
# The contradiction on the common residue disk
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Kummer

variable {E F : Curve} [E.W.IsElliptic] [F.W.IsElliptic] {P R : E.Pt} {Q S : F.Pt}
  {X A Y B : Coordinates} {d f : ℤ} {k j l m : ℕ}

lemma Disk.incompatible (h : Disk d f X A Y B) (he : Integral E) (hf : Integral F)
    (hx : At P X) (ha : At R A) (hy : At Q Y) (hb : At S B)
    (hk : k ≠ 0) (hl : l ≠ 0) (h₁ : Related P R k j) (h₂ : Related Q S l m)
    (hn : f+1+padicValRat 5 (↑(k^2:ℕ):ℚ) ≤ d+d)
    (hn' : f+1+padicValRat 5 (↑(l^2:ℕ):ℚ) ≤ d+d) : False := by
  have hd := h.lower
  have hdf := h.depth
  have hU := h₁.compare he hx ha hd (h.xu.high.down hdf) h.ru.high
  have hV := h₂.compare hf hy hb hd h.y_high h.su.high
  have hs := hV.second (pow_ne_zero _ hl) hd hy.near h.su h.sb h.yu hn'
  rcases h.link with ht|ht
  · exact hU.first (pow_ne_zero _ hk) hd hdf h.ru h.rb h.xu hn
      (cancel_second hb.unit hs ht (Reg.one _))
  · exact hU.exceptional hk hd h.rb (by omega)
      (cancel_second hb.unit (hs.down hdf) ht (ha.unit.reg.pow _))

lemma Disk.exclude (h : Disk d f X A Y B) (he : Integral E) (hf : Integral F)
    (hx : At P X) (ha : At R A) (hy : At Q Y) (hb : At S B)
    (hpr : Dependent P R) (hqs : Dependent Q S) : False := by
  obtain ⟨k,j,hk,h₁⟩ := hpr
  obtain ⟨l,m,hl,h₂⟩ := hqs
  have it (n : ℕ) : ∃ (P' R' : E.Pt) (Q' S' : F.Pt) (X' A' Y' B' : Coordinates),
      Disk (d+2*n) (f+2*n) X' A' Y' B' ∧
      At P' X' ∧ At R' A' ∧ At Q' Y' ∧ At S' B' ∧ Related P' R' k j ∧ Related Q' S' l m := by
    induction n with
    | zero => exact ⟨P,R,Q,S,X,A,Y,B,by simpa using h,hx,ha,hy,hb,h₁,h₂⟩
    | succ n ih =>
      obtain ⟨P',R',Q',S',X',A',Y',B',hd,hx',ha',hy',hb',hp,hq⟩ := ih
      have hd' := hd.lower
      have hdf := hd.depth
      refine ⟨_,_,_,_,_,_,_,_,?_,hx'.mul he (hd.xu.high.down (by omega)) 5,
        ha'.mul he (hd.ru.high.down hd') 5,hy'.mul hf (hd.y_high.down hd') 5,
        hb'.mul hf (hd.su.high.down hd') 5,hp.mul 5,hq.mul 5⟩
      rw [Nat.cast_succ,mul_add,mul_one,← add_assoc,← add_assoc f]
      exact hd.step he.good hf.good hx'.unit hy'.unit
  let n := (f+1+padicValRat 5 (↑(k^2:ℕ):ℚ)).toNat + (f+1+padicValRat 5 (↑(l^2:ℕ):ℚ)).toNat
  obtain ⟨_,_,_,_,_,_,_,_,hd,hx',ha',hy',hb',hp,hq⟩ := it n
  have hd' := h.lower
  exact hd.incompatible he hf hx' ha' hy' hb' hk hl hp hq
    (by unfold n; omega) (by unfold n; omega)

omit [F.W.IsElliptic] in
lemma At.nontorsion (h : At P X) (he : Integral E) (hx : Val 5 2 X.u)
    {n : ℕ} (hn : n ≠ 0) (hzero : n • P = 0) : False := by
  have it (a : ℕ) : ∃ (P' : E.Pt) (Y : Coordinates),
      At P' Y ∧ Val 5 (2+2*a) Y.u ∧ n • P' = 0 := by
    induction a with
    | zero => exact ⟨P,X,h,by simpa using hx,hzero⟩
    | succ a ih =>
      obtain ⟨P',Y,hy,hv,hz⟩ := ih
      refine ⟨_,_,hy.mul he (hv.high.down (by omega)) 5,?_,?_⟩
      · rw [Nat.cast_succ,mul_add,mul_one,← add_assoc]
        exact he.good.five_val (by omega) hv
      · rw [smul_comm,hz,nsmul_zero]
  let a := (padicValRat 5 (↑(n^2:ℕ):ℚ)).toNat
  obtain ⟨P',Y,hy,hv,hz⟩ := it a
  have hm := hy.mul he (hv.high.down (by omega)) n
  have h₀ : (act E Y n).u = 0 := by
    obtain ⟨W,C,hw,_,_,_,heq⟩ := hm
    rw [hz] at hw
    have hu := hw.chart (rep_zero E)
    have hc : (act E Y n).u = chart W := by
      exact congrArg Coordinates.u heq
    rw [hc,hu]
    norm_num [chart,origin]
  have hg := (hy.estimate he (by omega) hv.high n).1
  rw [h₀] at hg
  have hh : High 5 (2+2*a+(2+2*a)) ((↑(n^2:ℕ):ℚ)*Y.u) := by simpa [Near] using hg.symm
  have hn' : Val 5 (padicValRat 5 (↑(n^2:ℕ):ℚ)) (↑(n^2:ℕ):ℚ) :=
    ⟨by exact_mod_cast pow_ne_zero 2 hn,rfl⟩
  have := (hn'.mul hv).le hh
  unfold a at *
  omega

end Kdv.Proof.Kummer
