module

public import KdvSolution.Proof.ScaledDet

/-!
# Strict bounds from integer certificates for the doubled response
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Ball


def T : ℤ := 100000000000000000000000000
def ratioOK (N : ℕ) (A B : Box) (l u : ℤ) : Prop :=
  0 < l ∧ 0 < u ∧ 0 < lo B ∧
  l*3*N*hi B < T*lo A ∧ T*hi A < u*3*N*lo B

instance (N : ℕ) (A B : Box) (l u : ℤ) : Decidable (ratioOK N A B l u) := by
  unfold ratioOK; infer_instance

def valid (N : ℕ) (a : Pair) (r : Cert) (l u : ℤ) : Prop :=
  let b := 2*numerator a
  (1 ≤ a.1 ∧ 1 ≤ a.2 ∧ a.1^2+a.1*a.2+a.2^2 = N ∧ a.2 < a.1) ∧
  rootsOK N b r ∧ phaseOK b (left r) r.i ∧ phaseOK b (mid r) r.j ∧
    ratioOK N (top r) (bot r) l u

instance (N : ℕ) (a : Pair) (r : Cert) (l u : ℤ) : Decidable (valid N a r l u) := by
  unfold valid; infer_instance

/-- A proof-carrying enclosure, including positivity, membership and the resonance test. -/
structure Verified (N : ℕ) (a : Pair) (l u : ℤ) : Prop where
  mem : a ∈ positive N
  pos : 0 < l
  nonsplit : ¬SplitsAt N (2 * freq N a)
  lower : (l:ℝ) < T * ‖Γ N (2 * freq N a)‖^2
  upper : (T:ℝ) * ‖Γ N (2 * freq N a)‖^2 < u

variable {A B : Box} {N : ℕ} {l u : ℤ} {v w : ℂ} {a : Pair}

theorem Tpos : (0:ℝ) < T := by norm_num [T]

theorem ratio_bounds (ha : Covers A v) (hb : Covers B w) (hg : ratioOK N A B l u)
    {g : ℝ} (he : ‖v‖^2 = (3:ℝ)*N*g*‖w‖^2) :
    (l:ℝ) < T*g ∧ (T:ℝ)*g < u := by
  obtain ⟨h1,h2,_,h3,h4⟩ := hg
  have hl : (0:ℝ) ≤ l := by exact_mod_cast h1.le
  have hu : (0:ℝ) ≤ u := by exact_mod_cast h2.le
  have hp : (0:ℝ) ≤ 3*N*((S:ℝ)^2*‖w‖^2) := by positivity
  have ha' := ha.sq
  rw [he] at ha'
  constructor
  · apply lt_of_mul_lt_mul_right _ hp
    calc
      _ = (l:ℝ)*3*N*((S:ℝ)^2*‖w‖^2) := by ring
      _ ≤ (l:ℝ)*3*N*hi B := mul_le_mul_of_nonneg_left hb.sq.2 (by positivity)
      _ < (T:ℝ)*lo A := by exact_mod_cast h3
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left ha'.1 Tpos.le).trans
        exact le_of_eq (by ring)
  · apply lt_of_mul_lt_mul_right _ hp
    calc
      _ = (T:ℝ)*((S:ℝ)^2*(3*N*g*‖w‖^2)) := by ring
      _ ≤ (T:ℝ)*hi A := mul_le_mul_of_nonneg_left ha'.2 Tpos.le
      _ < (u:ℝ)*3*N*lo B := by exact_mod_cast h4
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left hb.sq.1 (show (0:ℝ) ≤ (u:ℝ)*3*N by positivity)).trans
        exact le_of_eq (by ring)

theorem verify (r : Cert) (ok : valid N a r l u) : Verified N a l u := by
  obtain ⟨⟨hk,hl,hn,hle⟩,hr,hx,hy,hg⟩ := ok
  have hp : a ∈ pairs N := pair_iff.mpr ⟨hk,hl,hn⟩
  have ha : a ∈ positive N := Finset.mem_filter.mpr ⟨hp,hle⟩
  have hc : Critical N := ⟨a,hp⟩
  have hs := double_mem (pos_signed ha)
  have hn' := mul_ne_zero (two_ne_zero (α:=ℝ)) (freq_ne (pos_signed ha))
  have hb : ρ N ^ 3 * (2*freq N a) = ((2*numerator a:ℤ):ℝ) := by
    push_cast
    rw [mul_left_comm,scale_freq hc]
  obtain ⟨R,hR,h0,h1,h2⟩ := covered_roots hb hr
  obtain ⟨hv,hw⟩ := coverage h0 h1 h2 (covers_angle hb 0 h0 hx)
    (covers_angle hb 1 h1 hy) (phase_product hc hs hR)
  have hd : (0:ℝ) < lo (bot r) := by exact_mod_cast hg.2.2.1
  have hns : ¬SplitsAt N (2*freq N a) := by
    intro hsp
    have he := hd.trans_le hw.sq.1
    rw [split_det hc hs hR hsp,zero_mul,norm_zero] at he
    norm_num at he
  have hh := ratio_bounds hv hw hg (ratio_eq hc hs hn' hR hns)
  exact ⟨ha,hg.1,hns,hh.1,hh.2⟩

theorem Verified.gamma_pos (h : Verified N a l u) : 0 < ‖Γ N (2*freq N a)‖^2 :=
  pos_of_mul_pos_right (lt_trans (by exact_mod_cast h.pos) h.lower) Tpos.le

theorem Verified.passes (h : Verified N a l u) :
    ∃ f v w, Boundary N (2 * freq N a)
      (Complex.exp ((((4 : ℕ) : ℝ) * π * ((a.1 : ℝ) - a.2) / 3 : ℝ) * Complex.I)) f v w ∧
      v 0 ≠ 0 := by
  have hp := (Finset.mem_filter.mp h.mem).1
  have hc : Critical N := ⟨a,hp⟩
  have hs := pos_signed h.mem
  obtain ⟨f,v,w,hb,hv,-⟩ := nonsplit_response hc (double_mem hs)
    (mul_ne_zero two_ne_zero (freq_ne hs)) h.nonsplit
  refine ⟨f,v,w,?_,?_⟩
  · norm_num only [Nat.cast_ofNat]
    rw [phase_double hc hp]; exact hb
  · rw [hv]
    intro he
    have ht := h.gamma_pos
    rw [he,norm_zero] at ht
    norm_num at ht

end Kdv.Proof.Ball
