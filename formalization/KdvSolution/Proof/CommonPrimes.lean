module

public import KdvSolution.Proof.LeadingResponse

/-!
# Simultaneous strictly positive response limits at every seven-power base
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real ComplexConjugate InnerProductSpace
set_option autoImplicit false

namespace Kdv.Proof.Bases

variable {e m n N B q : ℕ} {a : Pair} {r : Fin 3 → ℂ} {σ : ℝ}

def Usable (f : ℕ → ℂ) (q : ℕ → ℕ) :=
  (∀ j, f (q j) ≠ 0) ∧ ∃ z, z ≠ 0 ∧ Tendsto (f ∘ q) atTop (𝓝 z)

lemma joint_two {ι : Type} [Fintype ι] {L : Direction} {f g : ι → ℕ → ℂ}
    (hf : ∀ i, Leading L (f i)) (hg : ∀ i, Leading L (g i)) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ (∀ j, inert (q j)) ∧ ∀ i, Usable (f i) q ∧ Usable (g i) q := by
  let w (p : Bool × ι) := if p.1 then f p.2 else g p.2
  have h (p : Bool × ι) : Leading L (w p) := by unfold w; split; exact hf _; exact hg _
  obtain ⟨q,hq,hj,hw⟩ := joint h
  exact ⟨q,hq,hj,fun i => ⟨hw (true,i),hw (false,i)⟩⟩

def GoodLimit (B : ℕ) (a : Pair) (q : ℕ → ℕ) : Prop :=
  (∀ j, Γ (multiple B (q j)) (2*freq B a) ≠ 0) ∧
  ∃ g > 0, Tendsto (fun j => ‖Γ (multiple B (q j)) (2*freq B a)‖^2) atTop (𝓝 g)

lemma good_limit {f g : ℕ → ℂ} {q : ℕ → ℕ} (h : Critical B)
    (hf : Usable f q) (hg : Usable g q)
    (he : ∀ j, ‖Γ (multiple B (q j)) (2*freq B a)‖ = ‖f (q j)‖/(ρ B * ‖g (q j)‖)) :
    GoodLimit B a q := by
  obtain ⟨hf,z,hz,ht⟩ := hf
  obtain ⟨hg,y,hy,hu⟩ := hg
  have hr := rho_pos h
  constructor
  · intro j
    apply norm_pos_iff.mp
    rw [he]
    exact div_pos (norm_pos_iff.mpr (hf j)) (mul_pos hr (norm_pos_iff.mpr (hg j)))
  · have hn : 0 < ρ B * ‖y‖ := mul_pos hr (norm_pos_iff.mpr hy)
    refine ⟨(‖z‖/(ρ B*‖y‖))^2,pow_pos (div_pos (norm_pos_iff.mpr hz) hn) _,?_⟩
    exact ((ht.norm.div (hu.norm.const_mul (ρ B)) hn.ne').pow 2).congr
      (fun j => by rw [he]; rfl)

lemma response_sequence (he : e=1 ∨ e=3) (hB : B=e*7^n) (h : Critical B) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ (∀ j, inert (q j)) ∧ ∀ a ∈ positive B, GoodLimit B a q := by
  subst B
  let I := ↥(positive (e*7^n))
  choose r hr using (fun a : I => roots_exist (e*7^n) (2*freq (e*7^n) a.val))
  have hcl (a : I) : Function.Injective (cl ∘ arg (r a)) :=
    arg_inj (hr a) (base_irrational he a.property (hr a))
      (cl_injective h (double_mem (pos_signed a.property)) (double_ne a.property)
        (hr a) (nonsplit_double a.property))
  obtain ⟨L,hL⟩ := choose_key (fun i => arg (r i)) hcl
  choose f g hf hg hfg using fun i : I => factor_response i.property (hr i) (hL i)
  obtain ⟨q,hq,hj,hfg'⟩ := joint_two hf hg
  refine ⟨q,hq,hj,fun a ha => ?_⟩
  let i : I := ⟨a,ha⟩
  exact good_limit h (hfg' i).1 (hfg' i).2 (fun j => hfg i _ (hj j))

lemma common_test {q : ℕ → ℕ} (h : Critical B) (hq : ∀ j, inert (q j))
    (ha : ∀ a ∈ positive B, GoodLimit B a q) (j : ℕ) :
    DoubleTest (multiple B (q j)) := by
  apply (test_equivalence _ (critical_dilate h (hq j))).2.mpr
  intro p hp hp'
  rw [omega_dilate B (hq j)] at hp
  obtain ⟨a,hpa,rfl⟩ := Finset.mem_image.mp hp
  exact (ha a (Finset.mem_filter.mpr ⟨hpa,(freq_pos_iff hpa).mp hp'⟩)).1 j

lemma prime_family {kind : ℕ → Prop} (he : e=1 ∨ e=3) (ho : OffEdges (e*7^n))
    (hk : KindByCount e n kind) : PrimeFamily e n kind (n+1) := by
  let B := e*7^n
  have hc : (pairs B).card=n+1 := count he ho
  have h : Critical B := Finset.card_pos.mp (by rw [hc]; omega)
  have hm : B%3=e%3 := base_mod e n
  obtain ⟨q,hq,hj,ha⟩ := response_sequence he (rfl : B=e*7^n) h
  refine ⟨7,by decide,by decide,h,hk B hm hc,hc,q,hq,fun j => ?_,fun a hp => (ha a hp).2⟩
  have hn := (card_dilate B (hj j)).trans hc
  exact ⟨(hj j).1,(hj j).2,len_dilate _ _,inert_pairs _ (hj j).1 (hj j).2,
    omega_dilate _ (hj j),hk _ ((mod_dilate B (hj j)).trans hm) hn,hn,common_test h hj ha j⟩

end Kdv.Proof.Bases
