import OMAStatements.S_oeis_a166575
import Mathlib

-- Credit: @Zihanbubu
-- Localization of Shevelev's question about the primes at p/2, OEIS A166575.
namespace OMA.R_oeis_a166575_R1
open OMA.S_oeis_a166575 Finset Filter Asymptotics
open scoped Topology Classical
noncomputable section

/-- Signed balance on windows of each fixed logarithmic width. Both
sides must be occupied. The reflected search on the left stops at p-r. -/
def H1 : Prop :=
  let both (C p : ℕ) := 5 ≤ p ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧
    2*q < p ∧ p < 2*r ∧ p ≤ 2*q+C*Nat.log 2 p ∧ 2*r ≤ p+C*Nat.log 2 p
  let right (C p : ℕ) := ∃ r : ℕ, r.Prime ∧ p < 2*r ∧ 2*r ≤ p+C*Nat.log 2 p ∧
    ¬∃ q : ℕ, q.Prime ∧ 2*q < p ∧ p < q+r
  let V (C x : ℕ) := ((range (x+1)).filter Nat.Prime).filter (both C)
  ∀ C : ℕ, Tendsto (fun x : ℕ =>
    (2 * (((V C x).filter (right C)).card : ℝ) - (V C x).card) / Nat.primeCounting x)
    atTop (𝓝 0)

/-- Tightness of the two distances. The width may depend on the
tolerance but is fixed before the limit in the counting bound. -/
def H2 : Prop :=
  let both (C p : ℕ) := 5 ≤ p ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧
    2*q < p ∧ p < 2*r ∧ p ≤ 2*q+C*Nat.log 2 p ∧ 2*r ≤ p+C*Nat.log 2 p
  let V (C x : ℕ) := ((range (x+1)).filter Nat.Prime).filter (both C)
  ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ᶠ x : ℕ in atTop,
    1 - ((V C x).card : ℝ) / Nat.primeCounting x < ε

lemma reflected (p w : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (occ : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 2*q < p ∧ p < 2*r ∧
      p ≤ 2*q + w ∧ 2*r ≤ p + w) :
    IsTerm p ↔ ∃ r : ℕ, r.Prime ∧ p < 2*r ∧ 2*r ≤ p+w ∧
      ¬∃ q : ℕ, q.Prime ∧ 2*q < p ∧ p < q+r := by
  constructor
  · intro h
    obtain ⟨a,b,ha,hb,al,br,_,bw⟩ := occ
    let L := (range p).filter fun i => i.Prime ∧ 2*i < p
    have ne : L.Nonempty := ⟨a,mem_filter.mpr ⟨mem_range.mpr (by omega),ha,al⟩⟩
    let q := L.max' ne
    have hq : q.Prime ∧ 2*q < p := (mem_filter.mp (max'_mem L ne)).2
    have ml (j : ℕ) (hj : j.Prime) (hl : 2*j < p) : j ≤ q :=
      le_max' L j (mem_filter.mpr ⟨mem_range.mpr (by omega),hj,hl⟩)
    have ex : ∃ i : ℕ, i.Prime ∧ p < 2*i := ⟨b,hb,br⟩
    let r := Nat.find ex
    have hr : r.Prime ∧ p < 2*r := Nat.find_spec ex
    have rb : r ≤ b := Nat.find_min' ex ⟨hb,br⟩
    have gap : ∀ m : ℕ, q < m → m < r → ¬ m.Prime := by
      intro m hm hn hmp
      rcases lt_trichotomy (2*m) p with l|l|l
      · exact hm.not_ge (ml m hmp l)
      · obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
        omega
      · exact Nat.find_min ex hn ⟨hmp,l⟩
    have win := h.2.2 q r hq.1 hr.1 gap hq.2 hr.2
    refine ⟨r,hr.1,hr.2,by omega,?_⟩
    rintro ⟨s,hs,sl,sg⟩
    have := ml s hs sl
    omega
  · rintro ⟨b,hb,br,_,h⟩
    refine ⟨hp,h5,?_⟩
    intro q r hq _ gap ql _
    have le : r ≤ b := le_of_not_gt fun h' => gap b (by omega) h' hb
    by_contra! hi
    exact h ⟨q,hq,ql,by omega⟩

lemma countA (x : ℕ) :
    A x = (((range (x+1)).filter Nat.Prime).filter IsTerm).card := by
  have he : {p : ℕ | p ≤ x ∧ IsTerm p} =
      ↑(((range (x+1)).filter Nat.Prime).filter IsTerm) := by
    ext p
    change p ≤ x ∧ IsTerm p ↔ p ∈ ((range (x+1)).filter Nat.Prime).filter IsTerm
    simp only [mem_filter, mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [A,he,Set.ncard_coe_finset]

lemma truncation (P V : Finset ℕ) (sub : V ⊆ P)
    (R : ℕ → Prop) [DecidablePred R]
    (h : ∀ p ∈ V, IsTerm p ↔ R p) :
    let a := (P.filter IsTerm).card
    let b := (V.filter R).card
    b ≤ a ∧ a + V.card ≤ b + P.card := by
  have hi : V.filter R ⊆ P.filter IsTerm := by
    intro p hp
    obtain ⟨hv,hr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨sub hv,(h p hv).mpr hr⟩
  have ho : P.filter IsTerm ⊆ V.filter R ∪ (P \ V) := by
    intro p hp
    obtain ⟨hm,ht⟩ := mem_filter.mp hp
    by_cases hv : p ∈ V
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,(h p hv).mp ht⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hm,hv⟩)
  have ht := (card_le_card ho).trans (card_union_le _ _)
  have hd := card_sdiff_add_card_eq_card sub
  exact ⟨card_le_card hi,by omega⟩

lemma budget {a b v n ε : ℝ} (hn : 0 < n) (_hε : 0 < ε)
    (l : b ≤ a) (r : a + v ≤ b + n)
    (tail : 1 - v / n < ε/2) (bias : |(2*b-v) / n| < ε/2) :
    |a / (n/2) - 1| < ε := by
  rw [abs_lt] at bias ⊢
  rw [show a / (n/2) = 2*a/n by ring]
  have hl := div_le_div_of_nonneg_right l hn.le
  have hr := div_le_div_of_nonneg_right r hn.le
  rw [add_div,add_div,div_self hn.ne'] at hr
  simp only [sub_div, mul_div_assoc] at bias ⊢
  constructor <;> linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a166575.main := by
  intro h k
  let both (C p : ℕ) := 5 ≤ p ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧
    2*q < p ∧ p < 2*r ∧ p ≤ 2*q+C*Nat.log 2 p ∧ 2*r ≤ p+C*Nat.log 2 p
  let right (C p : ℕ) := ∃ r : ℕ, r.Prime ∧ p < 2*r ∧ 2*r ≤ p+C*Nat.log 2 p ∧
    ¬∃ q : ℕ, q.Prime ∧ 2*q < p ∧ p < q+r
  let V (C x : ℕ) := ((range (x+1)).filter Nat.Prime).filter (both C)
  have hp (x : ℕ) : ((range (x+1)).filter Nat.Prime).card = Nat.primeCounting x :=
    (Nat.count_eq_card_filter_range Nat.Prime (x+1)).symm
  have hn (x : ℕ) (hx : 2 ≤ x) : 0 < (Nat.primeCounting x : ℝ) := by
    rw [← hp]
    exact_mod_cast card_pos.mpr (show ((range (x+1)).filter Nat.Prime).Nonempty from
      ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩⟩)
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_ge_atTop 2] with x hx
    exact (half_pos (hn x hx)).ne'
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨C,ht⟩ := k (ε/2) (half_pos he)
  have hb : Tendsto (fun x : ℕ =>
      (2 * (((V C x).filter (right C)).card : ℝ) - (V C x).card) / Nat.primeCounting x)
      atTop (𝓝 0) := h C
  filter_upwards [ht,Metric.tendsto_nhds.mp hb (ε/2) (half_pos he),
    eventually_ge_atTop 2] with x tail bias hx
  rw [Real.dist_eq,sub_zero] at bias
  rw [Real.dist_eq,Pi.div_apply]
  have sub : V C x ⊆ (range (x+1)).filter Nat.Prime := filter_subset _ _
  have hr : ∀ p ∈ V C x, IsTerm p ↔ right C p := by
    intro p hm
    have hpr := (mem_filter.mp (sub hm)).2
    have hh : both C p := (mem_filter.mp hm).2
    exact reflected p (C*Nat.log 2 p) hpr hh.1 hh.2
  obtain ⟨hl,hu⟩ := truncation _ _ sub _ hr
  rw [hp x] at hu
  change |(A x : ℝ) / (Nat.primeCounting x / 2 : ℝ) - 1| < ε
  rw [countA]
  apply budget (v := ((V C x).card : ℝ))
    (b := (((V C x).filter (right C)).card : ℝ)) (hn x hx) he _ _ tail bias
  · exact_mod_cast hl
  · exact_mod_cast hu

end
end OMA.R_oeis_a166575_R1
