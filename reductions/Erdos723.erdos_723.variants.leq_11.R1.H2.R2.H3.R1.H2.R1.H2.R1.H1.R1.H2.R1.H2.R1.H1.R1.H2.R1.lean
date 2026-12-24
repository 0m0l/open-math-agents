import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.Colex

/-!
The exterior point on heavy lines 0 and 2 gives a four-edge matching of the remaining eight coordinates.
Since this point shares heavy line 0 with the pinned point on lines 0 and 1, its matching edges are disjoint from that pinned point.
Combining the surviving matchings on lines 0 and 2 with the pinned matching on lines 4 and 5 splits the branch into four subcases.
-/
-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2

open Finset
open scoped Classical

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

private abbrev Pt := Fin 111
private abbrev Coord := Fin 16
private abbrev Heavy := Fin 8
private abbrev Foot := Finset Coord
private abbrev Block := Finset Foot

private def labels : List (Heavy × Heavy) :=
  [(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(2,6),
   (3,4),(3,7),(4,6),(5,7),(6,7)]

private def atCoord (i : Coord) : Finset Heavy := {labels[i.val]!.1, labels[i.val]!.2}
private def star (a : Heavy) : Foot := univ.filter fun i => a ∈ atCoord i
private def edge (e : Coord × Coord) : Foot := {e.1, e.2}
private def good (e : Coord × Coord) : Prop :=
  e.1 < e.2 ∧ Disjoint (atCoord e.1) (atCoord e.2)

private instance (e : Coord × Coord) : Decidable (good e) := by
  unfold good
  infer_instance

private def rows : Block :=
  (univ.image star) ∪ ((univ.filter good).image edge)

private def shape (hs : Finset Heavy) (ms : Finset (Coord × Coord)) : Block :=
  hs.image star ∪ ms.image edge

private def Cover (P : Finset Pt) (K : Pt → Block) : Prop :=
  P.card = 95 ∧
  (∀ p ∈ P, K p ⊆ rows ∧ ∀ i : Coord, ∃ v ∈ K p, i ∈ v) ∧
  ∀ v w : Foot, v ≠ w →
    (v ∈ rows → w ∈ rows → Disjoint v w → ∃! p, p ∈ P ∧ v ∈ K p ∧ w ∈ K p) ∧
    (∀ p ∈ P, v ∈ K p → w ∈ K p → Disjoint v w)

private def Has (P : Finset Pt) (K : Pt → Block) (b : Block) : Prop :=
  ∃ p ∈ P, K p = b

private def triple1 : Block := shape {2,4,7} {(1,5),(2,7)}
private def triple2 : Block := shape {3,5,6} {(0,4),(3,6)}
private def qShape (ms : Finset (Coord × Coord)) : Block := shape {0,1} ms
private def qFixed : Block := qShape {(8,13),(9,12),(10,14),(11,15)}

private def pool02 : Block :=
  {{5,13},{5,14},{5,15},{6,12},{6,14},{6,15},{7,11},{7,12},
   {7,13},{7,15},{11,14},{11,15},{12,13},{13,14}}

private def remaining02 : Foot := {5,6,7,11,12,13,14,15}

private def Match02 (c : Block) : Prop :=
  (∀ v ∈ c, ∀ w ∈ c, v ≠ w → Disjoint v w) ∧ c.biUnion id = remaining02

private theorem pool02_size (v : Foot) (hv : v ∈ pool02) : v.card = 2 := by
  have hh : ∀ w ∈ pool02, w.card = 2 := by
    let : Decidable (∀ w ∈ pool02, w.card = 2) := Finset.decidableDforallFinset
    decide
  exact hh v hv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem matching02 {P : Finset Pt} {K : Pt → Block} (h : Cover P K) :
    ∃ c ∈ pool02.powersetCard 4, Match02 c ∧ Has P K ({star 0, star 2} ∪ c) := by
  have hn : star 0 ≠ star 2 := by decide
  obtain ⟨p, ⟨hp, h0, h2⟩, _⟩ := (h.2.2 _ _ hn).1
    (by decide) (by decide) (by decide)
  have row_case : ∀ v ∈ K p, v = star 0 ∨ v = star 2 ∨ v ∈ pool02 := by
    intro v hv
    by_cases h0' : v = star 0
    · exact Or.inl h0'
    by_cases h2' : v = star 2
    · exact Or.inr (Or.inl h2')
    have d0 := (h.2.2 _ _ h0').2 p hp hv h0
    have d2 := (h.2.2 _ _ h2').2 p hp hv h2
    have hs : ∀ a : Heavy, Disjoint (star a) (star 0) → Disjoint (star a) (star 2) →
        False := by decide
    have hm : ∀ e : Coord × Coord, good e → Disjoint (edge e) (star 0) →
        Disjoint (edge e) (star 2) → edge e ∈ pool02 := by decide
    rcases mem_union.mp ((h.2.1 p hp).1 hv) with hrow | hrow
    · obtain ⟨a, _, rfl⟩ := mem_image.mp hrow
      exact (hs a d0 d2).elim
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hrow
      exact Or.inr (Or.inr (hm e (mem_filter.mp he).2 d0 d2))
  let c := K p ∩ pool02
  have hc : c ⊆ pool02 := inter_subset_right
  have hp_eq : K p = {star 0, star 2} ∪ c := by
    ext v
    constructor
    · intro hv
      rcases row_case v hv with rfl | rfl | hv'
      · simp
      · simp
      · exact mem_union_right _ (mem_inter.mpr ⟨hv, hv'⟩)
    · simp only [mem_union, mem_insert, mem_singleton, c, mem_inter]
      rintro ((rfl | rfl) | hv)
      · exact h0
      · exact h2
      · exact hv.1
  have hdis : ∀ v ∈ c, ∀ w ∈ c, v ≠ w → Disjoint v w := by
    intro v hv w hw ne
    exact (h.2.2 _ _ ne).2 p hp (mem_inter.mp hv).1 (mem_inter.mp hw).1
  have hcover : c.biUnion id = remaining02 := by
    ext i
    constructor
    · intro hi
      obtain ⟨v, hv, hiv⟩ := mem_biUnion.mp hi
      have check : ∀ v ∈ pool02, v ⊆ remaining02 := by
        let : Decidable (∀ v ∈ pool02, v ⊆ remaining02) := Finset.decidableDforallFinset
        decide
      exact check v (hc hv) hiv
    · intro hi
      obtain ⟨v, hv, hiv⟩ := (h.2.1 p hp).2 i
      have hd : Disjoint remaining02 (star 0 ∪ star 2) := by decide
      have hn0 : i ∉ star 0 :=
        fun hx => disjoint_left.mp hd hi (mem_union_left _ hx)
      have hn2 : i ∉ star 2 :=
        fun hx => disjoint_left.mp hd hi (mem_union_right _ hx)
      rcases row_case v hv with rfl | rfl | hv'
      · exact (hn0 hiv).elim
      · exact (hn2 hiv).elim
      · exact mem_biUnion.mpr ⟨v, mem_inter.mpr ⟨hv, hv'⟩, hiv⟩
  have hsize : c.card = 4 := by
    have hh : (↑c : Set Foot).PairwiseDisjoint id :=
      fun v hv w hw ne => hdis v hv w hw ne
    have hcard := card_biUnion hh
    rw [hcover] at hcard
    change remaining02.card = ∑ v ∈ c, v.card at hcard
    rw [sum_congr rfl (fun v hv => pool02_size v (hc hv)), sum_const, smul_eq_mul] at hcard
    have hr : remaining02.card = 8 := by decide
    rw [hr] at hcard
    omega
  exact ⟨c, mem_powersetCard.mpr ⟨hc, hsize⟩, ⟨hdis, hcover⟩, p, hp, hp_eq⟩

private def enumerate02 : Nat → Foot → Finset Block
  | 0, todo => if todo = ∅ then {∅} else ∅
  | n + 1, todo =>
    if h : todo.Nonempty then
      (pool02.filter fun v => todo.min' h ∈ v ∧ v ⊆ todo).biUnion
        fun v => (enumerate02 n (todo \ v)).image (insert v)
    else ∅

private theorem enumerate02_complete (n : Nat) (todo : Foot) (c : Block)
    (hsub : c ⊆ pool02) (hsize : c.card = n)
    (hpair : ∀ v ∈ c, ∀ w ∈ c, v ≠ w → Disjoint v w) (hcover : c.biUnion id = todo) :
    c ∈ enumerate02 n todo := by
  induction n generalizing todo c with
  | zero =>
    have hc := card_eq_zero.mp hsize
    subst c
    have ht : todo = ∅ := by simpa using hcover.symm
    simp [enumerate02, ht]
  | succ n ih =>
    have hne : todo.Nonempty := by
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < c.card)
      obtain ⟨i, hi⟩ := card_pos.mp (by rw [pool02_size v (hsub hv)]; decide : 0 < v.card)
      exact ⟨i, hcover ▸ mem_biUnion.mpr ⟨v, hv, hi⟩⟩
    have hmin : todo.min' hne ∈ c.biUnion id := by
      rw [hcover]
      exact min'_mem todo hne
    obtain ⟨v, hv, hi⟩ := mem_biUnion.mp hmin
    have hv_sub : v ⊆ todo := by
      intro i hi
      exact hcover ▸ mem_biUnion.mpr ⟨v, hv, hi⟩
    have hs : (c.erase v).card = n := by rw [card_erase_of_mem hv, hsize]; rfl
    have he : (c.erase v).biUnion id = todo \ v := by
      ext i
      constructor
      · intro hi
        obtain ⟨w, hw, hiw⟩ := mem_biUnion.mp hi
        obtain ⟨hn, hw⟩ := mem_erase.mp hw
        exact mem_sdiff.mpr ⟨hcover ▸ mem_biUnion.mpr ⟨w, hw, hiw⟩,
          disjoint_left.mp (hpair w hw v hv hn) hiw⟩
      · intro hi
        obtain ⟨hit, hiv⟩ := mem_sdiff.mp hi
        obtain ⟨w, hw, hiw⟩ := mem_biUnion.mp (hcover.symm ▸ hit)
        have hn : w ≠ v := fun eq => hiv (eq ▸ hiw)
        exact mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨hn, hw⟩, hiw⟩
    have hrec := ih (todo \ v) (c.erase v)
      (fun _ hw => hsub (mem_erase.mp hw).2) hs
      (fun w hw u hu ne => hpair w (mem_erase.mp hw).2 u (mem_erase.mp hu).2 ne) he
    rw [enumerate02, dif_pos hne]
    exact mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨hsub hv, hi, hv_sub⟩,
      mem_image.mpr ⟨c.erase v, hrec, insert_erase hv⟩⟩

private theorem overlap_bound02 {P : Finset Pt} {K : Pt → Block} (h : Cover P K)
    {c Q : Block} (hm : Has P K ({star 0, star 2} ∪ c)) (hq : Has P K Q)
    (hne : star 2 ∉ Q) : (({star 0, star 2} ∪ c) ∩ Q).card ≤ 1 := by
  obtain ⟨p, hp, hm⟩ := hm
  obtain ⟨q, hq, hqeq⟩ := hq
  have hpq : p ≠ q := by
    rintro rfl
    apply hne
    rw [← hqeq, hm]
    simp
  by_contra! hbad
  obtain ⟨v, hv, w, hw, hvw⟩ := one_lt_card.mp hbad
  have vp : v ∈ K p := hm ▸ (mem_inter.mp hv).1
  have wp : w ∈ K p := hm ▸ (mem_inter.mp hw).1
  have vq : v ∈ K q := hqeq ▸ (mem_inter.mp hv).2
  have wq : w ∈ K q := hqeq ▸ (mem_inter.mp hw).2
  obtain ⟨_, _, unique⟩ := (h.2.2 _ _ hvw).1
    ((h.2.1 p hp).1 vp) ((h.2.1 p hp).1 wp) ((h.2.2 _ _ hvw).2 p hp vp wp)
  exact hpq ((unique p ⟨hp, vp, wp⟩).trans (unique q ⟨hq, vq, wq⟩).symm)

private def allMatches02 : Finset Block :=
  {{{5,13},{6,12},{7,15},{11,14}},{{5,13},{6,14},{7,12},{11,15}},{{5,13},{6,15},{7,12},{11,14}},{{5,14},{6,12},{7,13},{11,15}},{{5,14},{6,15},{7,11},{12,13}},{{5,15},{6,12},{7,11},{13,14}},{{5,15},{6,12},{7,13},{11,14}},{{5,15},{6,14},{7,11},{12,13}}}

private theorem all_matches02 :
    enumerate02 4 remaining02 = allMatches02 := by
  decide

private def parentGroup : Finset Block :=
  {{{2,4},{3,8},{5,15},{10,12}},{{2,5},{3,8},{4,15},{10,12}},{{2,8},{3,4},{5,15},{10,12}}}

private def b1 : Block := {{2,4},{3,8},{5,15},{10,12}}
private def b2 : Block := {{2,5},{3,8},{4,15},{10,12}}
private def b3 : Block := {{2,8},{3,4},{5,15},{10,12}}
private def b4 : Block := {{2,8},{3,4},{5,15},{10,12}}

private def cgroup1 : Finset Block := {{{5,13},{6,12},{7,15},{11,14}},{{5,13},{6,15},{7,12},{11,14}},{{5,14},{6,15},{7,11},{12,13}},{{5,15},{6,12},{7,11},{13,14}},{{5,15},{6,12},{7,13},{11,14}},{{5,15},{6,14},{7,11},{12,13}}}
private def cgroup2 : Finset Block := {{{5,13},{6,12},{7,15},{11,14}},{{5,13},{6,15},{7,12},{11,14}},{{5,14},{6,15},{7,11},{12,13}},{{5,15},{6,12},{7,11},{13,14}},{{5,15},{6,12},{7,13},{11,14}},{{5,15},{6,14},{7,11},{12,13}}}
private def cgroup3 : Finset Block := {{{5,13},{6,12},{7,15},{11,14}},{{5,13},{6,15},{7,12},{11,14}},{{5,14},{6,15},{7,11},{12,13}}}
private def cgroup4 : Finset Block := {{{5,15},{6,12},{7,11},{13,14}},{{5,15},{6,12},{7,13},{11,14}},{{5,15},{6,14},{7,11},{12,13}}}

private theorem classify :
    ∀ b ∈ parentGroup, ∀ c ∈ allMatches02,
      (({star 0, star 2} ∪ c) ∩ qFixed).card ≤ 1 →
        (b = b1 ∧ c ∈ cgroup1) ∨ (b = b2 ∧ c ∈ cgroup2) ∨
        (b = b3 ∧ c ∈ cgroup3) ∨ (b = b4 ∧ c ∈ cgroup4) := by
  let : ∀ b : Block, Decidable (∀ c ∈ allMatches02,
      (({star 0, star 2} ∪ c) ∩ qFixed).card ≤ 1 →
        (b = b1 ∧ c ∈ cgroup1) ∨ (b = b2 ∧ c ∈ cgroup2) ∨
        (b = b3 ∧ c ∈ cgroup3) ∨ (b = b4 ∧ c ∈ cgroup4)) :=
    fun _ => Finset.decidableDforallFinset
  let : Decidable (∀ b ∈ parentGroup, ∀ c ∈ allMatches02,
      (({star 0, star 2} ∪ c) ∩ qFixed).card ≤ 1 →
        (b = b1 ∧ c ∈ cgroup1) ∨ (b = b2 ∧ c ∈ cgroup2) ∨
        (b = b3 ∧ c ∈ cgroup3) ∨ (b = b4 ∧ c ∈ cgroup4)) :=
    Finset.decidableDforallFinset
  decide

private def Child (b : Block) (cs : Finset Block) : Prop :=
  ¬ ∃ (P : Finset Pt) (K : Pt → Block),
    Cover P K ∧ Has P K triple1 ∧ Has P K triple2 ∧
    Has P K qFixed ∧
    Has P K ({star 4, star 5} ∪ b) ∧
    (∃ c ∈ cs, Has P K ({star 0, star 2} ∪ c))

def H1 : Prop := Child b1 cgroup1
def H2 : Prop := Child b2 cgroup2
def H3 : Prop := Child b3 cgroup3
def H4 : Prop := Child b4 cgroup4

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  rintro ⟨P, K, hCover, ht1, ht2, ⟨Q, hQ, hq⟩, ⟨b, hb, hpin⟩⟩
  have hQeq : Q = qFixed := Finset.mem_singleton.mp hQ
  subst hQeq
  obtain ⟨c, hc, hm, h02⟩ := matching02 hCover
  have hc' : c ∈ allMatches02 := by
    rw [← all_matches02]
    obtain ⟨hsub, hsize⟩ := mem_powersetCard.mp hc
    exact enumerate02_complete 4 remaining02 c hsub hsize hm.1 hm.2
  have hne : star 2 ∉ qFixed := by decide
  have hov := overlap_bound02 hCover h02 hq hne
  rcases classify b hb c hc' hov with ⟨rfl, hc1⟩ | ⟨rfl, hc2⟩ | ⟨rfl, hc3⟩ | ⟨rfl, hc4⟩
  · exact h1 ⟨P, K, hCover, ht1, ht2, hq, hpin, ⟨c, hc1, h02⟩⟩
  · exact h2 ⟨P, K, hCover, ht1, ht2, hq, hpin, ⟨c, hc2, h02⟩⟩
  · exact h3 ⟨P, K, hCover, ht1, ht2, hq, hpin, ⟨c, hc3, h02⟩⟩
  · exact h4 ⟨P, K, hCover, ht1, ht2, hq, hpin, ⟨c, hc4, h02⟩⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
