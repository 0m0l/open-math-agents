import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1

/-!
The exterior point on heavy lines 0 and 2 gives a matching of eight coordinates.
Sharing heavy line 0 with the pinned point on lines 0 and 1 excludes matchings reusing any of its edges.
The two choices for the pinned point on lines 0 and 1 and their surviving matchings on lines 0 and 2 are split into four subcases.
-/
-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1

open Finset
open scoped Classical

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1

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

private def qBlock1 : Block := shape {0,1} {(8,15),(9,11),(10,12),(13,14)}
private def qBlock2 : Block := shape {0,1} {(8,15),(9,13),(10,12),(11,14)}
private def b45Block : Block := {{2,4},{3,8},{5,15},{10,12}}

private def pool02 : Block :=
  {{5,13},{5,14},{5,15},{6,12},{6,14},{6,15},{7,11},{7,12},
   {7,13},{7,15},{11,14},{11,15},{12,13},{13,14}}

private def rem02 : Foot := {5,6,7,11,12,13,14,15}

private def Match02 (b : Block) : Prop :=
  (∀ v ∈ b, ∀ w ∈ b, v ≠ w → Disjoint v w) ∧ b.biUnion id = rem02

private theorem pool02_size (v : Foot) (hv : v ∈ pool02) : v.card = 2 := by
  have hh : ∀ w ∈ pool02, w.card = 2 := by
    let : Decidable (∀ w ∈ pool02, w.card = 2) := Finset.decidableDforallFinset
    decide
  exact hh v hv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem matching02 {P : Finset Pt} {K : Pt → Block} (h : Cover P K) :
    ∃ b ∈ pool02.powersetCard 4, Match02 b ∧ Has P K ({star 0, star 2} ∪ b) := by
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
  let b := K p ∩ pool02
  have hb : b ⊆ pool02 := inter_subset_right
  have hp_eq : K p = {star 0, star 2} ∪ b := by
    ext v
    constructor
    · intro hv
      rcases row_case v hv with rfl | rfl | hv'
      · simp
      · simp
      · exact mem_union_right _ (mem_inter.mpr ⟨hv, hv'⟩)
    · simp only [mem_union, mem_insert, mem_singleton, b, mem_inter]
      rintro ((rfl | rfl) | hv)
      · exact h0
      · exact h2
      · exact hv.1
  have hdis : ∀ v ∈ b, ∀ w ∈ b, v ≠ w → Disjoint v w := by
    intro v hv w hw ne
    exact (h.2.2 _ _ ne).2 p hp (mem_inter.mp hv).1 (mem_inter.mp hw).1
  have hcover : b.biUnion id = rem02 := by
    ext i
    constructor
    · intro hi
      obtain ⟨v, hv, hiv⟩ := mem_biUnion.mp hi
      have check : ∀ v ∈ pool02, v ⊆ rem02 := by
        let : Decidable (∀ v ∈ pool02, v ⊆ rem02) := Finset.decidableDforallFinset
        decide
      exact check v (hb hv) hiv
    · intro hi
      obtain ⟨v, hv, hiv⟩ := (h.2.1 p hp).2 i
      have hd : Disjoint rem02 (star 0 ∪ star 2) := by decide
      have hn0 : i ∉ star 0 :=
        fun hx => disjoint_left.mp hd hi (mem_union_left _ hx)
      have hn2 : i ∉ star 2 :=
        fun hx => disjoint_left.mp hd hi (mem_union_right _ hx)
      rcases row_case v hv with rfl | rfl | hv'
      · exact (hn0 hiv).elim
      · exact (hn2 hiv).elim
      · exact mem_biUnion.mpr ⟨v, mem_inter.mpr ⟨hv, hv'⟩, hiv⟩
  have hsize : b.card = 4 := by
    have hh : (↑b : Set Foot).PairwiseDisjoint id :=
      fun v hv w hw ne => hdis v hv w hw ne
    have hcard := card_biUnion hh
    rw [hcover] at hcard
    change rem02.card = ∑ v ∈ b, v.card at hcard
    rw [sum_congr rfl (fun v hv => pool02_size v (hb hv)), sum_const, smul_eq_mul] at hcard
    have hr : rem02.card = 8 := by decide
    rw [hr] at hcard
    omega
  exact ⟨b, mem_powersetCard.mpr ⟨hb, hsize⟩, ⟨hdis, hcover⟩, p, hp, hp_eq⟩

private def enumerate02 : Nat → Foot → Finset Block
  | 0, todo => if todo = ∅ then {∅} else ∅
  | n + 1, todo =>
    if h : todo.Nonempty then
      (pool02.filter fun v => todo.min' h ∈ v ∧ v ⊆ todo).biUnion
        fun v => (enumerate02 n (todo \ v)).image (insert v)
    else ∅

private theorem enumerate02_complete (n : Nat) (todo : Foot) (b : Block)
    (hsub : b ⊆ pool02) (hsize : b.card = n)
    (hpair : ∀ v ∈ b, ∀ w ∈ b, v ≠ w → Disjoint v w) (hcover : b.biUnion id = todo) :
    b ∈ enumerate02 n todo := by
  induction n generalizing todo b with
  | zero =>
    have hb := card_eq_zero.mp hsize
    subst b
    have ht : todo = ∅ := by simpa using hcover.symm
    simp [enumerate02, ht]
  | succ n ih =>
    have hne : todo.Nonempty := by
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < b.card)
      obtain ⟨i, hi⟩ := card_pos.mp (by rw [pool02_size v (hsub hv)]; decide : 0 < v.card)
      exact ⟨i, hcover ▸ mem_biUnion.mpr ⟨v, hv, hi⟩⟩
    have hmin : todo.min' hne ∈ b.biUnion id := by
      rw [hcover]
      exact min'_mem todo hne
    obtain ⟨v, hv, hi⟩ := mem_biUnion.mp hmin
    have hv_sub : v ⊆ todo := by
      intro i hi
      exact hcover ▸ mem_biUnion.mpr ⟨v, hv, hi⟩
    have hs : (b.erase v).card = n := by rw [card_erase_of_mem hv, hsize]; rfl
    have he : (b.erase v).biUnion id = todo \ v := by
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
    have hrec := ih (todo \ v) (b.erase v)
      (fun _ hw => hsub (mem_erase.mp hw).2) hs
      (fun w hw u hu ne => hpair w (mem_erase.mp hw).2 u (mem_erase.mp hu).2 ne) he
    rw [enumerate02, dif_pos hne]
    exact mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨hsub hv, hi, hv_sub⟩,
      mem_image.mpr ⟨b.erase v, hrec, insert_erase hv⟩⟩

private theorem disjoint_from_q {P : Finset Pt} {K : Pt → Block} (h : Cover P K)
    {b Q : Block} (hm : Has P K ({star 0, star 2} ∪ b)) (hq : Has P K Q)
    (h0q : star 0 ∈ Q) (h2q : star 2 ∉ Q) (hb : b ⊆ pool02) : Disjoint b Q := by
  obtain ⟨p, hp, hm⟩ := hm
  obtain ⟨q, hq, hqeq⟩ := hq
  have hpq : p ≠ q := by
    rintro rfl
    apply h2q
    rw [← hqeq, hm]
    simp
  rw [disjoint_left]
  intro v hvb hvq
  have hne : star 0 ≠ v := by
    intro eq
    have hcard := congrArg Finset.card eq
    have h4 : (star 0).card = 4 := by decide
    rw [h4, pool02_size v (hb hvb)] at hcard
    omega
  have s0p : star 0 ∈ K p := hm ▸ (by simp)
  have vp : v ∈ K p := hm ▸ mem_union_right _ hvb
  have s0q : star 0 ∈ K q := hqeq ▸ h0q
  have vq : v ∈ K q := hqeq ▸ hvq
  obtain ⟨_, _, unique⟩ := (h.2.2 _ _ hne).1
    ((h.2.1 p hp).1 s0p) ((h.2.1 p hp).1 vp) ((h.2.2 _ _ hne).2 p hp s0p vp)
  exact hpq ((unique p ⟨hp, s0p, vp⟩).trans (unique q ⟨hq, s0q, vq⟩).symm)

private def allMatches02 : Finset Block :=
  {{{5,13},{6,12},{7,15},{11,14}},
   {{5,13},{6,14},{7,12},{11,15}},
   {{5,13},{6,15},{7,12},{11,14}},
   {{5,14},{6,12},{7,13},{11,15}},
   {{5,14},{6,15},{7,11},{12,13}},
   {{5,15},{6,12},{7,11},{13,14}},
   {{5,15},{6,12},{7,13},{11,14}},
   {{5,15},{6,14},{7,11},{12,13}}}

private theorem all_matches02 :
    enumerate02 4 rem02 = allMatches02 := by
  decide

private def group1A : Finset Block :=
  {{{5,13},{6,12},{7,15},{11,14}},
   {{5,13},{6,14},{7,12},{11,15}},
   {{5,13},{6,15},{7,12},{11,14}},
   {{5,14},{6,12},{7,13},{11,15}}}

private def group1B : Finset Block :=
  {{{5,14},{6,15},{7,11},{12,13}},
   {{5,15},{6,12},{7,13},{11,14}},
   {{5,15},{6,14},{7,11},{12,13}}}

private def group2A : Finset Block :=
  {{{5,13},{6,14},{7,12},{11,15}},
   {{5,14},{6,12},{7,13},{11,15}},
   {{5,14},{6,15},{7,11},{12,13}}}

private def group2B : Finset Block :=
  {{{5,15},{6,12},{7,11},{13,14}},
   {{5,15},{6,14},{7,11},{12,13}}}

private theorem classify02_q1 :
    ∀ b ∈ allMatches02, Disjoint b qBlock1 → b ∈ group1A ∨ b ∈ group1B := by
  let : Decidable (∀ b ∈ allMatches02, Disjoint b qBlock1 → b ∈ group1A ∨ b ∈ group1B) :=
    Finset.decidableDforallFinset
  decide

private theorem classify02_q2 :
    ∀ b ∈ allMatches02, Disjoint b qBlock2 → b ∈ group2A ∨ b ∈ group2B := by
  let : Decidable (∀ b ∈ allMatches02, Disjoint b qBlock2 → b ∈ group2A ∨ b ∈ group2B) :=
    Finset.decidableDforallFinset
  decide

private def Child (Q : Block) (bs02 : Finset Block) : Prop :=
  ¬ ∃ (P : Finset Pt) (K : Pt → Block),
    Cover P K ∧ Has P K triple1 ∧ Has P K triple2 ∧
    Has P K Q ∧ Has P K ({star 4, star 5} ∪ b45Block) ∧
    ∃ b ∈ bs02, Has P K ({star 0, star 2} ∪ b)

def H1 : Prop := Child qBlock1 group1A
def H2 : Prop := Child qBlock1 group1B
def H3 : Prop := Child qBlock2 group2A
def H4 : Prop := Child qBlock2 group2B

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  dsimp only [OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1]
  rintro ⟨P, K, hC, ht1, ht2, ⟨Q, hQ, hq⟩, ⟨b45, hb45, h45⟩⟩
  change b45 ∈ ({b45Block} : Finset Block) at hb45
  have hb45eq : b45 = b45Block := by simpa using hb45
  subst hb45eq
  have hCover : Cover P K := hC
  have ht1' : Has P K triple1 := ht1
  have ht2' : Has P K triple2 := ht2
  have h45' : Has P K ({star 4, star 5} ∪ b45Block) := h45
  obtain ⟨b, hb, hm, hpin⟩ := matching02 hCover
  obtain ⟨hsub, hsize⟩ := mem_powersetCard.mp hb
  have hb' : b ∈ allMatches02 := by
    rw [← all_matches02]
    exact enumerate02_complete 4 rem02 b hsub hsize hm.1 hm.2
  change Q ∈ ({qBlock1, qBlock2} : Finset Block) at hQ
  have hQ' : Q = qBlock1 ∨ Q = qBlock2 := by simpa using hQ
  rcases hQ' with rfl | rfl
  · have hq' : Has P K qBlock1 := hq
    have hdis : Disjoint b qBlock1 :=
      disjoint_from_q hCover hpin hq' (by decide) (by decide) hsub
    rcases classify02_q1 b hb' hdis with hA | hB
    · exact h1 ⟨P, K, hCover, ht1', ht2', hq', h45', b, hA, hpin⟩
    · exact h2 ⟨P, K, hCover, ht1', ht2', hq', h45', b, hB, hpin⟩
  · have hq' : Has P K qBlock2 := hq
    have hdis : Disjoint b qBlock2 :=
      disjoint_from_q hCover hpin hq' (by decide) (by decide) hsub
    rcases classify02_q2 b hb' hdis with hA | hB
    · exact h3 ⟨P, K, hCover, ht1', ht2', hq', h45', b, hA, hpin⟩
    · exact h4 ⟨P, K, hCover, ht1', ht2', hq', h45', b, hB, hpin⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
