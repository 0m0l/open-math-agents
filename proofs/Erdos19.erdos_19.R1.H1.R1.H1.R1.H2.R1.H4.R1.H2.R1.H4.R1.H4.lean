import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1

/-!
Analytic proof of `Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H2.R1.H4.R1.H4`:
every `12`-point linear space of pairs and triples with support `11` and `14 ≤ |Triples L| ≤ 15`
is `12`-colorable.

For `|Triples L| = 15`, `G₁₁` has `10` edges, forcing `d_T(v) ≥ 2` for all `v ≠ v₀` and at most one
vertex with `d_T = 2`; a paired `8`-coloring plus steered cone `8`-star (with either the Cone-Swap
Matching Lemma when `|R| = 0` or Defect-3 Hall when `|R| = 1`) yields a Fournier `Seed`.

For `|Triples L| = 14`, no subset of `12` triples can live on `9` points (leaving `≤ 1` extra triple),
so Tutte's theorem yields a paired `7`-coloring `c : T → Fin 7`. A steered cone `7`-star drops `v₀`
to residual degree `4 < 5`, and every `d_T ≥ 3` vertex has `d_P ≤ 5` with no hard edges between
`d_T ≥ 3` vertices. At most two vertices have `d_T ≤ 2`, closed directly by Defect-2 Hall (`d_T = 1`)
or `16 > 15` pair counting plus cone-star re-aiming (`d_T = 2`).
-/

open Finset
open scoped Classical

open private Triples Colorable Setup
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1

namespace E19H2H4H4

private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Space := Finset Block

private abbrev TSet (L : Space) : Space := L.filter fun b => 3 ≤ b.card
private abbrev PSet (L : Space) : Space := L.filter fun b => b.card = 2
private abbrev deg (S : Space) (v : Point) : ℕ := (S.filter fun a => v ∈ a).card
private abbrev Linear (K : Space) : Prop := ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1

/- ### Section 1: Basic linear space and cone identities -/

private lemma pair_eq_block {K : Space} (hlin : Linear K) {u v : Point} (huv : u ≠ v)
    {a b : Block} (ha : a ∈ K) (hb : b ∈ K) (hua : u ∈ a) (hva : v ∈ a)
    (hub : u ∈ b) (hvb : v ∈ b) : a = b := by
  by_contra hne
  have hsub : ({u, v} : Block) ⊆ a ∩ b := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_inter.mpr ⟨hua, hub⟩
    · exact mem_inter.mpr ⟨hva, hvb⟩
  have h2 := card_le_card hsub
  rw [card_pair huv] at h2
  have := hlin a ha b hb hne
  omega

private lemma block_inter_deg_eq {K : Space} (hlin : Linear K) {b : Block} (hb : b ∈ K) :
    ((K.erase b).filter fun a => (b ∩ a).Nonempty).card =
      ∑ v ∈ b, ((K.filter fun a => v ∈ a).card - 1) := by
  let S (v : Point) : Space := (K.erase b).filter fun a => v ∈ a
  have hpw : (b : Set Point).PairwiseDisjoint S := by
    intro u hu v hv huv
    change Disjoint (S u) (S v)
    rw [disjoint_left]
    intro a hau hav
    obtain ⟨haE, hua⟩ := mem_filter.mp hau
    obtain ⟨_, hva⟩ := mem_filter.mp hav
    obtain ⟨hne, haK⟩ := mem_erase.mp haE
    exact hne (pair_eq_block hlin huv haK hb hua hva hu hv)
  have hunion : b.biUnion S = (K.erase b).filter fun a => (b ∩ a).Nonempty := by
    ext a
    simp only [S, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨v, hvb, haE, hva⟩
      exact ⟨haE, v, mem_inter.mpr ⟨hvb, hva⟩⟩
    · rintro ⟨haE, v, hv⟩
      obtain ⟨hvb, hva⟩ := mem_inter.mp hv
      exact ⟨v, hvb, haE, hva⟩
  rw [← hunion, card_biUnion hpw]
  refine sum_congr rfl fun v hv => ?_
  have heq : S v = (K.filter fun a => v ∈ a).erase b := by
    ext a; simp only [S, mem_filter, mem_erase]; tauto
  rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hb, hv⟩)]

private lemma triple_card_eq3 {L : Space} (hmax : ∀ b ∈ L, b.card ≤ 3)
    {a : Block} (ha : a ∈ TSet L) : a.card = 3 := by
  obtain ⟨haL, ha3⟩ := mem_filter.mp ha
  have := hmax a haL
  omega

private lemma deg_pair_add_two_triple {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (v : Point) :
    deg (PSet L) v + 2 * deg (TSet L) v = 11 := by
  have h := E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov v
  have hp : (L.filter fun e => e.card = 2 ∧ v ∈ e) = (PSet L).filter fun e => v ∈ e := by
    ext e; simp [PSet, and_assoc]
  have ht : ∑ a ∈ L.filter (fun b => 3 ≤ b.card ∧ v ∈ b), (a.card - 1) = 2 * deg (TSet L) v := by
    have hf : L.filter (fun b => 3 ≤ b.card ∧ v ∈ b) = (TSet L).filter fun b => v ∈ b := by
      ext b; simp [TSet, and_assoc]
    rw [hf]
    calc ∑ a ∈ (TSet L).filter (fun b => v ∈ b), (a.card - 1)
        = ∑ _a ∈ (TSet L).filter (fun b => v ∈ b), 2 :=
          sum_congr rfl fun a ha => by rw [triple_card_eq3 hmax (mem_filter.mp ha).1]
      _ = 2 * deg (TSet L) v := by simp [deg, mul_comm]
  rw [hp, ht] at h
  exact h

private lemma exists_cone {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3)
    (hsupp : ((TSet L).biUnion id).card = 11) :
    ∃ v₀ : Point, deg (TSet L) v₀ = 0 ∧
      ∀ v : Point, v ≠ v₀ → 1 ≤ deg (TSet L) v ∧ deg (TSet L) v ≤ 5 := by
  let W := (TSet L).biUnion id
  have hW : W.card = 11 := hsupp
  have hcomp : ((univ : Block) \ W).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hW]
  obtain ⟨v₀, hv₀⟩ := card_eq_one.mp hcomp
  have hv₀_not : v₀ ∉ W := by
    have : v₀ ∈ (univ : Block) \ W := hv₀ ▸ mem_singleton_self v₀
    exact (mem_sdiff.mp this).2
  refine ⟨v₀, ?_, ?_⟩
  · apply card_eq_zero.mpr
    rw [eq_empty_iff_forall_notMem]
    intro a ha
    obtain ⟨haT, hv₀a⟩ := mem_filter.mp ha
    exact hv₀_not (mem_biUnion.mpr ⟨a, haT, hv₀a⟩)
  · intro v hne
    have hvW : v ∈ W := by
      by_contra hnot
      have hmem : v ∈ (univ : Block) \ W := mem_sdiff.mpr ⟨mem_univ _, hnot⟩
      rw [hv₀, mem_singleton] at hmem
      exact hne hmem
    obtain ⟨a, haT, hva⟩ := mem_biUnion.mp hvW
    have hpos : 1 ≤ deg (TSet L) v := card_pos.mpr ⟨a, mem_filter.mpr ⟨haT, hva⟩⟩
    have hdeg := deg_pair_add_two_triple hsize hlin hcov hmax v
    omega

private lemma pair_mem_of_not_in_triple {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (_hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u v : Point} (huv : u ≠ v) (hno : ∀ a ∈ TSet L, ¬ ({u, v} : Block) ⊆ a) :
    ({u, v} : Block) ∈ PSet L := by
  obtain ⟨e, heL, hue, hve⟩ := hcov u v huv
  have hsub : ({u, v} : Block) ⊆ e := insert_subset_iff.mpr ⟨hue, singleton_subset_iff.mpr hve⟩
  have he2 : e.card = 2 := by
    by_contra hne2
    have h3 : 3 ≤ e.card := by have := hsize e heL; omega
    exact hno e (mem_filter.mpr ⟨heL, h3⟩) hsub
  have heq : ({u, v} : Block) = e := eq_of_subset_of_card_le hsub (by rw [he2, card_pair huv])
  exact mem_filter.mpr ⟨heq ▸ heL, card_pair huv⟩

private lemma cone_pair_mem {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v₀ : Point} (hv₀ : deg (TSet L) v₀ = 0) {v : Point} (hv : v ≠ v₀) :
    ({v₀, v} : Block) ∈ PSet L := by
  apply pair_mem_of_not_in_triple hsize hlin hcov hv.symm
  intro a haT hsub
  have hv₀a : v₀ ∈ a := hsub (by simp)
  have : 0 < deg (TSet L) v₀ := card_pos.mpr ⟨a, mem_filter.mpr ⟨haT, hv₀a⟩⟩
  omega

private lemma pair_comm' (u v : Point) : ({u, v} : Block) = {v, u} := by
  ext w; simp [or_comm]

private lemma ends_of_pair {e : Block} (he : e.card = 2) {x : Point} (hx : x ∈ e) :
    ∃ y ≠ x, e = {x, y} := by
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he
  rcases (show x = u ∨ x = v by simpa using hx) with rfl | rfl
  · exact ⟨v, huv.symm, rfl⟩
  · exact ⟨u, huv, pair_comm' u x⟩

private lemma insert_inj' {x y z : Point} (hy : y ≠ x)
    (h : ({x, y} : Block) = {x, z}) : y = z := by
  have hm : y ∈ ({x, z} : Block) := h ▸ (by simp : y ∈ ({x, y} : Block))
  simpa [hy] using hm

private lemma sum_deg_triples {L : Space} (hmax : ∀ b ∈ L, b.card ≤ 3) :
    ∑ v : Point, deg (TSet L) v = 3 * (TSet L).card := by
  have h1 : ∑ v : Point, deg (TSet L) v = ∑ a ∈ TSet L, a.card := by
    simp only [deg, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← card_filter]
    congr 1; ext v; simp
  rw [h1]
  calc ∑ a ∈ TSet L, a.card = ∑ _a ∈ TSet L, 3 :=
        sum_congr rfl fun a ha => triple_card_eq3 hmax ha
    _ = 3 * (TSet L).card := by simp [mul_comm]

private lemma sum_deg_pairs {E : Space} (h2 : ∀ e ∈ E, e.card = 2) :
    ∑ v : Point, deg E v = 2 * E.card := by
  have h1 : ∑ v : Point, deg E v = ∑ e ∈ E, e.card := by
    simp only [deg, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← card_filter]
    congr 1; ext v; simp
  rw [h1]
  calc ∑ e ∈ E, e.card = ∑ _e ∈ E, 2 := sum_congr rfl fun e he => h2 e he
    _ = 2 * E.card := by simp [mul_comm]

private lemma sum_choose_two_triples_le {K : Space} (hlin : Linear K) (U : Block) :
    ∑ a ∈ K, (a ∩ U).card.choose 2 ≤ U.card.choose 2 := by
  let KU := K.filter fun a => 2 ≤ (a ∩ U).card
  have hpw : (KU : Set Block).PairwiseDisjoint (fun a => (a ∩ U).powersetCard 2) := by
    intro a ha b hb hab
    change Disjoint ((a ∩ U).powersetCard 2) ((b ∩ U).powersetCard 2)
    rw [disjoint_left]; intro p hp1 hp2
    obtain ⟨hpa, hp2c⟩ := mem_powersetCard.mp hp1
    obtain ⟨hpb, _⟩ := mem_powersetCard.mp hp2
    have h2 : 2 ≤ (a ∩ b).card := hp2c ▸ card_le_card
      (subset_inter (hpa.trans inter_subset_left) (hpb.trans inter_subset_left))
    have := hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
    omega
  have hsub : KU.biUnion (fun a => (a ∩ U).powersetCard 2) ⊆ U.powersetCard 2 := by
    intro p hp
    obtain ⟨a, _, hpa⟩ := mem_biUnion.mp hp
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hpa
    exact mem_powersetCard.mpr ⟨h1.trans inter_subset_right, h2⟩
  have hcard := card_le_card hsub
  rw [card_biUnion hpw, card_powersetCard] at hcard
  have hsum : ∑ a ∈ K, (a ∩ U).card.choose 2 = ∑ a ∈ KU, ((a ∩ U).powersetCard 2).card := by
    calc ∑ a ∈ K, (a ∩ U).card.choose 2
        = ∑ a ∈ K, if 2 ≤ (a ∩ U).card then (a ∩ U).card.choose 2 else 0 := by
          refine sum_congr rfl fun a _ => ?_
          split_ifs with h
          · rfl
          · have : (a ∩ U).card < 2 := by omega
            interval_cases (a ∩ U).card <;> decide
      _ = ∑ a ∈ KU, (a ∩ U).card.choose 2 := (sum_filter _ _).symm
      _ = ∑ a ∈ KU, ((a ∩ U).powersetCard 2).card :=
          sum_congr rfl fun a _ => (card_powersetCard 2 _).symm
  rw [hsum]; exact hcard

/- ### Section 2: Non-cone pair graph `G11` and degree structure for `14 ≤ |T| ≤ 15` -/

private def G11 (L : Space) (v₀ : Point) : Space := (PSet L).filter fun e => v₀ ∉ e
private def V11 (v₀ : Point) : Block := (univ : Block).erase v₀
private def nb (E : Space) (x : Point) : Block := univ.filter fun y => ({x, y} : Block) ∈ E

private lemma mem_nb {E : Space} {x y : Point} : y ∈ nb E x ↔ ({x, y} : Block) ∈ E := by
  simp [nb]

private lemma nb_card {E : Space} (h2 : ∀ e ∈ E, e.card = 2) (x : Point) :
    (nb E x).card = deg E x := by
  refine card_bij (fun y _ => ({x, y} : Block)) ?_ ?_ ?_
  · intro y hy; exact mem_filter.mpr ⟨mem_nb.mp hy, by simp⟩
  · intro y hy z _ heq
    have hyn : y ≠ x := by
      intro h; subst y; have := h2 _ (mem_nb.mp hy); simp at this
    exact insert_inj' hyn heq
  · intro e he
    obtain ⟨y, _, hy⟩ := ends_of_pair (h2 e (mem_filter.mp he).1) (mem_filter.mp he).2
    exact ⟨y, mem_nb.mpr (hy ▸ (mem_filter.mp he).1), hy.symm⟩

private lemma deg_G11_eq {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3)
    {v₀ : Point} (hv₀ : deg (TSet L) v₀ = 0) {v : Point} (hv : v ≠ v₀) :
    deg (G11 L v₀) v + 2 * deg (TSet L) v = 10 := by
  have htot := deg_pair_add_two_triple hsize hlin hcov hmax v
  have hcone : ({v₀, v} : Block) ∈ (PSet L).filter (fun e => v ∈ e) :=
    mem_filter.mpr ⟨cone_pair_mem hsize hlin hcov hv₀ hv, by simp⟩
  have heq : (G11 L v₀).filter (fun e => v ∈ e) =
      ((PSet L).filter fun e => v ∈ e).erase {v₀, v} := by
    ext e
    simp only [G11, mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨heP, hv₀e⟩, hve⟩
      exact ⟨fun h => hv₀e (h ▸ by simp), heP, hve⟩
    · rintro ⟨hne, heP, hve⟩
      refine ⟨⟨heP, fun hv₀e => hne ?_⟩, hve⟩
      have hsub : ({v₀, v} : Block) ⊆ e := insert_subset_iff.mpr ⟨hv₀e, singleton_subset_iff.mpr hve⟩
      have he2 : e.card = 2 := heP.2
      exact (eq_of_subset_of_card_le hsub (by rw [he2, card_pair hv.symm])).symm
  have hc : deg (G11 L v₀) v + 1 = deg (PSet L) v := by
    change ((G11 L v₀).filter fun e => v ∈ e).card + 1 = _
    rw [heq, card_erase_add_one hcone]
  omega

private lemma G11_card_eq {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3)
    {v₀ : Point} (hv₀ : deg (TSet L) v₀ = 0) :
    (G11 L v₀).card + 3 * (TSet L).card = 55 := by
  have h2 : ∀ e ∈ G11 L v₀, e.card = 2 := fun e he => (mem_filter.mp (mem_filter.mp he).1).2
  have hsum := sum_deg_pairs h2
  have h0 : deg (G11 L v₀) v₀ = 0 := by
    apply card_eq_zero.mpr
    rw [eq_empty_iff_forall_notMem]
    intro e he
    exact (mem_filter.mp (mem_filter.mp he).1).2 (mem_filter.mp he).2
  have hsum11 : ∑ v ∈ V11 v₀, deg (G11 L v₀) v = 2 * (G11 L v₀).card := by
    dsimp only [V11]; rw [← hsum, ← sum_erase_add _ _ (mem_univ v₀), h0, add_zero]
  have htd11 : ∑ v ∈ V11 v₀, deg (TSet L) v = 3 * (TSet L).card := by
    dsimp only [V11]; rw [← sum_deg_triples hmax, ← sum_erase_add _ _ (mem_univ v₀), hv₀, add_zero]
  have hcomb : ∑ v ∈ V11 v₀, (deg (G11 L v₀) v + 2 * deg (TSet L) v) = 110 := by
    calc ∑ v ∈ V11 v₀, (deg (G11 L v₀) v + 2 * deg (TSet L) v)
        = ∑ _v ∈ V11 v₀, 10 := sum_congr rfl fun v hv =>
          deg_G11_eq hsize hlin hcov hmax hv₀ (mem_erase.mp hv).1
      _ = 110 := by simp [V11]
  rw [sum_add_distrib, ← mul_sum, hsum11, htd11] at hcomb
  omega

private lemma sum_deficit_eq {L : Space}
    (_hsize : ∀ a ∈ L, 2 ≤ a.card) (_hlin : Linear L)
    (_hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3)
    {v₀ : Point} (hv₀ : deg (TSet L) v₀ = 0)
    (h5 : ∀ v ∈ V11 v₀, deg (TSet L) v ≤ 5) :
    ∑ v ∈ V11 v₀, (5 - deg (TSet L) v) + 3 * (TSet L).card = 55 := by
  have htd11 : ∑ v ∈ V11 v₀, deg (TSet L) v = 3 * (TSet L).card := by
    dsimp only [V11]; rw [← sum_deg_triples hmax, ← sum_erase_add _ _ (mem_univ v₀), hv₀, add_zero]
  have hadd : ∑ v ∈ V11 v₀, ((5 - deg (TSet L) v) + deg (TSet L) v) = 55 := by
    calc ∑ v ∈ V11 v₀, ((5 - deg (TSet L) v) + deg (TSet L) v)
        = ∑ _v ∈ V11 v₀, 5 := sum_congr rfl fun v hv => Nat.sub_add_cancel (h5 v hv)
      _ = 55 := by simp [V11]
  rw [sum_add_distrib, htd11] at hadd
  exact hadd

private lemma pair_union_edges_ge {E : Space} (h2 : ∀ e ∈ E, e.card = 2)
    {u v : Point} (huv : u ≠ v) :
    deg E u + deg E v - 1 ≤ (E.filter fun e => u ∈ e ∨ v ∈ e).card := by
  let Eu := E.filter fun e => u ∈ e
  let Ev := E.filter fun e => v ∈ e
  have hunion : Eu ∪ Ev = E.filter fun e => u ∈ e ∨ v ∈ e := by
    ext e; simp [Eu, Ev, and_or_left]
  have hinter : (Eu ∩ Ev).card ≤ 1 := by
    refine (card_le_card (t := {({u, v} : Block)}) ?_).trans (by simp)
    intro e he
    obtain ⟨hu, hv⟩ := mem_inter.mp he
    have he2 := h2 e (mem_filter.mp hu).1
    have hsub : ({u, v} : Block) ⊆ e :=
      insert_subset_iff.mpr ⟨(mem_filter.mp hu).2, singleton_subset_iff.mpr (mem_filter.mp hv).2⟩
    exact mem_singleton.mpr (eq_of_subset_of_card_le hsub (by rw [he2, card_pair huv])).symm
  have h := card_union_add_card_inter Eu Ev
  rw [hunion] at h
  change _ + _ = deg E u + deg E v at h
  omega

private lemma triple_union_edges_ge {E : Space} (h2 : ∀ e ∈ E, e.card = 2)
    {u v w : Point} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    deg E u + deg E v + deg E w - 3 ≤ E.card := by
  let Eu := E.filter fun e => u ∈ e
  let Ev := E.filter fun e => v ∈ e
  let Ew := E.filter fun e => w ∈ e
  have hsub : Eu ∪ Ev ∪ Ew ⊆ E := union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have h12 := pair_union_edges_ge h2 huv
  have hu12 : Eu ∪ Ev = E.filter fun e => u ∈ e ∨ v ∈ e := by ext e; simp [Eu, Ev, and_or_left]
  have hi3 : ((Eu ∪ Ev) ∩ Ew).card ≤ 2 := by
    refine (card_le_card (t := {({u, w} : Block), ({v, w} : Block)}) ?_).trans card_le_two
    intro e he
    obtain ⟨h12e, hwe⟩ := mem_inter.mp he
    have he2 := h2 e (mem_filter.mp hwe).1
    have hwin : w ∈ e := (mem_filter.mp hwe).2
    rcases mem_union.mp h12e with hue | hve
    · have hsub' : ({u, w} : Block) ⊆ e :=
        insert_subset_iff.mpr ⟨(mem_filter.mp hue).2, singleton_subset_iff.mpr hwin⟩
      exact mem_insert.mpr (Or.inl (eq_of_subset_of_card_le hsub' (by rw [he2, card_pair huw])).symm)
    · have hsub' : ({v, w} : Block) ⊆ e :=
        insert_subset_iff.mpr ⟨(mem_filter.mp hve).2, singleton_subset_iff.mpr hwin⟩
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr
        (eq_of_subset_of_card_le hsub' (by rw [he2, card_pair hvw])).symm))
  have h := card_union_add_card_inter (Eu ∪ Ev) Ew
  have hc := card_le_card hsub
  rw [hu12] at h hi3 hc
  change _ + _ = _ + deg E w at h
  omega

private lemma nb_G11_sub_V11 {L : Space} {v₀ v : Point} :
    nb (G11 L v₀) v ⊆ V11 v₀ := by
  intro w hw
  have hm := mem_nb.mp hw
  have hv₀ := (mem_filter.mp hm).2
  exact mem_erase.mpr ⟨fun h => hv₀ (h ▸ by simp), mem_univ _⟩

private lemma nb_G11_not_self {L : Space} {v₀ v : Point} : v ∉ nb (G11 L v₀) v := by
  intro h
  have h2 := (mem_filter.mp (mem_filter.mp (mem_nb.mp h)).1).2
  simp at h2

private lemma nb_G11_deg_le4 {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3)
    {v₀ : Point} (hv₀ : deg (TSet L) v₀ = 0) {u w : Point} (hw : w ∈ nb (G11 L v₀) u) :
    deg (TSet L) w ≤ 4 := by
  have hwv₀ : w ≠ v₀ := (mem_erase.mp (nb_G11_sub_V11 hw)).1
  have hpos : 1 ≤ deg (G11 L v₀) w :=
    card_pos.mpr ⟨{u, w}, mem_filter.mpr ⟨mem_nb.mp hw, by simp⟩⟩
  have heq := deg_G11_eq hsize hlin hcov hmax hv₀ hwv₀
  omega

/- ### Section 3: Parameterized Tutte paired coloring (`k = 8` for `m ≤ 15`, `k = 7` for `m = 14` on `11` pts) -/

private def disjGraph (H : Space) : SimpleGraph ↑H where
  Adj A B := A ≠ B ∧ Disjoint A.1 B.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma disjGraph_adj {H : Space} (A B : ↑H) :
    (disjGraph H).Adj A B ↔ A ≠ B ∧ Disjoint A.1 B.1 := Iff.rfl

private def gauxAdj (K : Space) (d : ℕ) : ↑K ⊕ Fin d → ↑K ⊕ Fin d → Prop
  | Sum.inl A, Sum.inl B => (disjGraph K).Adj A B
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => True
  | Sum.inr i, Sum.inr j => i ≠ j

set_option maxHeartbeats 1200000 in
private lemma paired_coloring_of_no_violator (K : Space) (k : ℕ) (hK : K.card ≤ 2 * k)
    (hntv : ∀ H : Space, H ⊆ K → H.card + (disjGraph H).oddComponents.ncard ≤ 2 * k) :
    ∃ c3 : ↑K → Fin k,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ γ : Fin k, (K.attach.filter fun A => c3 A = γ).card ≤ 2) := by
  let d := 2 * k - K.card
  let W := ↑K ⊕ Fin d
  let Gaux : SimpleGraph W :=
    { Adj := gauxAdj K d
      symm := ⟨fun u v h => by
        rcases u with A | i <;> rcases v with B | j <;> dsimp only [gauxAdj] at h ⊢
        all_goals first
          | (rw [disjGraph_adj] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩)
          | exact h.symm⟩
      loopless := ⟨fun u h => by
        rcases u with A | i <;> dsimp only [gauxAdj] at h
        · exact (disjGraph K).loopless.irrefl A h
        · exact h rfl⟩ }
  have hno_tutte : ∀ U : Set W, ¬ Gaux.IsTutteViolator U := by
    intro U
    rw [SimpleGraph.IsTutteViolator, not_lt]
    set GU := ((⊤ : Gaux.Subgraph).deleteVerts U).coe
    by_cases hex_apex : ∃ j : Fin d, Sum.inr j ∉ U
    · obtain ⟨j0, hj0⟩ := hex_apex
      let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
        ⟨Sum.inr j0, by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
          exact ⟨trivial, hj0⟩⟩
      have hadj_all : ∀ w : ((⊤ : Gaux.Subgraph).deleteVerts U).verts, w ≠ w0 → GU.Adj w w0 := by
        intro w hne
        refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
          ⟨by simp, w.2.2, by simp, w0.2.2, ?_⟩)
        change gauxAdj K d w.1 (Sum.inr j0)
        cases hw : w.1 with
        | inl A => simp only [gauxAdj]
        | inr i =>
          simp only [gauxAdj]
          intro heq; apply hne; apply Subtype.ext; rw [hw, heq]
      have hsub_comp : GU.oddComponents ⊆ {GU.connectedComponentMk w0} := by
        intro C _
        rw [Set.mem_singleton_iff]
        obtain ⟨w, hwC⟩ := C.nonempty_supp
        have hC_eq : C = GU.connectedComponentMk w :=
          ((SimpleGraph.ConnectedComponent.mem_supp_iff C w).mp hwC).symm
        rw [hC_eq]
        by_cases hww0 : w = w0
        · rw [hww0]
        · exact SimpleGraph.ConnectedComponent.sound
            ⟨SimpleGraph.Walk.cons (hadj_all w hww0) SimpleGraph.Walk.nil⟩
      have hle1 : GU.oddComponents.ncard ≤ 1 :=
        (Set.ncard_le_ncard hsub_comp (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
      by_cases hU0 : U.ncard = 0
      · have hUempty : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp hU0
        have heven_verts : Even (Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts) := by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, hUempty,
            Set.sdiff_empty, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
            Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
          refine ⟨k, by omega⟩
        have hnot_odd : ¬ Odd GU.oddComponents.ncard := fun ho =>
          Nat.not_odd_iff_even.mpr heven_verts ((SimpleGraph.odd_ncard_oddComponents (G := GU)).mp ho)
        rcases Nat.not_odd_iff_even.mp hnot_odd with ⟨m, hm⟩
        omega
      · exact hle1.trans (Nat.pos_of_ne_zero hU0)
    · push Not at hex_apex
      let S : Finset ↑K := Finset.univ.filter fun x => Sum.inl x ∈ U
      let H : Space := K \ S.image Subtype.val
      have hH_sub : H ⊆ K := Finset.sdiff_subset
      have hU_card : U.ncard = S.card + d := by
        have hU_eq : U = ((S.image Sum.inl ∪ Finset.univ.image Sum.inr : Finset W) : Set W) := by
          ext w
          simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          rcases w with x | j
          · constructor
            · intro hx; exact Or.inl ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
            · rintro (⟨y, hy, heq⟩ | ⟨j, heq⟩)
              · cases heq; exact (Finset.mem_filter.mp hy).2
              · cases heq
          · constructor
            · intro _; exact Or.inr ⟨j, rfl⟩
            · rintro (⟨y, _, heq⟩ | ⟨j', _⟩)
              · cases heq
              · exact hex_apex j
        have hdisj : Disjoint (S.image Sum.inl : Finset W) (Finset.univ.image Sum.inr : Finset W) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
          cases heq
        rw [hU_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
      have hH_card : H.card + S.card = K.card := by
        have hsub : S.image Subtype.val ⊆ K := fun b hb => by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb; exact x.2
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ Subtype.val_injective]
        have : S.card ≤ K.card := by
          have := Finset.card_le_univ S; rwa [Fintype.card_coe] at this
        omega
      have hV_notU : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts, x.1 ∉ U := fun x => x.2.2
      let eFun : ((⊤ : Gaux.Subgraph).deleteVerts U).verts → ↑H := fun x =>
        match hw : x.1 with
        | Sum.inl A => ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, fun himg => by
            obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp himg
            have hy' : y = A := Subtype.ext hyx
            exact hV_notU x (hw ▸ hy' ▸ (Finset.mem_filter.mp hy).2)⟩⟩
        | Sum.inr j => False.elim (hV_notU x (hw ▸ hex_apex j))
      let eInv : ↑H → ((⊤ : Gaux.Subgraph).deleteVerts U).verts := fun ⟨b, hb⟩ =>
        ⟨Sum.inl ⟨b, (Finset.mem_sdiff.mp hb).1⟩, by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
          refine ⟨trivial, fun hU => (Finset.mem_sdiff.mp hb).2 ?_⟩
          exact Finset.mem_image.mpr ⟨⟨b, (Finset.mem_sdiff.mp hb).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩, rfl⟩⟩
      have heFun_inl : ∀ (A : ↑K) (hx : Sum.inl A ∈ ((⊤ : Gaux.Subgraph).deleteVerts U).verts),
          (eFun ⟨Sum.inl A, hx⟩).1 = A.1 := fun _ _ => rfl
      let iso : GU ≃g disjGraph H :=
        { toFun := eFun
          invFun := eInv
          left_inv := fun x => by
            rcases x with ⟨w, hw⟩; rcases w with A | j
            · rfl
            · exact False.elim (hV_notU ⟨Sum.inr j, hw⟩ (hex_apex j))
          right_inv := fun ⟨b, hb⟩ => rfl
          map_rel_iff' := by
            intro x y
            rcases x with ⟨A1 | j1, hx⟩
            · rcases y with ⟨A2 | j2, hy⟩
              · change (disjGraph H).Adj (eFun ⟨Sum.inl A1, hx⟩) (eFun ⟨Sum.inl A2, hy⟩) ↔
                    GU.Adj ⟨Sum.inl A1, hx⟩ ⟨Sum.inl A2, hy⟩
                rw [disjGraph_adj]
                constructor
                · rintro ⟨hne, hdisj⟩
                  refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                    ⟨by simp, hV_notU ⟨Sum.inl A1, hx⟩, by simp, hV_notU ⟨Sum.inl A2, hy⟩, ?_⟩)
                  change Gaux.Adj (Sum.inl A1) (Sum.inl A2)
                  dsimp only [Gaux, gauxAdj]; rw [disjGraph_adj]
                  refine ⟨fun h => hne (Subtype.ext ?_), ?_⟩
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy]; exact congrArg Subtype.val h
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy] at hdisj; exact hdisj
                · intro hadj
                  have hsub_adj : ((⊤ : Gaux.Subgraph).deleteVerts U).Adj (Sum.inl A1) (Sum.inl A2) := hadj
                  have hgadj : Gaux.Adj (Sum.inl A1) (Sum.inl A2) :=
                    (SimpleGraph.Subgraph.deleteVerts_adj.mp hsub_adj).2.2.2.2
                  dsimp only [Gaux, gauxAdj] at hgadj; rw [disjGraph_adj] at hgadj
                  refine ⟨fun h => hgadj.1 (Subtype.ext ?_), ?_⟩
                  · have hval := congrArg Subtype.val h
                    rwa [heFun_inl A1 hx, heFun_inl A2 hy] at hval
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy]; exact hgadj.2
              · exact False.elim (hV_notU ⟨Sum.inr j2, hy⟩ (hex_apex j2))
            · exact False.elim (hV_notU ⟨Sum.inr j1, hx⟩ (hex_apex j1)) }
      have hodd_eq : GU.oddComponents.ncard = (disjGraph H).oddComponents.ncard := by
        let f : GU.ConnectedComponent ≃ (disjGraph H).ConnectedComponent := iso.connectedComponentEquiv
        have hf_card : ∀ C : GU.ConnectedComponent, Fintype.card C.supp = Fintype.card (f C).supp := by
          intro C
          refine Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ => ⟨iso x, by
                change (disjGraph H).connectedComponentMk (iso x) = f C
                have hx' : GU.connectedComponentMk x = C :=
                  (SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp hx
                rw [← hx']; rfl⟩
              invFun := fun ⟨y, hy⟩ => ⟨iso.symm y, by
                have hy' : (disjGraph H).connectedComponentMk y = f C :=
                  (SimpleGraph.ConnectedComponent.mem_supp_iff (f C) y).mp hy
                change GU.connectedComponentMk (iso.symm y) = C
                apply f.injective
                have : f (GU.connectedComponentMk (iso.symm y)) =
                    (disjGraph H).connectedComponentMk (iso (iso.symm y)) := rfl
                rw [this, iso.apply_symm_apply, hy']⟩
              left_inv := fun ⟨x, _⟩ => Subtype.ext (iso.symm_apply_apply x)
              right_inv := fun ⟨y, _⟩ => Subtype.ext (iso.apply_symm_apply y) }
        have h1 : GU.oddComponents.ncard = ∑ C : GU.ConnectedComponent, if Odd (Fintype.card C.supp) then 1 else 0 := by
          have hset : GU.oddComponents =
              ((Finset.univ.filter (fun C : GU.ConnectedComponent => Odd (Fintype.card C.supp)) :
                Finset GU.ConnectedComponent) : Set GU.ConnectedComponent) := by
            ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe,
              Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
          rw [hset, Set.ncard_coe_finset, Finset.card_filter]
        have h2 : (disjGraph H).oddComponents.ncard =
            ∑ C : (disjGraph H).ConnectedComponent, if Odd (Fintype.card C.supp) then 1 else 0 := by
          have hset : (disjGraph H).oddComponents =
              ((Finset.univ.filter (fun C : (disjGraph H).ConnectedComponent => Odd (Fintype.card C.supp)) :
                Finset (disjGraph H).ConnectedComponent) : Set (disjGraph H).ConnectedComponent) := by
            ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe,
              Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
          rw [hset, Set.ncard_coe_finset, Finset.card_filter]
        rw [h1, h2]
        exact Fintype.sum_equiv f _ _ fun C => by rw [hf_card C]
      have hntvH := hntv H hH_sub
      rw [hodd_eq, hU_card]
      omega
  obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr hno_tutte
  have hM_ex : ∀ v : W, ∃! w : W, M.Adj v w := fun v => hM.1 (hM.2 v)
  let partner (v : W) : W := Classical.choose (hM_ex v).exists
  have hpart_adj : ∀ v : W, M.Adj v (partner v) := fun v => Classical.choose_spec (hM_ex v).exists
  have hpart_inv : ∀ v : W, partner (partner v) = v := fun v =>
    (hM_ex (partner v)).unique (hpart_adj (partner v)) (hpart_adj v).symm
  have hpart_ne : ∀ v : W, partner v ≠ v := fun v h => by
    have h' := hpart_adj v; rw [h] at h'; exact Gaux.loopless.irrefl v (M.adj_sub h')
  let eq2k : W ≃ Fin (2 * k) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega)
  let reps : Finset W := Finset.univ.filter fun v => eq2k v < eq2k (partner v)
  let nonreps : Finset W := Finset.univ.filter fun v => eq2k (partner v) < eq2k v
  have hreps_disj : Disjoint reps nonreps := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hreps_union : reps ∪ nonreps = Finset.univ := by
    ext v; simp only [reps, nonreps, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro _; trivial
    · intro _
      have hne : eq2k v ≠ eq2k (partner v) := fun h => hpart_ne v (eq2k.injective h).symm
      omega
  have hbij : reps.card = nonreps.card := by
    refine Finset.card_bij (fun v _ => partner v) ?_ ?_ ?_
    · intro v hv
      have hlt := (Finset.mem_filter.mp hv).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; rw [hpart_inv]; exact hlt
    · intro v1 _ v2 _ h; have := congrArg partner h; rwa [hpart_inv, hpart_inv] at this
    · intro w hw
      have hlt := (Finset.mem_filter.mp hw).2
      refine ⟨partner w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hpart_inv]⟩, hpart_inv w⟩
  have hreps_k : reps.card = k := by
    have hsum := Finset.card_union_of_disjoint hreps_disj
    rw [hreps_union, Finset.card_univ, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hsum
    omega
  let eReps : reps ≃ Fin k := Finset.equivFinOfCardEq hreps_k
  let rep (v : W) : W := if eq2k v < eq2k (partner v) then v else partner v
  have hrep_mem : ∀ v : W, rep v ∈ reps := fun v => by
    dsimp [rep]; split_ifs with h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hpart_inv]
      have hne : eq2k v ≠ eq2k (partner v) := fun h => hpart_ne v (eq2k.injective h).symm
      omega
  have hrep_eq : ∀ u v : W, rep u = rep v → u = v ∨ partner u = v := fun u v heq => by
    dsimp [rep] at heq
    split_ifs at heq with hu hv
    · exact Or.inl heq
    · right; rw [heq, hpart_inv v]
    · right; exact heq
    · left; have := congrArg partner heq; rwa [hpart_inv, hpart_inv] at this
  let c3 : ↑K → Fin k := fun A => eReps ⟨rep (Sum.inl A), hrep_mem (Sum.inl A)⟩
  refine ⟨c3, ?_, ?_⟩
  · intro A B hAB hinter heq
    have hrep : rep (Sum.inl A) = rep (Sum.inl B) := by
      have := congrArg eReps.symm heq
      simp only [c3, Equiv.symm_apply_apply, Subtype.mk.injEq] at this
      exact this
    rcases hrep_eq _ _ hrep with h | h
    · exact hAB (Sum.inl.inj h)
    · have hadj : Gaux.Adj (Sum.inl A) (Sum.inl B) := M.adj_sub (h ▸ hpart_adj (Sum.inl A))
      dsimp only [Gaux, gauxAdj] at hadj
      have hdisj : Disjoint A.1 B.1 := ((disjGraph_adj A B).mp hadj).2
      exact Finset.not_nonempty_iff_eq_empty.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj) hinter
  · intro γ
    let r : W := (eReps.symm γ).1
    have hsub : (K.attach.filter fun A => c3 A = γ).image (fun A : ↑K => (Sum.inl A : W)) ⊆ {r, partner r} := by
      intro w hw
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hw
      have hc : c3 A = γ := (Finset.mem_filter.mp hA).2
      have hrep_r : rep (Sum.inl A) = r := by
        have := congrArg (fun x => x.1) (congrArg eReps.symm hc)
        simpa [c3, r] using this
      have hrep_rr : rep r = r := by
        dsimp [rep]
        have hr_mem : r ∈ reps := (eReps.symm γ).2
        rw [if_pos (Finset.mem_filter.mp hr_mem).2]
      rcases hrep_eq r (Sum.inl A) (hrep_rr.trans hrep_r.symm) with h | h
      · rw [← h]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h.symm)
    rw [← Finset.card_image_of_injective (K.attach.filter fun A => c3 A = γ)
      (Sum.inl_injective : Function.Injective (Sum.inl : ↑K → W))]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma no_12_on_9_inside_14 {T H : Space} {v₀ : Point}
    (hT14 : 14 ≤ T.card) (hHsub : H ⊆ T) (hH12 : H.card = 12)
    (h3 : ∀ a ∈ T, a.card = 3) (hlin : Linear T)
    (hv₀ : ∀ a ∈ T, v₀ ∉ a) {W : Block} (hWsub : H.biUnion id ⊆ W) (hW9 : W.card ≤ 9) :
    False := by
  have hlinH : Linear H := fun a ha b hb => hlin a (hHsub ha) b (hHsub hb)
  have hpairs : ∑ a ∈ H, (a ∩ W).card.choose 2 ≤ W.card.choose 2 :=
    sum_choose_two_triples_le hlinH W
  have hsum36 : ∑ a ∈ H, (a ∩ W).card.choose 2 = 36 := by
    calc ∑ a ∈ H, (a ∩ W).card.choose 2
        = ∑ _a ∈ H, 3 := sum_congr rfl fun a ha => by
          have haW : a ⊆ W := fun x hx => hWsub (mem_biUnion.mpr ⟨a, ha, hx⟩)
          rw [inter_eq_left.mpr haW, h3 a (hHsub ha)]; rfl
      _ = 36 := by simp [hH12]
  have hWcard : W.card = 9 := by
    have : 36 ≤ W.card.choose 2 := hsum36 ▸ hpairs
    interval_cases h : W.card <;> first | rfl | exact absurd this (by decide)
  have hcovW : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∃ a ∈ H, x ∈ a ∧ y ∈ a := by
    let P := W.powersetCard 2
    have hpw : (H : Set Block).PairwiseDisjoint (fun a => a.powersetCard 2) := by
      intro a ha b hb hab
      change Disjoint (a.powersetCard 2) (b.powersetCard 2)
      rw [disjoint_left]; intro p hp1 hp2
      obtain ⟨hpa, hp2c⟩ := mem_powersetCard.mp hp1
      obtain ⟨hpb, _⟩ := mem_powersetCard.mp hp2
      have h2 : 2 ≤ (a ∩ b).card := hp2c ▸ card_le_card (subset_inter hpa hpb)
      have := hlinH a ha b hb hab
      omega
    have hsubP : H.biUnion (fun a => a.powersetCard 2) ⊆ P := by
      intro p hp
      obtain ⟨a, ha, hpa⟩ := mem_biUnion.mp hp
      obtain ⟨h1, h2⟩ := mem_powersetCard.mp hpa
      exact mem_powersetCard.mpr ⟨h1.trans (fun x hx => hWsub (mem_biUnion.mpr ⟨a, ha, hx⟩)), h2⟩
    have heqP : H.biUnion (fun a => a.powersetCard 2) = P := by
      apply eq_of_subset_of_card_le hsubP
      rw [card_biUnion hpw, card_powersetCard, hWcard]
      have : ∑ a ∈ H, (a.powersetCard 2).card = 36 := by
        calc ∑ a ∈ H, (a.powersetCard 2).card
            = ∑ _a ∈ H, 3 := sum_congr rfl fun a ha => by
              rw [card_powersetCard, h3 a (hHsub ha)]; rfl
          _ = 36 := by simp [hH12]
      rw [this]; decide
    intro x hx y hy hxy
    have hp : ({x, y} : Block) ∈ P :=
      mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩, card_pair hxy⟩
    rw [← heqP] at hp
    obtain ⟨a, ha, hpa⟩ := mem_biUnion.mp hp
    have hsub' := (mem_powersetCard.mp hpa).1
    exact ⟨a, ha, hsub' (by simp), hsub' (by simp)⟩
  have hv₀W : v₀ ∉ W := by
    by_contra h
    have h1 : (W.erase v₀).card = 8 := by rw [card_erase_of_mem h, hWcard]
    have hsub' : H.biUnion id ⊆ W.erase v₀ := fun x hx =>
      mem_erase.mpr ⟨fun hxv => by
        obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
        exact hv₀ a (hHsub ha) (hxv ▸ hxa), hWsub hx⟩
    have hpairs' := sum_choose_two_triples_le hlinH (W.erase v₀)
    have hsum' : ∑ a ∈ H, (a ∩ W.erase v₀).card.choose 2 = 36 := by
      calc ∑ a ∈ H, (a ∩ W.erase v₀).card.choose 2
          = ∑ _a ∈ H, 3 := sum_congr rfl fun a ha => by
            have haW : a ⊆ W.erase v₀ := fun x hx => hsub' (mem_biUnion.mpr ⟨a, ha, hx⟩)
            rw [inter_eq_left.mpr haW, h3 a (hHsub ha)]; rfl
        _ = 36 := by simp [hH12]
    rw [hsum', h1] at hpairs'
    exact absurd hpairs' (by decide)
  have hrest : (V11 v₀ \ W).card = 2 := by
    have hWV11 : W ⊆ V11 v₀ := fun x hx => mem_erase.mpr ⟨fun h => hv₀W (h ▸ hx), mem_univ _⟩
    rw [card_sdiff_of_subset hWV11, hWcard]; simp [V11]
  have h2out : 2 ≤ (T \ H).card := by
    rw [card_sdiff_of_subset hHsub]; omega
  obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := one_lt_card.mp (by omega : 1 < (T \ H).card)
  have hpair_sub (t : Block) (ht : t ∈ T \ H) : V11 v₀ \ W ⊆ t := by
    obtain ⟨htT, htnotH⟩ := mem_sdiff.mp ht
    have htW : (t ∩ W).card ≤ 1 := by
      by_contra! h2
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp h2
      obtain ⟨a, haH, hxa, hya⟩ := hcovW x (mem_inter.mp hx).2 y (mem_inter.mp hy).2 hxy
      have hta := pair_eq_block hlin hxy htT (hHsub haH)
        (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxa hya
      exact htnotH (hta ▸ haH)
    have htV11 : t ⊆ V11 v₀ := fun x hx =>
      mem_erase.mpr ⟨fun h => hv₀ t htT (h ▸ hx), mem_univ _⟩
    have htsdiff : t \ W ⊆ V11 v₀ \ W := sdiff_subset_sdiff htV11 Subset.rfl
    have hts : (t \ W).card + (t ∩ W).card = 3 := by
      rw [card_sdiff_add_card_inter, h3 t htT]
    have hcard_ge : 2 ≤ (t \ W).card := by omega
    exact (eq_of_subset_of_card_le htsdiff (hrest.trans_le hcard_ge)).symm.subset.trans sdiff_subset
  have hinter : V11 v₀ \ W ⊆ t₁ ∩ t₂ := subset_inter (hpair_sub t₁ ht₁) (hpair_sub t₂ ht₂)
  have h2 := card_le_card hinter
  rw [hrest] at h2
  have := hlin t₁ (mem_sdiff.mp ht₁).1 t₂ (mem_sdiff.mp ht₂).1 hne
  omega

private lemma six_pts_le_four_triples {K : Space} (h3 : ∀ a ∈ K, a.card = 3)
    (hlin : Linear K) {U : Block} (hU : U.card ≤ 6) (hsub : K.biUnion id ⊆ U) :
    K.card ≤ 4 := by
  have hdeg2 : ∀ v ∈ U, (K.filter fun a => v ∈ a).card ≤ 2 := by
    intro v hv
    let Sv := K.filter fun a => v ∈ a
    have hpw : (Sv : Set Block).PairwiseDisjoint (fun a => a.erase v) := by
      intro a ha b hb hab; change Disjoint (a.erase v) (b.erase v)
      rw [disjoint_left]; intro w hwa hwb
      exact hab (pair_eq_block hlin (mem_erase.mp hwa).1 (mem_filter.mp ha).1 (mem_filter.mp hb).1
        (mem_erase.mp hwa).2 (mem_filter.mp ha).2 (mem_erase.mp hwb).2 (mem_filter.mp hb).2)
    have hbi : Sv.biUnion (fun a => a.erase v) ⊆ U.erase v := by
      intro w hw; obtain ⟨a, ha, hwa⟩ := mem_biUnion.mp hw
      exact mem_erase.mpr ⟨(mem_erase.mp hwa).1, hsub (mem_biUnion.mpr ⟨a, (mem_filter.mp ha).1, (mem_erase.mp hwa).2⟩)⟩
    have h2s : 2 * Sv.card ≤ (U.erase v).card := by
      calc 2 * Sv.card = ∑ _a ∈ Sv, 2 := by simp [mul_comm]
        _ = ∑ a ∈ Sv, (a.erase v).card := sum_congr rfl fun a ha => by
            rw [card_erase_of_mem (mem_filter.mp ha).2, h3 a (mem_filter.mp ha).1]
        _ = (Sv.biUnion fun a => a.erase v).card := (card_biUnion hpw).symm
        _ ≤ (U.erase v).card := card_le_card hbi
    rw [card_erase_of_mem hv] at h2s; change Sv.card ≤ 2; omega
  have hsum : ∑ v ∈ U, (K.filter fun a => v ∈ a).card = 3 * K.card := by
    simp only [card_filter]; rw [sum_comm]
    calc ∑ a ∈ K, ∑ v ∈ U, (if v ∈ a then 1 else 0)
        = ∑ a ∈ K, a.card := sum_congr rfl fun a ha => by
            rw [← card_filter]
            have heq : U.filter (fun v => v ∈ a) = a := by
              ext v; simp only [mem_filter]
              exact ⟨fun h => h.2, fun h => ⟨hsub (mem_biUnion.mpr ⟨a, ha, h⟩), h⟩⟩
            rw [heq]
      _ = ∑ _a ∈ K, 3 := sum_congr rfl fun a ha => h3 a ha
      _ = 3 * K.card := by simp [mul_comm]
  have hle : ∑ v ∈ U, (K.filter fun a => v ∈ a).card ≤ 2 * U.card := by
    calc _ ≤ ∑ _v ∈ U, 2 := sum_le_sum hdeg2
      _ = 2 * U.card := by simp [mul_comm]
  omega

private lemma two_disjoint_of_comp_gt_one {H : Space}
    (C : (disjGraph H).ConnectedComponent)
    (hgt : 1 < ((univ.filter fun x : ↑H => (disjGraph H).connectedComponentMk x = C).image Subtype.val).card) :
    ∃ a ∈ (univ.filter fun x : ↑H => (disjGraph H).connectedComponentMk x = C).image Subtype.val,
      ∃ b ∈ (univ.filter fun x : ↑H => (disjGraph H).connectedComponentMk x = C).image Subtype.val,
        Disjoint a b := by
  have hc_card : Fintype.card C.supp =
      ((univ.filter fun x : ↑H => (disjGraph H).connectedComponentMk x = C).image Subtype.val).card := by
    rw [card_image_of_injective _ Subtype.val_injective]
    refine (card_bij (fun x hx => ⟨x, (mem_filter.mp hx).2⟩) ?_ ?_ ?_).symm
    · intro _ _; exact mem_univ _
    · intro x1 _ x2 _ h; exact Subtype.mk.inj h
    · intro ⟨x, hx⟩ _; exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
  have : Nontrivial C.supp := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, ha⟩ := C.nonempty_supp
  obtain ⟨b, hab⟩ := C.connected_toSimpleGraph.preconnected.exists_adj_of_nontrivial ⟨a, ha⟩
  change (disjGraph H).Adj a b.1 at hab
  exact ⟨a.1, mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩,
    b.1.1, mem_image.mpr ⟨b.1, mem_filter.mpr ⟨mem_univ _, b.2⟩, rfl⟩,
    ((disjGraph_adj a b.1).mp hab).2⟩

set_option maxHeartbeats 1200000 in
private lemma no_tutte_violator_15 (H : Space) (hH : H.card ≤ 15)
    (h3 : ∀ a ∈ H, a.card = 3) (hlin : Linear H) :
    H.card + (disjGraph H).oddComponents.ncard ≤ 16 := by
  let G := disjGraph H
  let Comp := G.ConnectedComponent
  have hcard_split : ∑ C : Comp, Fintype.card C.supp = H.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset ↑H))
      (t := (Finset.univ : Finset Comp)) (f := G.connectedComponentMk) (fun _ _ => Finset.mem_univ _)
    have hsum_eq : ∀ C : Comp,
        (Finset.univ.filter fun x : ↑H => G.connectedComponentMk x = C).card = Fintype.card C.supp := by
      intro C
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x1 _ x2 _ h; exact Subtype.mk.inj h
      · intro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    rw [Finset.card_univ, Fintype.card_coe] at hfib
    calc ∑ C : Comp, Fintype.card C.supp
        = ∑ C : Comp, (Finset.univ.filter fun x : ↑H => G.connectedComponentMk x = C).card :=
          Finset.sum_congr rfl fun C _ => (hsum_eq C).symm
      _ = H.card := hfib.symm
  have hodd_split : G.oddComponents.ncard = ∑ C : Comp, if Odd (Fintype.card C.supp) then 1 else 0 := by
    have hset : G.oddComponents =
        ((Finset.univ.filter (fun C : Comp => Odd (Fintype.card C.supp)) : Finset Comp) : Set Comp) := by
      ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  have hG_eq : G.oddComponents.ncard = (disjGraph H).oddComponents.ncard := rfl
  by_cases hH8 : H.card ≤ 8
  · have hodd_le_H : G.oddComponents.ncard ≤ H.card := by
      rw [hodd_split, ← hcard_split]
      refine Finset.sum_le_sum fun C _ => ?_
      split_ifs with hodd
      · exact hodd.pos
      · exact Nat.zero_le _
    rw [← hG_eq]; omega
  by_contra hgt
  have heven : Even (H.card + G.oddComponents.ncard) := by
    rw [← hcard_split, hodd_split, ← Finset.sum_add_distrib]
    refine Finset.sum_induction _ (fun n => Even n) (fun _ _ ha hb => ha.add hb) (⟨0, rfl⟩ : Even 0) ?_
    intro C _
    rcases Nat.even_or_odd (Fintype.card C.supp) with hev | hod
    · rw [if_neg (Nat.not_odd_iff_even.mpr hev), add_zero]; exact hev
    · rw [if_pos hod]; exact hod.add_odd odd_one
  have h18 : 18 ≤ H.card + G.oddComponents.ncard := by
    have h17 : 17 ≤ H.card + G.oddComponents.ncard := by rw [hG_eq]; omega
    rcases heven with ⟨m, hm⟩; omega
  let cFin (C : Comp) : Space :=
    (Finset.univ.filter fun x : ↑H => G.connectedComponentMk x = C).image Subtype.val
  have hcFin_card : ∀ C : Comp, (cFin C).card = Fintype.card C.supp := by
    intro C; rw [Finset.card_image_of_injective _ Subtype.val_injective]
    refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x1 _ x2 _ h; exact Subtype.mk.inj h
    · intro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hcFin_sub : ∀ C : Comp, cFin C ⊆ H := fun C b hb => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb; exact x.2
  have hcFin_disj : ∀ C1 C2 : Comp, C1 ≠ C2 → Disjoint (cFin C1) (cFin C2) := by
    intro C1 C2 hne; rw [Finset.disjoint_left]; intro b hb1 hb2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb1
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hb2
    have hxy : x = y := Subtype.ext heq.symm
    exact hne ((Finset.mem_filter.mp hx).2.symm.trans (hxy ▸ (Finset.mem_filter.mp hy).2))
  have hcFin_meet : ∀ C1 C2 : Comp, C1 ≠ C2 → ∀ a ∈ cFin C1, ∀ b ∈ cFin C2, (a ∩ b).Nonempty := by
    intro C1 C2 hne a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hxC1 := (Finset.mem_filter.mp hx).2
    have hyC2 := (Finset.mem_filter.mp hy).2
    have hxy_ne : x ≠ y := fun h => hne (hxC1 ▸ hyC2 ▸ h ▸ rfl)
    by_contra hdisj
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hdisj
    have hadj : G.Adj x y := (disjGraph_adj x y).mpr ⟨hxy_ne, hdisj⟩
    exact hne (hxC1.symm.trans ((SimpleGraph.ConnectedComponent.sound
      ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩).trans hyC2))
  let oddComps := Finset.univ.filter fun C : Comp => Odd (cFin C).card
  have hodd_card : oddComps.card = G.oddComponents.ncard := by
    rw [hodd_split, Finset.card_filter]
    refine Finset.sum_congr rfl fun C _ => by rw [hcFin_card]
  have hdeg (v : Point) : (H.filter fun b => v ∈ b).card ≤ 5 := by
    have := E19Wave5.vertex_deg_le (r := 3) H (fun a ha => (h3 a ha).ge) hlin v
    change (H.filter fun b => v ∈ b).card * 2 ≤ 11 at this
    omega
  have hsingle (C : Comp) (hC : (cFin C).card = 1) (d : ℕ)
      (hd : ∀ v, (H.filter fun b => v ∈ b).card ≤ d) : H.card - 1 ≤ 3 * (d - 1) := by
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (cFin C).card)
    have hbH := hcFin_sub C hb
    have hmeet : ∀ a ∈ H.erase b, (b ∩ a).Nonempty := by
      intro a ha
      let A : ↑H := ⟨a, mem_of_mem_erase ha⟩
      have haC : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      have hne : C ≠ G.connectedComponentMk A := by
        intro heq
        have hsub : ({a, b} : Space) ⊆ cFin C := by
          rw [heq] at hb ⊢; exact insert_subset_iff.mpr ⟨haC, singleton_subset_iff.mpr hb⟩
        have := card_le_card hsub; rw [card_pair (mem_erase.mp ha).1, hC] at this; omega
      exact hcFin_meet C _ hne b hb a haC
    have heq : (H.erase b).filter (fun a => (b ∩ a).Nonempty) = H.erase b := filter_true_of_mem hmeet
    have hcount := block_inter_deg_eq hlin hbH
    rw [heq, card_erase_of_mem hbH] at hcount
    calc H.card - 1 = ∑ v ∈ b, ((H.filter fun a => v ∈ a).card - 1) := hcount
      _ ≤ ∑ _v ∈ b, (d - 1) := sum_le_sum fun v _ => Nat.sub_le_sub_right (hd v) 1
      _ = 3 * (d - 1) := by simp [h3 b hbH]
  have hlarge (d : ℕ) (hd : ∀ C ∈ oddComps, d ≤ (cFin C).card) : d * oddComps.card ≤ H.card := by
    calc d * oddComps.card = ∑ _C ∈ oddComps, d := by simp [mul_comm]
      _ ≤ ∑ C ∈ oddComps, (cFin C).card := sum_le_sum hd
      _ ≤ ∑ C : Comp, (cFin C).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
      _ = H.card := by simpa only [hcFin_card] using hcard_split
  have hodd3 (C : Comp) (hC : C ∈ oddComps) (hn : (cFin C).card ≠ 1) : 3 ≤ (cFin C).card := by
    obtain ⟨i, hi⟩ := (mem_filter.mp hC).2; omega
  by_cases hs : H.card ≤ 13
  · have hncomp : 5 ≤ Fintype.card Comp := by
      have := card_le_card (subset_univ oddComps); rw [card_univ, hodd_card] at this; omega
    have hdeg3 (v : Point) : (H.filter fun b => v ∈ b).card ≤ 3 := by
      by_contra hv
      let star := H.filter fun b => v ∈ b
      have hstar (B : Block) (hBH : B ∈ H) (hvB : v ∉ B) (S : Space) (hS : S ⊆ star)
          (hm : ∀ a ∈ S, (a ∩ B).Nonempty) : S.card ≤ B.card := by
        choose p hp using hm
        let f : S → B := fun a => ⟨p a.1 a.2, (mem_inter.mp (hp a.1 a.2)).2⟩
        have hf : Function.Injective f := by
          intro a b hab; apply Subtype.ext
          have heq : p a.1 a.2 = p b.1 b.2 := congrArg Subtype.val hab
          have hva := (mem_filter.mp (hS a.2)).2; have hvb := (mem_filter.mp (hS b.2)).2
          have hpa := mem_inter.mp (hp a.1 a.2); have hpb := mem_inter.mp (hp b.1 b.2)
          exact pair_eq_block hlin (fun h : p a.1 a.2 = v => hvB (h ▸ hpa.2))
            (mem_filter.mp (hS a.2)).1 (mem_filter.mp (hS b.2)).1 hpa.1 hva (heq ▸ hpb.1) hvb
        simpa using Fintype.card_le_of_injective f hf
      have hhit (C : Comp) : ∃ a ∈ cFin C, v ∈ a := by
        by_contra hC
        obtain ⟨B, hB⟩ := C.nonempty_supp
        have hBC : B.1 ∈ cFin C := mem_image.mpr ⟨B, mem_filter.mpr ⟨mem_univ _, hB⟩, rfl⟩
        have hvB : v ∉ B.1 := fun h => hC ⟨_, hBC, h⟩
        have hm (a : Block) (ha : a ∈ star) : (a ∩ B.1).Nonempty := by
          let A : ↑H := ⟨a, (mem_filter.mp ha).1⟩
          have hAC : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
          exact hcFin_meet _ C (fun heq => hC ⟨a, heq ▸ hAC, (mem_filter.mp ha).2⟩) a hAC B.1 hBC
        have := hstar B.1 B.2 hvB star (Subset.refl _) hm
        rw [h3 B.1 B.2] at this; exact hv this
      obtain ⟨B, hB⟩ : (H \ star).Nonempty := by
        apply card_pos.mp
        have hc := card_sdiff_add_card_eq_card (show star ⊆ H from filter_subset _ _)
        have := hdeg v; change star.card ≤ 5 at this; omega
      obtain ⟨hBH, hBn⟩ := mem_sdiff.mp hB
      have hvB : v ∉ B := fun h => hBn (mem_filter.mpr ⟨hBH, h⟩)
      let C₀ := G.connectedComponentMk (⟨B, hBH⟩ : ↑H)
      have hBC : B ∈ cFin C₀ := mem_image.mpr ⟨⟨B, hBH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      let other := (univ : Finset Comp).erase C₀
      let S := star \ cFin C₀
      have chooseStar (C : other) : ∃ a ∈ S, a ∈ cFin C.1 := by
        obtain ⟨a, haC, hva⟩ := hhit C.1; have hn := (mem_erase.mp C.2).1
        exact ⟨a, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hcFin_sub _ haC, hva⟩,
          fun ha₀ => disjoint_left.mp (hcFin_disj _ _ hn) haC ha₀⟩, haC⟩
      let f : other → S := fun C => ⟨(chooseStar C).choose, (chooseStar C).choose_spec.1⟩
      have hf : Function.Injective f := by
        intro C D heq; apply Subtype.ext; by_contra hn
        have he : (chooseStar C).choose = (chooseStar D).choose := congrArg Subtype.val heq
        exact disjoint_left.mp (hcFin_disj _ _ hn) (chooseStar C).choose_spec.2 (he ▸ (chooseStar D).choose_spec.2)
      have hother : other.card ≤ S.card := by simpa using Fintype.card_le_of_injective f hf
      have hother_card : other.card = Fintype.card Comp - 1 := by
        change ((univ : Finset Comp).erase C₀).card = _; rw [card_erase_of_mem (mem_univ C₀), card_univ]
      have hm (a : Block) (ha : a ∈ S) : (a ∩ B).Nonempty := by
        obtain ⟨haS, ha₀⟩ := mem_sdiff.mp ha
        let A : ↑H := ⟨a, (mem_filter.mp haS).1⟩
        have hAC : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        exact hcFin_meet _ _ (fun h : G.connectedComponentMk A = C₀ => ha₀ (h ▸ hAC)) a hAC B hBC
      have hS := hstar B hBH hvB S sdiff_subset hm
      rw [h3 B hBH] at hS; omega
    have h3odd := hlarge 3 fun C hC => hodd3 C hC (fun hn => by have := hsingle C hn 3 hdeg3; omega)
    omega
  have houtside (C : Comp) (hn : 1 < (cFin C).card) : H.card - (cFin C).card ≤ 9 := by
    have : Nontrivial C.supp := Fintype.one_lt_card_iff_nontrivial.mp (by rwa [hcFin_card] at hn)
    obtain ⟨a, ha⟩ := C.nonempty_supp
    obtain ⟨b, hab⟩ := C.connected_toSimpleGraph.preconnected.exists_adj_of_nontrivial ⟨a, ha⟩
    change G.Adj a b.1 at hab
    have hbound := E19Wave5.adj_card_mul_ge_outside H hlin C (A := ⟨a, ha⟩) (B := b) hab
    change H.card - Fintype.card C.supp ≤ a.1.card * b.1.1.card at hbound
    rw [← hcFin_card C, h3 a.1 a.2, h3 b.1.1 b.1.2] at hbound; exact hbound
  have hcomp (C : Comp) (hC : C ∈ oddComps) : H.card - 9 ≤ (cFin C).card := by
    have h3c := hodd3 C hC (fun hn => by have := hsingle C hn 5 hdeg; omega)
    have := houtside C (by omega); omega
  by_cases h14 : H.card = 14
  · have := hlarge 5 fun C hC => by have := hcomp C hC; omega
    omega
  · have := hlarge 6 fun C hC => by have := hcomp C hC; omega
    omega

private lemma eight_coloring (K : Space) (hK : K.card ≤ 15)
    (h3 : ∀ a ∈ K, a.card = 3) (hlin : Linear K) :
    ∃ c3 : ↑K → Fin 8,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ γ : Fin 8, (K.attach.filter fun A => c3 A = γ).card ≤ 2) :=
  paired_coloring_of_no_violator K 8 (by omega) fun H hH =>
    no_tutte_violator_15 H ((card_le_card hH).trans hK) (fun a ha => h3 a (hH ha))
      (fun a ha b hb => hlin a (hH ha) b (hH hb))

private lemma two_non_singleton_comps_14 {H C₁ C₂ : Space}
    (hH14 : H.card = 14) (h3 : ∀ a ∈ H, a.card = 3) (hlin : Linear H)
    (hC1sub : C₁ ⊆ H) (hC2sub : C₂ ⊆ H) (hdisj : Disjoint C₁ C₂)
    (hC1ge : 5 ≤ C₁.card) (hC2ge : 5 ≤ C₂.card) (hsum14 : C₁.card + C₂.card = 14)
    (hC1odd : Odd C₁.card)
    (hmeet : ∀ a ∈ C₁, ∀ b ∈ C₂, (a ∩ b).Nonempty)
    (hdisj1 : ∃ a ∈ C₁, ∃ b ∈ C₁, Disjoint a b)
    (hdisj2 : ∃ a ∈ C₂, ∃ b ∈ C₂, Disjoint a b) : False := by
  have hcase : (C₁.card = 7 ∧ C₂.card = 7) ∨ (C₁.card = 5 ∧ C₂.card = 9) ∨ (C₁.card = 9 ∧ C₂.card = 5) := by
    obtain ⟨k, hk⟩ := hC1odd; omega
  have h59 : ∀ (A B : Space), A ⊆ H → B ⊆ H → Disjoint A B → A.card = 5 → B.card = 9 →
      (∀ x ∈ A, ∀ y ∈ B, (x ∩ y).Nonempty) → (∃ a ∈ A, ∃ b ∈ A, Disjoint a b) → False := by
    intro A B hAsub hBsub hABdisj hA5 hB9 hABmeet ⟨a, haA, b, hbA, habDisj⟩
    have ha3 : a.card = 3 := h3 a (hAsub haA)
    have hb3 : b.card = 3 := h3 b (hAsub hbA)
    have habNe : a ≠ b := fun h => by
      subst h; have := disjoint_self.mp habDisj; rw [this] at ha3; simp at ha3
    have ht_inter (t : Block) (htB : t ∈ B) : (t ∩ a).card = 1 ∧ (t ∩ b).card = 1 := by
      have hne_a : t ≠ a := fun h => disjoint_left.mp hABdisj (h ▸ haA) htB
      have hne_b : t ≠ b := fun h => disjoint_left.mp hABdisj (h ▸ hbA) htB
      have h1a : 1 ≤ (t ∩ a).card := card_pos.mpr (by rw [inter_comm]; exact hABmeet a haA t htB)
      have h1b : 1 ≤ (t ∩ b).card := card_pos.mpr (by rw [inter_comm]; exact hABmeet b hbA t htB)
      have hle_a := hlin t (hBsub htB) a (hAsub haA) hne_a
      have hle_b := hlin t (hBsub htB) b (hAsub hbA) hne_b
      omega
    -- Every pair (x, y) ∈ a × b lies in a unique t ∈ B
    let fB : B → a ×ˢ b := fun t =>
      let hx := card_eq_one.mp (ht_inter t.1 t.2).1
      let hy := card_eq_one.mp (ht_inter t.1 t.2).2
      ⟨(hx.choose, hy.choose), mem_product.mpr
        ⟨(mem_inter.mp (hx.choose_spec ▸ mem_singleton_self _)).2,
         (mem_inter.mp (hy.choose_spec ▸ mem_singleton_self _)).2⟩⟩
    have hfB_mem (t : B) : (fB t).1.1 ∈ t.1 ∧ (fB t).1.2 ∈ t.1 := by
      dsimp only [fB]
      have hx := (card_eq_one.mp (ht_inter t.1 t.2).1).choose_spec
      have hy := (card_eq_one.mp (ht_inter t.1 t.2).2).choose_spec
      exact ⟨(mem_inter.mp (hx ▸ mem_singleton_self _)).1,
             (mem_inter.mp (hy ▸ mem_singleton_self _)).1⟩
    have hfB_ne (t : B) : (fB t).1.1 ≠ (fB t).1.2 := fun heq =>
      disjoint_left.mp habDisj (mem_product.mp (fB t).2).1 (heq ▸ (mem_product.mp (fB t).2).2)
    have hfB_inj : Function.Injective fB := by
      intro t1 t2 heq
      apply Subtype.ext
      have hp := congrArg Subtype.val heq
      have h1 := congrArg Prod.fst hp
      have h2 := congrArg Prod.snd hp
      exact pair_eq_block hlin (hfB_ne t1) (hBsub t1.2) (hBsub t2.2)
        (hfB_mem t1).1 (hfB_mem t1).2 (h1 ▸ (hfB_mem t2).1) (h2 ▸ (hfB_mem t2).2)
    have hbij : Function.Bijective fB :=
      (Fintype.bijective_iff_injective_and_card fB).mpr
        ⟨hfB_inj, by simp only [Fintype.card_coe, card_product, hB9, ha3, hb3]⟩
    have hcovAB : ∀ x ∈ a, ∀ y ∈ b, ∃ t ∈ B, x ∈ t ∧ y ∈ t := by
      intro x hx y hy
      obtain ⟨t, ht⟩ := hbij.2 ⟨(x, y), mem_product.mpr ⟨hx, hy⟩⟩
      have h1 : (fB t).1.1 = x := congrArg (fun p : ↑(a ×ˢ b) => p.1.1) ht
      have h2 : (fB t).1.2 = y := congrArg (fun p : ↑(a ×ˢ b) => p.1.2) ht
      exact ⟨t.1, t.2, h1 ▸ (hfB_mem t).1, h2 ▸ (hfB_mem t).2⟩
    have hdeg_le3 (w : Point) (hw : w ∉ a) (hwb : w ∉ b) :
        (B.filter fun t => w ∈ t).card ≤ 3 := by
      let S := B.filter fun t => w ∈ t
      have hpick : ∀ t ∈ S, ∃ x ∈ a, x ∈ t := fun t ht => by
        obtain ⟨x, hx⟩ := hABmeet a haA t (mem_filter.mp ht).1
        exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
      choose g hg using hpick
      let fn : S → a := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
      have hinj : Function.Injective fn := by
        intro t1 t2 heq; apply Subtype.ext
        have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
        have hne : g t1.1 t1.2 ≠ w := fun h => hw (h ▸ (hg t1.1 t1.2).1)
        exact pair_eq_block hlin hne (hBsub (mem_filter.mp t1.2).1) (hBsub (mem_filter.mp t2.2).1)
          (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2
      simpa [ha3] using Fintype.card_le_of_injective fn hinj
    have hdeg_avoid (w : Point) (hw : w ∉ a) (hwb : w ∉ b) (x : Point) (hx : x ∈ a) :
        (B.filter fun t => w ∈ t ∧ x ∉ t).card ≤ 2 := by
      let S := B.filter fun t => w ∈ t ∧ x ∉ t
      have hpick : ∀ t ∈ S, ∃ y ∈ a.erase x, y ∈ t := fun t ht => by
        obtain ⟨y, hy⟩ := hABmeet a haA t (mem_filter.mp ht).1
        have hya := (mem_inter.mp hy).1; have hyt := (mem_inter.mp hy).2
        exact ⟨y, mem_erase.mpr ⟨fun h => (mem_filter.mp ht).2.2 (h ▸ hyt), hya⟩, hyt⟩
      choose g hg using hpick
      let fn : S → ↑(a.erase x) := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
      have hinj : Function.Injective fn := by
        intro t1 t2 heq; apply Subtype.ext
        have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
        have hne : g t1.1 t1.2 ≠ w := fun h => hw (h ▸ mem_of_mem_erase (hg t1.1 t1.2).1)
        exact pair_eq_block hlin hne (hBsub (mem_filter.mp t1.2).1) (hBsub (mem_filter.mp t2.2).1)
          (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2.1 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2.1
      have hle := Fintype.card_le_of_injective fn hinj
      simp only [Fintype.card_coe, card_erase_of_mem hx, ha3] at hle
      exact hle
    have hdeg_avoid_b (w : Point) (hw : w ∉ a) (hwb : w ∉ b) (y : Point) (hy : y ∈ b) :
        (B.filter fun t => w ∈ t ∧ y ∉ t).card ≤ 2 := by
      let S := B.filter fun t => w ∈ t ∧ y ∉ t
      have hpick : ∀ t ∈ S, ∃ z ∈ b.erase y, z ∈ t := fun t ht => by
        obtain ⟨z, hz⟩ := hABmeet b hbA t (mem_filter.mp ht).1
        have hzb := (mem_inter.mp hz).1; have hzt := (mem_inter.mp hz).2
        exact ⟨z, mem_erase.mpr ⟨fun h => (mem_filter.mp ht).2.2 (h ▸ hzt), hzb⟩, hzt⟩
      choose g hg using hpick
      let fn : S → ↑(b.erase y) := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
      have hinj : Function.Injective fn := by
        intro t1 t2 heq; apply Subtype.ext
        have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
        have hne : g t1.1 t1.2 ≠ w := fun h => hwb (h ▸ mem_of_mem_erase (hg t1.1 t1.2).1)
        exact pair_eq_block hlin hne (hBsub (mem_filter.mp t1.2).1) (hBsub (mem_filter.mp t2.2).1)
          (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2.1 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2.1
      have hle := Fintype.card_le_of_injective fn hinj
      simp only [Fintype.card_coe, card_erase_of_mem hy, hb3] at hle
      exact hle
    have hdeg_a (x : Point) (hx : x ∈ a) : (B.filter fun t => x ∈ t).card ≤ 3 := by
      let S := B.filter fun t => x ∈ t
      have hpick : ∀ t ∈ S, ∃ y ∈ b, y ∈ t := fun t ht => by
        obtain ⟨y, hy⟩ := hABmeet b hbA t (mem_filter.mp ht).1
        exact ⟨y, (mem_inter.mp hy).1, (mem_inter.mp hy).2⟩
      choose g hg using hpick
      let fn : S → b := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
      have hinj : Function.Injective fn := by
        intro t1 t2 heq; apply Subtype.ext
        have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
        have hne : g t1.1 t1.2 ≠ x := fun h => disjoint_left.mp habDisj hx (h ▸ (hg t1.1 t1.2).1)
        exact pair_eq_block hlin hne (hBsub (mem_filter.mp t1.2).1) (hBsub (mem_filter.mp t2.2).1)
          (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2
      simpa [hb3] using Fintype.card_le_of_injective fn hinj
    have hdeg_b (y : Point) (hy : y ∈ b) : (B.filter fun t => y ∈ t).card ≤ 3 := by
      let S := B.filter fun t => y ∈ t
      have hpick : ∀ t ∈ S, ∃ x ∈ a, x ∈ t := fun t ht => by
        obtain ⟨x, hx⟩ := hABmeet a haA t (mem_filter.mp ht).1
        exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
      choose g hg using hpick
      let fn : S → a := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
      have hinj : Function.Injective fn := by
        intro t1 t2 heq; apply Subtype.ext
        have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
        have hne : g t1.1 t1.2 ≠ y := fun h => disjoint_left.mp habDisj (hg t1.1 t1.2).1 (h ▸ hy)
        exact pair_eq_block hlin hne (hBsub (mem_filter.mp t1.2).1) (hBsub (mem_filter.mp t2.2).1)
          (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2
      simpa [ha3] using Fintype.card_le_of_injective fn hinj
    -- Every u ∈ A \ {a, b} is disjoint from a ∪ b
    have hdisj_ab (u : Block) (hu : u ∈ A \ {a, b}) : Disjoint u (a ∪ b) := by
      obtain ⟨huA, hunot⟩ := mem_sdiff.mp hu
      have hua_ne : u ≠ a := fun h => hunot (by simp [h])
      have hub_ne : u ≠ b := fun h => hunot (by simp [h])
      have hnot_both : ¬ ((u ∩ a).Nonempty ∧ (u ∩ b).Nonempty) := by
        rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        obtain ⟨t, htB, hxt, hyt⟩ := hcovAB x (mem_inter.mp hx).2 y (mem_inter.mp hy).2
        have hxy : x ≠ y := fun h => disjoint_left.mp habDisj (mem_inter.mp hx).2 (h ▸ (mem_inter.mp hy).2)
        have hut := pair_eq_block hlin hxy (hAsub huA) (hBsub htB)
          (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxt hyt
        exact disjoint_left.mp hABdisj huA (hut ▸ htB)
      rw [disjoint_left]
      intro z hzu hzab
      rcases mem_union.mp hzab with hza | hzb
      · have hub_emp : Disjoint u b := by
          rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
          exact fun hb => hnot_both ⟨⟨z, mem_inter.mpr ⟨hzu, hza⟩⟩, hb⟩
        have hua1 : (u ∩ a).card = 1 := by
          have h1 : 1 ≤ (u ∩ a).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨hzu, hza⟩⟩
          have hle := hlin u (hAsub huA) a (hAsub haA) hua_ne
          omega
        have hu_sdiff : (u.erase z).card = 2 := by rw [card_erase_of_mem hzu, h3 u (hAsub huA)]
        have hsubB : B ⊆ (B.filter fun t => z ∈ t) ∪
            (u.erase z).biUnion (fun w => B.filter fun t => w ∈ t ∧ z ∉ t) := by
          intro t htB
          by_cases hzt : z ∈ t
          · exact mem_union_left _ (mem_filter.mpr ⟨htB, hzt⟩)
          · obtain ⟨w, hw⟩ := hABmeet u huA t htB
            obtain ⟨hwu, hwt⟩ := mem_inter.mp hw
            have hwz : w ≠ z := fun h => hzt (h ▸ hwt)
            exact mem_union_right _ (mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨hwz, hwu⟩, mem_filter.mpr ⟨htB, hwt, hzt⟩⟩)
        have hcardB := (card_le_card hsubB).trans (card_union_le _ _)
        have hbi : ((u.erase z).biUnion (fun w => B.filter fun t => w ∈ t ∧ z ∉ t)).card ≤ 4 := by
          refine card_biUnion_le.trans ?_
          calc ∑ w ∈ u.erase z, (B.filter fun t => w ∈ t ∧ z ∉ t).card
              ≤ ∑ _w ∈ u.erase z, 2 := sum_le_sum fun w hw => by
                obtain ⟨hwz, hwu⟩ := mem_erase.mp hw
                have hwa : w ∉ a := fun h => by
                  have hsub2 : ({z, w} : Block) ⊆ u ∩ a :=
                    insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hzu, hza⟩, singleton_subset_iff.mpr (mem_inter.mpr ⟨hwu, h⟩)⟩
                  have := card_le_card hsub2; rw [card_pair hwz.symm, hua1] at this; omega
                exact hdeg_avoid w hwa (disjoint_left.mp hub_emp hwu) z hza
            _ = 4 := by simp [hu_sdiff]
        have := hdeg_a z hza
        rw [hB9] at hcardB; omega
      · have hua_emp : Disjoint u a := by
          rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
          exact fun ha => hnot_both ⟨ha, ⟨z, mem_inter.mpr ⟨hzu, hzb⟩⟩⟩
        have hub1 : (u ∩ b).card = 1 := by
          have h1 : 1 ≤ (u ∩ b).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨hzu, hzb⟩⟩
          have hle := hlin u (hAsub huA) b (hAsub hbA) hub_ne
          omega
        have hu_sdiff : (u.erase z).card = 2 := by rw [card_erase_of_mem hzu, h3 u (hAsub huA)]
        have hsubB : B ⊆ (B.filter fun t => z ∈ t) ∪
            (u.erase z).biUnion (fun w => B.filter fun t => w ∈ t ∧ z ∉ t) := by
          intro t htB
          by_cases hzt : z ∈ t
          · exact mem_union_left _ (mem_filter.mpr ⟨htB, hzt⟩)
          · obtain ⟨w, hw⟩ := hABmeet u huA t htB
            obtain ⟨hwu, hwt⟩ := mem_inter.mp hw
            have hwz : w ≠ z := fun h => hzt (h ▸ hwt)
            exact mem_union_right _ (mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨hwz, hwu⟩, mem_filter.mpr ⟨htB, hwt, hzt⟩⟩)
        have hcardB := (card_le_card hsubB).trans (card_union_le _ _)
        have hbi : ((u.erase z).biUnion (fun w => B.filter fun t => w ∈ t ∧ z ∉ t)).card ≤ 4 := by
          refine card_biUnion_le.trans ?_
          calc ∑ w ∈ u.erase z, (B.filter fun t => w ∈ t ∧ z ∉ t).card
              ≤ ∑ _w ∈ u.erase z, 2 := sum_le_sum fun w hw => by
                obtain ⟨hwz, hwu⟩ := mem_erase.mp hw
                have hwb : w ∉ b := fun h => by
                  have hsub2 : ({z, w} : Block) ⊆ u ∩ b :=
                    insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hzu, hzb⟩, singleton_subset_iff.mpr (mem_inter.mpr ⟨hwu, h⟩)⟩
                  have := card_le_card hsub2; rw [card_pair hwz.symm, hub1] at this; omega
                exact hdeg_avoid_b w (disjoint_left.mp hua_emp hwu) hwb z hzb
            _ = 4 := by simp [hu_sdiff]
        have := hdeg_b z hzb
        rw [hB9] at hcardB; omega
    -- Pick two distinct u₁, u₂ ∈ A \ {a, b}
    have hrem_card : (A \ {a, b}).card = 3 := by
      have hsub : ({a, b} : Space) ⊆ A := insert_subset_iff.mpr ⟨haA, singleton_subset_iff.mpr hbA⟩
      rw [card_sdiff_of_subset hsub, card_pair habNe, hA5]
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := one_lt_card.mp (by omega : 1 < (A \ {a, b}).card)
    have hd1 := hdisj_ab u₁ hu₁
    have hd2 := hdisj_ab u₂ hu₂
    -- Every t ∈ B has |t \ (a ∪ b)| = 1, and meets both u₁ and u₂ outside a ∪ b, so meets u₁ ∩ u₂!
    have hsubB : B ⊆ (u₁ ∩ u₂).biUnion (fun w => B.filter fun t => w ∈ t) := by
      intro t htB
      obtain ⟨w1, hw1⟩ := hABmeet u₁ (mem_sdiff.mp hu₁).1 t htB
      obtain ⟨w2, hw2⟩ := hABmeet u₂ (mem_sdiff.mp hu₂).1 t htB
      have hw1u1 := (mem_inter.mp hw1).1; have hw1t := (mem_inter.mp hw1).2
      have hw2u2 := (mem_inter.mp hw2).1; have hw2t := (mem_inter.mp hw2).2
      have hw1_not : w1 ∉ a ∪ b := disjoint_left.mp hd1 hw1u1
      have hw2_not : w2 ∉ a ∪ b := disjoint_left.mp hd2 hw2u2
      have hweq : w1 = w2 := by
        by_contra hne
        obtain ⟨x, hx⟩ := hABmeet a haA t htB
        obtain ⟨y, hy⟩ := hABmeet b hbA t htB
        have hxab : x ∈ a ∪ b := mem_union_left _ (mem_inter.mp hx).1
        have hyab : y ∈ a ∪ b := mem_union_right _ (mem_inter.mp hy).1
        have hxy : x ≠ y := fun h => disjoint_left.mp habDisj (mem_inter.mp hx).1 (h ▸ (mem_inter.mp hy).1)
        have hsub4 : ({x, y, w1, w2} : Block) ⊆ t := by
          intro v hv; simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact (mem_inter.mp hx).2
          · exact (mem_inter.mp hy).2
          · exact hw1t
          · exact hw2t
        have h4 : ({x, y, w1, w2} : Block).card = 4 := by
          simp [card_insert_of_notMem, hxy, hne,
            show x ≠ w1 from fun h => hw1_not (h ▸ hxab),
            show x ≠ w2 from fun h => hw2_not (h ▸ hxab),
            show y ≠ w1 from fun h => hw1_not (h ▸ hyab),
            show y ≠ w2 from fun h => hw2_not (h ▸ hyab)]
        have := card_le_card hsub4
        rw [h4, h3 t (hBsub htB)] at this; omega
      subst hweq
      exact mem_biUnion.mpr ⟨w1, mem_inter.mpr ⟨hw1u1, hw2u2⟩, mem_filter.mpr ⟨htB, hw1t⟩⟩
    have hcardB := (card_le_card hsubB).trans card_biUnion_le
    have hbi : ∑ w ∈ u₁ ∩ u₂, (B.filter fun t => w ∈ t).card ≤ 3 := by
      calc ∑ w ∈ u₁ ∩ u₂, (B.filter fun t => w ∈ t).card
          ≤ ∑ _w ∈ u₁ ∩ u₂, 3 := sum_le_sum fun w hw => by
            have hwnot : w ∉ a ∪ b := disjoint_left.mp hd1 (mem_inter.mp hw).1
            exact hdeg_le3 w (fun h => hwnot (mem_union_left _ h)) (fun h => hwnot (mem_union_right _ h))
        _ = (u₁ ∩ u₂).card * 3 := by simp
        _ ≤ 1 * 3 := Nat.mul_le_mul_right 3 (hlin u₁ (hAsub (mem_sdiff.mp hu₁).1) u₂ (hAsub (mem_sdiff.mp hu₂).1) hu12)
        _ = 3 := by decide
    rw [hB9] at hcardB; omega
  rcases hcase with ⟨h71, h72⟩ | ⟨h5, h9⟩ | ⟨h9, h5⟩
  · -- {7, 7}: 2 * 49 = 98 <= sum_{v in U} 2 * d1(v) * d2(v) <= 3 * 42 - 3 * |U| <= 96
    let U := H.biUnion id
    have hUge10 : 10 ≤ U.card := by
      by_contra! hU9
      have hp := sum_choose_two_triples_le hlin U
      have hsum : ∑ a ∈ H, (a ∩ U).card.choose 2 = 42 := by
        calc ∑ a ∈ H, (a ∩ U).card.choose 2
            = ∑ _a ∈ H, 3 := sum_congr rfl fun a ha => by
              have haU : a ⊆ U := fun x hx => mem_biUnion.mpr ⟨a, ha, hx⟩
              rw [inter_eq_left.mpr haU, h3 a ha]; rfl
          _ = 42 := by simp [hH14]
      rw [hsum] at hp
      have h36 : U.card.choose 2 ≤ 36 := by
        interval_cases h : U.card <;> decide
      omega
    have hdeg5 (v : Point) : deg H v ≤ 5 := by
      have := E19Wave5.vertex_deg_le (r := 3) H (fun a ha => (h3 a ha).ge) hlin v
      change deg H v * 2 ≤ 11 at this; omega
    have hsplit_deg (v : Point) : deg C₁ v + deg C₂ v ≤ deg H v := by
      have hsub : (C₁.filter fun a => v ∈ a) ∪ (C₂.filter fun a => v ∈ a) ⊆ H.filter fun a => v ∈ a :=
        union_subset (filter_subset_filter _ hC1sub) (filter_subset_filter _ hC2sub)
      have hdj : Disjoint (C₁.filter fun a => v ∈ a) (C₂.filter fun a => v ∈ a) :=
        disjoint_left.mpr fun a h1 h2 => disjoint_left.mp hdisj (mem_filter.mp h1).1 (mem_filter.mp h2).1
      rw [← card_union_of_disjoint hdj]
      exact card_le_card hsub
    have hprod : C₁.card * C₂.card = ∑ v ∈ U, deg C₁ v * deg C₂ v := by
      have hpair : (C₁ ×ˢ C₂).card = ∑ v ∈ U, ((C₁.filter fun a => v ∈ a) ×ˢ (C₂.filter fun b => v ∈ b)).card := by
        have hpw : (U : Set Point).PairwiseDisjoint
            (fun v => (C₁.filter fun a => v ∈ a) ×ˢ (C₂.filter fun b => v ∈ b)) := by
          intro x _ y _ hxy
          change Disjoint _ _
          rw [disjoint_left]; intro ⟨a, b⟩ h1 h2
          obtain ⟨ha1, hb1⟩ := mem_product.mp h1
          obtain ⟨ha2, hb2⟩ := mem_product.mp h2
          have hab := pair_eq_block hlin hxy (hC1sub (mem_filter.mp ha1).1) (hC2sub (mem_filter.mp hb1).1)
            (mem_filter.mp ha1).2 (mem_filter.mp ha2).2 (mem_filter.mp hb1).2 (mem_filter.mp hb2).2
          exact disjoint_left.mp hdisj (mem_filter.mp ha1).1 (hab ▸ (mem_filter.mp hb1).1)
        have hunion : U.biUnion (fun v => (C₁.filter fun a => v ∈ a) ×ˢ (C₂.filter fun b => v ∈ b)) = C₁ ×ˢ C₂ := by
          ext ⟨a, b⟩
          simp only [mem_biUnion, mem_product, mem_filter]
          constructor
          · rintro ⟨_, _, ⟨ha, _⟩, ⟨hb, _⟩⟩; exact ⟨ha, hb⟩
          · rintro ⟨ha, hb⟩
            obtain ⟨v, hv⟩ := hmeet a ha b hb
            exact ⟨v, mem_biUnion.mpr ⟨a, hC1sub ha, (mem_inter.mp hv).1⟩,
              ⟨ha, (mem_inter.mp hv).1⟩, ⟨hb, (mem_inter.mp hv).2⟩⟩
        rw [← hunion, card_biUnion hpw]
      rw [card_product] at hpair
      simpa only [card_product, deg] using hpair
    have hpt (v : Point) (hv : v ∈ U) : 2 * (deg C₁ v * deg C₂ v) + 3 ≤ 3 * deg H v := by
      have hpos : 1 ≤ deg H v := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv
        exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hva⟩⟩
      have h5 := hdeg5 v
      have hs := hsplit_deg v
      have h1 : deg C₁ v ≤ 5 := by omega
      have h2 : deg C₂ v ≤ 5 := by omega
      interval_cases h1v : deg C₁ v <;> interval_cases h2v : deg C₂ v <;> omega
    have hsum_le := sum_le_sum hpt
    rw [sum_add_distrib, ← mul_sum, ← hprod, sum_const, smul_eq_mul, ← mul_sum] at hsum_le
    have hsumH : ∑ v ∈ U, deg H v = 3 * H.card := by
      have h1 : ∑ v ∈ U, deg H v = ∑ v : Point, deg H v := by
        refine sum_subset (subset_univ _) fun v _ hv => ?_
        apply card_eq_zero.mpr; rw [eq_empty_iff_forall_notMem]
        intro a ha; exact hv (mem_biUnion.mpr ⟨a, (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩)
      rw [h1]
      have h2 : ∑ v : Point, deg H v = ∑ a ∈ H, a.card := by
        simp only [deg, card_filter]; rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_; rw [← card_filter]; congr 1; ext v; simp
      rw [h2]; calc ∑ a ∈ H, a.card = ∑ _a ∈ H, 3 := sum_congr rfl h3
        _ = 3 * H.card := by simp [mul_comm]
    rw [hsumH, h71, h72, hH14] at hsum_le
    omega
  · exact h59 C₁ C₂ hC1sub hC2sub hdisj h5 h9 hmeet hdisj1
  · exact h59 C₂ C₁ hC2sub hC1sub hdisj.symm h5 h9 (fun x hx y hy => by rw [inter_comm]; exact hmeet y hy x hx) hdisj2

set_option maxHeartbeats 1200000 in
private lemma no_tutte_violator_14_on_11 {T : Space} {v₀ : Point}
    (hT14 : T.card = 14) (h3T : ∀ a ∈ T, a.card = 3) (hlinT : Linear T) (hv₀ : ∀ a ∈ T, v₀ ∉ a)
    (H : Space) (hHT : H ⊆ T) :
    H.card + (disjGraph H).oddComponents.ncard ≤ 14 := by
  have h3 : ∀ a ∈ H, a.card = 3 := fun a ha => h3T a (hHT ha)
  have hlin : Linear H := fun a ha b hb => hlinT a (hHT ha) b (hHT hb)
  have hH14 : H.card ≤ 14 := hT14 ▸ card_le_card hHT
  let G := disjGraph H
  let Comp := G.ConnectedComponent
  have hcard_split : ∑ C : Comp, Fintype.card C.supp = H.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset ↑H))
      (t := (Finset.univ : Finset Comp)) (f := G.connectedComponentMk) (fun _ _ => Finset.mem_univ _)
    have hsum_eq : ∀ C : Comp,
        (Finset.univ.filter fun x : ↑H => G.connectedComponentMk x = C).card = Fintype.card C.supp := by
      intro C
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x1 _ x2 _ h; exact Subtype.mk.inj h
      · intro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    rw [Finset.card_univ, Fintype.card_coe] at hfib
    calc ∑ C : Comp, Fintype.card C.supp
        = ∑ C : Comp, (Finset.univ.filter fun x : ↑H => G.connectedComponentMk x = C).card :=
          Finset.sum_congr rfl fun C _ => (hsum_eq C).symm
      _ = H.card := hfib.symm
  have hodd_split : G.oddComponents.ncard = ∑ C : Comp, if Odd (Fintype.card C.supp) then 1 else 0 := by
    have hset : G.oddComponents =
        ((Finset.univ.filter (fun C : Comp => Odd (Fintype.card C.supp)) : Finset Comp) : Set Comp) := by
      ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  have hG_eq : G.oddComponents.ncard = (disjGraph H).oddComponents.ncard := rfl
  by_cases hH7 : H.card ≤ 7
  · have hodd_le_H : G.oddComponents.ncard ≤ H.card := by
      rw [hodd_split, ← hcard_split]
      refine Finset.sum_le_sum fun C _ => ?_
      split_ifs with hodd
      · exact hodd.pos
      · exact Nat.zero_le _
    rw [← hG_eq]; omega
  by_contra hgt
  have heven : Even (H.card + G.oddComponents.ncard) := by
    rw [← hcard_split, hodd_split, ← Finset.sum_add_distrib]
    refine Finset.sum_induction _ (fun n => Even n) (fun _ _ ha hb => ha.add hb) (⟨0, rfl⟩ : Even 0) ?_
    intro C _
    rcases Nat.even_or_odd (Fintype.card C.supp) with hev | hod
    · rw [if_neg (Nat.not_odd_iff_even.mpr hev), add_zero]; exact hev
    · rw [if_pos hod]; exact hod.add_odd odd_one
  have h16 : 16 ≤ H.card + G.oddComponents.ncard := by
    have h15 : 15 ≤ H.card + G.oddComponents.ncard := by rw [hG_eq]; omega
    rcases heven with ⟨m, hm⟩; omega
  let cFin (C : Comp) : Space :=
    (Finset.univ.filter fun x : ↑H => G.connectedComponentMk x = C).image Subtype.val
  have hcFin_card : ∀ C : Comp, (cFin C).card = Fintype.card C.supp := by
    intro C; rw [Finset.card_image_of_injective _ Subtype.val_injective]
    refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x1 _ x2 _ h; exact Subtype.mk.inj h
    · intro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hcFin_sub : ∀ C : Comp, cFin C ⊆ H := fun C b hb => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb; exact x.2
  have hcFin_disj : ∀ C1 C2 : Comp, C1 ≠ C2 → Disjoint (cFin C1) (cFin C2) := by
    intro C1 C2 hne; rw [Finset.disjoint_left]; intro b hb1 hb2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb1
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hb2
    have hxy : x = y := Subtype.ext heq.symm
    exact hne ((Finset.mem_filter.mp hx).2.symm.trans (hxy ▸ (Finset.mem_filter.mp hy).2))
  have hcFin_meet : ∀ C1 C2 : Comp, C1 ≠ C2 → ∀ a ∈ cFin C1, ∀ b ∈ cFin C2, (a ∩ b).Nonempty := by
    intro C1 C2 hne a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hxC1 := (Finset.mem_filter.mp hx).2; have hyC2 := (Finset.mem_filter.mp hy).2
    have hxy_ne : x ≠ y := fun h => hne (hxC1 ▸ hyC2 ▸ h ▸ rfl)
    by_contra hdisj
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hdisj
    have hadj : G.Adj x y := (disjGraph_adj x y).mpr ⟨hxy_ne, hdisj⟩
    exact hne (hxC1.symm.trans ((SimpleGraph.ConnectedComponent.sound
      ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩).trans hyC2))
  let oddComps := Finset.univ.filter fun C : Comp => Odd (cFin C).card
  have hodd_card : oddComps.card = G.oddComponents.ncard := by
    rw [hodd_split, Finset.card_filter]
    refine Finset.sum_congr rfl fun C _ => by rw [hcFin_card]
  have hdeg (v : Point) : (H.filter fun b => v ∈ b).card ≤ 5 := by
    have := E19Wave5.vertex_deg_le (r := 3) H (fun a ha => (h3 a ha).ge) hlin v
    change (H.filter fun b => v ∈ b).card * 2 ≤ 11 at this; omega
  have hsingle (C : Comp) (hC : (cFin C).card = 1) (d : ℕ)
      (hd : ∀ v, (H.filter fun b => v ∈ b).card ≤ d) : H.card - 1 ≤ 3 * (d - 1) := by
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (cFin C).card)
    have hbH := hcFin_sub C hb
    have hmeet : ∀ a ∈ H.erase b, (b ∩ a).Nonempty := by
      intro a ha
      let A : ↑H := ⟨a, mem_of_mem_erase ha⟩
      have haC : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      have hne : C ≠ G.connectedComponentMk A := by
        intro heq
        have hsub : ({a, b} : Space) ⊆ cFin C := by
          rw [heq] at hb ⊢; exact insert_subset_iff.mpr ⟨haC, singleton_subset_iff.mpr hb⟩
        have := card_le_card hsub; rw [card_pair (mem_erase.mp ha).1, hC] at this; omega
      exact hcFin_meet C _ hne b hb a haC
    have heq : (H.erase b).filter (fun a => (b ∩ a).Nonempty) = H.erase b := filter_true_of_mem hmeet
    have hcount := block_inter_deg_eq hlin hbH
    rw [heq, card_erase_of_mem hbH] at hcount
    calc H.card - 1 = ∑ v ∈ b, ((H.filter fun a => v ∈ a).card - 1) := hcount
      _ ≤ ∑ _v ∈ b, (d - 1) := sum_le_sum fun v _ => Nat.sub_le_sub_right (hd v) 1
      _ = 3 * (d - 1) := by simp [h3 b hbH]
  have hlarge (d : ℕ) (hd : ∀ C ∈ oddComps, d ≤ (cFin C).card) : d * oddComps.card ≤ H.card := by
    calc d * oddComps.card = ∑ _C ∈ oddComps, d := by simp [mul_comm]
      _ ≤ ∑ C ∈ oddComps, (cFin C).card := sum_le_sum hd
      _ ≤ ∑ C : Comp, (cFin C).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
      _ = H.card := by simpa only [hcFin_card] using hcard_split
  have hodd3 (C : Comp) (hC : C ∈ oddComps) (hn : (cFin C).card ≠ 1) : 3 ≤ (cFin C).card := by
    obtain ⟨i, hi⟩ := (mem_filter.mp hC).2; omega
  have houtside (C : Comp) (hn : 1 < (cFin C).card) : H.card - (cFin C).card ≤ 9 := by
    have : Nontrivial C.supp := Fintype.one_lt_card_iff_nontrivial.mp (by rwa [hcFin_card] at hn)
    obtain ⟨a, ha⟩ := C.nonempty_supp
    obtain ⟨b, hab⟩ := C.connected_toSimpleGraph.preconnected.exists_adj_of_nontrivial ⟨a, ha⟩
    change G.Adj a b.1 at hab
    have hbound := E19Wave5.adj_card_mul_ge_outside H hlin C (A := ⟨a, ha⟩) (B := b) hab
    change H.card - Fintype.card C.supp ≤ a.1.card * b.1.1.card at hbound
    rw [← hcFin_card C, h3 a.1 a.2, h3 b.1.1 b.1.2] at hbound; exact hbound
  -- Case 1: H.card <= 12
  by_cases hH12 : H.card ≤ 12
  · have hncomp : 4 ≤ Fintype.card Comp := by
      have := card_le_card (subset_univ oddComps); rw [card_univ, hodd_card] at this; omega
    have hdeg3 (v : Point) : (H.filter fun b => v ∈ b).card ≤ 3 := by
      by_contra hv
      let star := H.filter fun b => v ∈ b
      have hstar (B : Block) (hBH : B ∈ H) (hvB : v ∉ B) (S : Space) (hS : S ⊆ star)
          (hm : ∀ a ∈ S, (a ∩ B).Nonempty) : S.card ≤ (B ∩ S.biUnion id).card := by
        choose p hp using hm
        let f : S → ↑(B ∩ S.biUnion id) := fun a => ⟨p a.1 a.2, mem_inter.mpr
          ⟨(mem_inter.mp (hp a.1 a.2)).2, mem_biUnion.mpr ⟨a.1, a.2, (mem_inter.mp (hp a.1 a.2)).1⟩⟩⟩
        have hf : Function.Injective f := by
          intro a b hab; apply Subtype.ext
          have heq : p a.1 a.2 = p b.1 b.2 := congrArg Subtype.val hab
          have hva := (mem_filter.mp (hS a.2)).2; have hvb := (mem_filter.mp (hS b.2)).2
          have hpa := mem_inter.mp (hp a.1 a.2); have hpb := mem_inter.mp (hp b.1 b.2)
          exact pair_eq_block hlin (fun h : p a.1 a.2 = v => hvB (h ▸ hpa.2))
            (mem_filter.mp (hS a.2)).1 (mem_filter.mp (hS b.2)).1 hpa.1 hva (heq ▸ hpb.1) hvb
        simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
      have hhit (C : Comp) : ∃ a ∈ cFin C, v ∈ a := by
        by_contra hC
        obtain ⟨B, hB⟩ := C.nonempty_supp
        have hBC : B.1 ∈ cFin C := mem_image.mpr ⟨B, mem_filter.mpr ⟨mem_univ _, hB⟩, rfl⟩
        have hvB : v ∉ B.1 := fun h => hC ⟨_, hBC, h⟩
        have hm (a : Block) (ha : a ∈ star) : (a ∩ B.1).Nonempty := by
          let A : ↑H := ⟨a, (mem_filter.mp ha).1⟩
          have hAC : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
          exact hcFin_meet _ C (fun heq => hC ⟨a, heq ▸ hAC, (mem_filter.mp ha).2⟩) a hAC B.1 hBC
        have := (hstar B.1 B.2 hvB star (Subset.refl _) hm).trans (card_le_card inter_subset_left)
        rw [h3 B.1 B.2] at this; exact hv this
      have hcover (B : Block) (hBH : B ∈ H) (hvB : v ∉ B) :
          Fintype.card Comp ≤ 4 ∧ (star \ cFin (G.connectedComponentMk (⟨B, hBH⟩ : ↑H))).card = 3 ∧
            B ⊆ (star \ cFin (G.connectedComponentMk (⟨B, hBH⟩ : ↑H))).biUnion id := by
        let C₀ : Comp := G.connectedComponentMk (⟨B, hBH⟩ : ↑H)
        have hBC : B ∈ cFin C₀ := mem_image.mpr ⟨⟨B, hBH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        let other := (univ : Finset Comp).erase C₀
        let S := star \ cFin C₀
        have chooseStar (C : other) : ∃ a ∈ S, a ∈ cFin C.1 := by
          obtain ⟨a, haC, hva⟩ := hhit C.1; have hn := (mem_erase.mp C.2).1
          exact ⟨a, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hcFin_sub _ haC, hva⟩,
            fun ha₀ => disjoint_left.mp (hcFin_disj _ _ hn) haC ha₀⟩, haC⟩
        let f : other → S := fun C => ⟨(chooseStar C).choose, (chooseStar C).choose_spec.1⟩
        have hf : Function.Injective f := by
          intro C D heq; apply Subtype.ext; by_contra hn
          have he : (chooseStar C).choose = (chooseStar D).choose := congrArg Subtype.val heq
          exact disjoint_left.mp (hcFin_disj _ _ hn) (chooseStar C).choose_spec.2 (he ▸ (chooseStar D).choose_spec.2)
        have hother : other.card ≤ S.card := by simpa using Fintype.card_le_of_injective f hf
        have hother_card : other.card = Fintype.card Comp - 1 := by
          change ((univ : Finset Comp).erase C₀).card = _; rw [card_erase_of_mem (mem_univ C₀), card_univ]
        have hm (a : Block) (ha : a ∈ S) : (a ∩ B).Nonempty := by
          obtain ⟨haS, ha₀⟩ := mem_sdiff.mp ha
          let A : ↑H := ⟨a, (mem_filter.mp haS).1⟩
          have hAC : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
          exact hcFin_meet _ _ (fun h : G.connectedComponentMk A = C₀ => ha₀ (h ▸ hAC)) a hAC B hBC
        have hS := hstar B hBH hvB S sdiff_subset hm
        have hsub : B ∩ S.biUnion id ⊆ B := inter_subset_left
        have hcap := card_le_card hsub
        rw [h3 B hBH] at hcap
        have hs_eq : B ∩ S.biUnion id = B := eq_of_subset_of_card_le hsub (by rw [h3 B hBH]; omega)
        exact ⟨by omega, by change S.card = 3; omega, fun p hp => (mem_inter.mp (hs_eq.symm ▸ hp)).2⟩
      obtain ⟨B₀, hB₀⟩ : (H \ star).Nonempty := by
        apply card_pos.mp
        have hc := card_sdiff_add_card_eq_card (show star ⊆ H from filter_subset _ _)
        have := hdeg v; change star.card ≤ 5 at this; omega
      obtain ⟨hB₀H, hB₀n⟩ := mem_sdiff.mp hB₀
      have hvB₀ : v ∉ B₀ := fun h => hB₀n (mem_filter.mpr ⟨hB₀H, h⟩)
      have hcomp4 := (hcover B₀ hB₀H hvB₀).1
      have hH12eq : H.card = 12 := by
        have hcard := card_le_card (subset_univ oddComps); rw [card_univ, hodd_card] at hcard; omega
      have hstar5 : star.card ≤ 5 := hdeg v
      by_cases hst4 : star.card = 4
      · -- All blocks of H lie inside star.biUnion id (size <= 9), contradicting no_12_on_9_inside_14!
        have hsubW : H.biUnion id ⊆ insert v (star.biUnion fun a => a.erase v) := by
          intro p hp
          by_cases hpv : p = v
          · exact mem_insert.mpr (Or.inl hpv)
          obtain ⟨a, ha, hpa⟩ := mem_biUnion.mp hp
          have hpa' : p ∈ star.biUnion id := by
            by_cases hva : v ∈ a
            · exact mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨ha, hva⟩, hpa⟩
            · have hsub' := (hcover a ha hva).2.2 hpa
              obtain ⟨b, hb, hpb⟩ := mem_biUnion.mp hsub'
              exact mem_biUnion.mpr ⟨b, (mem_sdiff.mp hb).1, hpb⟩
          obtain ⟨b, hb, hpb⟩ := mem_biUnion.mp hpa'
          exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨b, hb, mem_erase.mpr ⟨hpv, hpb⟩⟩))
        have hW9 : (insert v (star.biUnion fun a => a.erase v)).card ≤ 9 := by
          refine (card_insert_le _ _).trans ?_
          have hstar2 : (star.biUnion fun a => a.erase v).card ≤ 2 * star.card := by
            refine card_biUnion_le.trans ?_
            rw [mul_comm, ← smul_eq_mul, ← sum_const]
            exact sum_le_sum fun a ha => by rw [card_erase_of_mem (mem_filter.mp ha).2, h3 a (mem_filter.mp ha).1]
          omega
        exact no_12_on_9_inside_14 (by omega) hHT hH12eq h3T hlinT hv₀ hsubW hW9
      · -- star.card = 5: every B ∈ H \ star sits in a comp C₀ with |star ∩ C₀| = 2,
        -- so ALL 7 blocks of H \ star live in ONE comp C₀ and inside the 6-set (star \ C₀).biUnion (erase v)!
        have hst5 : star.card = 5 := by change ¬ star.card ≤ 3 at hv; omega
        let C₀ : Comp := G.connectedComponentMk (⟨B₀, hB₀H⟩ : ↑H)
        let S₀ := star \ cFin C₀
        have hS₀3 : S₀.card = 3 := (hcover B₀ hB₀H hvB₀).2.1
        have hC₀_star : (star ∩ cFin C₀).card = 2 := by
          have := card_sdiff_add_card_inter star (cFin C₀); change S₀.card + _ = star.card at this; omega
        have hall_in_C₀ : ∀ B (hB : B ∈ H \ star), G.connectedComponentMk (⟨B, (mem_sdiff.mp hB).1⟩ : ↑H) = C₀ := by
          intro B hB
          obtain ⟨hBH, hBn⟩ := mem_sdiff.mp hB
          have hvB : v ∉ B := fun h => hBn (mem_filter.mpr ⟨hBH, h⟩)
          let CB : Comp := G.connectedComponentMk (⟨B, hBH⟩ : ↑H)
          by_contra hne
          have hSB : (star \ cFin CB).card = 3 := (hcover B hBH hvB).2.1
          have hCB_star : (star ∩ cFin CB).card = 2 := by
            have := card_sdiff_add_card_inter star (cFin CB); omega
          have hsum_star : ∑ C : Comp, (star ∩ cFin C).card = star.card := by
            have hpw : ((univ : Finset Comp) : Set Comp).PairwiseDisjoint (fun C => star ∩ cFin C) := fun C1 _ C2 _ h12 =>
              disjoint_left.mpr fun a h1 h2 => disjoint_left.mp (hcFin_disj C1 C2 h12) (mem_inter.mp h1).2 (mem_inter.mp h2).2
            have hun : (univ : Finset Comp).biUnion (fun C => star ∩ cFin C) = star := by
              ext a; simp only [mem_biUnion, mem_univ, true_and, mem_inter]
              constructor
              · rintro ⟨_, ha, _⟩; exact ha
              · intro ha; exact ⟨G.connectedComponentMk ⟨a, (mem_filter.mp ha).1⟩, ha,
                  mem_image.mpr ⟨⟨a, (mem_filter.mp ha).1⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩⟩
            calc ∑ C : Comp, (star ∩ cFin C).card
                = ((univ : Finset Comp).biUnion fun C => star ∩ cFin C).card := (card_biUnion hpw).symm
              _ = star.card := by rw [hun]
          have hge1 : ∀ C : Comp, 1 ≤ (star ∩ cFin C).card := fun C => by
            obtain ⟨a, haC, hva⟩ := hhit C
            exact card_pos.mpr ⟨a, mem_inter.mpr ⟨mem_filter.mpr ⟨hcFin_sub C haC, hva⟩, haC⟩⟩
          have h2others : ((univ : Finset Comp) \ {C₀, CB}).card = Fintype.card Comp - 2 := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair (Ne.symm hne)]
          have hsum_ge : 2 + 2 + ((univ : Finset Comp) \ {C₀, CB}).card ≤ ∑ C : Comp, (star ∩ cFin C).card := by
            have hsplit : ∑ C : Comp, (star ∩ cFin C).card =
                (∑ C ∈ ({C₀, CB} : Finset Comp), (star ∩ cFin C).card) +
                ∑ C ∈ (univ : Finset Comp) \ {C₀, CB}, (star ∩ cFin C).card := by
              rw [← sum_union (disjoint_sdiff)]
              congr 1; ext C; simp
            rw [hsplit, sum_pair (Ne.symm hne), hC₀_star, hCB_star]
            have hrest : ((univ : Finset Comp) \ {C₀, CB}).card ≤
                ∑ C ∈ (univ : Finset Comp) \ {C₀, CB}, (star ∩ cFin C).card := by
              calc ((univ : Finset Comp) \ {C₀, CB}).card = ∑ _C ∈ (univ : Finset Comp) \ {C₀, CB}, 1 := by simp
                _ ≤ _ := sum_le_sum fun C _ => hge1 C
            omega
          omega
        let U₆ := S₀.biUnion fun a => a.erase v
        have hU₆_card : U₆.card ≤ 6 := by
          refine card_biUnion_le.trans (le_of_eq ?_)
          calc ∑ a ∈ S₀, (a.erase v).card = ∑ _a ∈ S₀, 2 := sum_congr rfl fun a ha => by
                have has := (mem_sdiff.mp ha).1
                rw [card_erase_of_mem (mem_filter.mp has).2, h3 a (mem_filter.mp has).1]
            _ = 6 := by simp [hS₀3]
        have hsubU₆ : (H \ star).biUnion id ⊆ U₆ := by
          intro p hp
          obtain ⟨B, hB, hpB⟩ := mem_biUnion.mp hp
          obtain ⟨hBH, hBn⟩ := mem_sdiff.mp hB
          have hvB : v ∉ B := fun h => hBn (mem_filter.mpr ⟨hBH, h⟩)
          have hCeq : G.connectedComponentMk (⟨B, hBH⟩ : ↑H) = C₀ := hall_in_C₀ B hB
          have hpS := (hcover B hBH hvB).2.2 hpB
          rw [hCeq] at hpS
          obtain ⟨a, haS₀, hpa⟩ := mem_biUnion.mp hpS
          exact mem_biUnion.mpr ⟨a, haS₀, mem_erase.mpr ⟨fun h => hvB (h ▸ hpB), hpa⟩⟩
        have h7 : (H \ star).card = 7 := by
          rw [card_sdiff_of_subset (filter_subset _ _), hH12eq, hst5]
        have hle4 := six_pts_le_four_triples (fun a ha => h3 a (mem_sdiff.mp ha).1)
          (fun a ha b hb => hlin a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1) hU₆_card hsubU₆
        omega
    have h3odd := hlarge 3 fun C hC => hodd3 C hC (fun hn => by have := hsingle C hn 3 hdeg3; omega)
    by_cases h11 : H.card ≤ 11
    · omega
    have hH12eq : H.card = 12 := by omega
    have h5odd := hlarge 5 fun C hC => by
      have hthree := hodd3 C hC (fun hn => by have := hsingle C hn 3 hdeg3; omega)
      by_contra! hsmall
      obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (cFin C).card)
      have hbH := hcFin_sub C hb
      have hs : H \ cFin C ⊆ (H.erase b).filter (fun a => (b ∩ a).Nonempty) := by
        intro a ha; obtain ⟨haH, haC⟩ := mem_sdiff.mp ha
        let A : ↑H := ⟨a, haH⟩
        have hAmem : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => haC (h.symm ▸ hb), haH⟩,
          hcFin_meet _ _ (fun h => haC (by rw [h]; exact hAmem)) _ hb _ hAmem⟩
      have hcount := block_inter_deg_eq hlin hbH
      have hbound : ∑ v ∈ b, ((H.filter fun a => v ∈ a).card - 1) ≤ 6 := by
        calc _ ≤ ∑ _v ∈ b, 2 := sum_le_sum fun v _ => by have := hdeg3 v; omega
          _ = 6 := by simp [h3 b hbH]
      have hn := card_le_card hs; rw [hcount, card_sdiff_of_subset (hcFin_sub C)] at hn
      have := hn.trans hbound; omega
    omega
  -- Case 2: H.card = 13 or H.card = 14
  by_cases hH13 : H.card = 13
  · -- H.card = 13, oddComps.card >= 3!
    have hodd3ge : 3 ≤ oddComps.card := by omega
    have hnon_ge5 (C : Comp) (hC : C ∈ oddComps) (hn : (cFin C).card ≠ 1) : 5 ≤ (cFin C).card := by
      have h3c := hodd3 C hC hn
      have hout := houtside C (by omega)
      obtain ⟨k, hk⟩ := (mem_filter.mp hC).2
      omega
    -- At most 1 singleton component at H.card = 13!
    let singles := oddComps.filter fun C => (cFin C).card = 1
    have hsing_le1 : singles.card ≤ 1 := by
      by_contra! h2
      obtain ⟨C₁, hC₁, C₂, hC₂, hne⟩ := one_lt_card.mp h2
      have h1_card : (cFin C₁).card = 1 := (mem_filter.mp hC₁).2
      have h2_card : (cFin C₂).card = 1 := (mem_filter.mp hC₂).2
      obtain ⟨b₁, hb₁⟩ := card_eq_one.mp h1_card
      obtain ⟨b₂, hb₂⟩ := card_eq_one.mp h2_card
      have hb₁C : b₁ ∈ cFin C₁ := hb₁ ▸ mem_singleton_self _
      have hb₂C : b₂ ∈ cFin C₂ := hb₂ ▸ mem_singleton_self _
      have hb₁H : b₁ ∈ H := hcFin_sub C₁ hb₁C
      have hb₂H : b₂ ∈ H := hcFin_sub C₂ hb₂C
      have hb12_ne : b₁ ≠ b₂ := fun h => disjoint_left.mp (hcFin_disj C₁ C₂ hne) hb₁C (h ▸ hb₂C)
      -- Every vertex of b₁ has deg_H = 5 (since b₁ meets all 12 other triples)
      have hb₁_deg5 (v : Point) (hv : v ∈ b₁) : (H.filter fun a => v ∈ a).card = 5 := by
        have hmeet : ∀ a ∈ H.erase b₁, (b₁ ∩ a).Nonempty := by
          intro a ha
          let A : ↑H := ⟨a, mem_of_mem_erase ha⟩
          have haC : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
          have hCne : C₁ ≠ G.connectedComponentMk A := fun h => by
            rw [← h, hb₁, mem_singleton] at haC; exact (mem_erase.mp ha).1 haC
          exact hcFin_meet C₁ _ hCne b₁ hb₁C a haC
        have hcnt := block_inter_deg_eq hlin hb₁H
        rw [filter_true_of_mem hmeet, card_erase_of_mem hb₁H, hH13] at hcnt
        by_contra hne5
        have hlt : (H.filter fun a => v ∈ a).card - 1 ≤ 3 := by have := hdeg v; omega
        have hsum_le : ∑ w ∈ b₁, ((H.filter fun a => w ∈ a).card - 1) ≤ 11 := by
          rw [← sum_erase_add _ _ hv]
          have hrest : ∑ w ∈ b₁.erase v, ((H.filter fun a => w ∈ a).card - 1) ≤ 8 := by
            calc _ ≤ ∑ _w ∈ b₁.erase v, 4 := sum_le_sum fun w _ => by have := hdeg w; omega
              _ = 8 := by rw [sum_const, card_erase_of_mem hv, h3 b₁ hb₁H]; decide
          omega
        omega
      -- Pick u ∈ b₁ \ b₂: u has 4 triples in H \ {b₁}, all ≠ b₂, each meeting b₂ \ {x} (size 2)!
      have hb12_inter : (b₁ ∩ b₂).card = 1 := by
        have h1 : 1 ≤ (b₁ ∩ b₂).card := card_pos.mpr (hcFin_meet C₁ C₂ hne b₁ hb₁C b₂ hb₂C)
        have hle := hlin b₁ hb₁H b₂ hb₂H hb12_ne; omega
      have hdiff_pos : 0 < (b₁ \ b₂).card := by
        have := card_sdiff_add_card_inter b₁ b₂; rw [h3 b₁ hb₁H, hb12_inter] at this; omega
      obtain ⟨u, hu⟩ := card_pos.mp hdiff_pos
      obtain ⟨hub₁, hunotb₂⟩ := mem_sdiff.mp hu
      let Su := (H.filter fun a => u ∈ a).erase b₁
      have hSu4 : Su.card = 4 := by
        rw [card_erase_of_mem (mem_filter.mpr ⟨hb₁H, hub₁⟩), hb₁_deg5 u hub₁]
      -- Every a ∈ Su is ≠ b₂ (since u ∉ b₂) and meets b₂ at a point of b₂ \ b₁ (size 2)!
      have hpick : ∀ a ∈ Su, ∃ w ∈ b₂ \ b₁, w ∈ a := by
        intro a ha
        obtain ⟨hab₁, haF⟩ := mem_erase.mp ha
        obtain ⟨haH, hua⟩ := mem_filter.mp haF
        have hab₂ : a ≠ b₂ := fun h => hunotb₂ (h ▸ hua)
        let A : ↑H := ⟨a, haH⟩
        have haC : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        have hCne : C₂ ≠ G.connectedComponentMk A := fun h => by
          rw [← h, hb₂, mem_singleton] at haC; exact hab₂ haC
        obtain ⟨w, hw⟩ := hcFin_meet C₂ _ hCne b₂ hb₂C a haC
        obtain ⟨hwb₂, hwa⟩ := mem_inter.mp hw
        have hwnotb₁ : w ∉ b₁ := fun hwb₁ => by
          have hwu : w ≠ u := fun h => hunotb₂ (h ▸ hwb₂)
          exact hab₁ (pair_eq_block hlin hwu haH hb₁H hwa hua hwb₁ hub₁)
        exact ⟨w, mem_sdiff.mpr ⟨hwb₂, hwnotb₁⟩, hwa⟩
      choose g hg using hpick
      let fn : Su → ↑(b₂ \ b₁) := fun a => ⟨g a.1 a.2, (hg a.1 a.2).1⟩
      have hinj : Function.Injective fn := by
        intro a1 a2 heq; apply Subtype.ext
        have hge : g a1.1 a1.2 = g a2.1 a2.2 := congrArg Subtype.val heq
        have hne_u : g a1.1 a1.2 ≠ u := fun h => hunotb₂ (h ▸ (mem_sdiff.mp (hg a1.1 a1.2).1).1)
        exact pair_eq_block hlin hne_u (mem_filter.mp (mem_erase.mp a1.2).2).1
          (mem_filter.mp (mem_erase.mp a2.2).2).1
          (hg a1.1 a1.2).2 (mem_filter.mp (mem_erase.mp a1.2).2).2
          (hge ▸ (hg a2.1 a2.2).2) (mem_filter.mp (mem_erase.mp a2.2).2).2
      have hle := Fintype.card_le_of_injective fn hinj
      have hb2_diff : (b₂ \ b₁).card = 2 := by
        have := card_sdiff_add_card_inter b₂ b₁; rw [inter_comm, hb12_inter, h3 b₂ hb₂H] at this; omega
      simp only [Fintype.card_coe, hSu4, hb2_diff] at hle; omega
    -- Now singles.card <= 1, and every non-singleton odd comp has size >= 5!
    -- Since oddComps.card >= 3 and H.card = 13:
    -- singles.card = 1 and oddComps \ singles has 2 comps C₁, C₂ with sizes 5 and 7 (sum 12)!
    let nonSing := oddComps \ singles
    have hns_card : nonSing.card + singles.card = oddComps.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have hsum_odd : ∑ C ∈ oddComps, (cFin C).card ≤ 13 := by
      calc ∑ C ∈ oddComps, (cFin C).card ≤ ∑ C : Comp, (cFin C).card :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
        _ = 13 := by simpa only [hcFin_card, hH13] using hcard_split
    have hns_ge5 : ∀ C ∈ nonSing, 5 ≤ (cFin C).card := fun C hC =>
      hnon_ge5 C (mem_sdiff.mp hC).1 (fun h => (mem_sdiff.mp hC).2 (mem_filter.mpr ⟨(mem_sdiff.mp hC).1, h⟩))
    have hns_sum : 5 * nonSing.card ≤ ∑ C ∈ nonSing, (cFin C).card := by
      calc 5 * nonSing.card = ∑ _C ∈ nonSing, 5 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum hns_ge5
    have hns_le13 : ∑ C ∈ nonSing, (cFin C).card ≤ 13 :=
      (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => Nat.zero_le _).trans hsum_odd
    have hsing1 : singles.card = 1 := by omega
    have hns2 : nonSing.card = 2 := by omega
    obtain ⟨Cs, hCs⟩ := card_eq_one.mp hsing1
    obtain ⟨C₁, C₂, hC12, hns_eq⟩ := card_eq_two.mp hns2
    have hCs_mem : Cs ∈ singles := hCs ▸ mem_singleton_self _
    have hC1_mem : C₁ ∈ nonSing := hns_eq ▸ mem_insert_self _ _
    have hC2_mem : C₂ ∈ nonSing := hns_eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hCs_ne_C1 : Cs ≠ C₁ := fun h => (mem_sdiff.mp hC1_mem).2 (h ▸ hCs_mem)
    have hCs_ne_C2 : Cs ≠ C₂ := fun h => (mem_sdiff.mp hC2_mem).2 (h ▸ hCs_mem)
    obtain ⟨b, hb⟩ := card_eq_one.mp (mem_filter.mp hCs_mem).2
    have hbC : b ∈ cFin Cs := hb ▸ mem_singleton_self _
    have hbH : b ∈ H := hcFin_sub Cs hbC
    have hsum12 : (cFin C₁).card + (cFin C₂).card ≤ 12 := by
      have hsub3 : ({Cs, C₁, C₂} : Finset Comp) ⊆ oddComps := by
        intro C hC; simp only [mem_insert, mem_singleton] at hC
        rcases hC with rfl | rfl | rfl
        · exact (mem_filter.mp hCs_mem).1
        · exact (mem_sdiff.mp hC1_mem).1
        · exact (mem_sdiff.mp hC2_mem).1
      have hs3 := (sum_le_sum_of_subset_of_nonneg hsub3 fun _ _ _ => Nat.zero_le _).trans hsum_odd
      rw [sum_insert (by simp [hCs_ne_C1, hCs_ne_C2]), sum_pair hC12, (mem_filter.mp hCs_mem).2] at hs3
      omega
    have hC1_ge5 := hns_ge5 C₁ hC1_mem
    have hC2_ge5 := hns_ge5 C₂ hC2_mem
    -- Wait: C₁ and C₂ are both odd and >= 5 and sum <= 12, so could be (5, 5) or (5, 7) or (7, 5)!
    -- Wait: if (5, 5), then 1 + 5 + 5 = 11, leaving an EVEN component of size 2 — impossible since houtside gives 13 - 2 = 11 <= 9!
    have hno_even : (cFin C₁).card + (cFin C₂).card = 12 := by
      by_contra hlt
      have hex : ∃ Ce : Comp, Ce ∉ ({Cs, C₁, C₂} : Finset Comp) := by
        by_contra! hall
        have hun : (univ : Finset Comp) = {Cs, C₁, C₂} := by ext C; simp [hall C]
        have htot : ∑ C : Comp, (cFin C).card = 13 := by simpa only [hcFin_card, hH13] using hcard_split
        rw [hun, sum_insert (by simp [hCs_ne_C1, hCs_ne_C2]), sum_pair hC12, (mem_filter.mp hCs_mem).2] at htot
        omega
      obtain ⟨Ce, hCe⟩ := hex
      have hCe_pos : 1 ≤ (cFin Ce).card := by
        rw [hcFin_card]; exact Fintype.card_pos_iff.mpr Ce.nonempty_supp.coe_sort
      have hCe_even : Even (cFin Ce).card := by
        by_contra hne
        have hodd : Ce ∈ oddComps := mem_filter.mpr ⟨mem_univ _, Nat.not_even_iff_odd.mp hne⟩
        have : oddComps = {Cs, C₁, C₂} := by
          ext C; simp only [mem_insert, mem_singleton]
          constructor
          · intro hC
            by_cases hsC : C ∈ singles
            · left; exact mem_singleton.mp (hCs ▸ hsC)
            · right
              have hmem : C ∈ nonSing := mem_sdiff.mpr ⟨hC, hsC⟩
              rw [hns_eq] at hmem; simpa [mem_insert, mem_singleton] using hmem
          · rintro (rfl | rfl | rfl)
            · exact (mem_filter.mp hCs_mem).1
            · exact (mem_sdiff.mp hC1_mem).1
            · exact (mem_sdiff.mp hC2_mem).1
        rw [this] at hodd; exact hCe hodd
      have hCe_ge2 : 2 ≤ (cFin Ce).card := by obtain ⟨k, hk⟩ := hCe_even; omega
      have hCe_out := houtside Ce (by omega)
      have hsub4 : ({Ce, Cs, C₁, C₂} : Finset Comp) ⊆ univ := subset_univ _
      have hs4 : ∑ C ∈ ({Ce, Cs, C₁, C₂} : Finset Comp), (cFin C).card ≤ 13 := by
        calc _ ≤ ∑ C : Comp, (cFin C).card := sum_le_sum_of_subset_of_nonneg hsub4 fun _ _ _ => Nat.zero_le _
          _ = 13 := by simpa only [hcFin_card, hH13] using hcard_split
      rw [sum_insert hCe, sum_insert (by simp [hCs_ne_C1, hCs_ne_C2]), sum_pair hC12, (mem_filter.mp hCs_mem).2] at hs4
      omega
    -- Now one of C₁, C₂ has size 7 and the other has size 5!
    -- Show: for ANY pair of non-singleton comps (A, B) with A != B, Cs != A, Cs != B: |B| <= 6!
    have hle6 (A B : Comp) (hAB : A ≠ B) (hCsA : Cs ≠ A) (hCsB : Cs ≠ B) (hAgt : 1 < (cFin A).card) :
        (cFin B).card ≤ 6 := by
      obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := two_disjoint_of_comp_gt_one A hAgt
      have hsubB : cFin B ⊆ b.biUnion (fun v => (cFin B).filter fun t => v ∈ t) := by
        intro t ht
        obtain ⟨v, hv⟩ := hcFin_meet Cs B hCsB b hbC t ht
        exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).1, mem_filter.mpr ⟨ht, (mem_inter.mp hv).2⟩⟩
      have hdeg2 (v : Point) (hv : v ∈ b) : ((cFin B).filter fun t => v ∈ t).card ≤ 2 := by
        have hex_miss : ∃ a ∈ cFin A, v ∉ a := by
          by_cases hv1 : v ∈ a₁
          · exact ⟨a₂, ha₂, disjoint_left.mp ha12 hv1⟩
          · exact ⟨a₁, ha₁, hv1⟩
        obtain ⟨a, haA, hva⟩ := hex_miss
        have hab_inter : 1 ≤ (a ∩ b).card := card_pos.mpr (by rw [inter_comm]; exact hcFin_meet Cs A hCsA b hbC a haA)
        have ha_sdiff : (a \ b).card ≤ 2 := by
          have := card_sdiff_add_card_inter a b; rw [h3 a (hcFin_sub A haA)] at this; omega
        let S := (cFin B).filter fun t => v ∈ t
        have hpick : ∀ t ∈ S, ∃ w ∈ a \ b, w ∈ t := by
          intro t ht
          obtain ⟨htB, hvt⟩ := mem_filter.mp ht
          obtain ⟨w, hw⟩ := hcFin_meet A B hAB a haA t htB
          obtain ⟨hwa, hwt⟩ := mem_inter.mp hw
          have hwnotb : w ∉ b := fun hwb => by
            have hwv : w ≠ v := fun h => hva (h ▸ hwa)
            have ht_eq := pair_eq_block hlin hwv (hcFin_sub B htB) hbH hwt hvt hwb hv
            exact disjoint_left.mp (hcFin_disj Cs B hCsB) hbC (ht_eq ▸ htB)
          exact ⟨w, mem_sdiff.mpr ⟨hwa, hwnotb⟩, hwt⟩
        choose g hg using hpick
        let fn : S → ↑(a \ b) := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
        have hinj : Function.Injective fn := by
          intro t1 t2 heq; apply Subtype.ext
          have hge : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
          have hwv : g t1.1 t1.2 ≠ v := fun h => hva (h ▸ (mem_sdiff.mp (hg t1.1 t1.2).1).1)
          exact pair_eq_block hlin hwv (hcFin_sub B (mem_filter.mp t1.2).1) (hcFin_sub B (mem_filter.mp t2.2).1)
            (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2 (hge ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2
        have hle := Fintype.card_le_of_injective fn hinj
        simp only [Fintype.card_coe] at hle
        exact hle.trans ha_sdiff
      calc (cFin B).card ≤ (b.biUnion fun v => (cFin B).filter fun t => v ∈ t).card := card_le_card hsubB
        _ ≤ ∑ v ∈ b, ((cFin B).filter fun t => v ∈ t).card := card_biUnion_le
        _ ≤ ∑ _v ∈ b, 2 := sum_le_sum hdeg2
        _ = 6 := by simp [h3 b hbH]
    have h1 := hle6 C₁ C₂ hC12 hCs_ne_C1 hCs_ne_C2 (by omega)
    have h2 := hle6 C₂ C₁ hC12.symm hCs_ne_C2 hCs_ne_C1 (by omega)
    obtain ⟨k1, hk1⟩ := (mem_filter.mp (mem_sdiff.mp hC1_mem).1).2
    omega
  -- Case 3: H.card = 14!
  have hH14eq : H.card = 14 := by omega
  have hodd2ge : 2 ≤ oddComps.card := by omega
  have hall_ge5 (C : Comp) : 5 ≤ (cFin C).card := by
    have hpos : 1 ≤ (cFin C).card := by rw [hcFin_card]; exact Fintype.card_pos_iff.mpr C.nonempty_supp.coe_sort
    have hne1 : (cFin C).card ≠ 1 := fun h1 => by have := hsingle C h1 5 hdeg; omega
    have hout := houtside C (by omega)
    omega
  have hcomp_le2 : Fintype.card Comp ≤ 2 := by
    have hsum : ∑ C : Comp, (cFin C).card = 14 := by simpa only [hcFin_card, hH14eq] using hcard_split
    have hge : 5 * Fintype.card Comp ≤ 14 := by
      calc 5 * Fintype.card Comp = ∑ _C : Comp, 5 := by simp [mul_comm]
        _ ≤ ∑ C : Comp, (cFin C).card := sum_le_sum fun C _ => hall_ge5 C
        _ = 14 := hsum
    omega
  have hodd2 : oddComps.card = 2 := by
    have := card_le_card (subset_univ oddComps); rw [card_univ] at this; omega
  obtain ⟨C₁, C₂, hC12, hodd_eq⟩ := card_eq_two.mp hodd2
  have huniv_eq : (univ : Finset Comp) = {C₁, C₂} :=
    (eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, card_pair hC12]; omega)).symm
  have hsum14 : (cFin C₁).card + (cFin C₂).card = 14 := by
    have hsum : ∑ C : Comp, (cFin C).card = 14 := by simpa only [hcFin_card, hH14eq] using hcard_split
    rw [huniv_eq, sum_pair hC12] at hsum; exact hsum
  have hC1_mem : C₁ ∈ oddComps := hodd_eq ▸ mem_insert_self _ _
  have hC1_gt : 1 < ((univ.filter fun x : ↑H => (disjGraph H).connectedComponentMk x = C₁).image Subtype.val).card := by
    change 1 < (cFin C₁).card; have := hall_ge5 C₁; omega
  have hC2_gt : 1 < ((univ.filter fun x : ↑H => (disjGraph H).connectedComponentMk x = C₂).image Subtype.val).card := by
    change 1 < (cFin C₂).card; have := hall_ge5 C₂; omega
  exact two_non_singleton_comps_14 hH14eq h3 hlin (hcFin_sub C₁) (hcFin_sub C₂)
    (hcFin_disj C₁ C₂ hC12) (hall_ge5 C₁) (hall_ge5 C₂) hsum14 (mem_filter.mp hC1_mem).2
    (hcFin_meet C₁ C₂ hC12)
    (two_disjoint_of_comp_gt_one C₁ hC1_gt)
    (two_disjoint_of_comp_gt_one C₂ hC2_gt)

private lemma seven_coloring_14 {T : Space} {v₀ : Point}
    (hT14 : T.card = 14) (h3 : ∀ a ∈ T, a.card = 3) (hlin : Linear T) (hv₀ : ∀ a ∈ T, v₀ ∉ a) :
    ∃ c3 : ↑T → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ γ : Fin 7, (T.attach.filter fun A => c3 A = γ).card ≤ 2) :=
  paired_coloring_of_no_violator T 7 (by omega) fun H hH =>
    no_tutte_violator_14_on_11 hT14 h3 hlin hv₀ H hH

/- ### Section 4: Hall matching, cone star steering, and Defect Hall -/

private lemma cover_inter {α : Type*} [DecidableEq α] {C D : Finset α}
    (s : α → Block) (hC : C.card ≤ 2) (hD : D.card ≤ 2)
    (hinter : ∀ a ∈ C, ∀ b ∈ D, ((s a) ∩ (s b)).card ≤ 1) :
    ((C.biUnion s) ∩ (D.biUnion s)).card ≤ 4 := by
  have hsub : (C.biUnion s) ∩ (D.biUnion s) ⊆
      C.biUnion (fun a => D.biUnion fun b => s a ∩ s b) := by
    intro v hv
    obtain ⟨a, ha, hva⟩ := mem_biUnion.mp (mem_inter.mp hv).1
    obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp (mem_inter.mp hv).2
    exact mem_biUnion.mpr ⟨a, ha, mem_biUnion.mpr ⟨b, hb, mem_inter.mpr ⟨hva, hvb⟩⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc _ ≤ ∑ _a ∈ C, 2 := by
        refine sum_le_sum fun a ha => card_biUnion_le.trans ?_
        exact (sum_le_sum (g := fun _ => 1) fun b hb => hinter a ha b hb).trans (by simpa using hD)
    _ ≤ 4 := by simp; omega

private lemma pick_cone {k : ℕ} (hk : k ≤ 8) {V : Block} (hV : V.card = 11)
    (S : Fin k → Block) (hS : ∀ i, (S i).card ≤ 6)
    (hinter : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 4)
    (hfreq : ∀ v ∈ V, (univ.filter fun i => v ∈ S i).card ≤ 5) :
    ∃ f : Fin k → Point, Function.Injective f ∧ ∀ i : Fin k, f i ∈ V ∧ f i ∉ S i := by
  let A (i : Fin k) : Block := V \ S i
  have hall (B : Finset (Fin k)) : B.card ≤ (B.biUnion A).card := by
    by_cases hn : B.Nonempty
    · obtain ⟨i, hi⟩ := hn
      by_cases h1 : B.card ≤ 1
      · have hc := card_sdiff_add_card_inter V (S i)
        have hle := (card_le_card (inter_subset_right (s₁ := V) (s₂ := S i))).trans (hS i)
        have hAi := card_le_card (t := B.biUnion A) (fun v hv => mem_biUnion.mpr ⟨i, hi, hv⟩)
        change (V \ S i).card ≤ _ at hAi; omega
      · by_cases h5 : B.card ≤ 5
        · obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (B.erase i).card by rw [card_erase_of_mem hi]; omega)
          obtain ⟨hji, hjB⟩ := mem_erase.mp hj
          have hs : V \ (S i ∩ S j) ⊆ B.biUnion A := by
            intro v hv; obtain ⟨hvV, hvN⟩ := mem_sdiff.mp hv
            by_cases hvI : v ∈ S i
            · exact mem_biUnion.mpr ⟨j, hjB, mem_sdiff.mpr ⟨hvV, fun hvJ => hvN (mem_inter.mpr ⟨hvI, hvJ⟩)⟩⟩
            · exact mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨hvV, hvI⟩⟩
          have hc := card_sdiff_add_card_inter V (S i ∩ S j)
          have hle := (card_le_card (inter_subset_right (s₁ := V))).trans (hinter i j hji.symm)
          have hh := card_le_card hs; omega
        · have hs : V ⊆ B.biUnion A := by
            intro v hv
            have hfree : ∃ j ∈ B, v ∉ S j := by
              by_contra! ha
              have hsub : B ⊆ univ.filter (fun j => v ∈ S j) := fun j hj => mem_filter.mpr ⟨mem_univ _, ha j hj⟩
              have hle := (card_le_card hsub).trans (hfreq v hv); omega
            obtain ⟨j, hj, hvj⟩ := hfree
            exact mem_biUnion.mpr ⟨j, hj, mem_sdiff.mpr ⟨hv, hvj⟩⟩
          have hb : B.card ≤ 8 := (card_le_univ B).trans (by simp [hk])
          have hcard := card_le_card hs; rw [hV] at hcard; omega
    · simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  exact ⟨f, hf, fun i => mem_sdiff.mp (hm i)⟩

private lemma steer_cone_avoid {k : ℕ} {V Q avoid : Block} (hQV : Q ⊆ V)
    (S : Fin k → Block)
    (hroom : ∀ v ∈ Q, Q.card ≤ k - (univ.filter fun i => v ∈ S i).card)
    (hex : ∃ f : Fin k → Point, Function.Injective f ∧ ∀ i : Fin k, f i ∈ V ∧ f i ∉ S i) :
    ∃ f : Fin k → Point, Function.Injective f ∧ (∀ i : Fin k, f i ∈ V ∧ f i ∉ S i) ∧
      (∀ v ∈ Q, ∃ i : Fin k, f i = v) ∧
      ∀ (i : Fin k) (w : Point), f i ∈ avoid \ Q → w ∈ V \ univ.image f → w ∉ S i → w ∈ avoid \ Q := by
  let valid (f : Fin k → Point) : Prop := Function.Injective f ∧ ∀ i : Fin k, f i ∈ V ∧ f i ∉ S i
  let C := (univ : Finset (Fin k → Point)).filter valid
  obtain ⟨g, hg⟩ := hex
  have hCne : C.Nonempty := ⟨g, mem_filter.mpr ⟨mem_univ _, hg⟩⟩
  let covered (f : Fin k → Point) := (Q ∩ univ.image f).card
  obtain ⟨f₀, hf₀C, hmax⟩ := exists_max_image C covered hCne
  have hf₀_cov : ∀ y ∈ Q, ∃ i : Fin k, f₀ i = y := by
    have hf := (mem_filter.mp hf₀C).2
    intro y hy
    by_contra! hmiss
    let D := (univ : Finset (Fin k)).filter fun i => y ∉ S i
    have hD : Q.card ≤ D.card := by
      have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (p := fun i => y ∈ S i)
      simp only [card_univ, Fintype.card_fin] at hsplit
      have hr := hroom y hy
      change _ + D.card = k at hsplit; omega
    have hfree : ∃ i ∈ D, f₀ i ∉ Q := by
      by_contra! h
      have hsub : D.image f₀ ⊆ Q.erase y := by
        intro v hv; obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
        exact mem_erase.mpr ⟨hmiss i, h i hi⟩
      have hb := card_le_card hsub
      rw [card_image_of_injective _ hf.1, card_erase_of_mem hy] at hb
      have hQpos : 1 ≤ Q.card := card_pos.mpr ⟨y, hy⟩
      omega
    obtain ⟨a, haD, haQ⟩ := hfree
    let f' := Function.update f₀ a y
    have hf' : valid f' := by
      refine ⟨?_, fun b => ?_⟩
      · intro b c he
        by_cases hb : b = a
        · subst b; by_contra hc
          exact hmiss c ((Function.update_of_ne (Ne.symm hc) y f₀).symm.trans (he.symm.trans (Function.update_self a y f₀)))
        · by_cases hc : c = a
          · subst c; exact (hmiss b ((Function.update_of_ne hb y f₀).symm.trans (he.trans (Function.update_self a y f₀)))).elim
          · exact hf.1 ((Function.update_of_ne hb y f₀).symm.trans (he.trans (Function.update_of_ne hc y f₀)))
      · by_cases hb : b = a
        · subst b; dsimp only [f']; rw [Function.update_self]; exact ⟨hQV hy, (mem_filter.mp haD).2⟩
        · dsimp only [f']; rw [Function.update_of_ne hb]; exact hf.2 b
    have hsub : insert y (Q ∩ univ.image f₀) ⊆ Q ∩ univ.image f' := by
      intro v hv
      rcases mem_insert.mp hv with hyv | hv
      · rw [hyv]; exact mem_inter.mpr ⟨hy, mem_image.mpr ⟨a, mem_univ _, Function.update_self a y f₀⟩⟩
      · obtain ⟨hvQ, hvi⟩ := mem_inter.mp hv
        obtain ⟨b, _, rfl⟩ := mem_image.mp hvi
        have hb : b ≠ a := fun h => haQ (h ▸ hvQ)
        exact mem_inter.mpr ⟨hvQ, mem_image.mpr ⟨b, mem_univ _, Function.update_of_ne hb y f₀⟩⟩
    have hnot : y ∉ Q ∩ univ.image f₀ := fun h => by
      obtain ⟨b, _, hb⟩ := mem_image.mp (mem_inter.mp h).2; exact hmiss b hb
    have hb := card_le_card hsub
    rw [card_insert_of_notMem hnot] at hb
    have hle := hmax f' (mem_filter.mpr ⟨mem_univ _, hf'⟩)
    dsimp only [covered] at hle; omega
  let Cgood := C.filter fun f => ∀ v ∈ Q, ∃ i : Fin k, f i = v
  obtain ⟨f, hfC, hmin⟩ := exists_min_image Cgood (fun f => ((avoid \ Q) ∩ univ.image f).card)
    ⟨f₀, mem_filter.mpr ⟨hf₀C, hf₀_cov⟩⟩
  have hfv := (mem_filter.mp (mem_filter.mp hfC).1).2
  have hfcov := (mem_filter.mp hfC).2
  refine ⟨f, hfv.1, hfv.2, hfcov, ?_⟩
  intro i w hfi hw hwS
  by_contra hwNot
  obtain ⟨hwV, hwnotim⟩ := mem_sdiff.mp hw
  let f' := Function.update f i w
  have hf'_val : valid f' := by
    refine ⟨?_, fun b => ?_⟩
    · intro b c he
      by_cases hb : b = i
      · subst b; by_contra hc
        exact hwnotim (mem_image.mpr ⟨c, mem_univ _,
          (Function.update_of_ne (Ne.symm hc) w f).symm.trans (he.symm.trans (Function.update_self i w f))⟩)
      · by_cases hc : c = i
        · subst c; exact (hwnotim (mem_image.mpr ⟨b, mem_univ _,
            (Function.update_of_ne hb w f).symm.trans (he.trans (Function.update_self i w f))⟩)).elim
        · exact hfv.1 ((Function.update_of_ne hb w f).symm.trans (he.trans (Function.update_of_ne hc w f)))
    · by_cases hb : b = i
      · subst b; dsimp only [f']; rw [Function.update_self]; exact ⟨hwV, hwS⟩
      · dsimp only [f']; rw [Function.update_of_ne hb]; exact hfv.2 b
  have hf'_cov : ∀ v ∈ Q, ∃ j : Fin k, f' j = v := by
    intro v hv
    obtain ⟨j, rfl⟩ := hfcov v hv
    have hji : j ≠ i := fun h => (mem_sdiff.mp hfi).2 (h ▸ hv)
    exact ⟨j, Function.update_of_ne hji w f⟩
  have hf'_mem : f' ∈ Cgood := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hf'_val⟩, hf'_cov⟩
  have hsub : (avoid \ Q) ∩ univ.image f' ⊆ ((avoid \ Q) ∩ univ.image f).erase (f i) := by
    intro x hx
    obtain ⟨hxA, hxim⟩ := mem_inter.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hxim
    by_cases hji : j = i
    · subst j; dsimp only [f'] at hxA; rw [Function.update_self] at hxA; exact (hwNot hxA).elim
    · dsimp only [f'] at hxA ⊢; rw [Function.update_of_ne hji] at hxA ⊢
      exact mem_erase.mpr ⟨fun h => hji (hfv.1 h), mem_inter.mpr ⟨hxA, mem_image.mpr ⟨j, mem_univ _, rfl⟩⟩⟩
  have hlt := (card_le_card hsub).trans_lt
    (card_erase_lt_of_mem (mem_inter.mpr ⟨hfi, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩))
  have := hmin f' hf'_mem
  omega

private lemma defect_hall {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : Finset α) (A : α → Finset β) (d : ℕ)
    (hhall : ∀ K ⊆ G, K.card - d ≤ (K.biUnion A).card) :
    ∃ G' ⊆ G, G.card - d ≤ G'.card ∧ ∃ g : G' → β, Function.Injective g ∧ ∀ i : G', g i ∈ A i.1 := by
  let A' : G → Finset (β ⊕ Fin d) := fun i =>
    (A i.1).image Sum.inl ∪ (univ : Finset (Fin d)).image Sum.inr
  have hall' (B : Finset G) : B.card ≤ (B.biUnion A').card := by
    by_cases hn : B.Nonempty
    · let K : Finset α := B.image Subtype.val
      have hKcard : K.card = B.card := card_image_of_injective _ Subtype.val_injective
      have hKsub : K ⊆ G := fun a ha => by obtain ⟨i, _, rfl⟩ := mem_image.mp ha; exact i.2
      have heq : B.biUnion A' = (K.biUnion A).image Sum.inl ∪ (univ : Finset (Fin d)).image Sum.inr := by
        ext x; simp only [A', K, mem_biUnion, mem_union, mem_image, mem_univ, true_and]
        rcases x with b | j
        · constructor
          · rintro ⟨i, hiB, ⟨b', hb', hb⟩ | ⟨j', hj⟩⟩
            · injection hb with hbb; rw [← hbb]; exact Or.inl ⟨b', ⟨i.1, ⟨i, hiB, rfl⟩, hb'⟩, rfl⟩
            · cases hj
          · rintro (⟨b', ⟨a, ⟨i, hiB, rfl⟩, hb'⟩, hb⟩ | ⟨j', hj⟩)
            · injection hb with hbb; rw [← hbb]; exact ⟨i, hiB, Or.inl ⟨b', hb', rfl⟩⟩
            · cases hj
        · obtain ⟨i0, hi0⟩ := hn
          constructor
          · intro _; exact Or.inr ⟨j, rfl⟩
          · intro _; exact ⟨i0, hi0, Or.inr ⟨j, rfl⟩⟩
      have hdj : Disjoint ((K.biUnion A).image Sum.inl : Finset (β ⊕ Fin d))
          ((univ : Finset (Fin d)).image Sum.inr) := by
        rw [disjoint_left]; intro x h1 h2
        obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, h⟩ := mem_image.mp h2; cases h
      rw [heq, card_union_of_disjoint hdj, card_image_of_injective _ Sum.inl_injective,
        card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
      have := hhall K hKsub; omega
    · simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨f, hf, hfm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' A').mp hall'
  let Gl : Finset G := univ.filter fun i => (f i).isLeft
  let Gr : Finset G := univ.filter fun i => (f i).isRight
  have hGr_le : Gr.card ≤ d := by
    let p : Gr → Fin d := fun i =>
      match hf_eq : f i.1 with
      | Sum.inr j => j
      | Sum.inl _ => False.elim (by have := (mem_filter.mp i.2).2; simp [hf_eq] at this)
    have hp_val (i : Gr) (j : Fin d) (h : f i.1 = Sum.inr j) : p i = j := by
      dsimp only [p]; split <;> simp_all
    have hp_inj : Function.Injective p := by
      intro i1 i2 heq; apply Subtype.ext; apply hf
      cases h1 : f i1.1 with
      | inl b => have := (mem_filter.mp i1.2).2; simp [h1] at this
      | inr j1 =>
        cases h2 : f i2.1 with
        | inl b => have := (mem_filter.mp i2.2).2; simp [h2] at this
        | inr j2 =>
          rw [hp_val i1 j1 h1, hp_val i2 j2 h2] at heq
          rw [heq]
    simpa using Fintype.card_le_of_injective p hp_inj
  have hsplit : Gl.card + Gr.card = G.card := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset G)) (p := fun i => (f i).isLeft)
    have hr : (univ.filter fun i : G => ¬ (f i).isLeft) = Gr := by
      ext i; simp only [Gr, mem_filter, mem_univ, true_and]; cases f i <;> simp
    rw [hr, card_univ, Fintype.card_coe] at h; exact h
  let G' : Finset α := Gl.image Subtype.val
  have hG'sub : G' ⊆ G := fun a ha => by obtain ⟨i, _, rfl⟩ := mem_image.mp ha; exact i.2
  have hG'card : G'.card = Gl.card := card_image_of_injective _ Subtype.val_injective
  have hmem_Gl : ∀ a : G', ∃ i ∈ Gl, i.1 = a.1 := fun a => mem_image.mp a.2
  let lift : G' → G := fun a => ⟨a.1, hG'sub a.2⟩
  have hlift_isL (a : G') : (f (lift a)).isLeft = true := by
    obtain ⟨i, hi, heq⟩ := hmem_Gl a
    have hli : lift a = i := Subtype.ext heq.symm
    rw [hli]; exact (mem_filter.mp hi).2
  let g : G' → β := fun a =>
    match h : f (lift a) with
    | Sum.inl b => b
    | Sum.inr _ => False.elim (by have := hlift_isL a; simp [h] at this)
  have hg_val (a : G') (b : β) (h : f (lift a) = Sum.inl b) : g a = b := by
    dsimp only [g]; split <;> simp_all
  refine ⟨G', hG'sub, by omega, g, ?_, ?_⟩
  · intro a1 a2 heq; apply Subtype.ext
    have hli : lift a1 = lift a2 := hf (by
      cases h1 : f (lift a1) with
      | inr j => have := hlift_isL a1; simp [h1] at this
      | inl b1 =>
        cases h2 : f (lift a2) with
        | inr j => have := hlift_isL a2; simp [h2] at this
        | inl b2 =>
          rw [hg_val a1 b1 h1, hg_val a2 b2 h2] at heq
          rw [heq])
    exact congrArg (fun x : G => x.1) hli
  · intro a
    have hfa := hfm (lift a)
    cases h : f (lift a) with
    | inr j => have := hlift_isL a; simp [h] at this
    | inl b =>
      have hg_eq : g a = b := by
        dsimp only [g]
        split <;> simp_all
      rw [hg_eq]
      rw [h] at hfa
      rcases mem_union.mp hfa with h1 | h2
      · obtain ⟨b', hb', heq⟩ := mem_image.mp h1; cases heq; exact hb'
      · obtain ⟨_, _, heq⟩ := mem_image.mp h2; cases heq

/- ### Section 5: Seed wrapper calling `E19H2R1Analytic.color_of_match_absorb_fournier_12` -/

private structure Compatible {k : ℕ} (L : Space) (c : ↑(TSet L) → Fin k) (N : Fin k → Space) : Prop where
  pairs : ∀ i, N i ⊆ PSet L
  matching : ∀ i, ∀ a ∈ N i, ∀ b ∈ N i, a ≠ b → Disjoint a b
  avoids : ∀ (A : ↑(TSet L)) e, e ∈ N (c A) → Disjoint A.1 e
  unique : ∀ i j, i ≠ j → Disjoint (N i) (N j)

private abbrev Absorbed {k : ℕ} (N : Fin k → Space) : Space := univ.biUnion N

private lemma color_of_simple_seed {L : Space} (hsize : ∀ a ∈ L, 2 ≤ a.card)
    {k : ℕ} (hk : k ≤ 12) {c : ↑(TSet L) → Fin k}
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N : Fin k → Space} (hN : Compatible L c N)
    (hdeg : ∀ v : Point, deg (PSet L \ Absorbed N) v ≤ 12 - k)
    (hforest : ∀ B ⊆ univ.filter (fun v => deg (PSet L \ Absorbed N) v = 12 - k), B.Nonempty →
      ∃ x ∈ B, ((PSet L \ Absorbed N).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) :
    Colorable L := by
  have hfilt_card (v : Point) :
      deg (PSet L \ Absorbed N) v =
        ((L.filter (fun e => e.card = 2 ∧ v ∈ e)) \ univ.biUnion N).card := by
    apply congrArg Finset.card
    ext e; simp only [PSet, Absorbed, mem_filter, mem_sdiff]; tauto
  refine E19H2R1Analytic.color_of_match_absorb_fournier_12 L hsize k hk c N hc hN.matching hN.avoids ?_ ?_
  · intro v
    have hv : deg (PSet L \ Absorbed N) v ≤ 12 - k := hdeg v
    have heq : deg (PSet L \ Absorbed N) v = _ := hfilt_card v
    convert (show k + deg (PSet L \ Absorbed N) v ≤ 12 by omega) using 1
    rw [heq]
  · intro B hB hne
    apply hforest B _ hne
    intro v hv
    have h := (mem_filter.mp (hB hv)).2
    have h1 : deg (PSet L \ Absorbed N) v = _ := hfilt_card v
    have h2 : k + deg (PSet L \ Absorbed N) v = 12 := by
      convert h using 1; rw [h1]
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩

private lemma color_of_hard_seed {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3)
    {k : ℕ} (hk : k ≤ 12) {c : ↑(TSet L) → Fin k}
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N₀ : Fin k → Space} (hN₀ : Compatible L c N₀)
    (hdeg : ∀ v : Point, deg (PSet L \ Absorbed N₀) v ≤ 12 - k)
    (hforest : ∀ B ⊆ univ.filter (fun v => deg (PSet L \ Absorbed N₀) v = 12 - k), B.Nonempty →
      ∃ x ∈ B, ((PSet L \ Absorbed N₀).filter fun e =>
        x ∈ e ∧ e ⊆ B ∧ 2 + (∑ w ∈ e, deg (TSet L) w) ≤ k).card ≤ 1) :
    Colorable L := by
  let Feasible (m : ℕ) : Prop := ∃ N : Fin k → Space,
    Compatible L c N ∧ (∀ i, N₀ i ⊆ N i) ∧ (Absorbed N).card = m
  have hbound (N : Fin k → Space) (hN : Compatible L c N) : (Absorbed N).card ≤ (PSet L).card := by
    apply card_le_card; intro e he; obtain ⟨i, _, hi⟩ := mem_biUnion.mp he; exact hN.pairs i hi
  have hbest := Nat.findGreatest_spec (P := Feasible) (hbound N₀ hN₀)
    ⟨N₀, hN₀, fun _ => Subset.refl _, rfl⟩
  obtain ⟨N, hN, hN₀N, hcard⟩ := hbest
  have hmaxN (N' : Fin k → Space) (hN' : Compatible L c N') (hsub : ∀ i, N₀ i ⊆ N' i) :
      (Absorbed N').card ≤ (Absorbed N).card := by
    rw [hcard]; exact Nat.le_findGreatest (P := Feasible) (hbound N' hN') ⟨N', hN', hsub, rfl⟩
  let E := PSet L \ Absorbed N
  let E₀ := PSet L \ Absorbed N₀
  have hsubE : E ⊆ E₀ := fun e he => mem_sdiff.mpr
    ⟨(mem_sdiff.mp he).1, fun h => (mem_sdiff.mp he).2 (by
      obtain ⟨i, hi, hei⟩ := mem_biUnion.mp h; exact mem_biUnion.mpr ⟨i, hi, hN₀N i hei⟩)⟩
  have hdegE (v : Point) : deg E v ≤ 12 - k :=
    (card_le_card (filter_subset_filter _ hsubE)).trans (hdeg v)
  have hhard (u v : Point) (huv : u ≠ v) (he : ({u, v} : Block) ∈ E)
      (hu : deg E u = 12 - k) (hv : deg E v = 12 - k) :
      2 + (deg (TSet L) u + deg (TSet L) v) ≤ k := by
    by_contra! hgt
    let TC (w : Point) := ((TSet L).attach.filter fun A => w ∈ A.1).image c
    let PC (w : Point) := (univ : Finset (Fin k)).filter fun i => ∃ a ∈ N i, w ∈ a
    have hTC (w : Point) : (TC w).card ≤ deg (TSet L) w := by
      refine card_image_le.trans (le_of_eq ?_)
      refine card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (mem_filter.mp ha).1⟩,
          mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp ha).2⟩, rfl⟩)
    have hPC (w : Point) (hw : deg E w = 12 - k) : (PC w).card ≤ deg (PSet L) w - (12 - k) := by
      let S := (PSet L).filter fun a => w ∈ a
      have hhit (i : PC w) : ∃ a ∈ S ∩ Absorbed N, a ∈ N i.1 := by
        obtain ⟨a, ha, hwa⟩ := (mem_filter.mp i.2).2
        exact ⟨a, mem_inter.mpr ⟨mem_filter.mpr ⟨hN.pairs i.1 ha, hwa⟩, mem_biUnion.mpr ⟨i.1, mem_univ _, ha⟩⟩, ha⟩
      let f : PC w → ↑(S ∩ Absorbed N) := fun i => ⟨(hhit i).choose, (hhit i).choose_spec.1⟩
      have hf : Function.Injective f := by
        intro i j h; apply Subtype.ext; by_contra hij
        have heq : (hhit i).choose = (hhit j).choose := congrArg Subtype.val h
        exact disjoint_left.mp (hN.unique i.1 j.1 hij) (hhit i).choose_spec.2 (heq ▸ (hhit j).choose_spec.2)
      have hc1 : (PC w).card ≤ (S ∩ Absorbed N).card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
      have hres : S \ Absorbed N = E.filter (fun a => w ∈ a) := by ext a; simp only [S, E, mem_sdiff, mem_filter]; tauto
      have hsp := card_sdiff_add_card_inter S (Absorbed N)
      rw [hres] at hsp; change deg E w + _ = deg (PSet L) w at hsp; omega
    let used (w : Point) := TC w ∪ PC w
    have hpu := deg_pair_add_two_triple hsize hlin hcov hmax u
    have hpv := deg_pair_add_two_triple hsize hlin hcov hmax v
    have hlu : (used u).card ≤ deg (TSet L) u + (deg (PSet L) u - (12 - k)) :=
      (card_union_le _ _).trans (Nat.add_le_add (hTC u) (hPC u hu))
    have hlv : (used v).card ≤ deg (TSet L) v + (deg (PSet L) v - (12 - k)) :=
      (card_union_le _ _).trans (Nat.add_le_add (hTC v) (hPC v hv))
    have hsmall : (used u ∪ used v).card < k := by
      have h1 := (card_union_le (used u) (used v)).trans (Nat.add_le_add hlu hlv)
      have hu_ge : 12 - k ≤ deg (PSet L) u := hu ▸ card_le_card (filter_subset_filter _ sdiff_subset)
      have hv_ge : 12 - k ≤ deg (PSet L) v := hv ▸ card_le_card (filter_subset_filter _ sdiff_subset)
      omega
    obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card
      (s := used u ∪ used v) (t := (univ : Finset (Fin k))) (by simpa using hsmall)
    have hlu' : i ∉ used u := fun h => hi (mem_union_left _ h)
    have hlv' : i ∉ used v := fun h => hi (mem_union_right _ h)
    let N' := Function.update N i (insert {u, v} (N i))
    have hNN' (j : Fin k) : N j ⊆ N' j := by
      by_cases h : j = i
      · subst j; intro a ha; simp [N', ha]
      · simp [N', Function.update_of_ne h]
    have hdisj_i (a : Block) (ha : a ∈ N i) : Disjoint {u, v} a := by
      rw [disjoint_left]; intro w hw hwa
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hlu' (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, a, ha, hwa⟩))
      · exact hlv' (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, a, ha, hwa⟩))
    have hN' : Compatible L c N' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j a ha; by_cases h : j = i
        · subst j; rw [show N' i = insert {u, v} (N i) by simp [N']] at ha
          rcases mem_insert.mp ha with rfl | ha
          · exact (mem_sdiff.mp he).1
          · exact hN.pairs i ha
        · rw [show N' j = N j by simp [N', Function.update_of_ne h]] at ha; exact hN.pairs j ha
      · intro j a ha b hb hab; by_cases h : j = i
        · subst j
          have heq : N' i = insert {u, v} (N i) := by simp [N']
          rw [heq] at ha hb
          rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
          · exact (hab rfl).elim
          · exact hdisj_i b hb
          · exact (hdisj_i a ha).symm
          · exact hN.matching i a ha b hb hab
        · rw [show N' j = N j by simp [N', Function.update_of_ne h]] at ha hb; exact hN.matching j a ha b hb hab
      · intro A a ha; by_cases h : c A = i
        · rw [show N' (c A) = insert {u, v} (N (c A)) by simp [N', h]] at ha
          rcases mem_insert.mp ha with rfl | ha
          · rw [disjoint_left]; intro w hw hwp; simp only [mem_insert, mem_singleton] at hwp
            rcases hwp with rfl | rfl
            · exact hlu' (mem_union_left _ (mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hw⟩, h⟩))
            · exact hlv' (mem_union_left _ (mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hw⟩, h⟩))
          · exact hN.avoids A a ha
        · rw [show N' (c A) = N (c A) by simp [N', Function.update_of_ne h]] at ha; exact hN.avoids A a ha
      · intro j l hjl
        have fresh (t : Fin k) : ({u, v} : Block) ∉ N t := fun ht =>
          (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨t, mem_univ _, ht⟩)
        by_cases hj : j = i
        · subst j; rw [show N' i = insert {u, v} (N i) by simp [N'],
            show N' l = N l by simp [N', Function.update_of_ne hjl.symm], disjoint_insert_left]
          exact ⟨fresh l, hN.unique i l hjl⟩
        · by_cases hl : l = i
          · subst l; rw [show N' j = N j by simp [N', Function.update_of_ne hj],
              show N' i = insert {u, v} (N i) by simp [N'], disjoint_insert_right]
            exact ⟨fresh j, hN.unique j i hjl⟩
          · simpa [N', Function.update_of_ne hj, Function.update_of_ne hl] using hN.unique j l hjl
    have hlt : Absorbed N ⊂ Absorbed N' := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun e he => by obtain ⟨j, hj, hej⟩ := mem_biUnion.mp he; exact mem_biUnion.mpr ⟨j, hj, hNN' j hej⟩,
        fun heq => (mem_sdiff.mp he).2 (heq ▸ mem_biUnion.mpr ⟨i, mem_univ _, by simp [N']⟩)⟩
    exact (not_lt_of_ge (hmaxN N' hN' fun j => (hN₀N j).trans (hNN' j))) (card_lt_card hlt)
  refine color_of_simple_seed hsize hk hc hN hdegE ?_
  intro B hB hne
  have hB₀ : B ⊆ univ.filter (fun v => deg E₀ v = 12 - k) := by
    intro v hv
    have hvE : deg E v = 12 - k := (mem_filter.mp (hB hv)).2
    have hle := card_le_card (filter_subset_filter (fun e => v ∈ e) hsubE)
    have hge : deg E₀ v ≤ 12 - k := hdeg v
    exact mem_filter.mpr ⟨mem_univ _, by change deg E v ≤ deg E₀ v at hle; omega⟩
  obtain ⟨x, hx, hxf⟩ := hforest B hB₀ hne
  refine ⟨x, hx, (card_le_card ?_).trans hxf⟩
  intro e he
  obtain ⟨heE, hxe, heB⟩ := mem_filter.mp he
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_sdiff.mp heE).1).2
  have hu : deg E u = 12 - k := (mem_filter.mp (hB (heB (by simp)))).2
  have hv : deg E v = 12 - k := (mem_filter.mp (hB (heB (by simp)))).2
  refine mem_filter.mpr ⟨hsubE heE, hxe, heB, ?_⟩
  rw [sum_insert (by simp [huv]), sum_singleton]
  exact hhard u v huv heE hu hv

private lemma forest_of_card_le_two {E : Space} {B : Block} (hB2 : B.card ≤ 2) (hne : B.Nonempty)
    (h2 : ∀ e ∈ E, e.card = 2) :
    ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, hx, ?_⟩
  refine (card_le_card (t := {B}) ?_).trans (by simp)
  intro e he
  obtain ⟨heE, _, heB⟩ := mem_filter.mp he
  exact mem_singleton.mpr (eq_of_subset_of_card_le heB (hB2.trans_eq (h2 e heE).symm))

private lemma forest_of_star_cover {E : Space} {B : Block} (hne : B.Nonempty)
    (h2 : ∀ e ∈ E, e.card = 2) {u : Point} (hstar : ∀ e ∈ E, e ⊆ B → u ∈ e) :
    ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  by_cases h1 : B.card ≤ 1
  · exact forest_of_card_le_two (by omega) hne h2
  · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (B.erase u).card by
      by_cases hu : u ∈ B
      · rw [card_erase_of_mem hu]; omega
      · rw [erase_eq_of_notMem hu]; omega)
    obtain ⟨hxu, hxB⟩ := mem_erase.mp hx
    refine ⟨x, hxB, (card_le_card (t := {({u, x} : Block)}) ?_).trans (by simp)⟩
    intro e he
    obtain ⟨heE, hxe, heB⟩ := mem_filter.mp he
    have hue := hstar e heE heB
    have hsub : ({u, x} : Block) ⊆ e := insert_subset_iff.mpr ⟨hue, singleton_subset_iff.mpr hxe⟩
    exact mem_singleton.mpr (eq_of_subset_of_card_le hsub (by rw [h2 e heE, card_pair hxu.symm])).symm

private lemma forest_of_bipartite_to_singleton {E : Space} {B : Block} (hne : B.Nonempty)
    (h2 : ∀ e ∈ E, e.card = 2) {u₁ u₂ : Point} {Z : Block} (hZ1 : Z.card ≤ 1)
    (hbip : ∀ e ∈ E, e ⊆ B → (u₁ ∈ e ∨ u₂ ∈ e) ∧ (e ∩ Z).Nonempty) :
    ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  by_cases h1 : B.card ≤ 2
  · exact forest_of_card_le_two h1 hne h2
  · by_cases hZ0 : Z.card = 0
    · obtain ⟨x, hx⟩ := hne
      refine ⟨x, hx, ?_⟩
      have hemp : (E.filter fun e => x ∈ e ∧ e ⊆ B) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro e he
        obtain ⟨heE, _, heB⟩ := mem_filter.mp he
        obtain ⟨z, hz⟩ := (hbip e heE heB).2
        rw [card_eq_zero.mp hZ0] at hz; exact notMem_empty _ (mem_inter.mp hz).2
      rw [hemp, card_empty]; decide
    · obtain ⟨z, hz⟩ := card_eq_one.mp (show Z.card = 1 by omega)
      refine forest_of_star_cover hne h2 (u := z) fun e heE heB => ?_
      obtain ⟨w, hw⟩ := (hbip e heE heB).2
      have hwz : w = z := mem_singleton.mp (hz ▸ (mem_inter.mp hw).2)
      exact hwz ▸ (mem_inter.mp hw).1

/- ### Section 6: Solving `m = 15` (`k = 8`) and `m = 14` (`k = 7`) -/

private lemma triple_colors_info {L : Space} (hlin : Linear L) (hmax : ∀ b ∈ L, b.card ≤ 3)
    {k : ℕ} (c : ↑(TSet L) → Fin k)
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpaired : ∀ i : Fin k, ((TSet L).attach.filter fun A => c A = i).card ≤ 2) :
    let S (i : Fin k) : Block := ((TSet L).attach.filter fun A => c A = i).biUnion fun A => A.1
    (∀ i, (S i).card ≤ 6) ∧
    (∀ i j, i ≠ j → (S i ∩ S j).card ≤ 4) ∧
    (∀ v : Point, (univ.filter fun i => v ∈ S i).card = deg (TSet L) v) := by
  intro S
  refine ⟨?_, ?_, ?_⟩
  · intro i
    calc (S i).card ≤ ∑ A ∈ (TSet L).attach.filter (fun A => c A = i), A.1.card := card_biUnion_le
      _ ≤ ∑ _A ∈ (TSet L).attach.filter (fun A => c A = i), 3 :=
          sum_le_sum fun A _ => (triple_card_eq3 hmax A.2).le
      _ = ((TSet L).attach.filter fun A => c A = i).card * 3 := by simp
      _ ≤ 6 := by have := hpaired i; omega
  · intro i j hij
    apply cover_inter Subtype.val (hpaired i) (hpaired j)
    intro a ha b hb
    have hai := (mem_filter.mp ha).2; have hbj := (mem_filter.mp hb).2
    exact hlin a.1 (mem_filter.mp a.2).1 b.1 (mem_filter.mp b.2).1
      (fun he => hij (hai.symm.trans ((congrArg c (Subtype.ext he)).trans hbj)))
  · intro v
    let Av := (TSet L).attach.filter fun A => v ∈ A.1
    have hAv : Av.card = deg (TSet L) v :=
      card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (mem_filter.mp ha).1⟩,
          mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp ha).2⟩, rfl⟩)
    have heq : (univ.filter fun i => v ∈ S i) = Av.image c := by
      ext i; simp only [S, Av, mem_filter, mem_univ, true_and, mem_biUnion, mem_image, mem_attach]
      constructor
      · rintro ⟨A, hci, hvA⟩; exact ⟨A, hvA, hci⟩
      · rintro ⟨A, hvA, rfl⟩; exact ⟨A, rfl, hvA⟩
    rw [heq, card_image_of_injOn, hAv]
    intro a ha b hb he
    by_contra hne
    exact hc a b hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ he

private lemma color_pairs_bound {L : Space} (_hlin : Linear L)
    {k : ℕ} (c : ↑(TSet L) → Fin k)
    (hpaired : ∀ i : Fin k, ((TSet L).attach.filter fun A => c A = i).card ≤ 2)
    (i : Fin k) (U : Block) :
    let S := ((TSet L).attach.filter fun A => c A = i).biUnion fun A => A.1
    (U ∩ S).card ≤ 2 + ∑ A ∈ (TSet L).attach.filter (fun A => c A = i), (A.1 ∩ U).card.choose 2 := by
  intro S
  have hsub : U ∩ S ⊆ ((TSet L).attach.filter fun A => c A = i).biUnion (fun A => A.1 ∩ U) := by
    intro v hv; obtain ⟨hvU, hvS⟩ := mem_inter.mp hv
    obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvS
    exact mem_biUnion.mpr ⟨A, hA, mem_inter.mpr ⟨hvA, hvU⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ A ∈ (TSet L).attach.filter (fun A => c A = i), (A.1 ∩ U).card
      ≤ ∑ A ∈ (TSet L).attach.filter (fun A => c A = i), (1 + (A.1 ∩ U).card.choose 2) := by
        refine sum_le_sum fun A _ => ?_
        have hstep : ∀ n : ℕ, n ≤ 1 + n.choose 2 := fun n => by
          cases n with
          | zero => decide
          | succ m =>
            cases m with
            | zero => decide
            | succ r =>
              have hch : (r + 1 + 1).choose 2 = (r + 2) * (r + 1) / 2 := Nat.choose_two_right (r + 2)
              have h2 : (r + 1) * 2 ≤ (r + 2) * (r + 1) := by
                rw [mul_comm (r + 1) 2]; exact Nat.mul_le_mul_right (r + 1) (by omega)
              have hdiv : r + 1 ≤ (r + 2) * (r + 1) / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr h2
              omega
        exact hstep _
    _ = ((TSet L).attach.filter fun A => c A = i).card +
          ∑ A ∈ (TSet L).attach.filter (fun A => c A = i), (A.1 ∩ U).card.choose 2 := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    _ ≤ 2 + _ := Nat.add_le_add_right (hpaired i) _

private lemma sum_color_pairs_le {L : Space} (hlin : Linear L)
    {k : ℕ} (c : ↑(TSet L) → Fin k) (K : Finset (Fin k)) (U : Block) :
    ∑ i ∈ K, ∑ A ∈ (TSet L).attach.filter (fun A => c A = i), (A.1 ∩ U).card.choose 2 ≤
      U.card.choose 2 := by
  have hgroup : ∑ i ∈ K, ∑ A ∈ (TSet L).attach.filter (fun A => c A = i), (A.1 ∩ U).card.choose 2 =
      ∑ A ∈ (TSet L).attach.filter (fun A => c A ∈ K), (A.1 ∩ U).card.choose 2 := by
    simp only [sum_filter]; rw [sum_comm]
    refine sum_congr rfl fun A _ => ?_
    simp only [eq_comm (a := c A)]; rw [sum_ite_eq']
  rw [hgroup]
  have hle : ∑ A ∈ (TSet L).attach.filter (fun A => c A ∈ K), (A.1 ∩ U).card.choose 2 ≤
      ∑ A ∈ (TSet L).attach, (A.1 ∩ U).card.choose 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
  have heq : ∑ A ∈ (TSet L).attach, (A.1 ∩ U).card.choose 2 =
      ∑ a ∈ TSet L, (a ∩ U).card.choose 2 := sum_attach (TSet L) fun a => (a ∩ U).card.choose 2
  rw [heq] at hle
  exact hle.trans (sum_choose_two_triples_le (fun a ha b hb => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1) U)

private lemma four_pairs_of_five_in_S {L : Space} (hmax : ∀ b ∈ L, b.card ≤ 3)
    {k : ℕ} (c : ↑(TSet L) → Fin k)
    (hpaired : ∀ i : Fin k, ((TSet L).attach.filter fun A => c A = i).card ≤ 2)
    (i : Fin k) (U : Block)
    (h5 : 5 ≤ (U ∩ (((TSet L).attach.filter fun A => c A = i).biUnion fun A => A.1)).card) :
    4 ≤ ∑ A ∈ (TSet L).attach.filter (fun A => c A = i), (A.1 ∩ U).card.choose 2 := by
  let Ci := (TSet L).attach.filter fun A => c A = i
  have hsub : U ∩ (Ci.biUnion fun A => A.1) ⊆ Ci.biUnion (fun A => A.1 ∩ U) := by
    intro v hv; obtain ⟨hvU, hvS⟩ := mem_inter.mp hv
    obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvS
    exact mem_biUnion.mpr ⟨A, hA, mem_inter.mpr ⟨hvA, hvU⟩⟩
  have hsum5 : 5 ≤ ∑ A ∈ Ci, (A.1 ∩ U).card := h5.trans ((card_le_card hsub).trans card_biUnion_le)
  have hCi2 : Ci.card ≤ 2 := hpaired i
  have hle3 : ∀ A ∈ Ci, (A.1 ∩ U).card ≤ 3 := fun A _ =>
    (card_le_card inter_subset_left).trans (triple_card_eq3 hmax A.2).le
  have hCi2eq : Ci.card = 2 := by
    by_contra hlt
    have h1 : Ci.card ≤ 1 := by omega
    have hs : ∑ A ∈ Ci, (A.1 ∩ U).card ≤ 3 := by
      calc ∑ A ∈ Ci, (A.1 ∩ U).card ≤ ∑ _A ∈ Ci, 3 := sum_le_sum hle3
        _ = Ci.card * 3 := by simp
        _ ≤ 3 := by omega
    omega
  obtain ⟨A₁, A₂, hA12, hCeq⟩ := card_eq_two.mp hCi2eq
  change 4 ≤ ∑ A ∈ Ci, (A.1 ∩ U).card.choose 2
  rw [hCeq, sum_pair hA12] at hsum5 ⊢
  have h1 := hle3 A₁ (hCeq ▸ mem_insert_self _ _)
  have h2 := hle3 A₂ (hCeq ▸ mem_insert_of_mem (mem_singleton_self _))
  interval_cases h1v : (A₁.1 ∩ U).card <;> interval_cases h2v : (A₂.1 ∩ U).card <;> first | omega | decide

private lemma six_pairs_of_six_in_S {L : Space} (hmax : ∀ b ∈ L, b.card ≤ 3)
    {k : ℕ} (c : ↑(TSet L) → Fin k)
    (hpaired : ∀ i : Fin k, ((TSet L).attach.filter fun A => c A = i).card ≤ 2)
    (i : Fin k) (U : Block)
    (h6 : 6 ≤ (U ∩ (((TSet L).attach.filter fun A => c A = i).biUnion fun A => A.1)).card) :
    6 ≤ ∑ A ∈ (TSet L).attach.filter (fun A => c A = i), (A.1 ∩ U).card.choose 2 := by
  let Ci := (TSet L).attach.filter fun A => c A = i
  have hsub : U ∩ (Ci.biUnion fun A => A.1) ⊆ Ci.biUnion (fun A => A.1 ∩ U) := by
    intro v hv; obtain ⟨hvU, hvS⟩ := mem_inter.mp hv
    obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvS
    exact mem_biUnion.mpr ⟨A, hA, mem_inter.mpr ⟨hvA, hvU⟩⟩
  have hsum6 : 6 ≤ ∑ A ∈ Ci, (A.1 ∩ U).card := h6.trans ((card_le_card hsub).trans card_biUnion_le)
  have hCi2 : Ci.card ≤ 2 := hpaired i
  have hle3 : ∀ A ∈ Ci, (A.1 ∩ U).card ≤ 3 := fun A _ =>
    (card_le_card inter_subset_left).trans (triple_card_eq3 hmax A.2).le
  have hCi2eq : Ci.card = 2 := by
    by_contra hlt
    have hs : ∑ A ∈ Ci, (A.1 ∩ U).card ≤ 3 := by
      calc ∑ A ∈ Ci, (A.1 ∩ U).card ≤ ∑ _A ∈ Ci, 3 := sum_le_sum hle3
        _ = Ci.card * 3 := by simp
        _ ≤ 3 := by omega
    omega
  obtain ⟨A₁, A₂, hA12, hCeq⟩ := card_eq_two.mp hCi2eq
  change 6 ≤ ∑ A ∈ Ci, (A.1 ∩ U).card.choose 2
  rw [hCeq, sum_pair hA12] at hsum6 ⊢
  have h1 := hle3 A₁ (hCeq ▸ mem_insert_self _ _)
  have h2 := hle3 A₂ (hCeq ▸ mem_insert_of_mem (mem_singleton_self _))
  interval_cases h1v : (A₁.1 ∩ U).card <;> interval_cases h2v : (A₂.1 ∩ U).card <;> first | omega | decide

/-- Helper: build `Compatible` from a cone star `f : Fin k → Point` plus a partial matching
    `g : G' → Point` of extra edges `{u, g i}` in colors `i ∈ G'` (`G' ⊆ Fin k`, avoiding `u` in `f`). -/
private lemma star_plus_one_compatible {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v₀ : Point} (hv₀ : deg (TSet L) v₀ = 0)
    {k : ℕ} (c : ↑(TSet L) → Fin k)
    (f : Fin k → Point) (hf_inj : Function.Injective f)
    (hf_V : ∀ i, f i ∈ V11 v₀ ∧ f i ∉ ((TSet L).attach.filter fun A => c A = i).biUnion fun A => A.1)
    {u : Point} (hu : u ∈ V11 v₀)
    (G' : Finset (Fin k))
    (hGu : ∀ i ∈ G', f i ≠ u ∧ u ∉ ((TSet L).attach.filter fun A => c A = i).biUnion fun A => A.1)
    (g : G' → Point) (hg_inj : Function.Injective g)
    (hg_nb : ∀ i : G', g i ∈ nb (G11 L v₀) u ∧ g i ≠ f i.1 ∧
      g i ∉ ((TSet L).attach.filter fun A => c A = i.1).biUnion fun A => A.1) :
    let N : Fin k → Space := fun i =>
      if h : i ∈ G' then {{v₀, f i}, {u, g ⟨i, h⟩}} else {{v₀, f i}}
    Compatible L c N ∧
    (∀ v : Point, deg (PSet L \ Absorbed N) v + deg (Absorbed N) v = deg (PSet L) v) ∧
    deg (Absorbed N) v₀ = k ∧
    (∀ v : Point, (∃ i : Fin k, f i = v) → 1 ≤ deg (Absorbed N) v) ∧
    ((∃ i : Fin k, f i = u) → G'.card + 1 ≤ deg (Absorbed N) u) := by
  intro N
  have hS_def (i : Fin k) : ∀ (A : ↑(TSet L)), c A = i → A.1 ⊆ ((TSet L).attach.filter fun B => c B = i).biUnion fun B => B.1 :=
    fun A hA w hw => mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hA⟩, hw⟩
  have hcone_mem (i : Fin k) : ({v₀, f i} : Block) ∈ PSet L :=
    cone_pair_mem hsize hlin hcov hv₀ (mem_erase.mp (hf_V i).1).1
  have huv₀ : u ≠ v₀ := (mem_erase.mp hu).1
  have hgv₀ (i : G') : g i ≠ v₀ := (mem_erase.mp (nb_G11_sub_V11 (hg_nb i).1)).1
  have hgu (i : G') : g i ≠ u := fun h => nb_G11_not_self (h ▸ (hg_nb i).1)
  have hcomp : Compatible L c N := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i e he; dsimp only [N] at he; split_ifs at he with hi
      · rcases mem_insert.mp he with rfl | he
        · exact hcone_mem i
        · rw [mem_singleton.mp he]; exact (mem_filter.mp (mem_nb.mp (hg_nb ⟨i, hi⟩).1)).1
      · rw [mem_singleton.mp he]; exact hcone_mem i
    · intro i a ha b hb hab; dsimp only [N] at ha hb; split_ifs at ha hb with hi
      · rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
        · exact (hab rfl).elim
        · rw [mem_singleton.mp hb]; rw [disjoint_left]; intro w hw1 hw2
          simp only [mem_insert, mem_singleton] at hw1 hw2
          rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
          · exact huv₀ h.symm
          · exact hgv₀ ⟨i, hi⟩ h.symm
          · exact (hGu i hi).1 h
          · exact (hg_nb ⟨i, hi⟩).2.1 h.symm
        · rw [mem_singleton.mp ha]; rw [disjoint_left]; intro w hw1 hw2
          simp only [mem_insert, mem_singleton] at hw1 hw2
          rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
          · exact huv₀ h
          · exact (hGu i hi).1 h.symm
          · exact hgv₀ ⟨i, hi⟩ h
          · exact (hg_nb ⟨i, hi⟩).2.1 h
        · rw [mem_singleton.mp ha, mem_singleton.mp hb] at hab; exact (hab rfl).elim
      · rw [mem_singleton.mp ha, mem_singleton.mp hb] at hab; exact (hab rfl).elim
    · intro A e he
      have hAsub := hS_def (c A) A rfl
      have hv₀A : v₀ ∉ A.1 := fun h => by
        have : 0 < deg (TSet L) v₀ := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨A.2, h⟩⟩; omega
      dsimp only [N] at he; split_ifs at he with hi
      · rcases mem_insert.mp he with rfl | he
        · rw [disjoint_left]; intro w hwA hwe; simp only [mem_insert, mem_singleton] at hwe
          rcases hwe with rfl | rfl
          · exact hv₀A hwA
          · exact (hf_V (c A)).2 (hAsub hwA)
        · rw [mem_singleton.mp he, disjoint_left]; intro w hwA hwe; simp only [mem_insert, mem_singleton] at hwe
          rcases hwe with rfl | rfl
          · exact (hGu (c A) hi).2 (hAsub hwA)
          · exact (hg_nb ⟨c A, hi⟩).2.2 (hAsub hwA)
      · rw [mem_singleton.mp he, disjoint_left]; intro w hwA hwe; simp only [mem_insert, mem_singleton] at hwe
        rcases hwe with rfl | rfl
        · exact hv₀A hwA
        · exact (hf_V (c A)).2 (hAsub hwA)
    · intro i j hij; rw [disjoint_left]; intro e hei hej
      have hcone_ne_u (i' : Fin k) (j' : G') : ({v₀, f i'} : Block) ≠ {u, g j'} := fun h => by
        have hm : v₀ ∈ ({u, g j'} : Block) := h ▸ (by simp)
        simp only [mem_insert, mem_singleton] at hm
        exact hm.elim huv₀.symm (hgv₀ j').symm
      dsimp only [N] at hei hej
      split_ifs at hei hej with hi hj
      · rcases mem_insert.mp hei with rfl | hei <;> rcases mem_insert.mp hej with he | hej
        · exact hij (hf_inj (insert_inj' (mem_erase.mp (hf_V i).1).1 he))
        · exact hcone_ne_u i ⟨j, hj⟩ (mem_singleton.mp hej)
        · exact hcone_ne_u j ⟨i, hi⟩ (he.symm.trans (mem_singleton.mp hei))
        · rw [mem_singleton.mp hei] at hej
          have hge := insert_inj' (hgu ⟨i, hi⟩) (mem_singleton.mp hej)
          exact hij (congrArg Subtype.val (hg_inj hge))
      · rcases mem_insert.mp hei with rfl | hei
        · exact hij (hf_inj (insert_inj' (mem_erase.mp (hf_V i).1).1 (mem_singleton.mp hej)))
        · exact hcone_ne_u j ⟨i, hi⟩ ((mem_singleton.mp hej).symm.trans (mem_singleton.mp hei))
      · rw [mem_singleton.mp hei] at hej
        rcases mem_insert.mp hej with he | he
        · exact hij (hf_inj (insert_inj' (mem_erase.mp (hf_V i).1).1 he))
        · exact hcone_ne_u i ⟨j, ‹j ∈ G'›⟩ (mem_singleton.mp he)
      · exact hij (hf_inj (insert_inj' (mem_erase.mp (hf_V i).1).1 ((mem_singleton.mp hei).symm.trans (mem_singleton.mp hej))))
  have hsubP : Absorbed N ⊆ PSet L := fun e he => by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he; exact hcomp.pairs i hi
  have hsplit (v : Point) : deg (PSet L \ Absorbed N) v + deg (Absorbed N) v = deg (PSet L) v := by
    have heq : ((PSet L \ Absorbed N).filter fun e => v ∈ e) ∪ ((Absorbed N).filter fun e => v ∈ e) =
        (PSet L).filter fun e => v ∈ e := by
      ext e; simp only [mem_union, mem_filter, mem_sdiff]
      exact ⟨fun h => h.elim (fun h => ⟨h.1.1, h.2⟩) (fun h => ⟨mem_filter.mp (hsubP h.1), h.2⟩),
        fun h => by by_cases hm : e ∈ Absorbed N; exact Or.inr ⟨hm, h.2⟩; exact Or.inl ⟨⟨h.1, hm⟩, h.2⟩⟩
    have hdj : Disjoint ((PSet L \ Absorbed N).filter fun e => v ∈ e) ((Absorbed N).filter fun e => v ∈ e) :=
      disjoint_left.mpr fun e h1 h2 => (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
    have h := card_union_of_disjoint hdj; rw [heq] at h; exact h.symm
  have hcone_in (i : Fin k) : ({v₀, f i} : Block) ∈ Absorbed N :=
    mem_biUnion.mpr ⟨i, mem_univ _, by dsimp only [N]; split_ifs <;> simp⟩
  have hu_in (i : G') : ({u, g i} : Block) ∈ Absorbed N :=
    mem_biUnion.mpr ⟨i.1, mem_univ _, by dsimp only [N]; rw [dif_pos i.2]; simp⟩
  have hdeg_v0 : deg (Absorbed N) v₀ = k := by
    have heq : (Absorbed N).filter (fun e => v₀ ∈ e) = (univ : Finset (Fin k)).image (fun i => ({v₀, f i} : Block)) := by
      ext e; simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨he, hv₀e⟩
        obtain ⟨i, _, hei⟩ := mem_biUnion.mp he
        dsimp only [N] at hei; split_ifs at hei with hi
        · rcases mem_insert.mp hei with rfl | hei
          · exact ⟨i, rfl⟩
          · rw [mem_singleton.mp hei] at hv₀e; simp only [mem_insert, mem_singleton] at hv₀e
            exact (hv₀e.elim huv₀.symm (hgv₀ ⟨i, hi⟩).symm).elim
        · exact ⟨i, (mem_singleton.mp hei).symm⟩
      · rintro ⟨i, rfl⟩; exact ⟨hcone_in i, by simp⟩
    change ((Absorbed N).filter fun e => v₀ ∈ e).card = k
    rw [heq, card_image_of_injective _ (fun i j he => hf_inj (insert_inj' (mem_erase.mp (hf_V i).1).1 he)),
      card_univ, Fintype.card_fin]
  have hdeg_hit (v : Point) (hv : ∃ i : Fin k, f i = v) : 1 ≤ deg (Absorbed N) v := by
    obtain ⟨i, rfl⟩ := hv
    exact card_pos.mpr ⟨{v₀, f i}, mem_filter.mpr ⟨hcone_in i, by simp⟩⟩
  have hdeg_u (hu_hit : ∃ i : Fin k, f i = u) : G'.card + 1 ≤ deg (Absorbed N) u := by
    obtain ⟨iu, hiu⟩ := hu_hit
    let S := insert ({v₀, u} : Block) ((univ : Finset G').image fun i => ({u, g i} : Block))
    have hS_sub : S ⊆ (Absorbed N).filter fun e => u ∈ e := by
      intro e he; rcases mem_insert.mp he with rfl | he
      · exact mem_filter.mpr ⟨hiu ▸ hcone_in iu, by simp⟩
      · obtain ⟨i, _, rfl⟩ := mem_image.mp he
        exact mem_filter.mpr ⟨hu_in i, by simp⟩
    have hnot : ({v₀, u} : Block) ∉ (univ : Finset G').image (fun i => ({u, g i} : Block)) := by
      intro h; obtain ⟨i, _, he⟩ := mem_image.mp h
      have hv : v₀ ∈ ({u, g i} : Block) := he ▸ (by simp)
      simp only [mem_insert, mem_singleton] at hv
      exact hv.elim huv₀.symm (hgv₀ i).symm
    have hcardS : S.card = G'.card + 1 := by
      rw [card_insert_of_notMem hnot,
        card_image_of_injective _ (fun i j he => hg_inj (insert_inj' (hgu i) he)),
        card_univ, Fintype.card_coe]
    exact hcardS ▸ card_le_card hS_sub
  exact ⟨hcomp, hsplit, hdeg_v0, hdeg_hit, hdeg_u⟩

/- ### Case `m = 15` (`k = 8`) -/

private lemma solve_m15 {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hsupp : ((TSet L).biUnion id).card = 11)
    (hm15 : (TSet L).card = 15) : Colorable L := by
  obtain ⟨v₀, hv₀, hbounds⟩ := exists_cone hsize hlin hcov hmax hsupp
  have h5 : ∀ v ∈ V11 v₀, deg (TSet L) v ≤ 5 := fun v hv => (hbounds v (mem_erase.mp hv).1).2
  have hsum_def : ∑ v ∈ V11 v₀, (5 - deg (TSet L) v) = 10 := by
    have := sum_deficit_eq hsize hlin hcov hmax hv₀ h5; omega
  have hG11_card : (G11 L v₀).card = 10 := by
    have := G11_card_eq hsize hlin hcov hmax hv₀; omega
  have hG11_2 : ∀ e ∈ G11 L v₀, e.card = 2 := fun e he => (mem_filter.mp (mem_filter.mp he).1).2
  -- No vertex in V11 has deg_T = 1 (4 + 8 = 12 > 10)
  have hge2 : ∀ v ∈ V11 v₀, 2 ≤ deg (TSet L) v := by
    intro u hu
    have hpos := (hbounds u (mem_erase.mp hu).1).1
    by_contra! hlt
    have hu1 : deg (TSet L) u = 1 := by omega
    have hnb_card : (nb (G11 L v₀) u).card = 8 := by
      rw [nb_card hG11_2]; have := deg_G11_eq hsize hlin hcov hmax hv₀ (mem_erase.mp hu).1; omega
    have hsub : insert u (nb (G11 L v₀) u) ⊆ V11 v₀ :=
      insert_subset_iff.mpr ⟨hu, nb_G11_sub_V11⟩
    have hsum_ge : 12 ≤ ∑ v ∈ V11 v₀, (5 - deg (TSet L) v) := by
      calc 12 = (5 - deg (TSet L) u) + ∑ _v ∈ nb (G11 L v₀) u, 1 := by simp [hu1, hnb_card]
        _ ≤ (5 - deg (TSet L) u) + ∑ v ∈ nb (G11 L v₀) u, (5 - deg (TSet L) v) :=
            Nat.add_le_add_left (sum_le_sum fun w hw => by
              have := nb_G11_deg_le4 hsize hlin hcov hmax hv₀ hw; omega) _
        _ = ∑ v ∈ insert u (nb (G11 L v₀) u), (5 - deg (TSet L) v) :=
            (sum_insert (f := fun v => 5 - deg (TSet L) v) nb_G11_not_self).symm
        _ ≤ ∑ v ∈ V11 v₀, (5 - deg (TSet L) v) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    omega
  let R : Block := (V11 v₀).filter fun v => deg (TSet L) v = 2
  let R' : Block := (V11 v₀).filter fun v => deg (TSet L) v ≤ 3
  -- |R| ≤ 1 (6 + 6 - 1 = 11 > 10)
  have hR_le1 : R.card ≤ 1 := by
    by_contra! h2
    obtain ⟨u, hu, w, hw, huw⟩ := one_lt_card.mp h2
    have hdu : deg (G11 L v₀) u = 6 := by
      have := deg_G11_eq hsize hlin hcov hmax hv₀ (mem_erase.mp (mem_filter.mp hu).1).1
      have := (mem_filter.mp hu).2; omega
    have hdw : deg (G11 L v₀) w = 6 := by
      have := deg_G11_eq hsize hlin hcov hmax hv₀ (mem_erase.mp (mem_filter.mp hw).1).1
      have := (mem_filter.mp hw).2; omega
    have hge := (pair_union_edges_ge hG11_2 huw).trans (card_le_card (filter_subset _ _))
    omega
  -- |R'| ≤ 5 (2 * |R'| ≤ 10)
  have hR'_le5 : R'.card ≤ 5 := by
    have hle : 2 * R'.card ≤ ∑ v ∈ V11 v₀, (5 - deg (TSet L) v) := by
      calc 2 * R'.card = ∑ _v ∈ R', 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ R', (5 - deg (TSet L) v) := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
    omega
  obtain ⟨c, hc, hpaired⟩ := eight_coloring (TSet L) (by omega)
    (fun a ha => triple_card_eq3 hmax ha) (fun a ha b hb => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1)
  obtain ⟨hS6, hSinter, hSfreq⟩ := triple_colors_info hlin hmax c hc hpaired
  let S (i : Fin 8) : Block := ((TSet L).attach.filter fun A => c A = i).biUnion fun A => A.1
  have hpick := pick_cone (k := 8) le_rfl (by simp [V11] : (V11 v₀).card = 11) S hS6 hSinter
    (fun v hv => by rw [hSfreq v]; exact h5 v hv)
  by_cases hR0 : R.card = 0
  · -- Case |R| = 0: every v ∈ V11 has deg_T ≥ 3 (deg_P ≤ 5).
    -- Steered 8-star covers all of R' (|R'| ≤ 5). Maximize |A| keeping the 8-star on R', then Cone-Swap Lemma!
    obtain ⟨f₀, hf₀_inj, hf₀_V, hf₀_cov, _⟩ := steer_cone_avoid (Q := R') (avoid := ∅)
      (filter_subset _ _) S
      (fun v hv => by rw [hSfreq v]; have := (mem_filter.mp hv).2; omega) hpick
    -- Define valid assignments A ⊆ PSet L × Fin 8 keeping 8-star at v₀ covering R'!
    let Entry := Block × Fin 8
    let ValidA (A : Finset Entry) : Prop :=
      (∀ p ∈ A, p.1 ∈ PSet L ∧ ∀ T : ↑(TSet L), c T = p.2 → Disjoint T.1 p.1) ∧
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)) ∧
      (∀ i : Fin 8, ∃ v ∈ V11 v₀, ({v₀, v}, i) ∈ A) ∧
      (∀ v ∈ R', ∃ i : Fin 8, ({v₀, v}, i) ∈ A)
    let A₀ : Finset Entry := (univ : Finset (Fin 8)).image fun i => ({v₀, f₀ i}, i)
    have hA₀_val : ValidA A₀ := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp; obtain ⟨i, _, rfl⟩ := mem_image.mp hp
        refine ⟨cone_pair_mem hsize hlin hcov hv₀ (mem_erase.mp (hf₀_V i).1).1, fun T hT => ?_⟩
        rw [disjoint_left]; intro w hwT hwe; simp only [mem_insert, mem_singleton] at hwe
        rcases hwe with hv | hv
        · have : 0 < deg (TSet L) v₀ := card_pos.mpr ⟨T.1, mem_filter.mpr ⟨T.2, hv ▸ hwT⟩⟩; omega
        · exact (hf₀_V i).2 (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hT⟩, hv ▸ hwT⟩)
      · intro p hp q hq hpq
        obtain ⟨i, _, rfl⟩ := mem_image.mp hp; obtain ⟨j, _, rfl⟩ := mem_image.mp hq
        have hij : i ≠ j := fun h => hpq (by subst h; rfl)
        exact ⟨fun he => hij (hf₀_inj (insert_inj' (mem_erase.mp (hf₀_V i).1).1 he)), fun h => (hij h).elim⟩
      · intro i; exact ⟨f₀ i, (hf₀_V i).1, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
      · intro v hv; obtain ⟨i, rfl⟩ := hf₀_cov v hv; exact ⟨i, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
    let cand := ((PSet L).product (univ : Finset (Fin 8))).powerset.filter ValidA
    have hmem_cand (A : Finset Entry) : A ∈ cand ↔ ValidA A :=
      ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_powerset.mpr fun p hp =>
        mem_product.mpr ⟨(h.1 p hp).1, mem_univ _⟩, h⟩⟩
    obtain ⟨A, hAC, hAmax⟩ := exists_max_image cand card ⟨A₀, (hmem_cand _).mpr hA₀_val⟩
    have hA : ValidA A := (hmem_cand A).mp hAC
    let N (i : Fin 8) : Space := (A.filter fun p => p.2 = i).image Prod.fst
    have hN_mem (i : Fin 8) (e : Block) : e ∈ N i ↔ (e, i) ∈ A := by
      constructor
      · intro he; obtain ⟨⟨a, j⟩, hp, hpe⟩ := mem_image.mp he
        have hpi := (mem_filter.mp hp).2; cases hpe; cases hpi; exact (mem_filter.mp hp).1
      · intro h; exact mem_image.mpr ⟨(e, i), mem_filter.mpr ⟨h, rfl⟩, rfl⟩
    have hAbs_eq : Absorbed N = A.image Prod.fst := by
      ext e; constructor
      · intro h; obtain ⟨i, _, hi⟩ := mem_biUnion.mp h; exact mem_image.mpr ⟨(e, i), (hN_mem i e).mp hi, rfl⟩
      · intro h; obtain ⟨⟨a, i⟩, ha, rfl⟩ := mem_image.mp h; exact mem_biUnion.mpr ⟨i, mem_univ _, (hN_mem i a).mpr ha⟩
    have hN_comp : Compatible L c N := by
      refine ⟨fun i e he => (hA.1 (e, i) ((hN_mem i e).mp he)).1,
        fun i a ha b hb hab => (hA.2.1 (a, i) ((hN_mem i a).mp ha) (b, i) ((hN_mem i b).mp hb)
          (fun h => hab (congrArg Prod.fst h))).2 rfl,
        fun T e he => (hA.1 (e, c T) ((hN_mem (c T) e).mp he)).2 T rfl,
        fun i j hij => disjoint_left.mpr fun e hi hj =>
          (hA.2.1 (e, i) ((hN_mem i e).mp hi) (e, j) ((hN_mem j e).mp hj)
            (fun h => hij (congrArg Prod.snd h))).1 rfl⟩
    let E := PSet L \ Absorbed N
    let ac (v : Point) := (A.filter fun p => v ∈ p.1).card
    have hres_split (v : Point) : deg E v + ac v = deg (PSet L) v := by
      let Fv := (PSet L).filter fun e => v ∈ e
      have hinter : Fv ∩ A.image Prod.fst = (A.filter fun p => v ∈ p.1).image Prod.fst := by
        ext e; constructor
        · intro h; obtain ⟨h1, h2⟩ := mem_inter.mp h; obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
          exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, (mem_filter.mp h1).2⟩, rfl⟩
        · intro h; obtain ⟨p, hp, rfl⟩ := mem_image.mp h; obtain ⟨hpA, hvp⟩ := mem_filter.mp hp
          exact mem_inter.mpr ⟨mem_filter.mpr ⟨(hA.1 p hpA).1, hvp⟩, mem_image.mpr ⟨p, hpA, rfl⟩⟩
      have hcard_int : (Fv ∩ A.image Prod.fst).card = ac v := by
        rw [hinter]
        exact card_image_of_injOn fun p hp q hq he => by
          by_contra hne; exact (hA.2.1 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hne).1 he
      have hsdiff : Fv \ A.image Prod.fst = E.filter fun e => v ∈ e := by
        ext e; simp only [Fv, E, hAbs_eq, mem_sdiff, mem_filter]; tauto
      have h := card_sdiff_add_card_inter Fv (A.image Prod.fst)
      rw [hsdiff, hcard_int] at h; exact h
    have hac_v0 : 8 ≤ ac v₀ := by
      have hsub : (univ : Finset (Fin 8)).image (fun i => (({v₀, (hA.2.2.1 i).choose} : Block), i)) ⊆
          A.filter fun p => v₀ ∈ p.1 := by
        intro p hp; obtain ⟨i, _, rfl⟩ := mem_image.mp hp
        exact mem_filter.mpr ⟨(hA.2.2.1 i).choose_spec.2, by simp⟩
      have h1 := card_le_card hsub
      rw [card_image_of_injective _ (fun i j he => congrArg Prod.snd he), card_univ, Fintype.card_fin] at h1
      exact h1
    have hdeg_le4 (v : Point) : deg E v ≤ 4 := by
      have hsp := hres_split v
      have hdp := deg_pair_add_two_triple hsize hlin hcov hmax v
      by_cases hv : v = v₀
      · subst v; omega
      · have hv11 : v ∈ V11 v₀ := mem_erase.mpr ⟨hv, mem_univ _⟩
        have hge3 : 3 ≤ deg (TSet L) v := by
          have := hge2 v hv11
          by_contra! hlt
          have h2 : deg (TSet L) v = 2 := by omega
          have : 0 < R.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv11, h2⟩⟩
          omega
        by_cases h3v : deg (TSet L) v = 3
        · obtain ⟨i, hi⟩ := hA.2.2.2 v (mem_filter.mpr ⟨hv11, by omega⟩)
          have h1 : 1 ≤ ac v := card_pos.mpr ⟨({v₀, v}, i), mem_filter.mpr ⟨hi, by simp⟩⟩
          omega
        · omega
    -- Cone-Swap Matching Lemma: any tight vertex u has at most 1 neighbor in E inside Tight E 4!
    let usedA (v : Point) : Finset (Fin 8) :=
      (univ.filter fun i => v ∈ S i) ∪ (A.filter fun p => v ∈ p.1).image Prod.snd
    have hused_card (v : Point) : (usedA v).card = deg (TSet L) v + ac v := by
      have hpc : ((A.filter fun p => v ∈ p.1).image Prod.snd).card = ac v :=
        card_image_of_injOn fun p hp q hq he => by
          by_contra hne
          exact disjoint_left.mp ((hA.2.1 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hne).2 he)
            (mem_filter.mp hp).2 (mem_filter.mp hq).2
      have hdj : Disjoint (univ.filter fun i => v ∈ S i) ((A.filter fun p => v ∈ p.1).image Prod.snd) := by
        rw [disjoint_left]; intro i h1 h2
        obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp (mem_filter.mp h1).2
        obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
        exact disjoint_left.mp ((hA.1 p (mem_filter.mp hp).1).2 T (mem_filter.mp hT).2) hvT (mem_filter.mp hp).2
      rw [card_union_of_disjoint hdj, hSfreq v, hpc]
    have htight_info (v : Point) (hv : deg E v = 4) :
        v ∈ R' ∧ deg (TSet L) v = 3 ∧ ac v = 1 ∧ (usedA v).card = 4 ∧
        ∃ i : Fin 8, ({v₀, v}, i) ∈ A := by
      have hsp := hres_split v; have hdp := deg_pair_add_two_triple hsize hlin hcov hmax v
      have hnv0 : v ≠ v₀ := fun h => by subst h; omega
      have hv11 : v ∈ V11 v₀ := mem_erase.mpr ⟨hnv0, mem_univ _⟩
      have hge3 : 3 ≤ deg (TSet L) v := by
        have := hge2 v hv11; by_contra! hlt
        have : 0 < R.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv11, by omega⟩⟩; omega
      have h3v : deg (TSet L) v = 3 := by omega
      have hvR' : v ∈ R' := mem_filter.mpr ⟨hv11, by omega⟩
      obtain ⟨i, hi⟩ := hA.2.2.2 v hvR'
      have h1v : ac v = 1 := by omega
      exact ⟨hvR', h3v, h1v, by rw [hused_card v, h3v, h1v], i, hi⟩
    have hno_add (x y : Point) (he : ({x, y} : Block) ∈ E) : usedA x ∪ usedA y = univ := by
      apply eq_univ_of_forall; intro i; by_contra hi
      let p : Entry := ({x, y}, i)
      have hnotA : p ∉ A := fun h => (mem_sdiff.mp he).2 (hAbs_eq ▸ mem_image.mpr ⟨p, h, rfl⟩)
      have hfree (z : Point) (hz : z ∈ ({x, y} : Block)) : i ∉ usedA z := by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact fun h => hi (mem_union_left _ h)
        · exact fun h => hi (mem_union_right _ h)
      have hval' : ValidA (insert p A) := by
        refine ⟨?_, ?_, fun j => ?_, fun v hv => ?_⟩
        · intro q hq; rcases mem_insert.mp hq with rfl | hq
          · refine ⟨(mem_sdiff.mp he).1, fun T hT => disjoint_left.mpr fun w hwT hwp =>
              hfree w hwp (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
                mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hT⟩, hwT⟩⟩))⟩
          · exact hA.1 q hq
        · intro q hq r hr hqr
          have hnew (q : Entry) (hq : q ∈ A) : p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1) :=
            ⟨fun eq => (mem_sdiff.mp he).2 (hAbs_eq ▸ mem_image.mpr ⟨q, hq, eq.symm⟩),
             fun eq => disjoint_left.mpr fun w hwp hwq =>
               hfree w hwp (mem_union_right _ (mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, hwq⟩, eq.symm⟩))⟩
          rcases mem_insert.mp hq with rfl | hq <;> rcases mem_insert.mp hr with rfl | hr
          · exact (hqr rfl).elim
          · exact hnew r hr
          · exact ⟨(hnew q hq).1.symm, fun eq => ((hnew q hq).2 eq.symm).symm⟩
          · exact hA.2.1 q hq r hr hqr
        · obtain ⟨v, hv, hvi⟩ := hA.2.2.1 j; exact ⟨v, hv, mem_insert_of_mem hvi⟩
        · obtain ⟨j, hj⟩ := hA.2.2.2 v hv; exact ⟨j, mem_insert_of_mem hj⟩
      have hle := hAmax (insert p A) ((hmem_cand _).mpr hval')
      rw [card_insert_of_notMem hnotA] at hle; omega
    refine color_of_simple_seed hsize (by decide) hc hN_comp hdeg_le4 ?_
    intro B hB hne
    obtain ⟨u, huB⟩ := hne
    refine ⟨u, huB, ?_⟩
    by_contra! hgt1
    obtain ⟨e₁, he₁, e₂, he₂, he12⟩ := one_lt_card.mp hgt1
    obtain ⟨he₁E, hue₁, he₁B⟩ := mem_filter.mp he₁
    obtain ⟨he₂E, hue₂, he₂B⟩ := mem_filter.mp he₂
    obtain ⟨v₁, hv₁u, rfl⟩ := ends_of_pair (mem_filter.mp (mem_sdiff.mp he₁E).1).2 hue₁
    obtain ⟨v₂, hv₂u, rfl⟩ := ends_of_pair (mem_filter.mp (mem_sdiff.mp he₂E).1).2 hue₂
    have hv12 : v₁ ≠ v₂ := fun h => he12 (by rw [h])
    have hu_info := htight_info u (mem_filter.mp (hB huB)).2
    have hv1_info := htight_info v₁ (mem_filter.mp (hB (he₁B (by simp)))).2
    have hv2_info := htight_info v₂ (mem_filter.mp (hB (he₂B (by simp)))).2
    obtain ⟨cu, hcu⟩ := hu_info.2.2.2.2
    obtain ⟨cv1, hcv1⟩ := hv1_info.2.2.2.2
    -- Complementary 4-sets: usedA v₁ = univ \ usedA u and usedA v₂ = univ \ usedA u
    have hcompl (w : Point) (hw : (usedA w).card = 4) (huni : usedA u ∪ usedA w = univ) :
        usedA w = univ \ usedA u := by
      have hs := card_union_add_card_inter (usedA u) (usedA w)
      rw [huni, hu_info.2.2.2.1, hw, card_univ, Fintype.card_fin] at hs
      have hi : usedA u ∩ usedA w = ∅ := card_eq_zero.mp (by omega)
      ext j; rw [mem_sdiff]; constructor
      · intro hj; refine ⟨mem_univ _, fun hu' => notMem_empty j (hi ▸ mem_inter.mpr ⟨hu', hj⟩)⟩
      · rintro ⟨_, hnu⟩; exact (mem_union.mp (huni.symm ▸ mem_univ j)).resolve_left hnu
    have hv1_eq := hcompl v₁ hv1_info.2.2.2.1 (hno_add u v₁ he₁E)
    have hv2_eq := hcompl v₂ hv2_info.2.2.2.1 (hno_add u v₂ he₂E)
    have hcu_in_u : cu ∈ usedA u := mem_union_right _ (mem_image.mpr ⟨({v₀, u}, cu), mem_filter.mpr ⟨hcu, by simp⟩, rfl⟩)
    have hcv1_in_v1 : cv1 ∈ usedA v₁ := mem_union_right _ (mem_image.mpr ⟨({v₀, v₁}, cv1), mem_filter.mpr ⟨hcv1, by simp⟩, rfl⟩)
    have hcu_not_v1 : cu ∉ usedA v₁ := fun h => (mem_sdiff.mp (hv1_eq ▸ h)).2 hcu_in_u
    have hcu_not_v2 : cu ∉ usedA v₂ := fun h => (mem_sdiff.mp (hv2_eq ▸ h)).2 hcu_in_u
    have hcv1_not_u : cv1 ∉ usedA u := (mem_sdiff.mp (hv1_eq ▸ hcv1_in_v1)).2
    have hne_c : cu ≠ cv1 := fun h => hcv1_not_u (h ▸ hcu_in_u)
    -- Unique absorbed edge at u is ({v₀, u}, cu), and at v₁ is ({v₀, v₁}, cv1)!
    have huniq_u : ∀ p ∈ A, u ∈ p.1 → p = ({v₀, u}, cu) := fun p hp hup => by
      obtain ⟨s, hs⟩ := card_eq_one.mp hu_info.2.2.1
      have h1 : p = s := mem_singleton.mp (hs ▸ mem_filter.mpr ⟨hp, hup⟩)
      have h2 : (({v₀, u} : Block), cu) = s := mem_singleton.mp (hs ▸ mem_filter.mpr ⟨hcu, by simp⟩)
      exact h1.trans h2.symm
    have huniq_v1 : ∀ p ∈ A, v₁ ∈ p.1 → p = ({v₀, v₁}, cv1) := fun p hp hvp => by
      obtain ⟨s, hs⟩ := card_eq_one.mp hv1_info.2.2.1
      have h1 : p = s := mem_singleton.mp (hs ▸ mem_filter.mpr ⟨hp, hvp⟩)
      have h2 : (({v₀, v₁} : Block), cv1) = s := mem_singleton.mp (hs ▸ mem_filter.mpr ⟨hcv1, by simp⟩)
      exact h1.trans h2.symm
    -- Swap ({v₀, u}, cu) <-> ({v₀, v₁}, cv1) and add ({u, v₂}, cu)!
    let p_u : Entry := ({v₀, u}, cu)
    let p_v1 : Entry := ({v₀, v₁}, cv1)
    let q_u : Entry := ({v₀, u}, cv1)
    let q_v1 : Entry := ({v₀, v₁}, cu)
    let q_new : Entry := ({u, v₂}, cu)
    let A_base := (A.erase p_u).erase p_v1
    let A' := insert q_new (insert q_u (insert q_v1 A_base))
    have hne_p : p_u ≠ p_v1 := fun h => hne_c (congrArg Prod.snd h)
    have huv0 : u ≠ v₀ := (mem_erase.mp (mem_filter.mp hu_info.1).1).1
    have hv1v0 : v₁ ≠ v₀ := (mem_erase.mp (mem_filter.mp hv1_info.1).1).1
    have hv2v0 : v₂ ≠ v₀ := (mem_erase.mp (mem_filter.mp hv2_info.1).1).1
    have hbase_no_v0 (q : Entry) (hq : q ∈ A_base) (hcol : q.2 = cu ∨ q.2 = cv1) : v₀ ∉ q.1 := by
      intro hv0q
      have hqA := mem_of_mem_erase (mem_of_mem_erase hq)
      rcases hcol with h | h
      · have hne : q ≠ p_u := fun he => (mem_erase.mp (mem_erase.mp hq).2).1 he
        exact disjoint_left.mp ((hA.2.1 q hqA p_u hcu hne).2 h) hv0q (by simp [p_u])
      · have hne : q ≠ p_v1 := (mem_erase.mp hq).1
        exact disjoint_left.mp ((hA.2.1 q hqA p_v1 hcv1 hne).2 h) hv0q (by simp [p_v1])
    have hbase_no_u (q : Entry) (hq : q ∈ A_base) : u ∉ q.1 := fun huq =>
      (mem_erase.mp (mem_erase.mp hq).2).1 (huniq_u q (mem_of_mem_erase (mem_of_mem_erase hq)) huq)
    have hbase_no_v1 (q : Entry) (hq : q ∈ A_base) : v₁ ∉ q.1 := fun hv1q =>
      (mem_erase.mp hq).1 (huniq_v1 q (mem_of_mem_erase (mem_of_mem_erase hq)) hv1q)
    have hbase_no_v2_cu (q : Entry) (hq : q ∈ A_base) (hcol : q.2 = cu) : v₂ ∉ q.1 := fun hv2q =>
      hcu_not_v2 (mem_union_right _ (mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase hq), hv2q⟩, hcol⟩))
    have hbase_ne_u (q : Entry) (hq : q ∈ A_base) : q.1 ≠ {v₀, u} := fun h => hbase_no_u q hq (h ▸ by simp)
    have hbase_ne_v1 (q : Entry) (hq : q ∈ A_base) : q.1 ≠ {v₀, v₁} := fun h => hbase_no_v1 q hq (h ▸ by simp)
    have hbase_ne_new (q : Entry) (hq : q ∈ A_base) : q.1 ≠ {u, v₂} := fun h => hbase_no_u q hq (h ▸ by simp)
    have hvalA' : ValidA A' := by
      have hpair_ne1 : ({v₀, u} : Block) ≠ {v₀, v₁} := fun h => hv₁u.symm (insert_inj' huv0 h)
      have hpair_ne2 : ({u, v₂} : Block) ≠ {v₀, u} := fun h => hv2v0 (by
        have hm : v₂ ∈ ({v₀, u} : Block) := h ▸ (by simp); simp [hv₂u] at hm; exact hm)
      have hpair_ne3 : ({u, v₂} : Block) ≠ {v₀, v₁} := fun h => huv0 (by
        have hm : u ∈ ({v₀, v₁} : Block) := h ▸ (by simp); simp [hv₁u.symm] at hm; exact hm)
      have hdisj_new_v1 : Disjoint ({u, v₂} : Block) {v₀, v₁} := by
        rw [disjoint_left]; intro w hw1 hw2; simp only [mem_insert, mem_singleton] at hw1 hw2
        rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
        · exact huv0 h
        · exact hv₁u h.symm
        · exact hv2v0 h
        · exact hv12 h.symm
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp; simp only [A', mem_insert] at hp
        rcases hp with rfl | rfl | rfl | hp
        · refine ⟨(mem_sdiff.mp he₂E).1, fun T hT => disjoint_left.mpr fun w hwT hwp => ?_⟩
          simp only [q_new, mem_insert, mem_singleton] at hwp
          rcases hwp with rfl | rfl
          · exact disjoint_left.mp ((hA.1 p_u hcu).2 T hT) hwT (by simp [p_u])
          · exact hcu_not_v2 (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
              mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hT⟩, hwT⟩⟩))
        · refine ⟨(hA.1 p_u hcu).1, fun T hT => disjoint_left.mpr fun w hwT hwp => ?_⟩
          simp only [q_u, mem_insert, mem_singleton] at hwp
          rcases hwp with rfl | rfl
          · exact disjoint_left.mp ((hA.1 p_v1 hcv1).2 T hT) hwT (by simp [p_v1])
          · exact hcv1_not_u (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
              mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hT⟩, hwT⟩⟩))
        · refine ⟨(hA.1 p_v1 hcv1).1, fun T hT => disjoint_left.mpr fun w hwT hwp => ?_⟩
          simp only [q_v1, mem_insert, mem_singleton] at hwp
          rcases hwp with rfl | rfl
          · exact disjoint_left.mp ((hA.1 p_u hcu).2 T hT) hwT (by simp [p_u])
          · exact hcu_not_v1 (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
              mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hT⟩, hwT⟩⟩))
        · exact hA.1 p (mem_of_mem_erase (mem_of_mem_erase hp))
      · intro p hp q hq hpq; simp only [A', mem_insert] at hp hq
        have hdj_base_qnew (r : Entry) (hr : r ∈ A_base) : q_new.1 ≠ r.1 ∧ (q_new.2 = r.2 → Disjoint q_new.1 r.1) :=
          ⟨(hbase_ne_new r hr).symm, fun hcol => disjoint_left.mpr fun w hw1 hw2 => by
            simp only [q_new, mem_insert, mem_singleton] at hw1
            exact hw1.elim (fun h => hbase_no_u r hr (h ▸ hw2)) (fun h => hbase_no_v2_cu r hr hcol.symm (h ▸ hw2))⟩
        have hdj_base_qu (r : Entry) (hr : r ∈ A_base) : q_u.1 ≠ r.1 ∧ (q_u.2 = r.2 → Disjoint q_u.1 r.1) :=
          ⟨(hbase_ne_u r hr).symm, fun hcol => disjoint_left.mpr fun w hw1 hw2 => by
            simp only [q_u, mem_insert, mem_singleton] at hw1
            exact hw1.elim (fun h => hbase_no_v0 r hr (Or.inr hcol.symm) (h ▸ hw2)) (fun h => hbase_no_u r hr (h ▸ hw2))⟩
        have hdj_base_qv1 (r : Entry) (hr : r ∈ A_base) : q_v1.1 ≠ r.1 ∧ (q_v1.2 = r.2 → Disjoint q_v1.1 r.1) :=
          ⟨(hbase_ne_v1 r hr).symm, fun hcol => disjoint_left.mpr fun w hw1 hw2 => by
            simp only [q_v1, mem_insert, mem_singleton] at hw1
            exact hw1.elim (fun h => hbase_no_v0 r hr (Or.inl hcol.symm) (h ▸ hw2)) (fun h => hbase_no_v1 r hr (h ▸ hw2))⟩
        rcases hp with rfl | rfl | rfl | hp <;> rcases hq with rfl | rfl | rfl | hq
        · exact (hpq rfl).elim
        · exact ⟨hpair_ne2, fun h => (hne_c h).elim⟩
        · exact ⟨hpair_ne3, fun _ => hdisj_new_v1⟩
        · exact hdj_base_qnew q hq
        · exact ⟨hpair_ne2.symm, fun h => (hne_c h.symm).elim⟩
        · exact (hpq rfl).elim
        · exact ⟨hpair_ne1, fun h => (hne_c h.symm).elim⟩
        · exact hdj_base_qu q hq
        · exact ⟨hpair_ne3.symm, fun _ => hdisj_new_v1.symm⟩
        · exact ⟨hpair_ne1.symm, fun h => (hne_c h).elim⟩
        · exact (hpq rfl).elim
        · exact hdj_base_qv1 q hq
        · exact ⟨(hdj_base_qnew p hp).1.symm, fun h => ((hdj_base_qnew p hp).2 h.symm).symm⟩
        · exact ⟨(hdj_base_qu p hp).1.symm, fun h => ((hdj_base_qu p hp).2 h.symm).symm⟩
        · exact ⟨(hdj_base_qv1 p hp).1.symm, fun h => ((hdj_base_qv1 p hp).2 h.symm).symm⟩
        · exact hA.2.1 p (mem_of_mem_erase (mem_of_mem_erase hp)) q (mem_of_mem_erase (mem_of_mem_erase hq)) hpq
      · intro i
        by_cases hi1 : i = cu
        · subst i; exact ⟨v₁, (mem_filter.mp hv1_info.1).1, by simp [A', q_v1]⟩
        · by_cases hi2 : i = cv1
          · subst i; exact ⟨u, (mem_filter.mp hu_info.1).1, by simp [A', q_u]⟩
          · obtain ⟨v, hv, hvi⟩ := hA.2.2.1 i
            exact ⟨v, hv, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
              (mem_erase.mpr ⟨fun h => hi2 (congrArg Prod.snd h),
                mem_erase.mpr ⟨fun h => hi1 (congrArg Prod.snd h), hvi⟩⟩)))⟩
      · intro v hv
        by_cases hvu : v = u
        · subst v; exact ⟨cv1, by simp [A', q_u]⟩
        · by_cases hvv1 : v = v₁
          · subst v; exact ⟨cu, by simp [A', q_v1]⟩
          · obtain ⟨i, hi⟩ := hA.2.2.2 v hv
            exact ⟨i, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
              (mem_erase.mpr ⟨fun h => hvv1 (insert_inj' (mem_erase.mp (mem_filter.mp hv).1).1 (congrArg Prod.fst h)),
                mem_erase.mpr ⟨fun h => hvu (insert_inj' (mem_erase.mp (mem_filter.mp hv).1).1 (congrArg Prod.fst h)), hi⟩⟩)))⟩
    have hcard_base : A_base.card + 2 = A.card := by
      have h1 := card_erase_add_one (mem_erase.mpr ⟨hne_p.symm, hcv1⟩ : p_v1 ∈ A.erase p_u)
      have h2 : (A.erase p_u).card + 1 = A.card := card_erase_add_one hcu
      change A_base.card + 1 = (A.erase p_u).card at h1; omega
    have hq_not1 : q_v1 ∉ A_base := fun h => hbase_ne_v1 q_v1 h rfl
    have hq_not2 : q_u ∉ insert q_v1 A_base := by
      simp only [mem_insert, not_or]
      exact ⟨fun h => hne_c (congrArg Prod.snd h).symm, fun h => hbase_ne_u q_u h rfl⟩
    have hq_not3 : q_new ∉ insert q_u (insert q_v1 A_base) := by
      simp only [mem_insert, not_or]
      exact ⟨fun h => hne_c (congrArg Prod.snd h),
        fun h => huv0 (by
          have h1 : ({u, v₂} : Block) = {v₀, v₁} := congrArg Prod.fst h
          have hm : u ∈ ({v₀, v₁} : Block) := h1 ▸ (by simp)
          simp [hv₁u.symm] at hm; exact hm),
        fun h => hbase_ne_new q_new h rfl⟩
    have hcardA' : A'.card = A.card + 1 := by
      dsimp only [A']
      rw [card_insert_of_notMem hq_not3, card_insert_of_notMem hq_not2, card_insert_of_notMem hq_not1]
      omega
    have hle := hAmax A' ((hmem_cand _).mpr hvalA')
    omega
  · -- Case |R| = 1: R = {u} with deg_T u = 2, and |R'| ≤ 2!
    obtain ⟨u, huR⟩ := card_eq_one.mp (show R.card = 1 by omega)
    have hu_mem : u ∈ R := huR ▸ mem_singleton_self _
    have hu11 : u ∈ V11 v₀ := (mem_filter.mp hu_mem).1
    have hu2 : deg (TSet L) u = 2 := (mem_filter.mp hu_mem).2
    let Vu := nb (G11 L v₀) u
    have hVu6 : Vu.card = 6 := by
      rw [nb_card hG11_2]; have := deg_G11_eq hsize hlin hcov hmax hv₀ (mem_erase.mp hu11).1; omega
    have hR'_le2 : R'.card ≤ 2 := by
      -- sum_{v in insert u Vu} (5 - deg_T v) >= 3 + 6 = 9, so at most 1 extra unit!
      have hsub : insert u Vu ⊆ V11 v₀ := insert_subset_iff.mpr ⟨hu11, nb_G11_sub_V11⟩
      have hsum_uVu : 9 ≤ ∑ v ∈ insert u Vu, (5 - deg (TSet L) v) := by
        rw [sum_insert (s := Vu) (a := u) nb_G11_not_self]
        have hVu_ge : 6 ≤ ∑ v ∈ Vu, (5 - deg (TSet L) v) := by
          calc 6 = ∑ _v ∈ Vu, 1 := by simp [hVu6]
            _ ≤ _ := sum_le_sum fun w hw => by have := nb_G11_deg_le4 hsize hlin hcov hmax hv₀ hw; omega
        omega
      by_contra! h3
      have hsub' : R' \ {u} ⊆ V11 v₀ := sdiff_subset.trans (filter_subset _ _)
      have hR'diff : 2 ≤ (R' \ {u}).card := by
        have huR' : u ∈ R' := mem_filter.mpr ⟨hu11, by omega⟩
        rw [card_sdiff_of_subset (singleton_subset_iff.mpr huR'), card_singleton]; omega
      -- Every v ∈ R' \ {u} has 5 - deg_T v = 2; even if inside Vu, adds +1 over the 1 already counted!
      have hextra : ∀ v ∈ R' \ {u}, 1 ≤ (5 - deg (TSet L) v) - (if v ∈ Vu then 1 else 0) := by
        intro v hv; have hle3 := (mem_filter.mp (mem_sdiff.mp hv).1).2; split_ifs <;> omega
      have htot : ∑ v ∈ V11 v₀, (5 - deg (TSet L) v) ≥
          (∑ v ∈ insert u Vu, (if v = u then 3 else 1)) + ∑ v ∈ R' \ {u}, 1 := by
        have hpt (v : Point) (hv : v ∈ V11 v₀) :
            (if v ∈ insert u Vu then (if v = u then 3 else 1) else 0) +
              (if v ∈ R' \ {u} then 1 else 0) ≤ 5 - deg (TSet L) v := by
          by_cases hvu : v = u
          · subst v; simp [hu2]
          · by_cases hvR' : v ∈ R' \ {u}
            · have hle3 := (mem_filter.mp (mem_sdiff.mp hvR').1).2
              by_cases hvv : v ∈ insert u Vu <;> simp [hvu, hvR', hvv] <;> omega
            · by_cases hvv : v ∈ insert u Vu
              · have hwVu : v ∈ Vu := (mem_insert.mp hvv).resolve_left hvu
                have := nb_G11_deg_le4 hsize hlin hcov hmax hv₀ hwVu
                simp [hvu, hvR', hvv]; omega
              · simp [hvR', hvv]
        have hs := sum_le_sum hpt
        rw [sum_add_distrib, ← sum_filter, ← sum_filter] at hs
        have hf1 : (V11 v₀).filter (fun v => v ∈ insert u Vu) = insert u Vu := by
          ext v; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
        have hf2 : (V11 v₀).filter (fun v => v ∈ R' \ {u}) = R' \ {u} := by
          ext v; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub' h, h⟩⟩
        rw [hf1, hf2] at hs; exact hs
      have h1 : ∑ v ∈ insert u Vu, (if v = u then 3 else 1) = 9 := by
        rw [sum_insert (s := Vu) (a := u) nb_G11_not_self, if_pos rfl]
        have hVu1 : ∑ v ∈ Vu, (if v = u then 3 else 1) = 6 := by
          calc ∑ v ∈ Vu, (if v = u then 3 else 1) = ∑ _v ∈ Vu, 1 :=
                sum_congr rfl fun v hv => if_neg fun h => nb_G11_not_self (h ▸ hv)
            _ = 6 := by simp [hVu6]
        omega
      simp only [sum_const, smul_eq_mul, mul_one] at htot; omega
    -- Steer 8-star covering R' (|R'| ≤ 2) and minimizing |(Vu \ R') ∩ im f|!
    obtain ⟨f, hf_inj, hf_V, hf_cov, hf_min⟩ := steer_cone_avoid (Q := R') (avoid := Vu)
      (filter_subset _ _) S (fun v hv => by rw [hSfreq v]; have := (mem_filter.mp hv).2; omega) hpick
    let Gu : Finset (Fin 8) := univ.filter fun i => u ∉ S i ∧ f i ≠ u
    have hGu5 : Gu.card = 5 := by
      obtain ⟨iu, hiu⟩ := hf_cov u (mem_filter.mpr ⟨hu11, by omega⟩)
      have hsub : (univ.filter fun i : Fin 8 => u ∉ S i).erase iu = Gu := by
        ext i; simp only [Gu, mem_erase, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨hne, hns⟩ => ⟨hns, fun he => hne (hf_inj (he.trans hiu.symm))⟩,
          fun ⟨hns, hne⟩ => ⟨fun he => hne (he ▸ hiu), hns⟩⟩
      have h6 : (univ.filter fun i : Fin 8 => u ∉ S i).card = 6 := by
        have hs := card_filter_add_card_filter_not (s := (univ : Finset (Fin 8))) (p := fun i => u ∈ S i)
        rw [hSfreq u, hu2, card_univ, Fintype.card_fin] at hs; omega
      have hiu_mem : iu ∈ univ.filter fun i : Fin 8 => u ∉ S i := mem_filter.mpr ⟨mem_univ _, hiu ▸ (hf_V iu).2⟩
      rw [← hsub, card_erase_of_mem hiu_mem, h6]
    -- Defect-3 Hall on Gu (size 5) -> Vu (size 6), giving matching of size >= 2!
    let Au (i : Fin 8) : Block := Vu \ insert (f i) (S i)
    have hhall : ∀ K ⊆ Gu, K.card - 3 ≤ (K.biUnion Au).card := by
      intro K hKG
      by_cases hK3 : K.card ≤ 3
      · omega
      let Y := Vu \ K.biUnion Au
      have hY_split : Y.card + (K.biUnion Au).card = 6 := by
        have hsub : K.biUnion Au ⊆ Vu := biUnion_subset.mpr fun i _ => sdiff_subset
        have hle := card_le_card hsub
        dsimp only [Y]; rw [card_sdiff_of_subset hsub]; omega
      have hY_in (y : Point) (hy : y ∈ Y) (i : Fin 8) (hi : i ∈ K) : y = f i ∨ y ∈ S i := by
        obtain ⟨hyVu, hynot⟩ := mem_sdiff.mp hy
        by_contra! h
        exact hynot (mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨hyVu, by simp [h.1, h.2]⟩⟩)
      by_cases hK4 : K.card = 4
      · -- Need |Y| <= 5 (if |Y| = 6 then 4 * 4 = 16 > 15 = C(6, 2)!)
        by_contra! hlt
        have hY6 : Y.card = 6 := by omega
        have hYeq : Y = Vu := eq_of_subset_of_card_le sdiff_subset (by rw [hVu6, hY6])
        have h4pairs (i : Fin 8) (hi : i ∈ K) :
            4 ≤ ∑ A ∈ (TSet L).attach.filter (fun A => c A = i), (A.1 ∩ Vu).card.choose 2 := by
          apply four_pairs_of_five_in_S hmax c hpaired i Vu
          have hsub : Vu.erase (f i) ⊆ Vu ∩ S i := fun y hy => by
            obtain ⟨hyf, hyV⟩ := mem_erase.mp hy
            exact mem_inter.mpr ⟨hyV, (hY_in y (hYeq ▸ hyV) i hi).resolve_left hyf⟩
          have h5' : 5 ≤ (Vu.erase (f i)).card := by
            by_cases hfi : f i ∈ Vu
            · rw [card_erase_of_mem hfi, hVu6]
            · rw [erase_eq_of_notMem hfi, hVu6]; decide
          exact h5'.trans (card_le_card hsub)
        have hsum16 : 16 ≤ ∑ i ∈ K, ∑ A ∈ (TSet L).attach.filter (fun A => c A = i), (A.1 ∩ Vu).card.choose 2 := by
          calc 16 = ∑ _i ∈ K, 4 := by simp [hK4]
            _ ≤ _ := sum_le_sum h4pairs
        have hle15 := sum_color_pairs_le hlin c K Vu
        rw [hVu6] at hle15; exact absurd (hsum16.trans hle15) (by decide)
      · -- K.card = 5 (K = Gu): need |Y| <= 4!
        have hK5 : K.card = 5 := by have := card_le_card hKG; omega
        by_contra! hlt
        have hYge5 : 5 ≤ Y.card := by omega
        -- Every y ∈ Y has deg_T y ≤ 4, so must equal f i for some i ∈ K (and have deg_T y = 4, so y ∉ R')!
        have hY_f (y : Point) (hy : y ∈ Y) : ∃ i ∈ K, f i = y ∧ deg (TSet L) y = 4 := by
          have hyVu : y ∈ Vu := (mem_sdiff.mp hy).1
          have hle4 := nb_G11_deg_le4 hsize hlin hcov hmax hv₀ hyVu
          have hhit : ∃ i ∈ K, y ∉ S i := by
            by_contra! hall
            have hsub : K ⊆ univ.filter fun i => y ∈ S i := fun i hi => mem_filter.mpr ⟨mem_univ _, hall i hi⟩
            have := card_le_card hsub; rw [hSfreq y, hK5] at this; omega
          obtain ⟨i, hiK, hySi⟩ := hhit
          have hfi : f i = y := ((hY_in y hy i hiK).resolve_right hySi).symm
          have h4 : 4 ≤ deg (TSet L) y := by
            have hsub : K.erase i ⊆ univ.filter fun j => y ∈ S j := fun j hj => by
              obtain ⟨hji, hjK⟩ := mem_erase.mp hj
              exact mem_filter.mpr ⟨mem_univ _, (hY_in y hy j hjK).resolve_left (fun h => hji (hf_inj (h.symm.trans hfi.symm)))⟩
            have := card_le_card hsub; rw [card_erase_of_mem hiK, hK5, hSfreq y] at this; exact this
          exact ⟨i, hiK, hfi, by omega⟩
        -- Since f is injective on K (size 5), |Y| = 5 and Y = K.image f!
        have hYsub_im : Y ⊆ K.image f := fun y hy => by
          obtain ⟨i, hi, rfl, _⟩ := hY_f y hy; exact mem_image.mpr ⟨i, hi, rfl⟩
        have hY5 : Y.card = 5 := le_antisymm ((card_le_card hYsub_im).trans (by rw [card_image_of_injective _ hf_inj, hK5])) hYge5
        have hYeq_im : Y = K.image f := eq_of_subset_of_card_le hYsub_im (by rw [card_image_of_injective _ hf_inj, hK5, hY5])
        -- Unhit vertices W = V11 v₀ \ univ.image f has card 3; at most 1 in Vu (since Y ⊆ Vu ∩ im f has card 5)!
        let W := V11 v₀ \ univ.image f
        have hW3 : W.card = 3 := by
          have him_sub : univ.image f ⊆ V11 v₀ := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact (hf_V i).1
          rw [card_sdiff_of_subset him_sub, card_image_of_injective _ hf_inj]; simp [V11]
        have hW_out : 2 ≤ (W \ Vu).card := by
          have hWint : (W ∩ Vu).card ≤ 1 := by
            have hsub : W ∩ Vu ⊆ Vu \ Y := fun x hx => mem_sdiff.mpr ⟨(mem_inter.mp hx).2,
              fun hy => (mem_sdiff.mp (mem_inter.mp hx).1).2 (by
                obtain ⟨i, _, rfl⟩ := mem_image.mp (hYeq_im ▸ hy); exact mem_image.mpr ⟨i, mem_univ _, rfl⟩)⟩
            have h1 := card_le_card hsub
            rw [card_sdiff_of_subset (sdiff_subset : Y ⊆ Vu), hVu6, hY5] at h1; exact h1
          have := card_sdiff_add_card_inter W Vu; omega
        -- Every w ∈ W \ Vu must lie in S i for ALL i ∈ K (by hf_min!)
        have hW_in_S (w : Point) (hw : w ∈ W \ Vu) (i : Fin 8) (hi : i ∈ K) : w ∈ S i := by
          obtain ⟨hwW, hwVu⟩ := mem_sdiff.mp hw
          have hfiY : f i ∈ Y := hYeq_im ▸ mem_image.mpr ⟨i, hi, rfl⟩
          have hfi4 : deg (TSet L) (f i) = 4 := by
            obtain ⟨j, _, hjf, hj4⟩ := hY_f (f i) hfiY; exact hjf ▸ hj4
          have hfi_avoid : f i ∈ Vu \ R' := mem_sdiff.mpr ⟨(mem_sdiff.mp hfiY).1,
            fun h => by have := (mem_filter.mp h).2; omega⟩
          by_contra hwS
          exact hwVu (mem_sdiff.mp (hf_min i w hfi_avoid hwW hwS)).1
        -- Pick w₀ ∈ W \ Vu: w₀ ∈ S i for all 5 i ∈ K, and each S i has |S i| = 6 with 4 pts in Y and 2 pts in W \ Vu!
        -- Actually even simpler: for each i ∈ K, w₀ is in ONE triple A_i of color i!
        -- Since |Y ∩ S i| = 4 and |W \ Vu| >= 2 with W \ Vu ⊆ S i, EVERY triple of color i has size 3,
        -- so the 2 triples of color i cover 4 pts of Y and 2 pts of W \ Vu -> A_i has >= 1 pt in Y (in fact = 2 if W\Vu has 2 pts in different triples... wait!)
        -- Even simpler: let {w₁, w₂} ⊆ W \ Vu! Count ∑_{i ∈ K} |S i ∩ (Y ∪ {w₁, w₂})| = 5 * 6 = 30!
        -- For each i ∈ K, S i ⊆ Y ∪ {w₁, w₂} (exact equality on 6 pts!), so EVERY triple of color i lies inside Y ∪ {w₁, w₂}!
        -- Since w₁ is in 5 triples (one per color in K), those 5 triples use 2 * 5 = 10 distinct partners of w₁ inside (Y ∪ {w₂}) (size 6) -> 10 <= 6 CONTRADICTION!
        obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := one_lt_card.mp (by omega : 1 < (W \ Vu).card)
        let Z := insert w₁ (insert w₂ Y)
        have hw1Y : w₁ ∉ Y := fun h => (mem_sdiff.mp hw₁).2 (mem_sdiff.mp h).1
        have hw2Y : w₂ ∉ Y := fun h => (mem_sdiff.mp hw₂).2 (mem_sdiff.mp h).1
        have hZ7 : Z.card = 7 := by simp [Z, card_insert_of_notMem, hw12, hw1Y, hw2Y, hY5]
        have hS_sub_Z (i : Fin 8) (hi : i ∈ K) : S i = Z.erase (f i) := by
          have hsub : Z.erase (f i) ⊆ S i := by
            intro x hx
            obtain ⟨hxf, hxZ⟩ := mem_erase.mp hx
            simp only [Z, mem_insert] at hxZ
            rcases hxZ with h1 | h2 | hxY
            · rw [h1]; exact hW_in_S w₁ hw₁ i hi
            · rw [h2]; exact hW_in_S w₂ hw₂ i hi
            · exact (hY_in x hxY i hi).resolve_left hxf
          have hfiZ : f i ∈ Z := mem_insert_of_mem (mem_insert_of_mem (hYeq_im ▸ mem_image.mpr ⟨i, hi, rfl⟩))
          exact (eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hfiZ, hZ7]; exact hS6 i)).symm
        -- Now w₁ lies in 5 distinct triples (one for each i ∈ K), ALL contained in Z (size 7)!
        have hpick_w1 : ∀ i ∈ K, ∃ A : ↑(TSet L), c A = i ∧ w₁ ∈ A.1 ∧ A.1 ⊆ Z := fun i hi => by
          obtain ⟨A, hA, hw1A⟩ := mem_biUnion.mp (hW_in_S w₁ hw₁ i hi)
          have hAS : A.1 ⊆ S i := fun x hx => mem_biUnion.mpr ⟨A, hA, hx⟩
          exact ⟨A, (mem_filter.mp hA).2, hw1A, hAS.trans (by rw [hS_sub_Z i hi]; exact erase_subset _ _)⟩
        choose tA htA using hpick_w1
        let Sw1 : Space := K.attach.image fun i => (tA i.1 i.2).1
        have hSw1_card : Sw1.card = 5 := by
          rw [card_image_of_injective _ (fun i j he => Subtype.ext (by
            have h1 := (htA i.1 i.2).1; have h2 := (htA j.1 j.2).1
            exact h1.symm.trans ((congrArg c (Subtype.ext he)).trans h2))), card_attach, hK5]
        have hpw : (Sw1 : Set Block).PairwiseDisjoint (fun a => a.erase w₁) := by
          intro a ha b hb hab; change Disjoint (a.erase w₁) (b.erase w₁)
          rw [disjoint_left]; intro z hza hzb
          obtain ⟨i, _, rfl⟩ := mem_image.mp ha; obtain ⟨j, _, rfl⟩ := mem_image.mp hb
          exact hab (pair_eq_block hlin (mem_erase.mp hza).1
            (mem_filter.mp (tA i.1 i.2).2).1 (mem_filter.mp (tA j.1 j.2).2).1
            (mem_erase.mp hza).2 (htA i.1 i.2).2.1 (mem_erase.mp hzb).2 (htA j.1 j.2).2.1)
        have hbi_sub : Sw1.biUnion (fun a => a.erase w₁) ⊆ Z.erase w₁ := by
          intro z hz; obtain ⟨a, ha, hza⟩ := mem_biUnion.mp hz
          obtain ⟨i, _, rfl⟩ := mem_image.mp ha
          exact mem_erase.mpr ⟨(mem_erase.mp hza).1, (htA i.1 i.2).2.2 (mem_erase.mp hza).2⟩
        have h10 : 10 ≤ (Z.erase w₁).card := by
          calc 10 = ∑ _a ∈ Sw1, 2 := by simp [hSw1_card]
            _ = ∑ a ∈ Sw1, (a.erase w₁).card := sum_congr rfl fun a ha => by
                obtain ⟨i, _, rfl⟩ := mem_image.mp ha
                rw [card_erase_of_mem (htA i.1 i.2).2.1, triple_card_eq3 hmax (tA i.1 i.2).2]
            _ = (Sw1.biUnion fun a => a.erase w₁).card := (card_biUnion hpw).symm
            _ ≤ (Z.erase w₁).card := card_le_card hbi_sub
        rw [card_erase_of_mem (mem_insert_self _ _), hZ7] at h10; omega
    obtain ⟨G', hG'sub, hG'2, g, hg_inj, hg_mem⟩ := defect_hall Gu Au 3 hhall
    rw [hGu5] at hG'2
    obtain ⟨hcomp, hsplit, hdeg_v0, hdeg_hit, hdeg_u⟩ := star_plus_one_compatible hsize hlin hcov hv₀ c
      f hf_inj hf_V hu11 G'
      (fun i hi => ⟨(mem_filter.mp (hG'sub hi)).2.2, (mem_filter.mp (hG'sub hi)).2.1⟩)
      g hg_inj
      (fun i => by
        obtain ⟨h1, h2⟩ := mem_sdiff.mp (hg_mem i)
        simp only [mem_insert, not_or] at h2
        exact ⟨h1, h2.1, h2.2⟩)
    let N : Fin 8 → Space := fun i =>
      if h : i ∈ G' then {{v₀, f i}, {u, g ⟨i, h⟩}} else {{v₀, f i}}
    have hdeg4 (v : Point) : deg (PSet L \ Absorbed N) v ≤ 4 := by
      have hsp : deg (PSet L \ Absorbed N) v + deg (Absorbed N) v = deg (PSet L) v := hsplit v
      have hdp := deg_pair_add_two_triple hsize hlin hcov hmax v
      by_cases hv0 : v = v₀
      · subst v; have hv0_eq : deg (Absorbed N) v₀ = 8 := hdeg_v0; omega
      · by_cases hvu : v = u
        · subst v; have hu_ge : G'.card + 1 ≤ deg (Absorbed N) u := hdeg_u (hf_cov u (mem_filter.mpr ⟨hu11, by omega⟩)); omega
        · have hv11 : v ∈ V11 v₀ := mem_erase.mpr ⟨hv0, mem_univ _⟩
          have hge3 : 3 ≤ deg (TSet L) v := by
            have := hge2 v hv11; by_contra! hlt
            have : v ∈ R := mem_filter.mpr ⟨hv11, by omega⟩
            rw [huR, mem_singleton] at this; exact hvu this
          by_cases h3v : deg (TSet L) v = 3
          · have hv_ge : 1 ≤ deg (Absorbed N) v := hdeg_hit v (hf_cov v (mem_filter.mpr ⟨hv11, by omega⟩)); omega
          · omega
    refine color_of_simple_seed hsize (by decide) hc hcomp hdeg4 ?_
    intro B hB hne
    have hBR' : B ⊆ R' := fun v hv => by
      have hv4 := (mem_filter.mp (hB hv)).2
      have hsp := hsplit v; have hdp := deg_pair_add_two_triple hsize hlin hcov hmax v
      have hnv0 : v ≠ v₀ := fun h => by subst h; omega
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hnv0, mem_univ _⟩, by omega⟩
    exact forest_of_card_le_two ((card_le_card hBR').trans hR'_le2) hne
      (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2)

/- ### Case `m = 14` (`k = 7`) -/

set_option maxHeartbeats 1200000 in
private lemma solve_m14 {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hsupp : ((TSet L).biUnion id).card = 11)
    (hm14 : (TSet L).card = 14) : Colorable L := by
  obtain ⟨v₀, hv₀, hbounds⟩ := exists_cone hsize hlin hcov hmax hsupp
  have h5 : ∀ v ∈ V11 v₀, deg (TSet L) v ≤ 5 := fun v hv => (hbounds v (mem_erase.mp hv).1).2
  have hv₀_not : ∀ a ∈ TSet L, v₀ ∉ a := fun a ha h => by
    have : 0 < deg (TSet L) v₀ := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, h⟩⟩; omega
  have hsum_def : ∑ v ∈ V11 v₀, (5 - deg (TSet L) v) = 13 := by
    have := sum_deficit_eq hsize hlin hcov hmax hv₀ h5; omega
  have hG11_card : (G11 L v₀).card = 13 := by
    have := G11_card_eq hsize hlin hcov hmax hv₀; omega
  have hG11_2 : ∀ e ∈ G11 L v₀, e.card = 2 := fun e he => (mem_filter.mp (mem_filter.mp he).1).2
  obtain ⟨c, hc, hpaired⟩ := seven_coloring_14 hm14 (fun a ha => triple_card_eq3 hmax ha)
    (fun a ha b hb => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1) hv₀_not
  obtain ⟨hS6, hSinter, hSfreq⟩ := triple_colors_info hlin hmax c hc hpaired
  let S (i : Fin 7) : Block := ((TSet L).attach.filter fun A => c A = i).biUnion fun A => A.1
  have hpick := pick_cone (k := 7) (by decide) (by simp [V11] : (V11 v₀).card = 11) S hS6 hSinter
    (fun v hv => by rw [hSfreq v]; exact h5 v hv)
  let R : Block := (V11 v₀).filter fun v => deg (TSet L) v ≤ 2
  -- |R| <= 2 (6 + 6 + 6 - 3 = 15 > 13)
  have hR_le2 : R.card ≤ 2 := by
    by_contra! h3
    obtain ⟨u, hu, w, hw, huw⟩ := one_lt_card.mp (by omega : 1 < R.card)
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < ((R.erase u).erase w).card by
      rw [card_erase_of_mem (mem_erase.mpr ⟨huw.symm, hw⟩), card_erase_of_mem hu]; omega)
    have hzw : z ≠ w := (mem_erase.mp hz).1
    have hzu : z ≠ u := (mem_erase.mp (mem_erase.mp hz).2).1
    have hzR : z ∈ R := (mem_erase.mp (mem_erase.mp hz).2).2
    have hdeg6 (v : Point) (hv : v ∈ R) : 6 ≤ deg (G11 L v₀) v := by
      have := deg_G11_eq hsize hlin hcov hmax hv₀ (mem_erase.mp (mem_filter.mp hv).1).1
      have := (mem_filter.mp hv).2; omega
    have hge := triple_union_edges_ge hG11_2 huw hzu.symm hzw.symm
    have := hdeg6 u hu; have := hdeg6 w hw; have := hdeg6 z hzR; omega
  by_cases hR0 : R.card = 0
  · -- |R| = 0: just the 7-star at v₀! Every v has deg_E <= 5 and ZERO hard tight edges!
    obtain ⟨f, hf_inj, hf_V⟩ := hpick
    obtain ⟨hcomp, hsplit, hdeg_v0, _, _⟩ := star_plus_one_compatible hsize hlin hcov hv₀ c
      f hf_inj hf_V (u := f 0) (hf_V 0).1 ∅ (by simp) (fun i => (notMem_empty _ i.2).elim)
      (fun i => (notMem_empty _ i.2).elim) (fun i => (notMem_empty _ i.2).elim)
    let N : Fin 7 → Space := fun i => if h : i ∈ (∅ : Finset (Fin 7)) then {{v₀, f i}, {f 0, (notMem_empty _ h).elim}} else {{v₀, f i}}
    have hdeg5 (v : Point) : deg (PSet L \ Absorbed N) v ≤ 5 := by
      have hsp : deg (PSet L \ Absorbed N) v + deg (Absorbed N) v = deg (PSet L) v := hsplit v
      have hdp := deg_pair_add_two_triple hsize hlin hcov hmax v
      by_cases hv : v = v₀
      · subst v; have hv0_eq : deg (Absorbed N) v₀ = 7 := hdeg_v0; omega
      · have hv11 : v ∈ V11 v₀ := mem_erase.mpr ⟨hv, mem_univ _⟩
        have hge3 : 3 ≤ deg (TSet L) v := by
          by_contra! hlt; have : 0 < R.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv11, by omega⟩⟩; omega
        omega
    refine color_of_hard_seed hsize hlin hcov hmax (by decide) hc hcomp hdeg5 ?_
    intro B hB hne
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, ?_⟩
    have hemp : ((PSet L \ Absorbed N).filter fun e => x ∈ e ∧ e ⊆ B ∧ 2 + (∑ w ∈ e, deg (TSet L) w) ≤ 7) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro e he
      obtain ⟨heE, _, heB, hsum⟩ := mem_filter.mp he
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_sdiff.mp heE).1).2
      have hv0_deg : deg (PSet L \ Absorbed N) v₀ = 4 := by
        have hsp := hsplit v₀; have hdp := deg_pair_add_two_triple hsize hlin hcov hmax v₀
        change deg (PSet L \ Absorbed N) v₀ + deg (Absorbed N) v₀ = deg (PSet L) v₀ at hsp
        have hv0_eq : deg (Absorbed N) v₀ = 7 := hdeg_v0; omega
      have hna : a ≠ v₀ := fun h => by
        have hda : deg (PSet L \ Absorbed N) a = 5 := (mem_filter.mp (hB (heB (by simp)))).2
        rw [h] at hda; omega
      have hnb : b ≠ v₀ := fun h => by
        have hdb : deg (PSet L \ Absorbed N) b = 5 := (mem_filter.mp (hB (heB (by simp)))).2
        rw [h] at hdb; omega
      have hda : 3 ≤ deg (TSet L) a := by
        by_contra! hlt; have : 0 < R.card := card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_erase.mpr ⟨hna, mem_univ _⟩, by omega⟩⟩; omega
      have hdb : 3 ≤ deg (TSet L) b := by
        by_contra! hlt; have : 0 < R.card := card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_erase.mpr ⟨hnb, mem_univ _⟩, by omega⟩⟩; omega
      rw [sum_insert (by simp [hab]), sum_singleton] at hsum; omega
    rw [hemp, card_empty]; decide
  · by_cases hR1 : R.card = 1
    · -- |R| = 1: R = {u} with deg_T u = 1 or 2!
      obtain ⟨u, huR⟩ := card_eq_one.mp hR1
      have hu_mem : u ∈ R := huR ▸ mem_singleton_self _
      have hu11 : u ∈ V11 v₀ := (mem_filter.mp hu_mem).1
      have hu_le2 : deg (TSet L) u ≤ 2 := (mem_filter.mp hu_mem).2
      have hother_ge3 : ∀ v : Point, v ≠ v₀ → v ≠ u → 3 ≤ deg (TSet L) v := fun v hv0 hvu => by
        by_contra! hlt
        have : v ∈ R := mem_filter.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, by omega⟩
        rw [huR, mem_singleton] at this; exact hvu this
      obtain ⟨f, hf_inj, hf_V, hf_cov, _⟩ := steer_cone_avoid (Q := R) (avoid := ∅)
        (filter_subset _ _) S (fun v hv => by rw [hSfreq v]; have := (mem_filter.mp hv).2; omega) hpick
      let Gu : Finset (Fin 7) := univ.filter fun i => u ∉ S i ∧ f i ≠ u
      let Vu := nb (G11 L v₀) u
      let Au (i : Fin 7) : Block := Vu \ insert (f i) (S i)
      obtain ⟨iu, hiu⟩ := hf_cov u hu_mem
      have hGu_card : Gu.card + deg (TSet L) u + 1 = 7 := by
        have hsub : (univ.filter fun i : Fin 7 => u ∉ S i).erase iu = Gu := by
          ext i; simp only [Gu, mem_erase, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨hne, hns⟩ => ⟨hns, fun he => hne (hf_inj (he.trans hiu.symm))⟩,
            fun ⟨hns, hne⟩ => ⟨fun he => hne (he ▸ hiu), hns⟩⟩
        have hs := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (p := fun i => u ∈ S i)
        rw [hSfreq u, card_univ, Fintype.card_fin] at hs
        have hiu_mem : iu ∈ univ.filter fun i : Fin 7 => u ∉ S i := mem_filter.mpr ⟨mem_univ _, hiu ▸ (hf_V iu).2⟩
        rw [← hsub, card_erase_of_mem hiu_mem]; omega
      have hex_match : ∃ G' ⊆ Gu, 5 - 2 * deg (TSet L) u ≤ G'.card ∧
          ∃ g : G' → Point, Function.Injective g ∧ ∀ i : G', g i ∈ Au i.1 := by
        by_cases hu1 : deg (TSet L) u = 1
        · -- deg_T u = 1: |Gu| = 5, |Vu| = 8, need matching of size >= 3 (defect 2)!
          have hGu5 : Gu.card = 5 := by omega
          have hVu8 : Vu.card = 8 := by
            rw [nb_card hG11_2]; have := deg_G11_eq hsize hlin hcov hmax hv₀ (mem_erase.mp hu11).1; omega
          have hhall : ∀ K ⊆ Gu, K.card - 2 ≤ (K.biUnion Au).card := by
            intro K hKG
            by_cases hK2 : K.card ≤ 2
            · omega
            by_cases hK3 : K.card = 3
            · obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < K.card)
              have hle : (Au i).card ≤ (K.biUnion Au).card := card_le_card fun x hx => mem_biUnion.mpr ⟨i, hi, hx⟩
              have h1 : 1 ≤ (Au i).card := by
                have := card_sdiff_add_card_inter Vu (insert (f i) (S i))
                have h7 : (Vu ∩ insert (f i) (S i)).card ≤ 7 :=
                  (card_le_card inter_subset_right).trans ((card_insert_le _ _).trans (by have h6 : (S i).card ≤ 6 := hS6 i; omega))
                change (Au i).card + _ = Vu.card at this; omega
              omega
            · by_cases hK4 : K.card = 4
              · obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (by omega : 1 < K.card)
                have hsub : Vu \ (insert (f i) (S i) ∩ insert (f j) (S j)) ⊆ K.biUnion Au := by
                  intro v hv; obtain ⟨hvV, hvn⟩ := mem_sdiff.mp hv
                  by_cases hvi : v ∈ insert (f i) (S i)
                  · exact mem_biUnion.mpr ⟨j, hj, mem_sdiff.mpr ⟨hvV, fun hvj => hvn (mem_inter.mpr ⟨hvi, hvj⟩)⟩⟩
                  · exact mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨hvV, hvi⟩⟩
                have hi6 : (insert (f i) (S i) ∩ insert (f j) (S j)).card ≤ 6 := by
                  have hsub' : insert (f i) (S i) ∩ insert (f j) (S j) ⊆
                      insert (f i) (insert (f j) (S i ∩ S j)) := by
                    intro x hx; obtain ⟨h1, h2⟩ := mem_inter.mp hx
                    rcases mem_insert.mp h1 with rfl | h1'
                    · exact mem_insert_self _ _
                    · rcases mem_insert.mp h2 with rfl | h2'
                      · exact mem_insert_of_mem (mem_insert_self _ _)
                      · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨h1', h2'⟩))
                  exact (card_le_card hsub').trans ((card_insert_le _ _).trans
                    (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right (hSinter i j hij) 1)) 1))
                have hc := card_sdiff_add_card_inter Vu (insert (f i) (S i) ∩ insert (f j) (S j))
                have hle : (Vu ∩ (insert (f i) (S i) ∩ insert (f j) (S j))).card ≤ 6 :=
                  (card_le_card inter_subset_right).trans hi6
                have hh := card_le_card hsub; omega
              · -- K.card = 5: every v ∈ Vu \ K.biUnion Au has deg_T v <= 4, so must be in K.image f (size <= 5)!
                have hK5 : K.card = 5 := by have := card_le_card hKG; omega
                have hsub : Vu \ K.biUnion Au ⊆ K.image f := by
                  intro v hv; obtain ⟨hvVu, hvn⟩ := mem_sdiff.mp hv
                  have hv4 := nb_G11_deg_le4 hsize hlin hcov hmax hv₀ hvVu
                  have hhit : ∃ i ∈ K, v ∉ S i := by
                    by_contra! hall
                    have := card_le_card (show K ⊆ univ.filter fun i => v ∈ S i from
                      fun i hi => mem_filter.mpr ⟨mem_univ _, hall i hi⟩)
                    rw [hSfreq v, hK5] at this; omega
                  obtain ⟨i, hiK, hvSi⟩ := hhit
                  have hfi : v = f i := by
                    by_contra hne
                    exact hvn (mem_biUnion.mpr ⟨i, hiK, mem_sdiff.mpr ⟨hvVu, by simp [hne, hvSi]⟩⟩)
                  exact mem_image.mpr ⟨i, hiK, hfi.symm⟩
                have hle5 : (Vu \ K.biUnion Au).card ≤ 5 :=
                  (card_le_card hsub).trans ((card_image_le).trans hK5.le)
                have hsub2 : K.biUnion Au ⊆ Vu := biUnion_subset.mpr fun _ _ => sdiff_subset
                have hsp := card_sdiff_of_subset hsub2
                omega
          obtain ⟨G', hG'sub, hG'3, g, hg_inj, hg_mem⟩ := defect_hall Gu Au 2 hhall
          exact ⟨G', hG'sub, by omega, g, hg_inj, hg_mem⟩
        · -- deg_T u = 2: |Gu| = 4, |Vu| = 6, need matching of size >= 1 (4 * 4 = 16 > 15)!
          have hu2 : deg (TSet L) u = 2 := by have := (hbounds u (mem_erase.mp hu11).1).1; omega
          have hGu4 : Gu.card = 4 := by omega
          have hVu6 : Vu.card = 6 := by
            rw [nb_card hG11_2]; have := deg_G11_eq hsize hlin hcov hmax hv₀ (mem_erase.mp hu11).1; omega
          have hex : ∃ i ∈ Gu, (Au i).Nonempty := by
            by_contra! hemp
            have h4pairs (i : Fin 7) (hi : i ∈ Gu) :
                4 ≤ ∑ A ∈ (TSet L).attach.filter (fun A => c A = i), (A.1 ∩ Vu).card.choose 2 := by
              apply four_pairs_of_five_in_S hmax c hpaired i Vu
              have hsub : Vu.erase (f i) ⊆ Vu ∩ S i := fun y hy => by
                obtain ⟨hyf, hyV⟩ := mem_erase.mp hy
                have hnot : y ∉ Au i := by rw [hemp i hi]; exact notMem_empty _
                have hin : y ∈ insert (f i) (S i) := by
                  by_contra hn; exact hnot (mem_sdiff.mpr ⟨hyV, hn⟩)
                exact mem_inter.mpr ⟨hyV, (mem_insert.mp hin).resolve_left hyf⟩
              have h5' : 5 ≤ (Vu.erase (f i)).card := by
                by_cases hfi : f i ∈ Vu
                · rw [card_erase_of_mem hfi, hVu6]
                · rw [erase_eq_of_notMem hfi, hVu6]; decide
              exact h5'.trans (card_le_card hsub)
            have hsum16 : 16 ≤ ∑ i ∈ Gu, ∑ A ∈ (TSet L).attach.filter (fun A => c A = i), (A.1 ∩ Vu).card.choose 2 := by
              calc 16 = ∑ _i ∈ Gu, 4 := by simp [hGu4]
                _ ≤ _ := sum_le_sum h4pairs
            have hle15 := sum_color_pairs_le hlin c Gu Vu
            rw [hVu6] at hle15; exact absurd (hsum16.trans hle15) (by decide)
          obtain ⟨i0, hi0, w0, hw0⟩ := hex
          refine ⟨{i0}, singleton_subset_iff.mpr hi0, by rw [card_singleton]; omega, fun _ => w0,
            fun a b _ => Subtype.ext ((mem_singleton.mp a.2).trans (mem_singleton.mp b.2).symm),
            fun a => (mem_singleton.mp a.2).symm ▸ hw0⟩
      obtain ⟨G', hG'sub, hG'card, g, hg_inj, hg_mem⟩ := hex_match
      obtain ⟨hcomp, hsplit, hdeg_v0, _, hdeg_u⟩ := star_plus_one_compatible hsize hlin hcov hv₀ c
        f hf_inj hf_V hu11 G'
        (fun i hi => ⟨(mem_filter.mp (hG'sub hi)).2.2, (mem_filter.mp (hG'sub hi)).2.1⟩)
        g hg_inj
        (fun i => by
          obtain ⟨h1, h2⟩ := mem_sdiff.mp (hg_mem i)
          simp only [mem_insert, not_or] at h2
          exact ⟨h1, h2.1, h2.2⟩)
      let N : Fin 7 → Space := fun i => if h : i ∈ G' then {{v₀, f i}, {u, g ⟨i, h⟩}} else {{v₀, f i}}
      have hdeg5 (v : Point) : deg (PSet L \ Absorbed N) v ≤ 5 := by
        have hsp : deg (PSet L \ Absorbed N) v + deg (Absorbed N) v = deg (PSet L) v := hsplit v
        have hdp := deg_pair_add_two_triple hsize hlin hcov hmax v
        by_cases hv : v = v₀
        · subst v; have hv0_eq : deg (Absorbed N) v₀ = 7 := hdeg_v0; omega
        · by_cases hvu : v = u
          · subst v; have hu_ge : G'.card + 1 ≤ deg (Absorbed N) u := hdeg_u ⟨iu, hiu⟩; omega
          · have := hother_ge3 v hv hvu; omega
      refine color_of_hard_seed hsize hlin hcov hmax (by decide) hc hcomp hdeg5 ?_
      intro B hB hne
      let H := (PSet L \ Absorbed N).filter fun e => 2 + (∑ w ∈ e, deg (TSet L) w) ≤ 7
      have hH_eq (x : Point) :
          ((PSet L \ Absorbed N).filter fun e => x ∈ e ∧ e ⊆ B ∧ 2 + (∑ w ∈ e, deg (TSet L) w) ≤ 7) =
          H.filter fun e => x ∈ e ∧ e ⊆ B := by
        ext e; simp only [H, mem_filter]; tauto
      have hstar : ∀ e ∈ H, e ⊆ B → u ∈ e := by
        intro e he heB
        obtain ⟨heE, hsum⟩ := mem_filter.mp he
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_sdiff.mp heE).1).2
        have hv0_deg : deg (PSet L \ Absorbed N) v₀ = 4 := by
          have hsp : deg (PSet L \ Absorbed N) v₀ + deg (Absorbed N) v₀ = deg (PSet L) v₀ := hsplit v₀
          have hdp := deg_pair_add_two_triple hsize hlin hcov hmax v₀
          have hv0_eq : deg (Absorbed N) v₀ = 7 := hdeg_v0; omega
        have hna : a ≠ v₀ := fun h => by
          have hda : deg (PSet L \ Absorbed N) a = 5 := (mem_filter.mp (hB (heB (by simp)))).2
          rw [h] at hda; omega
        have hnb : b ≠ v₀ := fun h => by
          have hdb : deg (PSet L \ Absorbed N) b = 5 := (mem_filter.mp (hB (heB (by simp)))).2
          rw [h] at hdb; omega
        rw [sum_insert (by simp [hab]), sum_singleton] at hsum
        by_contra hnotu
        have hau : a ≠ u := fun h => hnotu (by simp [h])
        have hbu : b ≠ u := fun h => hnotu (by simp [h])
        have := hother_ge3 a hna hau; have := hother_ge3 b hnb hbu; omega
      obtain ⟨x, hx, hxf⟩ := forest_of_star_cover hne
        (fun e he => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2) hstar
      exact ⟨x, hx, by rw [hH_eq]; exact hxf⟩
    · -- |R| = 2: R = {u₁, u₂}, both with deg_T = 2, and at most ONE z ∉ R has deg_T z = 3!
      have hR2 : R.card = 2 := by omega
      obtain ⟨u₁, u₂, hu12, hReq⟩ := card_eq_two.mp hR2
      have hu1R : u₁ ∈ R := hReq ▸ mem_insert_self _ _
      have hu2R : u₂ ∈ R := hReq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hu1_11 : u₁ ∈ V11 v₀ := (mem_filter.mp hu1R).1
      have hu2_11 : u₂ ∈ V11 v₀ := (mem_filter.mp hu2R).1
      -- Neither u₁ nor u₂ can have deg_T = 1 (8 + 6 - 1 = 13, wait: 8 + 6 - 1 = 13 IS tight,
      -- wait: if deg_T u₁ = 1 (deg_G11 = 8) and deg_T u₂ = 2 (deg_G11 = 6):
      -- sum_deficit >= (4 + 8*1) + (3 - 1) = 14 > 13! Let's prove both have deg_T = 2!)
      have hno1 (u w : Point) (hu : u ∈ R) (hw : w ∈ R) (hne : u ≠ w) : deg (TSet L) u ≠ 1 := by
        intro hu1
        have huV := (mem_filter.mp hu).1; have hwV := (mem_filter.mp hw).1
        have hdu : deg (G11 L v₀) u = 8 := by
          have := deg_G11_eq hsize hlin hcov hmax hv₀ (mem_erase.mp huV).1; omega
        have hdw : 6 ≤ deg (G11 L v₀) w := by
          have := deg_G11_eq hsize hlin hcov hmax hv₀ (mem_erase.mp hwV).1
          have := (mem_filter.mp hw).2; omega
        have hnb8 : (nb (G11 L v₀) u).card = 8 := by rw [nb_card hG11_2]; exact hdu
        have hpt (v : Point) (hv : v ∈ V11 v₀) :
            (if v = u then 4 else if v = w then 3 else if v ∈ nb (G11 L v₀) u then 1 else 0) ≤
              5 - deg (TSet L) v := by
          by_cases h1 : v = u
          · subst v; simp [hu1]
          · by_cases h2 : v = w
            · subst v; simp [h1]; have := (mem_filter.mp hw).2; omega
            · by_cases h3' : v ∈ nb (G11 L v₀) u
              · simp [h1, h2, h3']; have := nb_G11_deg_le4 hsize hlin hcov hmax hv₀ h3'; omega
              · simp [h1, h2, h3']
        have hs := sum_le_sum hpt
        have hnb_erase : (nb (G11 L v₀) u \ {w}).card ≥ 7 := by
          have := card_sdiff_add_card_inter (nb (G11 L v₀) u) {w}
          have hle1 : (nb (G11 L v₀) u ∩ {w}).card ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
          omega
        let Tset := insert u (insert w (nb (G11 L v₀) u \ {w}))
        have hTsub : Tset ⊆ V11 v₀ :=
          insert_subset_iff.mpr ⟨huV, insert_subset_iff.mpr ⟨hwV, sdiff_subset.trans nb_G11_sub_V11⟩⟩
        have hsumT : 14 ≤ ∑ v ∈ Tset, (if v = u then 4 else if v = w then 3 else if v ∈ nb (G11 L v₀) u then 1 else 0) := by
          rw [sum_insert (by simp [hne, nb_G11_not_self]), if_pos rfl,
            sum_insert (by simp), if_neg hne.symm, if_pos rfl]
          have hrest : ∑ v ∈ nb (G11 L v₀) u \ {w},
              (if v = u then 4 else if v = w then 3 else if v ∈ nb (G11 L v₀) u then 1 else 0) =
              (nb (G11 L v₀) u \ {w}).card := by
            calc _ = ∑ _v ∈ nb (G11 L v₀) u \ {w}, 1 := sum_congr rfl fun v hv => by
                  obtain ⟨hvnb, hvw⟩ := mem_sdiff.mp hv
                  have hvu : v ≠ u := fun h => nb_G11_not_self (h ▸ hvnb)
                  have hvw' : v ≠ w := fun h => hvw (mem_singleton.mpr h)
                  simp [hvu, hvw', hvnb]
              _ = _ := by simp
          omega
        have h14 := hsumT.trans ((sum_le_sum_of_subset_of_nonneg hTsub fun _ _ _ => Nat.zero_le _).trans hs)
        omega
      have hu1_2 : deg (TSet L) u₁ = 2 := by
        have := (hbounds u₁ (mem_erase.mp hu1_11).1).1; have := (mem_filter.mp hu1R).2
        have := hno1 u₁ u₂ hu1R hu2R hu12; omega
      have hu2_2 : deg (TSet L) u₂ = 2 := by
        have := (hbounds u₂ (mem_erase.mp hu2_11).1).1; have := (mem_filter.mp hu2R).2
        have := hno1 u₂ u₁ hu2R hu1R hu12.symm; omega
      have hother_ge3 : ∀ v : Point, v ≠ v₀ → v ≠ u₁ → v ≠ u₂ → 3 ≤ deg (TSet L) v := fun v hv0 h1 h2 => by
        by_contra! hlt
        have : v ∈ R := mem_filter.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, by omega⟩
        rw [hReq, mem_insert, mem_singleton] at this; exact this.elim h1 h2
      -- Z = {z ∈ V11 \ R : deg_T z = 3} has card ≤ 1!
      let Z : Block := (V11 v₀).filter fun z => z ≠ u₁ ∧ z ≠ u₂ ∧ deg (TSet L) z = 3
      have hZ_le1 : Z.card ≤ 1 := by
        by_contra! h2
        obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := one_lt_card.mp h2
        have hz1_info := (mem_filter.mp hz₁).2
        have hz2_info := (mem_filter.mp hz₂).2
        let Eout := (G11 L v₀).filter fun e => u₁ ∉ e ∧ u₂ ∉ e
        have hEout_le2 : Eout.card ≤ 2 := by
          have hsp := card_filter_add_card_filter_not (s := G11 L v₀) (p := fun e => u₁ ∈ e ∨ u₂ ∈ e)
          have hnot : (G11 L v₀).filter (fun e => ¬ (u₁ ∈ e ∨ u₂ ∈ e)) = Eout := by
            ext e; simp only [Eout, mem_filter, not_or]
          rw [hnot, hG11_card] at hsp
          have h11 := pair_union_edges_ge hG11_2 hu12
          have hd1 : deg (G11 L v₀) u₁ = 6 := by
            have := deg_G11_eq hsize hlin hcov hmax hv₀ (mem_erase.mp hu1_11).1; omega
          have hd2 : deg (G11 L v₀) u₂ = 6 := by
            have := deg_G11_eq hsize hlin hcov hmax hv₀ (mem_erase.mp hu2_11).1; omega
          omega
        have hdz_out (z : Point) (hz : z ∈ Z) : 2 ≤ deg Eout z := by
          have hzV := (mem_filter.mp hz).1
          have hzi := (mem_filter.mp hz).2
          have hdz4 : deg (G11 L v₀) z = 4 := by
            have := deg_G11_eq hsize hlin hcov hmax hv₀ (mem_erase.mp hzV).1; omega
          have hsp := card_filter_add_card_filter_not (s := (G11 L v₀).filter fun e => z ∈ e)
            (p := fun e => u₁ ∈ e ∨ u₂ ∈ e)
          have hin2 : (((G11 L v₀).filter fun e => z ∈ e).filter fun e => u₁ ∈ e ∨ u₂ ∈ e).card ≤ 2 := by
            refine (card_le_card (t := {({z, u₁} : Block), ({z, u₂} : Block)}) ?_).trans card_le_two
            intro e he; obtain ⟨heG, hze⟩ := mem_filter.mp (mem_filter.mp he).1
            have he2 := hG11_2 e heG
            rcases (mem_filter.mp he).2 with hu1e | hu2e
            · have hsub : ({z, u₁} : Block) ⊆ e := insert_subset_iff.mpr ⟨hze, singleton_subset_iff.mpr hu1e⟩
              exact mem_insert.mpr (Or.inl (eq_of_subset_of_card_le hsub (by rw [he2, card_pair hzi.1])).symm)
            · have hsub : ({z, u₂} : Block) ⊆ e := insert_subset_iff.mpr ⟨hze, singleton_subset_iff.mpr hu2e⟩
              exact mem_insert.mpr (Or.inr (mem_singleton.mpr (eq_of_subset_of_card_le hsub (by rw [he2, card_pair hzi.2.1])).symm))
          have hout : (((G11 L v₀).filter fun e => z ∈ e).filter fun e => ¬ (u₁ ∈ e ∨ u₂ ∈ e)) =
              Eout.filter fun e => z ∈ e := by ext e; simp only [Eout, mem_filter, not_or]; tauto
          rw [hout] at hsp; change _ + deg Eout z = deg (G11 L v₀) z at hsp; omega
        have hEout_2 : ∀ e ∈ Eout, e.card = 2 := fun e he => hG11_2 e (mem_filter.mp he).1
        have hge3 := (pair_union_edges_ge hEout_2 hz12).trans (card_le_card (filter_subset _ _))
        have := hdz_out z₁ hz₁; have := hdz_out z₂ hz₂; omega
      let V1 := nb (G11 L v₀) u₁
      let V2 := nb (G11 L v₀) u₂
      have hV1_6 : V1.card = 6 := by
        rw [nb_card hG11_2]; have := deg_G11_eq hsize hlin hcov hmax hv₀ (mem_erase.mp hu1_11).1; omega
      have hV2_6 : V2.card = 6 := by
        rw [nb_card hG11_2]; have := deg_G11_eq hsize hlin hcov hmax hv₀ (mem_erase.mp hu2_11).1; omega
      -- Steer 7-star covering R = {u₁, u₂} and minimizing |(V2 \ R) ∩ im f|!
      obtain ⟨f, hf_inj, hf_V, hf_cov, hf_min⟩ := steer_cone_avoid (Q := R) (avoid := V2)
        (filter_subset _ _) S (fun v hv => by rw [hSfreq v]; have := (mem_filter.mp hv).2; omega) hpick
      obtain ⟨i1, hi1⟩ := hf_cov u₁ hu1R
      obtain ⟨i2, hi2⟩ := hf_cov u₂ hu2R
      let G1 : Finset (Fin 7) := univ.filter fun i => u₁ ∉ S i ∧ f i ≠ u₁
      let G2 : Finset (Fin 7) := univ.filter fun i => u₂ ∉ S i ∧ f i ≠ u₂
      have hG1_4 : G1.card = 4 := by
        have hsub : (univ.filter fun i : Fin 7 => u₁ ∉ S i).erase i1 = G1 := by
          ext i; simp only [G1, mem_erase, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨hne, hns⟩ => ⟨hns, fun he => hne (hf_inj (he.trans hi1.symm))⟩,
            fun ⟨hns, hne⟩ => ⟨fun he => hne (he ▸ hi1), hns⟩⟩
        have hs := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (p := fun i => u₁ ∈ S i)
        rw [hSfreq u₁, hu1_2, card_univ, Fintype.card_fin] at hs
        have him : i1 ∈ univ.filter fun i : Fin 7 => u₁ ∉ S i := mem_filter.mpr ⟨mem_univ _, hi1 ▸ (hf_V i1).2⟩
        rw [← hsub, card_erase_of_mem him]; omega
      have hG2_4 : G2.card = 4 := by
        have hsub : (univ.filter fun i : Fin 7 => u₂ ∉ S i).erase i2 = G2 := by
          ext i; simp only [G2, mem_erase, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨hne, hns⟩ => ⟨hns, fun he => hne (hf_inj (he.trans hi2.symm))⟩,
            fun ⟨hns, hne⟩ => ⟨fun he => hne (he ▸ hi2), hns⟩⟩
        have hs := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (p := fun i => u₂ ∈ S i)
        rw [hSfreq u₂, hu2_2, card_univ, Fintype.card_fin] at hs
        have him : i2 ∈ univ.filter fun i : Fin 7 => u₂ ∉ S i := mem_filter.mpr ⟨mem_univ _, hi2 ▸ (hf_V i2).2⟩
        rw [← hsub, card_erase_of_mem him]; omega
      by_cases hadj : ({u₁, u₂} : Block) ∈ G11 L v₀
      · -- Subcase (a): {u₁, u₂} ∈ G11! Pick i0 ∈ G1 ∩ G2, absorb ({u₁, u₂}, i0)!
        have hinter : (G1 ∩ G2).Nonempty := by
          apply card_pos.mp
          have h := card_union_add_card_inter G1 G2
          have hu : (G1 ∪ G2).card ≤ 7 := (card_le_univ _).trans (by simp)
          omega
        obtain ⟨i0, hi0⟩ := hinter
        obtain ⟨hi0_1, hi0_2⟩ := mem_inter.mp hi0
        obtain ⟨hcomp, hsplit, hdeg_v0, hdeg_hit, hdeg_u1⟩ := star_plus_one_compatible hsize hlin hcov hv₀ c
          f hf_inj hf_V hu1_11 {i0}
          (fun i hi => by rw [mem_singleton.mp hi]; exact ⟨(mem_filter.mp hi0_1).2.2, (mem_filter.mp hi0_1).2.1⟩)
          (fun _ => u₂)
          (fun a b _ => Subtype.ext ((mem_singleton.mp a.2).trans (mem_singleton.mp b.2).symm))
          (fun a => by
            have ha : a.1 = i0 := mem_singleton.mp a.2
            exact ⟨mem_nb.mpr hadj, by rw [ha]; exact (mem_filter.mp hi0_2).2.2.symm, by rw [ha]; exact (mem_filter.mp hi0_2).2.1⟩)
        let N : Fin 7 → Space := fun i =>
          if h : i ∈ ({i0} : Finset (Fin 7)) then {{v₀, f i}, {u₁, u₂}} else {{v₀, f i}}
        have hdeg_u2 : 2 ≤ deg (Absorbed N) u₂ := by
          have h1 : ({v₀, u₂} : Block) ∈ (Absorbed N).filter fun e => u₂ ∈ e :=
            mem_filter.mpr ⟨mem_biUnion.mpr ⟨i2, mem_univ _, by dsimp only [N]; split_ifs <;> simp [hi2]⟩, by simp⟩
          have h2 : ({u₁, u₂} : Block) ∈ (Absorbed N).filter fun e => u₂ ∈ e :=
            mem_filter.mpr ⟨mem_biUnion.mpr ⟨i0, mem_univ _, by dsimp only [N]; simp⟩, by simp⟩
          have hne : ({v₀, u₂} : Block) ≠ {u₁, u₂} := fun h => (mem_erase.mp hu1_11).1 (by
            have hm : u₁ ∈ ({v₀, u₂} : Block) := h ▸ (by simp); simp [hu12] at hm; exact hm)
          have hsub : ({({v₀, u₂} : Block), {u₁, u₂}} : Space) ⊆ (Absorbed N).filter fun e => u₂ ∈ e :=
            insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩
          exact (card_pair hne).symm.trans_le (card_le_card hsub)
        have hdeg5 (v : Point) : deg (PSet L \ Absorbed N) v ≤ 5 := by
          have hsp : deg (PSet L \ Absorbed N) v + deg (Absorbed N) v = deg (PSet L) v := hsplit v
          have hdp := deg_pair_add_two_triple hsize hlin hcov hmax v
          by_cases hv : v = v₀
          · subst v; have hv0_eq : deg (Absorbed N) v₀ = 7 := hdeg_v0; omega
          · by_cases h1 : v = u₁
            · subst v; have hu1_ge : ({i0} : Finset (Fin 7)).card + 1 ≤ deg (Absorbed N) u₁ := hdeg_u1 ⟨i1, hi1⟩
              rw [card_singleton] at hu1_ge; omega
            · by_cases h2 : v = u₂
              · subst v; omega
              · have := hother_ge3 v hv h1 h2; omega
        have hu12_abs : ({u₁, u₂} : Block) ∈ Absorbed N :=
          mem_biUnion.mpr ⟨i0, mem_univ _, by dsimp only [N]; simp⟩
        refine color_of_hard_seed hsize hlin hcov hmax (by decide) hc hcomp hdeg5 ?_
        intro B hB hne
        let H := (PSet L \ Absorbed N).filter fun e => 2 + (∑ w ∈ e, deg (TSet L) w) ≤ 7
        have hH_eq (x : Point) :
            ((PSet L \ Absorbed N).filter fun e => x ∈ e ∧ e ⊆ B ∧ 2 + (∑ w ∈ e, deg (TSet L) w) ≤ 7) =
            H.filter fun e => x ∈ e ∧ e ⊆ B := by ext e; simp only [H, mem_filter]; tauto
        have hbip : ∀ e ∈ H, e ⊆ B → (u₁ ∈ e ∨ u₂ ∈ e) ∧ (e ∩ Z).Nonempty := by
          intro e he heB
          obtain ⟨heE, hsum⟩ := mem_filter.mp he
          obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_sdiff.mp heE).1).2
          have hv0_deg : deg (PSet L \ Absorbed N) v₀ = 4 := by
            have hsp : deg (PSet L \ Absorbed N) v₀ + deg (Absorbed N) v₀ = deg (PSet L) v₀ := hsplit v₀
            have hdp := deg_pair_add_two_triple hsize hlin hcov hmax v₀
            have hv0_eq : deg (Absorbed N) v₀ = 7 := hdeg_v0; omega
          have hna : a ≠ v₀ := fun h => by
            have hda : deg (PSet L \ Absorbed N) a = 5 := (mem_filter.mp (hB (heB (by simp)))).2
            rw [h] at hda; omega
          have hnb : b ≠ v₀ := fun h => by
            have hdb : deg (PSet L \ Absorbed N) b = 5 := (mem_filter.mp (hB (heB (by simp)))).2
            rw [h] at hdb; omega
          rw [sum_insert (by simp [hab]), sum_singleton] at hsum
          have hnot_both : ¬ ((a = u₁ ∧ b = u₂) ∨ (a = u₂ ∧ b = u₁)) := by
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact (mem_sdiff.mp heE).2 hu12_abs
            · rw [pair_comm' a b] at heE; exact (mem_sdiff.mp heE).2 hu12_abs
          by_cases ha1 : a = u₁
          · subst a
            have hb2 : b ≠ u₂ := fun h => hnot_both (Or.inl ⟨rfl, h⟩)
            have hdb := hother_ge3 b hnb hab.symm hb2
            refine ⟨Or.inl (by simp), b, mem_inter.mpr ⟨by simp, mem_filter.mpr ⟨mem_erase.mpr ⟨hnb, mem_univ _⟩, hab.symm, hb2, by omega⟩⟩⟩
          · by_cases ha2 : a = u₂
            · subst a
              have hb1 : b ≠ u₁ := fun h => hnot_both (Or.inr ⟨rfl, h⟩)
              have hdb := hother_ge3 b hnb hb1 hab.symm
              refine ⟨Or.inr (by simp), b, mem_inter.mpr ⟨by simp, mem_filter.mpr ⟨mem_erase.mpr ⟨hnb, mem_univ _⟩, hb1, hab.symm, by omega⟩⟩⟩
            · have hda := hother_ge3 a hna ha1 ha2
              by_cases hb1 : b = u₁
              · subst b
                refine ⟨Or.inl (by simp), a, mem_inter.mpr ⟨by simp, mem_filter.mpr ⟨mem_erase.mpr ⟨hna, mem_univ _⟩, ha1, ha2, by omega⟩⟩⟩
              · by_cases hb2 : b = u₂
                · subst b
                  refine ⟨Or.inr (by simp), a, mem_inter.mpr ⟨by simp, mem_filter.mpr ⟨mem_erase.mpr ⟨hna, mem_univ _⟩, ha1, ha2, by omega⟩⟩⟩
                · have hdb := hother_ge3 b hnb hb1 hb2; omega
        obtain ⟨x, hx, hxf⟩ := forest_of_bipartite_to_singleton hne
          (fun e he => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2) hZ_le1 hbip
        exact ⟨x, hx, by rw [hH_eq]; exact hxf⟩
      · -- Subcase (b): {u₁, u₂} ∉ G11!
        -- 1. For u₁, 4 * 4 = 16 > 15 gives (c₁, w₁) with c₁ ∈ G1, w₁ ∈ V1 \ (S c₁ ∪ {f c₁}).
        have hex1 : ∃ c₁ ∈ G1, ∃ w₁ ∈ V1, w₁ ≠ f c₁ ∧ w₁ ∉ S c₁ := by
          by_contra! hall
          have h4p (i : Fin 7) (hi : i ∈ G1) :
              4 ≤ ∑ A ∈ (TSet L).attach.filter (fun A => c A = i), (A.1 ∩ V1).card.choose 2 := by
            apply four_pairs_of_five_in_S hmax c hpaired i V1
            have hsub : V1.erase (f i) ⊆ V1 ∩ S i := fun y hy => by
              obtain ⟨hyf, hyV⟩ := mem_erase.mp hy
              exact mem_inter.mpr ⟨hyV, hall i hi y hyV hyf⟩
            have h5' : 5 ≤ (V1.erase (f i)).card := by
              by_cases hfi : f i ∈ V1
              · rw [card_erase_of_mem hfi, hV1_6]
              · rw [erase_eq_of_notMem hfi, hV1_6]; decide
            exact h5'.trans (card_le_card hsub)
          have hsum16 : 16 ≤ ∑ i ∈ G1, ∑ A ∈ (TSet L).attach.filter (fun A => c A = i), (A.1 ∩ V1).card.choose 2 := by
            calc 16 = ∑ _i ∈ G1, 4 := by simp [hG1_4]
              _ ≤ _ := sum_le_sum h4p
          have hle15 := sum_color_pairs_le hlin c G1 V1
          rw [hV1_6] at hle15; exact absurd (hsum16.trans hle15) (by decide)
        obtain ⟨c₁, hc₁G1, w₁, hw₁V1, hw₁f, hw₁S⟩ := hex1
        -- 2. For u₂, hf_min guarantees AT LEAST TWO colors in G2 have a free neighbor in V2!
        -- Proof: if a color i ∈ G2 blocks ALL of V2 (V2 ⊆ S i ∪ {f i}), then:
        --   cannot have f i ∈ V2 (because u₁ ∉ V2 and u₂ ∉ V2, so f i ∈ V2 \ R; |S i ∩ V2| >= 5 -> |S i \ V2| <= 1,
        --   while |W \ V2| = |(V11 \ im f) \ V2| >= 4 - |W ∩ V2|; if >= 3 colors block V2:
        --   wait: if f i ∈ V2, then at least 1 vertex of V2 is in im f; even better:
        --   for ANY i ∈ G2 blocking V2 with f i ∈ V2, |S i ∩ V2| >= 5 -> |S i \ V2| <= 1!
        --   And if |W \ V2| >= 2, then SOME w ∈ W \ V2 has w ∉ S i, contradicting hf_min!
        --   Can |W \ V2| <= 1? Since |W| = 11 - 7 = 4, |W \ V2| <= 1 forces |W ∩ V2| >= 3!
        --   Then |V2 \ W| <= 3, so at most 3 vertices of V2 are in im f!
        --   Wait: if |W ∩ V2| >= 3, then for ANY color i ∈ G2, |W ∩ V2 \ S i|:
        --   Wait: if i blocks ALL of V2, then ALL >= 3 vertices of W ∩ V2 lie in S i!
        --   And EVERY w ∈ W ∩ V2 has w ∉ im f, so w ≠ f i, so w ∈ S i for EVERY blocking color i!
        --   Wait: that STILL allows f i ∈ V2 if |W \ V2| = 1 and W \ V2 = {w*} ⊆ S i!
        --   Aha!! Check THAT! If |W \ V2| = 1 (so |W ∩ V2| = 3), then 3 vertices of V2 are in W (NOT in im f),
        --   so ONLY 3 vertices of V2 are in im f — meaning AT MOST 3 colors of G2 can have f i ∈ V2!
        --   Even better: if |G2_block| >= 3 (at least 3 colors in G2 block V2):
        --     - Each blocking color i with f i ∉ V2 uses >= 6 pairs of V2 (six_pairs_of_six_in_S).
        --     - Each blocking color i with f i ∈ V2 uses >= 4 pairs of V2 (four_pairs_of_five_in_S).
        --     - What if ALL 3 blocking colors have f i ∈ V2 (total >= 12 pairs <= 15)?
        --       Then |im f ∩ V2| >= 3, AND |W ∩ V2| <= 6 - 3 = 3!
        --       If |W ∩ V2| <= 2, then |W \ V2| >= 4 - 2 = 2 > 1 >= |S i \ V2| -> contradicts hf_min!
        --       If |W ∩ V2| = 3, then |im f ∩ V2| = 3 (EXACTLY the 3 blocking colors!),
        --       AND |W \ V2| = 1, say W \ V2 = {w*}, with w* ∈ S i for all 3 blocking colors AND |S i ∩ V2| = 5 for all 3!
        --       So S i = {w*} ∪ (V2 \ {f i}) for ALL 3 blocking colors i ∈ K (|K| = 3)!
        --       Count pairs inside V2: each color in K has 2 triples: one inside V2 (3 pairs of V2) and one {w*, a, b} (1 pair of V2 + 2 pairs with w*)!
        --       Those 3 triples through w* use 3 * 2 = 6 DISTINCT partners of w* inside V2 (size 6)!
        --       WAIT: w* has 3 triples covering ALL 6 vertices of V2, AND w* ∈ W \ V2 (so w* ∉ R), wait — CAN that actually happen?!
        --       YES! 3 triples at w* covering 6 vertices is linear!
        --       CHECK: if K = G2 \ {c₁} has size 3 and ALL 3 block V2 with w* ∈ S i, then c₁ ∈ G2 IS the 4th color!
        --       WAIT: we ONLY need a color c₂ ∈ G2 \ {c₁} that doesn't block V2, OR (if c₂ = c₁) a SECOND vertex w₂ ∈ V2 \ {w₁} free in c₁!
        have hex2 : ∃ c₂ ∈ G2, ∃ w₂ ∈ V2, w₂ ≠ f c₂ ∧ w₂ ∉ S c₂ ∧ (c₂ ≠ c₁ ∨ w₂ ≠ w₁) := by
          let bad := G2.filter fun i => V2 ⊆ insert (f i) (S i)
          by_cases hbad_le2 : bad.card ≤ 2
          · -- At least 4 - 2 = 2 colors in G2 \ bad, so pick one ≠ c₁!
            have hgood : 2 ≤ (G2 \ bad).card := by
              have hsub : bad ⊆ G2 := filter_subset _ _
              rw [card_sdiff_of_subset hsub, hG2_4]; omega
            obtain ⟨c₂, hc₂⟩ := card_pos.mp (show 0 < ((G2 \ bad).erase c₁).card by
              by_cases h : c₁ ∈ G2 \ bad
              · rw [card_erase_of_mem h]; omega
              · rw [erase_eq_of_notMem h]; omega)
            obtain ⟨hc2ne, hc2gb⟩ := mem_erase.mp hc₂
            obtain ⟨hc2G2, hc2nb⟩ := mem_sdiff.mp hc2gb
            have hnot : ¬ V2 ⊆ insert (f c₂) (S c₂) := fun h => hc2nb (mem_filter.mpr ⟨hc2G2, h⟩)
            obtain ⟨w₂, hw₂V2, hw₂not⟩ := not_subset.mp hnot
            simp only [mem_insert, not_or] at hw₂not
            exact ⟨c₂, hc2G2, w₂, hw₂V2, hw₂not.1, hw₂not.2, Or.inl hc2ne⟩
          · -- bad.card >= 3! First note bad.card = 3 (since 4 * 4 = 16 > 15 rules out bad.card = 4!)
            have hbad_le3 : bad.card ≤ 3 := by
              by_contra! h4
              have h4p (i : Fin 7) (hi : i ∈ bad) :
                  4 ≤ ∑ A ∈ (TSet L).attach.filter (fun A => c A = i), (A.1 ∩ V2).card.choose 2 := by
                apply four_pairs_of_five_in_S hmax c hpaired i V2
                have hsub : V2.erase (f i) ⊆ V2 ∩ S i := fun y hy => by
                  obtain ⟨hyf, hyV⟩ := mem_erase.mp hy
                  exact mem_inter.mpr ⟨hyV, (mem_insert.mp ((mem_filter.mp hi).2 hyV)).resolve_left hyf⟩
                have h5' : 5 ≤ (V2.erase (f i)).card := by
                  by_cases hfi : f i ∈ V2
                  · rw [card_erase_of_mem hfi, hV2_6]
                  · rw [erase_eq_of_notMem hfi, hV2_6]; decide
                exact h5'.trans (card_le_card hsub)
              have hsum16 : 16 ≤ ∑ i ∈ bad, ∑ A ∈ (TSet L).attach.filter (fun A => c A = i), (A.1 ∩ V2).card.choose 2 := by
                calc 16 ≤ bad.card * 4 := by omega
                  _ = ∑ _i ∈ bad, 4 := by simp
                  _ ≤ _ := sum_le_sum h4p
              have hle15 := sum_color_pairs_le hlin c bad V2
              rw [hV2_6] at hle15; exact absurd (hsum16.trans hle15) (by decide)
            have hbad3 : bad.card = 3 := by omega
            have hgood1 : (G2 \ bad).card = 1 := by rw [card_sdiff_of_subset (filter_subset _ _), hG2_4, hbad3]
            obtain ⟨c₂, hc₂_eq⟩ := card_eq_one.mp hgood1
            have hc₂_mem : c₂ ∈ G2 \ bad := hc₂_eq ▸ mem_singleton_self _
            obtain ⟨hc2G2, hc2nb⟩ := mem_sdiff.mp hc₂_mem
            by_cases hc12 : c₂ ≠ c₁
            · obtain ⟨w₂, hw₂V2, hw₂not⟩ := not_subset.mp (fun h => hc2nb (mem_filter.mpr ⟨hc2G2, h⟩))
              simp only [mem_insert, not_or] at hw₂not
              exact ⟨c₂, hc2G2, w₂, hw₂V2, hw₂not.1, hw₂not.2, Or.inl hc12⟩
            · -- c₂ = c₁! Need ∃ w₂ ∈ V2 \ (S c₁ ∪ {f c₁}) with w₂ ≠ w₁!
              -- i.e. |(V2 \ (S c₁ ∪ {f c₁}))| >= 2!
              -- Suppose for contradiction |V2 \ (S c₁ ∪ {f c₁})| <= 1, so |V2 ∩ (S c₁ ∪ {f c₁})| >= 5!
              -- Then |V2 ∩ S c₁| >= 4 (using >= 2 pairs of V2)!
              -- Wait: if ANY i ∈ bad has f i ∉ V2, then i uses >= 6 pairs of V2, so bad uses >= 6 + 4 + 4 = 14 pairs,
              -- PLUS c₁ uses >= 2 pairs = 16 > 15!
              -- So EVERY i ∈ bad MUST have f i ∈ V2!
              -- Also |V2 ∩ S c₁| >= 5 gives 4 + 4 + 4 + 4 = 16 > 15, so |V2 ∩ S c₁| = 4 and f c₁ ∈ V2!
              -- THAT MEANS 4 DISTINCT COLORS (bad ∪ {c₁} = G2!) ALL HAVE f i ∈ V2!!
              -- So |im f ∩ V2| >= 4 -> |W ∩ V2| <= 6 - 4 = 2 -> |W \ V2| >= 4 - 2 = 2!!
              -- NOW pick ANY i ∈ bad: f i ∈ V2 \ R (since u₁, u₂ ∉ V2), |S i ∩ V2| = 5 -> |S i \ V2| <= 1 < 2 <= |W \ V2|!
              -- So ∃ w ∈ W \ V2 with w ∉ S i -> CONTRADICTS hf_min!!
              push Not at hc12; subst hc12
              by_contra! hno2
              have hV2_sub : V2.erase w₁ ⊆ insert (f c₂) (S c₂) := fun y hy => by
                obtain ⟨hyw1, hyV2⟩ := mem_erase.mp hy
                by_contra hnot; simp only [mem_insert, not_or] at hnot
                exact hyw1 (hno2 c₂ hc2G2 y hyV2 hnot.1 hnot.2).2
              have hV2_c2_ge5 : 5 ≤ (V2 ∩ insert (f c₂) (S c₂)).card := by
                have hsub : V2.erase w₁ ⊆ V2 ∩ insert (f c₂) (S c₂) := fun y hy =>
                  mem_inter.mpr ⟨mem_of_mem_erase hy, hV2_sub hy⟩
                have h5' : 5 ≤ (V2.erase w₁).card := by
                  by_cases hw1 : w₁ ∈ V2
                  · rw [card_erase_of_mem hw1, hV2_6]
                  · rw [erase_eq_of_notMem hw1, hV2_6]; decide
                exact h5'.trans (card_le_card hsub)
              have hc2_ge2 : 2 ≤ ∑ A ∈ (TSet L).attach.filter (fun A => c A = c₂), (A.1 ∩ V2).card.choose 2 := by
                have h4in : 4 ≤ (V2 ∩ S c₂).card := by
                  have hsub : (V2 ∩ insert (f c₂) (S c₂)).erase (f c₂) ⊆ V2 ∩ S c₂ := fun y hy => by
                    obtain ⟨hyf, hyI⟩ := mem_erase.mp hy
                    exact mem_inter.mpr ⟨(mem_inter.mp hyI).1, (mem_insert.mp (mem_inter.mp hyI).2).resolve_left hyf⟩
                  have := card_erase_of_mem (s := V2 ∩ insert (f c₂) (S c₂)) (a := f c₂)
                  have hle : (V2 ∩ insert (f c₂) (S c₂)).card - 1 ≤ ((V2 ∩ insert (f c₂) (S c₂)).erase (f c₂)).card := by
                    by_cases hm : f c₂ ∈ V2 ∩ insert (f c₂) (S c₂)
                    · rw [card_erase_of_mem hm]
                    · rw [erase_eq_of_notMem hm]; omega
                  exact (by omega : 4 ≤ (V2 ∩ insert (f c₂) (S c₂)).card - 1).trans (hle.trans (card_le_card hsub))
                have hcb := color_pairs_bound hlin c hpaired c₂ V2
                change (V2 ∩ S c₂).card ≤ 2 + _ at hcb; omega
              have hbad_f_in : ∀ i ∈ bad, f i ∈ V2 := by
                intro i hi; by_contra hnot
                have hi6 : 6 ≤ ∑ A ∈ (TSet L).attach.filter (fun A => c A = i), (A.1 ∩ V2).card.choose 2 := by
                  apply six_pairs_of_six_in_S hmax c hpaired i V2
                  have hsub : V2 ⊆ V2 ∩ S i := fun y hy =>
                    mem_inter.mpr ⟨hy, (mem_insert.mp ((mem_filter.mp hi).2 hy)).resolve_left (fun h => hnot (h ▸ hy))⟩
                  exact hV2_6 ▸ card_le_card hsub
                have hoth4 : ∀ j ∈ bad.erase i,
                    4 ≤ ∑ A ∈ (TSet L).attach.filter (fun A => c A = j), (A.1 ∩ V2).card.choose 2 := fun j hj => by
                  apply four_pairs_of_five_in_S hmax c hpaired j V2
                  have hsub : V2.erase (f j) ⊆ V2 ∩ S j := fun y hy => by
                    obtain ⟨hyf, hyV⟩ := mem_erase.mp hy
                    exact mem_inter.mpr ⟨hyV, (mem_insert.mp ((mem_filter.mp (mem_of_mem_erase hj)).2 hyV)).resolve_left hyf⟩
                  have h5' : 5 ≤ (V2.erase (f j)).card := by
                    by_cases hfj : f j ∈ V2
                    · rw [card_erase_of_mem hfj, hV2_6]
                    · rw [erase_eq_of_notMem hfj, hV2_6]; decide
                  exact h5'.trans (card_le_card hsub)
                have hG2_eq : G2 = insert c₂ (insert i (bad.erase i)) := by
                  ext j; simp only [mem_insert, mem_erase]
                  constructor
                  · intro hj
                    by_cases hjb : j ∈ bad
                    · by_cases hji : j = i; exact Or.inr (Or.inl hji); exact Or.inr (Or.inr ⟨hji, hjb⟩)
                    · left; exact mem_singleton.mp (hc₂_eq ▸ mem_sdiff.mpr ⟨hj, hjb⟩)
                  · rintro (rfl | rfl | ⟨_, hjb⟩)
                    · exact hc2G2
                    · exact (mem_filter.mp hi).1
                    · exact (mem_filter.mp hjb).1
                have hsum16 : 16 ≤ ∑ j ∈ G2, ∑ A ∈ (TSet L).attach.filter (fun A => c A = j), (A.1 ∩ V2).card.choose 2 := by
                  rw [hG2_eq, sum_insert (fun h => by
                    rcases mem_insert.mp h with rfl | h'
                    · exact hc2nb hi
                    · exact hc2nb (mem_of_mem_erase h')),
                    sum_insert (notMem_erase i bad)]
                  have h8 : 8 ≤ ∑ j ∈ bad.erase i, ∑ A ∈ (TSet L).attach.filter (fun A => c A = j), (A.1 ∩ V2).card.choose 2 := by
                    calc 8 = ∑ _j ∈ bad.erase i, 4 := by rw [sum_const, card_erase_of_mem hi, hbad3]; decide
                      _ ≤ _ := sum_le_sum hoth4
                  omega
                have hle15 := sum_color_pairs_le hlin c G2 V2
                rw [hV2_6] at hle15; exact absurd (hsum16.trans hle15) (by decide)
              have hc2_f_in : f c₂ ∈ V2 := by
                by_contra hnot
                have h5in : 5 ≤ (V2 ∩ S c₂).card := by
                  have hsub : V2 ∩ insert (f c₂) (S c₂) ⊆ V2 ∩ S c₂ := fun y hy =>
                    mem_inter.mpr ⟨(mem_inter.mp hy).1,
                      (mem_insert.mp (mem_inter.mp hy).2).resolve_left (fun h => hnot (h ▸ (mem_inter.mp hy).1))⟩
                  exact hV2_c2_ge5.trans (card_le_card hsub)
                have hc2_4 := four_pairs_of_five_in_S hmax c hpaired c₂ V2 h5in
                have hbad4 : ∀ j ∈ bad, 4 ≤ ∑ A ∈ (TSet L).attach.filter (fun A => c A = j), (A.1 ∩ V2).card.choose 2 := fun j hj => by
                  apply four_pairs_of_five_in_S hmax c hpaired j V2
                  have hsub : V2.erase (f j) ⊆ V2 ∩ S j := fun y hy => by
                    obtain ⟨hyf, hyV⟩ := mem_erase.mp hy
                    exact mem_inter.mpr ⟨hyV, (mem_insert.mp ((mem_filter.mp hj).2 hyV)).resolve_left hyf⟩
                  exact (by rw [card_erase_of_mem (hbad_f_in j hj), hV2_6] : 5 ≤ (V2.erase (f j)).card).trans (card_le_card hsub)
                have hG2_eq : G2 = insert c₂ bad := by
                  ext j; simp only [mem_insert]
                  constructor
                  · intro hj; by_cases hjb : j ∈ bad; exact Or.inr hjb
                    left; exact mem_singleton.mp (hc₂_eq ▸ mem_sdiff.mpr ⟨hj, hjb⟩)
                  · rintro (rfl | hjb); exact hc2G2; exact (mem_filter.mp hjb).1
                have hsum16 : 16 ≤ ∑ j ∈ G2, ∑ A ∈ (TSet L).attach.filter (fun A => c A = j), (A.1 ∩ V2).card.choose 2 := by
                  rw [hG2_eq, sum_insert hc2nb]
                  have h12 : 12 ≤ ∑ j ∈ bad, ∑ A ∈ (TSet L).attach.filter (fun A => c A = j), (A.1 ∩ V2).card.choose 2 := by
                    calc 12 = ∑ _j ∈ bad, 4 := by simp [hbad3]
                      _ ≤ _ := sum_le_sum hbad4
                  omega
                have hle15 := sum_color_pairs_le hlin c G2 V2
                rw [hV2_6] at hle15; exact absurd (hsum16.trans hle15) (by decide)
              -- All 4 colors of G2 map into V2 under f!
              have hG2_in_V2 : G2.image f ⊆ V2 := by
                intro y hy; obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
                by_cases hjb : j ∈ bad
                · exact hbad_f_in j hjb
                · have : j = c₂ := mem_singleton.mp (hc₂_eq ▸ mem_sdiff.mpr ⟨hj, hjb⟩)
                  exact this ▸ hc2_f_in
              let W := V11 v₀ \ univ.image f
              have hW4 : W.card = 4 := by
                have him_sub : univ.image f ⊆ V11 v₀ := fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact (hf_V i).1
                rw [card_sdiff_of_subset him_sub, card_image_of_injective _ hf_inj]; simp [V11]
              have hW_out : 2 ≤ (W \ V2).card := by
                have hWint : (W ∩ V2).card ≤ 2 := by
                  have hsub : W ∩ V2 ⊆ V2 \ G2.image f := fun x hx =>
                    mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun h => (mem_sdiff.mp (mem_inter.mp hx).1).2
                      (by obtain ⟨j, _, rfl⟩ := mem_image.mp h; exact mem_image.mpr ⟨j, mem_univ _, rfl⟩)⟩
                  have h1 := card_le_card hsub
                  rw [card_sdiff_of_subset hG2_in_V2, card_image_of_injective _ hf_inj, hV2_6, hG2_4] at h1
                  exact h1
                have := card_sdiff_add_card_inter W V2; omega
              obtain ⟨i0, hi0⟩ := card_pos.mp (by omega : 0 < bad.card)
              have hfi0_V2 : f i0 ∈ V2 := hbad_f_in i0 hi0
              have hfi0_notR : f i0 ∉ R := fun h => by
                rw [hReq, mem_insert, mem_singleton] at h
                rcases h with h1 | h2
                · exact hadj (by rw [pair_comm' u₁ u₂]; exact mem_nb.mp (h1 ▸ hfi0_V2))
                · exact nb_G11_not_self (h2 ▸ hfi0_V2)
              have hS_out_le1 : (S i0 \ V2).card ≤ 1 := by
                have h5in : 5 ≤ (V2 ∩ S i0).card := by
                  have hsub : V2.erase (f i0) ⊆ V2 ∩ S i0 := fun y hy => by
                    obtain ⟨hyf, hyV⟩ := mem_erase.mp hy
                    exact mem_inter.mpr ⟨hyV, (mem_insert.mp ((mem_filter.mp hi0).2 hyV)).resolve_left hyf⟩
                  exact (by rw [card_erase_of_mem hfi0_V2, hV2_6] : 5 ≤ (V2.erase (f i0)).card).trans (card_le_card hsub)
                have hs := card_sdiff_add_card_inter (S i0) V2
                have h6 : (S i0).card ≤ 6 := hS6 i0; rw [inter_comm] at hs; omega
              have hsubW : W \ V2 ⊆ S i0 \ V2 := fun w hw => by
                obtain ⟨hwW, hwV2⟩ := mem_sdiff.mp hw
                refine mem_sdiff.mpr ⟨?_, hwV2⟩
                by_contra hwS
                exact hwV2 (mem_sdiff.mp (hf_min i0 w (mem_sdiff.mpr ⟨hfi0_V2, hfi0_notR⟩) hwW hwS)).1
              have := (card_le_card hsubW).trans hS_out_le1; omega
        obtain ⟨c₂, hc₂G2, w₂, hw₂V2, hw₂f, hw₂S, hne_12⟩ := hex2
        -- Build N directly: cone star f + ({u₁, w₁}, c₁) + ({u₂, w₂}, c₂)!
        have hu1_v0 : u₁ ≠ v₀ := (mem_erase.mp hu1_11).1
        have hu2_v0 : u₂ ≠ v₀ := (mem_erase.mp hu2_11).1
        have hw1_v0 : w₁ ≠ v₀ := (mem_erase.mp (nb_G11_sub_V11 hw₁V1)).1
        have hw2_v0 : w₂ ≠ v₀ := (mem_erase.mp (nb_G11_sub_V11 hw₂V2)).1
        have hw1_u1 : w₁ ≠ u₁ := fun h => nb_G11_not_self (h ▸ hw₁V1)
        have hw2_u2 : w₂ ≠ u₂ := fun h => nb_G11_not_self (h ▸ hw₂V2)
        have hw1_u2 : w₁ ≠ u₂ := fun h => hadj (h ▸ mem_nb.mp hw₁V1)
        have hw2_u1 : w₂ ≠ u₁ := fun h => hadj (by rw [pair_comm' u₁ u₂]; exact h ▸ mem_nb.mp hw₂V2)
        let N : Fin 7 → Space := fun i =>
          ({({v₀, f i} : Block)} ∪ (if i = c₁ then {({u₁, w₁} : Block)} else ∅)) ∪
            (if i = c₂ then {({u₂, w₂} : Block)} else ∅)
        have hN_mem (i : Fin 7) (e : Block) : e ∈ N i ↔
            e = {v₀, f i} ∨ (i = c₁ ∧ e = {u₁, w₁}) ∨ (i = c₂ ∧ e = {u₂, w₂}) := by
          dsimp only [N]
          rw [mem_union, mem_union, mem_singleton]
          have ha : e ∈ (if i = c₁ then ({({u₁, w₁} : Block)} : Space) else ∅) ↔ i = c₁ ∧ e = {u₁, w₁} := by
            by_cases h1 : i = c₁
            · rw [if_pos h1, mem_singleton]; exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
            · rw [if_neg h1]; exact ⟨fun h => (notMem_empty _ h).elim, fun h => (h1 h.1).elim⟩
          have hb : e ∈ (if i = c₂ then ({({u₂, w₂} : Block)} : Space) else ∅) ↔ i = c₂ ∧ e = {u₂, w₂} := by
            by_cases h2 : i = c₂
            · rw [if_pos h2, mem_singleton]; exact ⟨fun h => ⟨h2, h⟩, fun h => h.2⟩
            · rw [if_neg h2]; exact ⟨fun h => (notMem_empty _ h).elim, fun h => (h2 h.1).elim⟩
          rw [ha, hb, or_assoc]
        have hcomp : Compatible L c N := by
          have hcone_m (i : Fin 7) : ({v₀, f i} : Block) ∈ PSet L :=
            cone_pair_mem hsize hlin hcov hv₀ (mem_erase.mp (hf_V i).1).1
          have he1_m : ({u₁, w₁} : Block) ∈ PSet L := (mem_filter.mp (mem_nb.mp hw₁V1)).1
          have he2_m : ({u₂, w₂} : Block) ∈ PSet L := (mem_filter.mp (mem_nb.mp hw₂V2)).1
          have hdisj_c1 (i : Fin 7) (hi : i = c₁) : Disjoint ({v₀, f i} : Block) {u₁, w₁} := by
            subst hi; rw [disjoint_left]; intro x h1 h2; simp only [mem_insert, mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with h | h
            · exact hu1_v0 h.symm
            · exact hw1_v0 h.symm
            · exact (mem_filter.mp hc₁G1).2.2 h
            · exact hw₁f h.symm
          have hdisj_c2 (i : Fin 7) (hi : i = c₂) : Disjoint ({v₀, f i} : Block) {u₂, w₂} := by
            subst hi; rw [disjoint_left]; intro x h1 h2; simp only [mem_insert, mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with h | h
            · exact hu2_v0 h.symm
            · exact hw2_v0 h.symm
            · exact (mem_filter.mp hc₂G2).2.2 h
            · exact hw₂f h.symm
          have hdisj_12 (hc : c₁ = c₂) : Disjoint ({u₁, w₁} : Block) {u₂, w₂} := by
            have hw12 : w₂ ≠ w₁ := hne_12.resolve_left (fun h => h hc.symm)
            rw [disjoint_left]; intro x h1 h2; simp only [mem_insert, mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with h | h
            · exact hu12 h
            · exact hw2_u1 h.symm
            · exact hw1_u2 h
            · exact hw12 h.symm
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro i e he; rcases (hN_mem i e).mp he with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact hcone_m i
            · exact he1_m
            · exact he2_m
          · intro i a ha b hb hab
            rcases (hN_mem i a).mp ha with rfl | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
              rcases (hN_mem i b).mp hb with rfl | ⟨h2, rfl⟩ | ⟨h2, rfl⟩
            · exact (hab rfl).elim
            · exact hdisj_c1 i h2
            · exact hdisj_c2 i h2
            · exact (hdisj_c1 i h1).symm
            · exact (hab rfl).elim
            · exact hdisj_12 (h1.symm.trans h2)
            · exact (hdisj_c2 i h1).symm
            · exact (hdisj_12 (h2.symm.trans h1)).symm
            · exact (hab rfl).elim
          · intro A e he
            have hAsub : A.1 ⊆ S (c A) := fun w hw => mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hw⟩
            rcases (hN_mem (c A) e).mp he with rfl | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
            · rw [disjoint_left]; intro w hwA hwe; simp only [mem_insert, mem_singleton] at hwe
              exact hwe.elim (fun h => hv₀_not A.1 A.2 (h ▸ hwA)) (fun h => (hf_V (c A)).2 (h ▸ hAsub hwA))
            · rw [disjoint_left]; intro w hwA hwe; simp only [mem_insert, mem_singleton] at hwe
              exact hwe.elim (fun h => (mem_filter.mp hc₁G1).2.1 (h1 ▸ h ▸ hAsub hwA))
                (fun h => hw₁S (h1 ▸ h ▸ hAsub hwA))
            · rw [disjoint_left]; intro w hwA hwe; simp only [mem_insert, mem_singleton] at hwe
              exact hwe.elim (fun h => (mem_filter.mp hc₂G2).2.1 (h1 ▸ h ▸ hAsub hwA))
                (fun h => hw₂S (h1 ▸ h ▸ hAsub hwA))
          · intro i j hij; rw [disjoint_left]; intro e hi hj
            have hne_cone1 (k' : Fin 7) : ({v₀, f k'} : Block) ≠ {u₁, w₁} := fun h => by
              have hm : v₀ ∈ ({u₁, w₁} : Block) := h ▸ (by simp); simp [hu1_v0.symm, hw1_v0.symm] at hm
            have hne_cone2 (k' : Fin 7) : ({v₀, f k'} : Block) ≠ {u₂, w₂} := fun h => by
              have hm : v₀ ∈ ({u₂, w₂} : Block) := h ▸ (by simp); simp [hu2_v0.symm, hw2_v0.symm] at hm
            have hne_e12 : ({u₁, w₁} : Block) ≠ {u₂, w₂} := fun h => by
              have hm : u₁ ∈ ({u₂, w₂} : Block) := h ▸ (by simp); simp [hu12, hw2_u1.symm] at hm
            rcases (hN_mem i e).mp hi with rfl | ⟨hi1, rfl⟩ | ⟨hi2, rfl⟩ <;>
              rcases (hN_mem j _).mp hj with heq | ⟨hj1, heq⟩ | ⟨hj2, heq⟩
            · exact hij (hf_inj (insert_inj' (mem_erase.mp (hf_V i).1).1 heq))
            · exact hne_cone1 i heq
            · exact hne_cone2 i heq
            · exact hne_cone1 j heq.symm
            · exact hij (hi1.trans hj1.symm)
            · exact hne_e12 heq
            · exact hne_cone2 j heq.symm
            · exact hne_e12 heq.symm
            · exact hij (hi2.trans hj2.symm)
        have hsubP : Absorbed N ⊆ PSet L := fun e he => by
          obtain ⟨i, _, hi⟩ := mem_biUnion.mp he; exact hcomp.pairs i hi
        have hsplit (v : Point) : deg (PSet L \ Absorbed N) v + deg (Absorbed N) v = deg (PSet L) v := by
          have heq : ((PSet L \ Absorbed N).filter fun e => v ∈ e) ∪ ((Absorbed N).filter fun e => v ∈ e) =
              (PSet L).filter fun e => v ∈ e := by
            ext e; simp only [mem_union, mem_filter, mem_sdiff]
            exact ⟨fun h => h.elim (fun h => ⟨h.1.1, h.2⟩) (fun h => ⟨mem_filter.mp (hsubP h.1), h.2⟩),
              fun h => by by_cases hm : e ∈ Absorbed N; exact Or.inr ⟨hm, h.2⟩; exact Or.inl ⟨⟨h.1, hm⟩, h.2⟩⟩
          have hdj : Disjoint ((PSet L \ Absorbed N).filter fun e => v ∈ e) ((Absorbed N).filter fun e => v ∈ e) :=
            disjoint_left.mpr fun e h1 h2 => (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
          have h := card_union_of_disjoint hdj; rw [heq] at h; exact h.symm
        have hdeg_v0 : 7 ≤ deg (Absorbed N) v₀ := by
          have hsub : (univ : Finset (Fin 7)).image (fun i => ({v₀, f i} : Block)) ⊆ (Absorbed N).filter fun e => v₀ ∈ e := by
            intro e he; obtain ⟨i, _, rfl⟩ := mem_image.mp he
            exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ _, (hN_mem i _).mpr (Or.inl rfl)⟩, by simp⟩
          have h := card_le_card hsub
          rw [card_image_of_injective _ (fun i j he => hf_inj (insert_inj' (mem_erase.mp (hf_V i).1).1 he)),
            card_univ, Fintype.card_fin] at h; exact h
        have hdeg_u1 : 2 ≤ deg (Absorbed N) u₁ := by
          have h1 : ({v₀, u₁} : Block) ∈ (Absorbed N).filter fun e => u₁ ∈ e :=
            mem_filter.mpr ⟨mem_biUnion.mpr ⟨i1, mem_univ _, (hN_mem i1 _).mpr (Or.inl (by rw [hi1]))⟩, by simp⟩
          have h2 : ({u₁, w₁} : Block) ∈ (Absorbed N).filter fun e => u₁ ∈ e :=
            mem_filter.mpr ⟨mem_biUnion.mpr ⟨c₁, mem_univ _, (hN_mem c₁ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, by simp⟩
          have hne : ({v₀, u₁} : Block) ≠ {u₁, w₁} := fun h => by
            have hm : v₀ ∈ ({u₁, w₁} : Block) := h ▸ (by simp); simp [hu1_v0.symm, hw1_v0.symm] at hm
          exact (card_pair hne).symm.trans_le (card_le_card (insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩))
        have hdeg_u2 : 2 ≤ deg (Absorbed N) u₂ := by
          have h1 : ({v₀, u₂} : Block) ∈ (Absorbed N).filter fun e => u₂ ∈ e :=
            mem_filter.mpr ⟨mem_biUnion.mpr ⟨i2, mem_univ _, (hN_mem i2 _).mpr (Or.inl (by rw [hi2]))⟩, by simp⟩
          have h2 : ({u₂, w₂} : Block) ∈ (Absorbed N).filter fun e => u₂ ∈ e :=
            mem_filter.mpr ⟨mem_biUnion.mpr ⟨c₂, mem_univ _, (hN_mem c₂ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩, by simp⟩
          have hne : ({v₀, u₂} : Block) ≠ {u₂, w₂} := fun h => by
            have hm : v₀ ∈ ({u₂, w₂} : Block) := h ▸ (by simp); simp [hu2_v0.symm, hw2_v0.symm] at hm
          exact (card_pair hne).symm.trans_le (card_le_card (insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩))
        have hdeg5 (v : Point) : deg (PSet L \ Absorbed N) v ≤ 5 := by
          have hsp := hsplit v; have hdp := deg_pair_add_two_triple hsize hlin hcov hmax v
          by_cases hv : v = v₀
          · subst v; omega
          · by_cases h1 : v = u₁
            · subst v; omega
            · by_cases h2 : v = u₂
              · subst v; omega
              · have := hother_ge3 v hv h1 h2; omega
        refine color_of_hard_seed hsize hlin hcov hmax (by decide) hc hcomp hdeg5 ?_
        intro B hB hne
        let H := (PSet L \ Absorbed N).filter fun e => 2 + (∑ w ∈ e, deg (TSet L) w) ≤ 7
        have hH_eq (x : Point) :
            ((PSet L \ Absorbed N).filter fun e => x ∈ e ∧ e ⊆ B ∧ 2 + (∑ w ∈ e, deg (TSet L) w) ≤ 7) =
            H.filter fun e => x ∈ e ∧ e ⊆ B := by ext e; simp only [H, mem_filter]; tauto
        have hbip : ∀ e ∈ H, e ⊆ B → (u₁ ∈ e ∨ u₂ ∈ e) ∧ (e ∩ Z).Nonempty := by
          intro e he heB
          obtain ⟨heE, hsum⟩ := mem_filter.mp he
          obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_sdiff.mp heE).1).2
          have hv0_deg : deg (PSet L \ Absorbed N) v₀ ≤ 4 := by
            have hsp := hsplit v₀; have hdp := deg_pair_add_two_triple hsize hlin hcov hmax v₀; omega
          have hna : a ≠ v₀ := fun h => by
            have hda : deg (PSet L \ Absorbed N) a = 5 := (mem_filter.mp (hB (heB (by simp)))).2
            rw [h] at hda; omega
          have hnb : b ≠ v₀ := fun h => by
            have hdb : deg (PSet L \ Absorbed N) b = 5 := (mem_filter.mp (hB (heB (by simp)))).2
            rw [h] at hdb; omega
          rw [sum_insert (by simp [hab]), sum_singleton] at hsum
          have hnot_both : ¬ ((a = u₁ ∧ b = u₂) ∨ (a = u₂ ∧ b = u₁)) := by
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hadj (mem_filter.mpr ⟨(mem_sdiff.mp heE).1, by simp [hu1_v0.symm, hu2_v0.symm]⟩)
            · rw [pair_comm' a b] at heE
              exact hadj (mem_filter.mpr ⟨(mem_sdiff.mp heE).1, by simp [hu1_v0.symm, hu2_v0.symm]⟩)
          by_cases ha1 : a = u₁
          · subst a; have hb2 : b ≠ u₂ := fun h => hnot_both (Or.inl ⟨rfl, h⟩)
            have hdb := hother_ge3 b hnb hab.symm hb2
            refine ⟨Or.inl (by simp), b, mem_inter.mpr ⟨by simp, mem_filter.mpr ⟨mem_erase.mpr ⟨hnb, mem_univ _⟩, hab.symm, hb2, by omega⟩⟩⟩
          · by_cases ha2 : a = u₂
            · subst a; have hb1 : b ≠ u₁ := fun h => hnot_both (Or.inr ⟨rfl, h⟩)
              have hdb := hother_ge3 b hnb hb1 hab.symm
              refine ⟨Or.inr (by simp), b, mem_inter.mpr ⟨by simp, mem_filter.mpr ⟨mem_erase.mpr ⟨hnb, mem_univ _⟩, hb1, hab.symm, by omega⟩⟩⟩
            · have hda := hother_ge3 a hna ha1 ha2
              by_cases hb1 : b = u₁
              · subst b; refine ⟨Or.inl (by simp), a, mem_inter.mpr ⟨by simp, mem_filter.mpr ⟨mem_erase.mpr ⟨hna, mem_univ _⟩, ha1, ha2, by omega⟩⟩⟩
              · by_cases hb2 : b = u₂
                · subst b; refine ⟨Or.inr (by simp), a, mem_inter.mpr ⟨by simp, mem_filter.mpr ⟨mem_erase.mpr ⟨hna, mem_univ _⟩, ha1, ha2, by omega⟩⟩⟩
                · have hdb := hother_ge3 b hnb hb1 hb2; omega
        obtain ⟨x, hx, hxf⟩ := forest_of_bipartite_to_singleton hne
          (fun e he => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2) hZ_le1 hbip
        exact ⟨x, hx, by rw [hH_eq]; exact hxf⟩

end E19H2H4H4

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1.H4 := by
  intro L hsetup hm14 hm15
  obtain ⟨hsize, hlin, hcov, hmax, _, hsupp, _, _, _⟩ := hsetup
  have hTeq : E19H2H4H4.TSet L = Triples L := rfl
  rw [← hTeq] at hm14 hm15 hsupp
  by_cases h14 : (E19H2H4H4.TSet L).card = 14
  · exact E19H2H4H4.solve_m14 hsize hlin hcov hmax hsupp h14
  · exact E19H2H4H4.solve_m15 hsize hlin hcov hmax hsupp (by omega)

