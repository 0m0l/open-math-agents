import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1

/-!
Analytic proof of `Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H2.R1.H4.R1.H3`:
every `12`-point linear space of pairs and triples with support `11` and `12 ≤ |Triples L| ≤ 13`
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

namespace E19H2H4H3Shared

private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Space := Finset Block

private abbrev TSet (L : Space) : Space := L.filter fun b => 3 ≤ b.card
private abbrev PSet (L : Space) : Space := L.filter fun b => b.card = 2
private abbrev deg (S : Space) (v : Point) : ℕ := (S.filter fun a => v ∈ a).card
private abbrev Linear (K : Space) : Prop := ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1

/- ### Section 1: Basic linear space and cone identities -/

lemma pair_eq_block {K : Space} (hlin : Linear K) {u v : Point} (huv : u ≠ v)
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

lemma block_inter_deg_eq {K : Space} (hlin : Linear K) {b : Block} (hb : b ∈ K) :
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

lemma triple_card_eq3 {L : Space} (hmax : ∀ b ∈ L, b.card ≤ 3)
    {a : Block} (ha : a ∈ TSet L) : a.card = 3 := by
  obtain ⟨haL, ha3⟩ := mem_filter.mp ha
  have := hmax a haL
  omega

lemma deg_pair_add_two_triple {L : Space}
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

lemma exists_cone {L : Space}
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

lemma pair_mem_of_not_in_triple {L : Space}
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

lemma cone_pair_mem {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v₀ : Point} (hv₀ : deg (TSet L) v₀ = 0) {v : Point} (hv : v ≠ v₀) :
    ({v₀, v} : Block) ∈ PSet L := by
  apply pair_mem_of_not_in_triple hsize hlin hcov hv.symm
  intro a haT hsub
  have hv₀a : v₀ ∈ a := hsub (by simp)
  have : 0 < deg (TSet L) v₀ := card_pos.mpr ⟨a, mem_filter.mpr ⟨haT, hv₀a⟩⟩
  omega

lemma pair_comm' (u v : Point) : ({u, v} : Block) = {v, u} := by
  ext w; simp [or_comm]

lemma ends_of_pair {e : Block} (he : e.card = 2) {x : Point} (hx : x ∈ e) :
    ∃ y ≠ x, e = {x, y} := by
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he
  rcases (show x = u ∨ x = v by simpa using hx) with rfl | rfl
  · exact ⟨v, huv.symm, rfl⟩
  · exact ⟨u, huv, pair_comm' u x⟩

lemma insert_inj' {x y z : Point} (hy : y ≠ x)
    (h : ({x, y} : Block) = {x, z}) : y = z := by
  have hm : y ∈ ({x, z} : Block) := h ▸ (by simp : y ∈ ({x, y} : Block))
  simpa [hy] using hm

lemma sum_deg_triples {L : Space} (hmax : ∀ b ∈ L, b.card ≤ 3) :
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

lemma sum_deg_pairs {E : Space} (h2 : ∀ e ∈ E, e.card = 2) :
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

lemma sum_choose_two_triples_le {K : Space} (hlin : Linear K) (U : Block) :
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

lemma mem_nb {E : Space} {x y : Point} : y ∈ nb E x ↔ ({x, y} : Block) ∈ E := by
  simp [nb]

lemma nb_card {E : Space} (h2 : ∀ e ∈ E, e.card = 2) (x : Point) :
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

lemma deg_G11_eq {L : Space}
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

lemma G11_card_eq {L : Space}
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

lemma sum_deficit_eq {L : Space}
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

lemma nb_G11_sub_V11 {L : Space} {v₀ v : Point} :
    nb (G11 L v₀) v ⊆ V11 v₀ := by
  intro w hw
  have hm := mem_nb.mp hw
  have hv₀ := (mem_filter.mp hm).2
  exact mem_erase.mpr ⟨fun h => hv₀ (h ▸ by simp), mem_univ _⟩

lemma nb_G11_not_self {L : Space} {v₀ v : Point} : v ∉ nb (G11 L v₀) v := by
  intro h
  have h2 := (mem_filter.mp (mem_filter.mp (mem_nb.mp h)).1).2
  simp at h2

lemma nb_G11_deg_le4 {L : Space}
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

lemma disjGraph_adj {H : Space} (A B : ↑H) :
    (disjGraph H).Adj A B ↔ A ≠ B ∧ Disjoint A.1 B.1 := Iff.rfl

private def gauxAdj (K : Space) (d : ℕ) : ↑K ⊕ Fin d → ↑K ⊕ Fin d → Prop
  | Sum.inl A, Sum.inl B => (disjGraph K).Adj A B
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => True
  | Sum.inr i, Sum.inr j => i ≠ j

set_option maxHeartbeats 1200000 in
lemma paired_coloring_of_no_violator (K : Space) (k : ℕ) (hK : K.card ≤ 2 * k)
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


lemma six_pts_le_four_triples {K : Space} (h3 : ∀ a ∈ K, a.card = 3)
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

lemma two_disjoint_of_comp_gt_one {H : Space}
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

lemma two_non_singleton_comps_14 {H C₁ C₂ : Space}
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
lemma no_tutte_violator_14_of_no_ag23 {T : Space}
    (hT14 : T.card ≤ 14) (h3T : ∀ a ∈ T, a.card = 3) (hlinT : Linear T)
    (hnoag : ∀ K ⊆ T, K.card = 12 → ¬ (K.biUnion id).card ≤ 9)
    (H : Space) (hHT : H ⊆ T) :
    H.card + (disjGraph H).oddComponents.ncard ≤ 14 := by
  have h3 : ∀ a ∈ H, a.card = 3 := fun a ha => h3T a (hHT ha)
  have hlin : Linear H := fun a ha b hb => hlinT a (hHT ha) b (hHT hb)
  have hH14 : H.card ≤ 14 := (card_le_card hHT).trans hT14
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
        exact hnoag H hHT hH12eq ((card_le_card hsubW).trans hW9)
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

lemma seven_coloring_or_ag23 {T : Space}
    (hT14 : T.card ≤ 14) (h3 : ∀ a ∈ T, a.card = 3) (hlin : Linear T) :
    (∃ H ⊆ T, H.card = 12 ∧ (H.biUnion id).card ≤ 9) ∨
    ∃ c3 : ↑T → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ γ : Fin 7, (T.attach.filter fun A => c3 A = γ).card ≤ 2) := by
  by_cases hag : ∃ H ⊆ T, H.card = 12 ∧ (H.biUnion id).card ≤ 9
  · exact Or.inl hag
  · push Not at hag
    exact Or.inr (paired_coloring_of_no_violator T 7 (by omega) fun H hH =>
      no_tutte_violator_14_of_no_ag23 hT14 h3 hlin
        (fun K hKT hK12 h9 => absurd h9 (not_le.mpr (hag K hKT hK12))) H hH)

/- ### Section 4: Hall matching, cone star steering, and Defect Hall -/

lemma cover_inter {α : Type*} [DecidableEq α] {C D : Finset α}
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

lemma pick_cone {k : ℕ} (hk : k ≤ 8) {V : Block} (hV : V.card = 11)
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

lemma defect_hall {α β : Type*} [DecidableEq α] [DecidableEq β]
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

lemma color_of_simple_seed {L : Space} (hsize : ∀ a ∈ L, 2 ≤ a.card)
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

lemma forest_of_card_le_two {E : Space} {B : Block} (hB2 : B.card ≤ 2) (hne : B.Nonempty)
    (h2 : ∀ e ∈ E, e.card = 2) :
    ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, hx, ?_⟩
  refine (card_le_card (t := {B}) ?_).trans (by simp)
  intro e he
  obtain ⟨heE, _, heB⟩ := mem_filter.mp he
  exact mem_singleton.mpr (eq_of_subset_of_card_le heB (hB2.trans_eq (h2 e heE).symm))

lemma triple_colors_info {L : Space} (hlin : Linear L) (hmax : ∀ b ∈ L, b.card ≤ 3)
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

lemma color_pairs_bound {L : Space} (_hlin : Linear L)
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

lemma sum_color_pairs_le {L : Space} (hlin : Linear L)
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

lemma four_pairs_of_five_in_S {L : Space} (hmax : ∀ b ∈ L, b.card ≤ 3)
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

lemma six_pairs_of_six_in_S {L : Space} (hmax : ∀ b ∈ L, b.card ≤ 3)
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
/- ### Section 7: `AG(2,3)`, `8`-on-`8` parallel-class colorings, and `m ∈ {12, 13}` degree bounds -/

lemma exists_distinct_avoid {s : Block} {forb : Block} (h : forb.card < s.card) :
    ∃ x ∈ s, x ∉ forb := by
  have hne : (s \ forb).Nonempty := by
    rw [← card_pos]
    have h1 := card_sdiff_add_card_inter s forb
    have h2 : (s ∩ forb).card ≤ forb.card := card_le_card inter_subset_right
    omega
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩

lemma pick_three_from_three {A : Block} (hA : A.card = 3)
    {p1 p2 p3 : Point} (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (h1 : p1 ∈ A → p2 ∉ A ∧ p3 ∉ A) :
    ∃ q1 q2 q3 : Point, q1 ∈ A ∧ q2 ∈ A ∧ q3 ∈ A ∧
      q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3 ∧ q1 ≠ p1 ∧ q2 ≠ p2 ∧ q3 ≠ p3 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hA
  by_cases ha1 : a = p1
  · subst ha1
    have hbp2 : b ≠ p2 := fun h => (h1 (by simp)).1 (h ▸ by simp)
    have hcp2 : c ≠ p2 := fun h => (h1 (by simp)).1 (h ▸ by simp)
    have hbp3 : b ≠ p3 := fun h => (h1 (by simp)).2 (h ▸ by simp)
    have hcp3 : c ≠ p3 := fun h => (h1 (by simp)).2 (h ▸ by simp)
    exact ⟨b, c, a, by simp, by simp, by simp, hbc, hab.symm, hac.symm, hab.symm, hcp2, h13⟩
  · by_cases hb1 : b = p1
    · subst hb1
      have hap2 : a ≠ p2 := fun h => (h1 (by simp)).1 (h ▸ by simp)
      have hcp2 : c ≠ p2 := fun h => (h1 (by simp)).1 (h ▸ by simp)
      exact ⟨c, a, b, by simp, by simp, by simp, hac.symm, hbc.symm, hab, hbc.symm, hap2, h13⟩
    · by_cases hc1 : c = p1
      · subst hc1
        have hap2 : a ≠ p2 := fun h => (h1 (by simp)).1 (h ▸ by simp)
        have hbp2 : b ≠ p2 := fun h => (h1 (by simp)).1 (h ▸ by simp)
        exact ⟨a, b, c, by simp, by simp, by simp, hab, hac, hbc, hac, hbp2, h13⟩
      · -- p1 ∉ {a, b, c}
        by_cases ha2 : a = p2
        · subst ha2
          by_cases hb3 : b = p3
          · subst hb3
            exact ⟨b, c, a, by simp, by simp, by simp, hbc, hab.symm, hac.symm, hb1, hac.symm, hab⟩
          · exact ⟨c, b, a, by simp, by simp, by simp, hbc.symm, hac.symm, hab.symm, hc1, hab.symm, h23⟩
        · by_cases hb2 : b = p2
          · subst hb2
            by_cases hc3 : c = p3
            · subst hc3
              exact ⟨c, a, b, by simp, by simp, by simp, hac.symm, hbc.symm, hab, hc1, ha2, hbc⟩
            · exact ⟨a, c, b, by simp, by simp, by simp, hac, hab, hbc.symm, ha1, hbc.symm, h23⟩
          · by_cases hc3 : c = p3
            · subst hc3
              exact ⟨c, a, b, by simp, by simp, by simp, hac.symm, hbc.symm, hab, hc1, ha2, hbc⟩
            · exact ⟨a, b, c, by simp, by simp, by simp, hab, hac, hbc, ha1, hb2, hc3⟩

/-- Any `12` linear triples on at most `9` points (`AG(2,3)`) have support size `9`, uniform degree `4`,
    and partition into `4` parallel classes of `3` pairwise-disjoint triples each. -/
lemma ag23_four_classes {H : Space} (hH12 : H.card = 12)
    (h3 : ∀ a ∈ H, a.card = 3) (hlin : Linear H) (hW9 : (H.biUnion id).card ≤ 9) :
    let W := H.biUnion id
    W.card = 9 ∧ (∀ w ∈ W, deg H w = 4) ∧
    (∀ u ∈ W, ∀ v ∈ W, u ≠ v → ∃ a ∈ H, u ∈ a ∧ v ∈ a) ∧
    ∃ P : Fin 4 → Space,
      (∀ i, P i ⊆ H) ∧ (∀ i, (P i).card = 3) ∧
      (∀ i, ∀ a ∈ P i, ∀ b ∈ P i, a ≠ b → Disjoint a b) ∧
      (∀ i, (P i).biUnion id = W) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      (univ : Finset (Fin 4)).biUnion P = H := by
  intro W
  have hsum_deg : ∑ v ∈ W, deg H v = 36 := by
    have h1 : ∑ v ∈ W, deg H v = ∑ a ∈ H, a.card := by
      simp_rw [deg, card_filter, sum_comm (s := W) (t := H)]
      refine sum_congr rfl fun a ha => ?_
      have hsub : a ⊆ W := fun x hx => mem_biUnion.mpr ⟨a, ha, hx⟩
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
    rw [h1, sum_congr rfl fun a ha => h3 a ha, sum_const, smul_eq_mul, hH12]
  have hdeg_le4 : ∀ w ∈ W, deg H w ≤ 4 := by
    intro w hw
    have hdisj : (H.filter fun a => w ∈ a).biUnion (fun a => a.erase w) ⊆ W.erase w := by
      intro x hx
      obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
      obtain ⟨haH, _⟩ := mem_filter.mp ha
      obtain ⟨hxw, hxa'⟩ := mem_erase.mp hxa
      exact mem_erase.mpr ⟨hxw, mem_biUnion.mpr ⟨a, haH, hxa'⟩⟩
    have hcard_bi : ((H.filter fun a => w ∈ a).biUnion (fun a => a.erase w)).card = 2 * deg H w := by
      rw [card_biUnion]
      · rw [sum_congr rfl fun a ha => by rw [card_erase_of_mem (mem_filter.mp ha).2, h3 a (mem_filter.mp ha).1],
          sum_const, smul_eq_mul, Nat.mul_comm]
      · intro a ha b hb hab
        change Disjoint (a.erase w) (b.erase w)
        rw [disjoint_left]; intro x hxa hxb
        obtain ⟨hxw, hxa'⟩ := mem_erase.mp hxa
        obtain ⟨_, hxb'⟩ := mem_erase.mp hxb
        have hsub : ({w, x} : Block) ⊆ a ∩ b := by
          intro y hy; simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
          · exact mem_inter.mpr ⟨hxa', hxb'⟩
        have h2 := (card_pair (Ne.symm hxw)).symm.le.trans (card_le_card hsub)
        have h1 := hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
        omega
    have hle := card_le_card hdisj
    rw [hcard_bi, card_erase_of_mem hw] at hle
    have hW9' : W.card ≤ 9 := hW9
    omega
  have hW_ge9 : 9 ≤ W.card := by
    have hle : ∑ v ∈ W, deg H v ≤ ∑ _v ∈ W, 4 := sum_le_sum hdeg_le4
    rw [hsum_deg, sum_const, smul_eq_mul] at hle; omega
  have hW_eq9 : W.card = 9 := le_antisymm hW9 hW_ge9
  have hdeg_eq4 : ∀ w ∈ W, deg H w = 4 := by
    intro w hw
    by_contra hne
    have hlt : deg H w < 4 := Nat.lt_of_le_of_ne (hdeg_le4 w hw) hne
    have hsum_lt : ∑ v ∈ W, deg H v < ∑ _v ∈ W, 4 :=
      sum_lt_sum hdeg_le4 ⟨w, hw, hlt⟩
    rw [hsum_deg, sum_const, smul_eq_mul, hW_eq9] at hsum_lt; omega
  have hcovW : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → ∃ a ∈ H, u ∈ a ∧ v ∈ a := by
    intro u hu v hv huv
    have hdisj : (H.filter fun a => u ∈ a).biUnion (fun a => a.erase u) = W.erase u := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
        exact mem_erase.mpr ⟨(mem_erase.mp hxa).1, mem_biUnion.mpr ⟨a, (mem_filter.mp ha).1, (mem_erase.mp hxa).2⟩⟩
      · rw [card_biUnion, card_erase_of_mem hu, hW_eq9]
        · rw [sum_congr rfl fun a ha => by rw [card_erase_of_mem (mem_filter.mp ha).2, h3 a (mem_filter.mp ha).1],
            sum_const, smul_eq_mul]; change 8 ≤ deg H u * 2; rw [hdeg_eq4 u hu]
        · intro a ha b hb hab
          change Disjoint (a.erase u) (b.erase u)
          rw [disjoint_left]; intro x hxa hxb
          have hsub : ({u, x} : Block) ⊆ a ∩ b := by
            intro y hy; simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
            · exact mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩
          have h2 := (card_pair (Ne.symm (mem_erase.mp hxa).1)).symm.le.trans (card_le_card hsub)
          have h1 := hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
          omega
    have hvmem : v ∈ (H.filter fun a => u ∈ a).biUnion (fun a => a.erase u) :=
      hdisj ▸ mem_erase.mpr ⟨huv.symm, hv⟩
    obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hvmem
    exact ⟨a, (mem_filter.mp ha).1, (mem_filter.mp ha).2, (mem_erase.mp hva).2⟩
  -- For any `a ∈ H`, the set `cls a := insert a (H.filter (Disjoint a))` has card 3,
  -- is pairwise disjoint, and covers W!
  let cls (a : Block) : Space := insert a (H.filter fun b => Disjoint a b)
  have hcls_props : ∀ a ∈ H, (cls a).card = 3 ∧
      (∀ x ∈ cls a, ∀ y ∈ cls a, x ≠ y → Disjoint x y) ∧
      (cls a).biUnion id = W := by
    intro a ha
    have hmeet : ((H.erase a).filter fun b => (a ∩ b).Nonempty).card = 9 := by
      rw [block_inter_deg_eq hlin ha]
      rw [sum_congr rfl fun v hv => show (H.filter fun b => v ∈ b).card - 1 = 3 by
        have := hdeg_eq4 v (mem_biUnion.mpr ⟨a, ha, hv⟩); change (H.filter fun b => v ∈ b).card = 4 at this; omega]
      rw [sum_const, smul_eq_mul, h3 a ha]
    have hdisj_eq : H.filter (fun b => Disjoint a b) =
        (H.erase a).filter (fun b => ¬ (a ∩ b).Nonempty) := by
      ext b; simp only [mem_filter, mem_erase, disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
      constructor
      · rintro ⟨hbH, hnd⟩
        refine ⟨⟨fun hba => hnd ?_, hbH⟩, hnd⟩
        subst hba; rw [inter_self]; exact card_pos.mp (by rw [h3 b ha]; decide)
      · rintro ⟨⟨_, hbH⟩, hnd⟩; exact ⟨hbH, hnd⟩
    have hdisj_card : (H.filter fun b => Disjoint a b).card = 2 := by
      have hsp := card_filter_add_card_filter_not (s := H.erase a) (p := fun b => (a ∩ b).Nonempty)
      rw [hmeet, card_erase_of_mem ha, hH12] at hsp
      rw [hdisj_eq]; omega
    have ha_not : a ∉ H.filter (fun b => Disjoint a b) := fun h => by
      have hd := (mem_filter.mp h).2
      rw [disjoint_self, Finset.bot_eq_empty, ← card_eq_zero, h3 a ha] at hd; omega
    have hcls3 : (cls a).card = 3 := by rw [card_insert_of_notMem ha_not, hdisj_card]
    have hpw : ∀ x ∈ cls a, ∀ y ∈ cls a, x ≠ y → Disjoint x y := by
      intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx'
      · rcases mem_insert.mp hy with rfl | hy'
        · exact (hxy rfl).elim
        · exact (mem_filter.mp hy').2
      · rcases mem_insert.mp hy with rfl | hy'
        · exact (mem_filter.mp hx').2.symm
        · -- Both x, y ∈ H are disjoint from a! If z ∈ x ∩ y, then z ∈ W \ a has 3 triples
          -- hitting a plus x and y -> deg H z >= 5, contradicting deg H z = 4!
          rw [disjoint_left]; intro z hzx hzy
          have hzW : z ∈ W := mem_biUnion.mpr ⟨x, (mem_filter.mp hx').1, hzx⟩
          have hza : z ∉ a := disjoint_left.mp (mem_filter.mp hx').2.symm hzx
          let pick (u : Point) (hu : u ∈ a) : Block :=
            Classical.choose (hcovW z hzW u (mem_biUnion.mpr ⟨a, ha, hu⟩) (fun h => hza (h ▸ hu)))
          have hpick_spec (u : Point) (hu : u ∈ a) :
              pick u hu ∈ H ∧ z ∈ pick u hu ∧ u ∈ pick u hu :=
            Classical.choose_spec (hcovW z hzW u (mem_biUnion.mpr ⟨a, ha, hu⟩) (fun h => hza (h ▸ hu)))
          let f : ↑a → Block := fun u => pick u.1 u.2
          have hf_inj : Function.Injective f := by
            intro u v heq
            by_contra hne
            have huv : u.1 ≠ v.1 := fun h => hne (Subtype.ext h)
            have hp := hpick_spec u.1 u.2
            have hv_in : v.1 ∈ f u := heq ▸ (hpick_spec v.1 v.2).2.2
            have hsub : ({u.1, v.1} : Block) ⊆ a ∩ f u := by
              intro w hw; simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact mem_inter.mpr ⟨u.2, hp.2.2⟩
              · exact mem_inter.mpr ⟨v.2, hv_in⟩
            have h2 := (card_pair huv).symm.le.trans (card_le_card hsub)
            have hne_af : a ≠ f u := fun h => hza (h ▸ hp.2.1)
            have h1 := hlin a ha (f u) hp.1 hne_af
            omega
          have hsubH : insert x (insert y (a.attach.image f)) ⊆ H.filter (fun b => z ∈ b) := by
            intro b hb
            rcases mem_insert.mp hb with rfl | hb
            · exact mem_filter.mpr ⟨(mem_filter.mp hx').1, hzx⟩
            · rcases mem_insert.mp hb with rfl | hb
              · exact mem_filter.mpr ⟨(mem_filter.mp hy').1, hzy⟩
              · obtain ⟨u, _, rfl⟩ := mem_image.mp hb
                exact mem_filter.mpr ⟨(hpick_spec u.1 u.2).1, (hpick_spec u.1 u.2).2.1⟩
          have hx_not : x ∉ a.attach.image f := fun h => by
            obtain ⟨u, _, hu⟩ := mem_image.mp h
            exact disjoint_left.mp (mem_filter.mp hx').2 u.2 (hu ▸ (hpick_spec u.1 u.2).2.2)
          have hy_not : y ∉ a.attach.image f := fun h => by
            obtain ⟨u, _, hu⟩ := mem_image.mp h
            exact disjoint_left.mp (mem_filter.mp hy').2 u.2 (hu ▸ (hpick_spec u.1 u.2).2.2)
          have h5 : 5 ≤ deg H z := by
            have hcard := card_le_card hsubH
            rw [card_insert_of_notMem (by simp [hxy, hx_not]), card_insert_of_notMem hy_not,
              card_image_of_injective _ hf_inj, card_attach, h3 a ha] at hcard
            exact hcard
          have h4 := hdeg_eq4 z hzW
          omega
    have hcov : (cls a).biUnion id = W := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro p hp
        obtain ⟨b, hb, hpb⟩ := mem_biUnion.mp hp
        have hbH : b ∈ H := by
          rcases mem_insert.mp hb with rfl | hb'
          · exact ha
          · exact (mem_filter.mp hb').1
        exact mem_biUnion.mpr ⟨b, hbH, hpb⟩
      · rw [card_biUnion (t := id) (fun x hx y hy hxy => hpw x hx y hy hxy)]
        rw [sum_congr rfl fun b hb => by
          have hbH : b ∈ H := by
            rcases mem_insert.mp hb with rfl | hb'
            · exact ha
            · exact (mem_filter.mp hb').1
          exact h3 b hbH, sum_const, smul_eq_mul, hcls3, hW_eq9]
    exact ⟨hcls3, hpw, hcov⟩
  -- Pick one point w₀ ∈ W: the 4 triples through w₀ generate the 4 distinct parallel classes!
  obtain ⟨w₀, hw₀W⟩ := card_pos.mp (by rw [hW_eq9]; decide : 0 < W.card)
  let star := H.filter fun a => w₀ ∈ a
  have hstar4 : star.card = 4 := hdeg_eq4 w₀ hw₀W
  have eStar : Fin 4 ≃ ↑star := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hstar4])).symm
  let P : Fin 4 → Space := fun i => cls (eStar i).1
  refine ⟨hW_eq9, hdeg_eq4, hcovW, P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i b hb
    rcases mem_insert.mp hb with rfl | hb'
    · exact (mem_filter.mp (eStar i).2).1
    · exact (mem_filter.mp hb').1
  · intro i; exact (hcls_props _ (mem_filter.mp (eStar i).2).1).1
  · intro i; exact (hcls_props _ (mem_filter.mp (eStar i).2).1).2.1
  · intro i; exact (hcls_props _ (mem_filter.mp (eStar i).2).1).2.2
  · intro i j hij
    rw [disjoint_left]; intro b hbi hbj
    have ha_i := (mem_filter.mp (eStar i).2)
    have ha_j := (mem_filter.mp (eStar j).2)
    have hne_ij : (eStar i).1 ≠ (eStar j).1 := fun h => hij (eStar.injective (Subtype.ext h))
    -- If b ∈ cls a_i and b ∈ cls a_j:
    -- since a_i, a_j share w₀, b cannot equal a_i (else a_i ∈ cls a_j -> disjoint from a_j, impossible!)
    have hbi' : b ≠ (eStar i).1 := fun h => by
      subst h
      rcases mem_insert.mp hbj with h1 | h2
      · exact hne_ij h1
      · exact disjoint_left.mp (mem_filter.mp h2).2 ha_j.2 ha_i.2
    have hbj' : b ≠ (eStar j).1 := fun h => by
      subst h
      rcases mem_insert.mp hbi with h1 | h2
      · exact hne_ij h1.symm
      · exact disjoint_left.mp (mem_filter.mp h2).2 ha_i.2 ha_j.2
    -- So b is disjoint from both a_i and a_j, and w₀ ∉ b; then cls b contains both a_i and a_j,
    -- so a_i and a_j must be disjoint by hcls_props b, contradicting w₀ ∈ a_i ∩ a_j!
    have hbH : b ∈ H := (mem_filter.mp ((mem_insert.mp hbi).resolve_left hbi')).1
    have hda_i : Disjoint b (eStar i).1 := (mem_filter.mp ((mem_insert.mp hbi).resolve_left hbi')).2.symm
    have hda_j : Disjoint b (eStar j).1 := (mem_filter.mp ((mem_insert.mp hbj).resolve_left hbj')).2.symm
    have hd_ij := (hcls_props b hbH).2.1 (eStar i).1
      (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨ha_i.1, hda_i⟩)))
      (eStar j).1 (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨ha_j.1, hda_j⟩))) hne_ij
    exact disjoint_left.mp hd_ij ha_i.2 ha_j.2
  · refine eq_of_subset_of_card_le ?_ ?_
    · intro b hb
      obtain ⟨i, _, hbi⟩ := mem_biUnion.mp hb
      rcases mem_insert.mp hbi with rfl | hb'
      · exact (mem_filter.mp (eStar i).2).1
      · exact (mem_filter.mp hb').1
    · rw [card_biUnion]
      · rw [sum_congr rfl fun i _ => (hcls_props _ (mem_filter.mp (eStar i).2).1).1,
          sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hH12]
      · intro i _ j _ hij
        change Disjoint (P i) (P j)
        rw [disjoint_left]; intro b hbi hbj
        have ha_i := (mem_filter.mp (eStar i).2)
        have ha_j := (mem_filter.mp (eStar j).2)
        have hne_ij : (eStar i).1 ≠ (eStar j).1 := fun h => hij (eStar.injective (Subtype.ext h))
        have hbi' : b ≠ (eStar i).1 := fun h => by
          subst h; rcases mem_insert.mp hbj with h1 | h2
          · exact hne_ij h1
          · exact disjoint_left.mp (mem_filter.mp h2).2 ha_j.2 ha_i.2
        have hbj' : b ≠ (eStar j).1 := fun h => by
          subst h; rcases mem_insert.mp hbi with h1 | h2
          · exact hne_ij h1.symm
          · exact disjoint_left.mp (mem_filter.mp h2).2 ha_i.2 ha_j.2
        have hbH : b ∈ H := (mem_filter.mp ((mem_insert.mp hbi).resolve_left hbi')).1
        have hd_ij := (hcls_props b hbH).2.1 (eStar i).1
          (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨ha_i.1, (mem_filter.mp ((mem_insert.mp hbi).resolve_left hbi')).2.symm⟩)))
          (eStar j).1 (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨ha_j.1, (mem_filter.mp ((mem_insert.mp hbj).resolve_left hbj')).2.symm⟩))) hne_ij
        exact disjoint_left.mp hd_ij ha_i.2 ha_j.2

/-- Any `8` linear triples on at most `8` points have uniform degree `3` and partition into `4`
    disjoint pairs of triples. -/
lemma eight_on_eight_four_classes {H : Space} {Q : Block} (hH8 : H.card = 8)
    (hQ8 : Q.card = 8) (h3 : ∀ a ∈ H, a.card = 3) (hlin : Linear H)
    (hsub : ∀ a ∈ H, a ⊆ Q) :
    (∀ q ∈ Q, deg H q = 3) ∧
    ∃ P : Fin 4 → Space,
      (∀ i, P i ⊆ H) ∧ (∀ i, (P i).card = 2) ∧
      (∀ i, ∀ a ∈ P i, ∀ b ∈ P i, a ≠ b → Disjoint a b) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      (univ : Finset (Fin 4)).biUnion P = H := by
  have hsum_deg : ∑ v ∈ Q, deg H v = 24 := by
    have h1 : ∑ v ∈ Q, deg H v = ∑ a ∈ H, a.card := by
      simp_rw [deg, card_filter, sum_comm (s := Q) (t := H)]
      refine sum_congr rfl fun a ha => ?_
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hsub a ha)]
    rw [h1, sum_congr rfl fun a ha => h3 a ha, sum_const, smul_eq_mul, hH8]
  have hdeg_le3 : ∀ q ∈ Q, deg H q ≤ 3 := by
    intro q hq
    have hdisj : (H.filter fun a => q ∈ a).biUnion (fun a => a.erase q) ⊆ Q.erase q := by
      intro x hx
      obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hxa).1, hsub a (mem_filter.mp ha).1 (mem_erase.mp hxa).2⟩
    have hcard_bi : ((H.filter fun a => q ∈ a).biUnion (fun a => a.erase q)).card = 2 * deg H q := by
      rw [card_biUnion]
      · rw [sum_congr rfl fun a ha => by rw [card_erase_of_mem (mem_filter.mp ha).2, h3 a (mem_filter.mp ha).1],
          sum_const, smul_eq_mul, Nat.mul_comm]
      · intro a ha b hb hab
        change Disjoint (a.erase q) (b.erase q)
        rw [disjoint_left]; intro x hxa hxb
        have hsub' : ({q, x} : Block) ⊆ a ∩ b := by
          intro y hy; simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
          · exact mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩
        have h2 := (card_pair (Ne.symm (mem_erase.mp hxa).1)).symm.le.trans (card_le_card hsub')
        have h1 := hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
        omega
    have hle := card_le_card hdisj
    rw [hcard_bi, card_erase_of_mem hq, hQ8] at hle; omega
  have hdeg_eq3 : ∀ q ∈ Q, deg H q = 3 := by
    intro q hq
    by_contra hne
    have hlt := sum_lt_sum hdeg_le3 ⟨q, hq, Nat.lt_of_le_of_ne (hdeg_le3 q hq) hne⟩
    rw [hsum_deg, sum_const, smul_eq_mul, hQ8] at hlt; omega
  -- Every a ∈ H meets exactly 3*(3-1) = 6 others, so has a UNIQUE mate b ∈ H disjoint from a!
  have hmate : ∀ a ∈ H, (H.filter fun b => Disjoint a b).card = 1 := by
    intro a ha
    have hmeet : ((H.erase a).filter fun b => (a ∩ b).Nonempty).card = 6 := by
      rw [block_inter_deg_eq hlin ha]
      rw [sum_congr rfl fun v hv => show (H.filter fun b => v ∈ b).card - 1 = 2 by
        have := hdeg_eq3 v (hsub a ha hv); change (H.filter fun b => v ∈ b).card = 3 at this; omega]
      rw [sum_const, smul_eq_mul, h3 a ha]
    have hdisj_eq : H.filter (fun b => Disjoint a b) =
        (H.erase a).filter (fun b => ¬ (a ∩ b).Nonempty) := by
      ext b; simp only [mem_filter, mem_erase, disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
      constructor
      · rintro ⟨hbH, hnd⟩
        refine ⟨⟨fun hba => hnd ?_, hbH⟩, hnd⟩
        subst hba; rw [inter_self]; exact card_pos.mp (by rw [h3 b ha]; decide)
      · rintro ⟨⟨_, hbH⟩, hnd⟩; exact ⟨hbH, hnd⟩
    have hsp := card_filter_add_card_filter_not (s := H.erase a) (p := fun b => (a ∩ b).Nonempty)
    rw [hmeet, card_erase_of_mem ha, hH8] at hsp
    rw [hdisj_eq]; omega
  -- So the set of unordered pairs {a, mate a} has cardinality 4!
  let pairOf (a : Block) : Space := insert a (H.filter fun b => Disjoint a b)
  let Pairs := H.image pairOf
  have hpair_card : ∀ a ∈ H, (pairOf a).card = 2 := fun a ha => by
    have hnot : a ∉ H.filter (fun b => Disjoint a b) := fun h => by
      have hd := (mem_filter.mp h).2
      rw [disjoint_self, Finset.bot_eq_empty, ← card_eq_zero, h3 a ha] at hd; omega
    rw [card_insert_of_notMem hnot, hmate a ha]
  have hpair_eq : ∀ a ∈ H, ∀ b ∈ pairOf a, pairOf b = pairOf a := by
    intro a ha b hb
    rcases mem_insert.mp hb with rfl | hb'
    · rfl
    · obtain ⟨hbH, hab⟩ := mem_filter.mp hb'
      obtain ⟨c, hc⟩ := card_eq_one.mp (hmate a ha)
      have hbc : b = c := mem_singleton.mp (hc ▸ hb')
      subst hbc
      obtain ⟨d, hd⟩ := card_eq_one.mp (hmate b hbH)
      have had : a = d := mem_singleton.mp (hd ▸ mem_filter.mpr ⟨ha, hab.symm⟩)
      subst had
      dsimp only [pairOf]; rw [hc, hd]; ext x; simp [or_comm]
  have hPairs_pw : ∀ X ∈ Pairs, ∀ Y ∈ Pairs, X ≠ Y → Disjoint X Y := by
    intro X hX Y hY hXY
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hX
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hY
    rw [disjoint_left]; intro z hza hzb
    exact hXY ((hpair_eq a ha z hza).symm.trans (hpair_eq b hb z hzb))
  have hPairs_bi : Pairs.biUnion id = H := by
    ext a
    simp only [mem_biUnion, id_eq, Pairs, mem_image]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, hab⟩
      rcases mem_insert.mp hab with rfl | h
      · exact hb
      · exact (mem_filter.mp h).1
    · intro ha
      exact ⟨pairOf a, ⟨a, ha, rfl⟩, mem_insert_self _ _⟩
  have hPairs4 : Pairs.card = 4 := by
    have h8 : (Pairs.biUnion id).card = 8 := by rw [hPairs_bi, hH8]
    rw [card_biUnion (t := id) (fun X hX Y hY hXY => hPairs_pw X hX Y hY hXY)] at h8
    have hsum : ∑ X ∈ Pairs, X.card = 2 * Pairs.card := by
      rw [sum_congr rfl (g := fun _ => 2) fun X hX => by obtain ⟨a, ha, rfl⟩ := mem_image.mp hX; exact hpair_card a ha,
        sum_const, smul_eq_mul, Nat.mul_comm]
    change ∑ X ∈ Pairs, X.card = 8 at h8
    omega
  have eP : Fin 4 ≃ ↑Pairs := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hPairs4])).symm
  refine ⟨hdeg_eq3, fun i => (eP i).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i b hb
    dsimp only at hb
    obtain ⟨a, ha, heq⟩ := mem_image.mp (eP i).2
    rw [← heq] at hb
    rcases mem_insert.mp hb with rfl | hb'
    · exact ha
    · exact (mem_filter.mp hb').1
  · intro i
    dsimp only
    obtain ⟨a, ha, heq⟩ := mem_image.mp (eP i).2
    rw [← heq]; exact hpair_card a ha
  · intro i x hx y hy hxy
    dsimp only at hx hy
    obtain ⟨a, ha, heq⟩ := mem_image.mp (eP i).2
    rw [← heq] at hx hy
    rcases mem_insert.mp hx with rfl | hx'
    · exact (mem_filter.mp ((mem_insert.mp hy).resolve_left hxy.symm)).2
    · rcases mem_insert.mp hy with rfl | hy'
      · exact (mem_filter.mp hx').2.symm
      · obtain ⟨c, hc⟩ := card_eq_one.mp (hmate a ha)
        have hx_eq : x = c := mem_singleton.mp (hc ▸ hx')
        have hy_eq : y = c := mem_singleton.mp (hc ▸ hy')
        exact (hxy (hx_eq.trans hy_eq.symm)).elim
  · intro i j hij
    exact hPairs_pw _ (eP i).2 _ (eP j).2 (fun h => hij (eP.injective (Subtype.ext h)))
  · rw [← hPairs_bi]; ext a
    simp only [mem_biUnion, mem_univ, true_and, id_eq]
    exact ⟨fun ⟨i, hi⟩ => ⟨(eP i).1, (eP i).2, hi⟩,
      fun ⟨X, hX, haX⟩ => ⟨eP.symm ⟨X, hX⟩, by simpa using haX⟩⟩

/- ### Section 8: Explicit `AG(2,3)`, `11`-on-`9`, and `8`-on-`8` colorings -/

lemma deg_sdiff_ge_of_edges {L : Space} {k : ℕ} {N : Fin k → Space}
    (hsub : ∀ i, N i ⊆ PSet L) (v : Point) {E' : Space}
    (hE' : E' ⊆ Absorbed N) (hvE' : ∀ e ∈ E', v ∈ e) :
    deg (PSet L \ Absorbed N) v + E'.card ≤ deg (PSet L) v := by
  have hU : Absorbed N ⊆ PSet L := fun e he => by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he; exact hsub i hi
  have hsp := card_sdiff_add_card_eq_card (filter_subset_filter (fun e => v ∈ e) hU)
  have heq : (PSet L).filter (fun e => v ∈ e) \ (Absorbed N).filter (fun e => v ∈ e) =
      (PSet L \ Absorbed N).filter (fun e => v ∈ e) := by
    ext e; simp only [mem_filter, mem_sdiff]; tauto
  rw [heq] at hsp
  have hle : E'.card ≤ ((Absorbed N).filter fun e => v ∈ e).card :=
    card_le_card fun e he => mem_filter.mpr ⟨hE' he, hvE' e he⟩
  change deg (PSet L \ Absorbed N) v + ((Absorbed N).filter fun e => v ∈ e).card = deg (PSet L) v at hsp
  omega

lemma pair_ne_of_left_eq {x y z : Point} (hy : y ≠ x) (_hz : z ≠ x) (hyz : y ≠ z) :
    ({x, y} : Block) ≠ {x, z} := fun h => hyz (insert_inj' hy h)

lemma pair_ne_of_disj_pt {a b c d : Point} (ha : a ≠ c) (hb : a ≠ d) :
    ({a, b} : Block) ≠ {c, d} := fun h => by
  have hm : a ∈ ({c, d} : Block) := h ▸ by simp
  simp only [mem_insert, mem_singleton] at hm
  exact hm.elim ha hb

lemma disjoint_pair_of_ne {a b c d : Point}
    (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    Disjoint ({a, b} : Block) {c, d} := by
  rw [disjoint_left]; intro x hx1 hx2
  simp only [mem_insert, mem_singleton] at hx1 hx2
  rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> contradiction

lemma solve_ag23 {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hsupp : ((TSet L).biUnion id).card = 11)
    (hv₀ : ∀ a ∈ TSet L, v₀ ∉ a) (hm13 : (TSet L).card ≤ 13)
    {H : Space} (hHT : H ⊆ TSet L) (hH12 : H.card = 12) (hW9 : (H.biUnion id).card ≤ 9) :
    Colorable L := by
  have h3T : ∀ a ∈ TSet L, a.card = 3 := fun a ha => triple_card_eq3 hmax ha
  have h3H : ∀ a ∈ H, a.card = 3 := fun a ha => h3T a (hHT ha)
  have hlinH : Linear H := fun a ha b hb hne => hlin a (mem_filter.mp (hHT ha)).1 b (mem_filter.mp (hHT hb)).1 hne
  obtain ⟨hW_eq9, hdegH, hcovW, P, hPH, hP3, hPdisj, hPcov, hPsep, hPbi⟩ :=
    ag23_four_classes hH12 h3H hlinH hW9
  let W := H.biUnion id
  have hv₀W : v₀ ∉ W := fun h => by obtain ⟨a, ha, hva⟩ := mem_biUnion.mp h; exact hv₀ a (hHT ha) hva
  let V11 := (univ : Block).erase v₀
  have hWV11 : W ⊆ V11 := fun w hw => mem_erase.mpr ⟨fun h => hv₀W (h ▸ hw), mem_univ _⟩
  have hU_card : (V11 \ W).card = 2 := by
    rw [card_sdiff_of_subset hWV11, card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin, hW_eq9]
  obtain ⟨a, b, hab, hU_eq⟩ := card_eq_two.mp hU_card
  have haV : a ∈ V11 := (mem_sdiff.mp (hU_eq ▸ by simp : a ∈ V11 \ W)).1
  have hbV : b ∈ V11 := (mem_sdiff.mp (hU_eq ▸ by simp : b ∈ V11 \ W)).1
  have haW : a ∉ W := (mem_sdiff.mp (hU_eq ▸ by simp : a ∈ V11 \ W)).2
  have hbW : b ∉ W := (mem_sdiff.mp (hU_eq ▸ by simp : b ∈ V11 \ W)).2
  have hav₀ : a ≠ v₀ := (mem_erase.mp haV).1
  have hbv₀ : b ≠ v₀ := (mem_erase.mp hbV).1
  -- Since supp(T) = 11 = |V11| and W = 9, T \ H must be nonempty (hence card = 1, covering a and b)!
  have hsupp_eq : (TSet L).biUnion id = V11 := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨fun h => hv₀ t ht (h ▸ hxt), mem_univ _⟩
    · rw [card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin, hsupp]
  have haT : a ∈ (TSet L).biUnion id := hsupp_eq ▸ haV
  obtain ⟨t₀, ht₀T, hat₀⟩ := mem_biUnion.mp haT
  have ht₀H : t₀ ∉ H := fun h => haW (mem_biUnion.mpr ⟨t₀, h, hat₀⟩)
  have hTH_card : (TSet L \ H).card = 1 := by
    have h1 := card_sdiff_of_subset hHT
    have hpos : 0 < (TSet L \ H).card := card_pos.mpr ⟨t₀, mem_sdiff.mpr ⟨ht₀T, ht₀H⟩⟩
    omega
  have hTH_eq : TSet L \ H = {t₀} := by
    obtain ⟨t', ht'⟩ := card_eq_one.mp hTH_card
    have hmem : t₀ ∈ ({t'} : Space) := ht' ▸ mem_sdiff.mpr ⟨ht₀T, ht₀H⟩
    rw [ht', mem_singleton.mp hmem]
  have hbt₀ : b ∈ t₀ := by
    obtain ⟨t, htT, hbt⟩ := mem_biUnion.mp (hsupp_eq ▸ hbV)
    have htH : t ∉ H := fun h => hbW (mem_biUnion.mpr ⟨t, h, hbt⟩)
    have : t = t₀ := mem_singleton.mp (hTH_eq ▸ mem_sdiff.mpr ⟨htT, htH⟩)
    exact this ▸ hbt
  -- t₀ = {a, b, w*} for a unique w* ∈ W!
  have ht₀_sub : t₀ ⊆ V11 := fun x hx => mem_erase.mpr ⟨fun h => hv₀ t₀ ht₀T (h ▸ hx), mem_univ _⟩
  have hrest_card : (t₀ \ {a, b}).card = 1 := by
    have hsub : ({a, b} : Block) ⊆ t₀ := by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    rw [card_sdiff_of_subset hsub, h3T t₀ ht₀T, card_pair hab]
  obtain ⟨wstar, hwstar_eq⟩ := card_eq_one.mp hrest_card
  have hwstar_t₀ : wstar ∈ t₀ := (mem_sdiff.mp (hwstar_eq ▸ mem_singleton_self wstar)).1
  have hwstar_ne : wstar ≠ a ∧ wstar ≠ b := by
    have hnot := (mem_sdiff.mp (hwstar_eq ▸ mem_singleton_self wstar)).2
    simp only [mem_insert, mem_singleton, not_or] at hnot; exact hnot
  have hwstarW : wstar ∈ W := by
    by_contra hnot
    have hm : wstar ∈ V11 \ W := mem_sdiff.mpr ⟨ht₀_sub hwstar_t₀, hnot⟩
    rw [hU_eq] at hm; simp only [mem_insert, mem_singleton] at hm
    exact hm.elim hwstar_ne.1 hwstar_ne.2
  have ht₀_eq : t₀ = {a, b, wstar} := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      by_cases h1 : x = a
      · simp [h1]
      · by_cases h2 : x = b
        · simp [h2]
        · have hm : x ∈ t₀ \ {a, b} := mem_sdiff.mpr ⟨hx, by simp [h1, h2]⟩
          rw [hwstar_eq, mem_singleton] at hm; simp [hm]
    · rw [h3T t₀ ht₀T, card_insert_of_notMem (by simp [hab, hwstar_ne.1.symm]),
        card_insert_of_notMem (by simp [hwstar_ne.2.symm]), card_singleton]
  -- Every w ∈ W \ {wstar} has {a, w}, {b, w} ∈ PSet L!
  have hv₀_deg0 : deg (TSet L) v₀ = 0 := by
    rw [deg, card_eq_zero, eq_empty_iff_forall_notMem]
    intro t ht; exact hv₀ t (mem_filter.mp ht).1 (mem_filter.mp ht).2
  have hpair_a : ∀ w ∈ W, w ≠ wstar → ({a, w} : Block) ∈ PSet L := fun w hw hne => by
    apply pair_mem_of_not_in_triple hsize hlin hcov (u := a) (v := w) (fun h => haW (h ▸ hw))
    intro t ht hsub
    have hat : a ∈ t := hsub (by simp)
    have hwt : w ∈ t := hsub (by simp)
    by_cases htH : t ∈ H
    · exact haW (mem_biUnion.mpr ⟨t, htH, hat⟩)
    · have : t = t₀ := mem_singleton.mp (hTH_eq ▸ mem_sdiff.mpr ⟨ht, htH⟩)
      rw [this, ht₀_eq] at hwt; simp only [mem_insert, mem_singleton] at hwt
      rcases hwt with rfl | rfl | rfl
      · exact haW hw
      · exact hbW hw
      · exact hne rfl
  have hpair_b : ∀ w ∈ W, w ≠ wstar → ({b, w} : Block) ∈ PSet L := fun w hw hne => by
    apply pair_mem_of_not_in_triple hsize hlin hcov (u := b) (v := w) (fun h => hbW (h ▸ hw))
    intro t ht hsub
    have hbt : b ∈ t := hsub (by simp)
    have hwt : w ∈ t := hsub (by simp)
    by_cases htH : t ∈ H
    · exact hbW (mem_biUnion.mpr ⟨t, htH, hbt⟩)
    · have : t = t₀ := mem_singleton.mp (hTH_eq ▸ mem_sdiff.mpr ⟨ht, htH⟩)
      rw [this, ht₀_eq] at hwt; simp only [mem_insert, mem_singleton] at hwt
      rcases hwt with rfl | rfl | rfl
      · exact haW hw
      · exact hbW hw
      · exact hne rfl
  -- Pick L₁ ∈ P 2 avoiding wstar, and M₁ ∈ P 3 avoiding wstar
  have hex_avoid (i : Fin 4) : ∃ B ∈ P i, wstar ∉ B := by
    by_contra! hall
    obtain ⟨B₁, hB₁⟩ := card_pos.mp (by rw [hP3 i]; decide : 0 < (P i).card)
    obtain ⟨B₂, hB₂⟩ := card_pos.mp (by rw [card_erase_of_mem hB₁, hP3 i]; decide : 0 < ((P i).erase B₁).card)
    obtain ⟨hne, hB₂P⟩ := mem_erase.mp hB₂
    exact disjoint_left.mp (hPdisj i B₁ hB₁ B₂ hB₂P hne.symm) (hall B₁ hB₁) (hall B₂ hB₂P)
  obtain ⟨L1, hL1P, hwL1⟩ := hex_avoid 2
  obtain ⟨M1, hM1P, hwM1⟩ := hex_avoid 3
  have hL1_card : L1.card = 3 := h3H L1 (hPH 2 hL1P)
  have hM1_card : M1.card = 3 := h3H M1 (hPH 3 hM1P)
  have hL1W : L1 ⊆ W := fun x hx => mem_biUnion.mpr ⟨L1, hPH 2 hL1P, hx⟩
  have hM1W : M1 ⊆ W := fun x hx => mem_biUnion.mpr ⟨M1, hPH 3 hM1P, hx⟩
  have hL1M1_ne : L1 ≠ M1 := fun h => disjoint_left.mp (hPsep 2 3 (by decide)) hL1P (h ▸ hM1P)
  -- Pick p1, p2, p3 ∈ L1 distinct
  obtain ⟨p1, p2, p3, hp12, hp13, hp23, hL1_eq⟩ := card_eq_three.mp hL1_card
  have hp1W : p1 ∈ W := hL1W (hL1_eq ▸ by simp)
  have hp2W : p2 ∈ W := hL1W (hL1_eq ▸ by simp)
  have hp3W : p3 ∈ W := hL1W (hL1_eq ▸ by simp)
  have hp1w : p1 ≠ wstar := fun h => hwL1 (hL1_eq ▸ h ▸ by simp)
  have hp2w : p2 ≠ wstar := fun h => hwL1 (hL1_eq ▸ h ▸ by simp)
  have hp3w : p3 ≠ wstar := fun h => hwL1 (hL1_eq ▸ h ▸ by simp)
  -- Pick q1, q2, q3 ∈ M1 distinct with q1 ≠ p1, q2 ≠ p2, q3 ≠ p3 (since |L1 ∩ M1| ≤ 1!)
  have hL1M1_le1 : (L1 ∩ M1).card ≤ 1 := hlinH L1 (hPH 2 hL1P) M1 (hPH 3 hM1P) hL1M1_ne
  obtain ⟨q1, q2, q3, hq1M, hq2M, hq3M, hq12, hq13, hq23, hqp1, hqp2, hqp3⟩ :=
    pick_three_from_three hM1_card hp12 hp13 hp23 (fun hp1M => by
      constructor
      · intro hp2M
        have hsub : ({p1, p2} : Block) ⊆ L1 ∩ M1 := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_inter.mpr ⟨hL1_eq ▸ by simp, hp1M⟩
          · exact mem_inter.mpr ⟨hL1_eq ▸ by simp, hp2M⟩
        have := (card_pair hp12).symm.le.trans (card_le_card hsub); omega
      · intro hp3M
        have hsub : ({p1, p3} : Block) ⊆ L1 ∩ M1 := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_inter.mpr ⟨hL1_eq ▸ by simp, hp1M⟩
          · exact mem_inter.mpr ⟨hL1_eq ▸ by simp, hp3M⟩
        have := (card_pair hp13).symm.le.trans (card_le_card hsub); omega)
  have hq1W : q1 ∈ W := hM1W hq1M
  have hq2W : q2 ∈ W := hM1W hq2M
  have hq3W : q3 ∈ W := hM1W hq3M
  have hq1w : q1 ≠ wstar := fun h => hwM1 (h ▸ hq1M)
  have hq2w : q2 ≠ wstar := fun h => hwM1 (h ▸ hq2M)
  have hq3w : q3 ≠ wstar := fun h => hwM1 (h ▸ hq3M)
  -- Pick r1, r2, r3 ∈ W \ L1 (size 6; W \ (L1 ∪ {wstar}) has size 5!)
  have hWL1_card : (W \ L1).card = 6 := by rw [card_sdiff_of_subset hL1W, hW_eq9, hL1_card]
  have hWL1w_card : ((W \ L1).erase wstar).card = 5 := by
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hwstarW, hwL1⟩), hWL1_card]
  obtain ⟨r1, hr1, hr1_av⟩ := exists_distinct_avoid (s := (W \ L1).erase wstar) (forb := {p1, q1})
    (by rw [hWL1w_card]; exact (card_insert_le _ _).trans_lt (by simp))
  obtain ⟨r2, hr2, hr2_av⟩ := exists_distinct_avoid (s := (W \ L1).erase wstar) (forb := {p2, q2, r1})
    (by rw [hWL1w_card]; exact (card_insert_le _ _).trans_lt (by have := card_insert_le q2 ({r1} : Block); simp at this ⊢; omega))
  obtain ⟨r3, hr3, hr3_av⟩ := exists_distinct_avoid (s := W \ L1) (forb := {p3, q3, r1, r2})
    (by rw [hWL1_card]; have h1 := card_insert_le p3 ({q3, r1, r2} : Block); have h2 := card_insert_le q3 ({r1, r2} : Block); have h3 := card_insert_le r1 ({r2} : Block); simp at h1 h2 h3 ⊢; omega)
  have hr1w : r1 ≠ wstar := (mem_erase.mp hr1).1
  have hr1W : r1 ∈ W := (mem_sdiff.mp (mem_erase.mp hr1).2).1
  have hr1L1 : r1 ∉ L1 := (mem_sdiff.mp (mem_erase.mp hr1).2).2
  have hr2w : r2 ≠ wstar := (mem_erase.mp hr2).1
  have hr2W : r2 ∈ W := (mem_sdiff.mp (mem_erase.mp hr2).2).1
  have hr2L1 : r2 ∉ L1 := (mem_sdiff.mp (mem_erase.mp hr2).2).2
  have hr3W : r3 ∈ W := (mem_sdiff.mp hr3).1
  have hr3L1 : r3 ∉ L1 := (mem_sdiff.mp hr3).2
  simp only [mem_insert, mem_singleton, not_or] at hr1_av hr2_av hr3_av
  -- Pick s1, s2, s3 ∈ W \ M1 (size 6; (W \ M1).erase wstar has size 5!)
  have hWM1_card : (W \ M1).card = 6 := by rw [card_sdiff_of_subset hM1W, hW_eq9, hM1_card]
  have hWM1w_card : ((W \ M1).erase wstar).card = 5 := by
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hwstarW, hwM1⟩), hWM1_card]
  obtain ⟨s1, hs1, hs1_av⟩ := exists_distinct_avoid (s := (W \ M1).erase wstar) (forb := {p1, q1, r1})
    (by rw [hWM1w_card]; have h1 := card_insert_le p1 ({q1, r1} : Block); have h2 := card_insert_le q1 ({r1} : Block); simp at h1 h2 ⊢; omega)
  obtain ⟨s2, hs2, hs2_av⟩ := exists_distinct_avoid (s := (W \ M1).erase wstar) (forb := {p2, q2, r2, s1})
    (by rw [hWM1w_card]; have h1 := card_insert_le p2 ({q2, r2, s1} : Block); have h2 := card_insert_le q2 ({r2, s1} : Block); have h3 := card_insert_le r2 ({s1} : Block); simp at h1 h2 h3 ⊢; omega)
  obtain ⟨s3, hs3, hs3_av⟩ := exists_distinct_avoid (s := W \ M1) (forb := {p3, q3, r3, s1, s2})
    (by rw [hWM1_card]; have h1 := card_insert_le p3 ({q3, r3, s1, s2} : Block); have h2 := card_insert_le q3 ({r3, s1, s2} : Block); have h3 := card_insert_le r3 ({s1, s2} : Block); have h4 := card_insert_le s1 ({s2} : Block); simp at h1 h2 h3 h4 ⊢; omega)
  have hs1w : s1 ≠ wstar := (mem_erase.mp hs1).1
  have hs1W : s1 ∈ W := (mem_sdiff.mp (mem_erase.mp hs1).2).1
  have hs1M1 : s1 ∉ M1 := (mem_sdiff.mp (mem_erase.mp hs1).2).2
  have hs2w : s2 ≠ wstar := (mem_erase.mp hs2).1
  have hs2W : s2 ∈ W := (mem_sdiff.mp (mem_erase.mp hs2).2).1
  have hs2M1 : s2 ∉ M1 := (mem_sdiff.mp (mem_erase.mp hs2).2).2
  have hs3W : s3 ∈ W := (mem_sdiff.mp hs3).1
  have hs3M1 : s3 ∉ M1 := (mem_sdiff.mp hs3).2
  simp only [mem_insert, mem_singleton, not_or] at hs1_av hs2_av hs3_av
  -- Pick t3 ∈ W.erase wstar avoiding {p3, q3, r3, s3} (size 8 > 4!)
  obtain ⟨t3, ht3, ht3_av⟩ := exists_distinct_avoid (s := W.erase wstar) (forb := {p3, q3, r3, s3})
    (by rw [card_erase_of_mem hwstarW, hW_eq9]; have h1 := card_insert_le p3 ({q3, r3, s3} : Block); have h2 := card_insert_le q3 ({r3, s3} : Block); have h3 := card_insert_le r3 ({s3} : Block); simp at h1 h2 h3 ⊢; omega)
  have ht3w : t3 ≠ wstar := (mem_erase.mp ht3).1
  have ht3W : t3 ∈ W := (mem_erase.mp ht3).2
  simp only [mem_insert, mem_singleton, not_or] at ht3_av
  -- Define proper 7-coloring c : ↑(TSet L) → Fin 7:
  --   0: P 0, 1: P 1, 2: (P 2).erase L1, 3: {L1}, 4: (P 3).erase M1, 5: {M1}, 6: {t₀}
  let c : ↑(TSet L) → Fin 7 := fun A =>
    if A.1 ∈ P 0 then 0
    else if A.1 ∈ P 1 then 1
    else if A.1 ∈ (P 2).erase L1 then 2
    else if A.1 = L1 then 3
    else if A.1 ∈ (P 3).erase M1 then 4
    else if A.1 = M1 then 5
    else 6
  have hmem_c : ∀ A : ↑(TSet L),
      (c A = 0 → A.1 ∈ P 0) ∧
      (c A = 1 → A.1 ∈ P 1) ∧
      (c A = 2 → A.1 ∈ (P 2).erase L1) ∧
      (c A = 3 → A.1 = L1) ∧
      (c A = 4 → A.1 ∈ (P 3).erase M1) ∧
      (c A = 5 → A.1 = M1) ∧
      (c A = 6 → A.1 = t₀) := by
    intro A
    dsimp only [c]
    split_ifs with h0 h1 h2 h3' h4 h5
    · refine ⟨fun _ => h0, fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩
    · refine ⟨fun h => absurd h (by decide), fun _ => h1, fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩
    · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h2,
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩
    · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ => h3', fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩
    · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun _ => h4, fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩
    · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h5,
        fun h => absurd h (by decide)⟩
    · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ => ?_⟩
      by_cases hAH : A.1 ∈ H
      · rw [← hPbi] at hAH
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hAH
        fin_cases i
        · exact (h0 hi).elim
        · exact (h1 hi).elim
        · exact (h2 (mem_erase.mpr ⟨h3', hi⟩)).elim
        · exact (h4 (mem_erase.mpr ⟨h5, hi⟩)).elim
      · exact mem_singleton.mp (hTH_eq ▸ mem_sdiff.mpr ⟨A.2, hAH⟩)
  have hc_prop : ∀ A B : ↑(TSet L), A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
    intro A B hne hmeet heq
    have hAB : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
    have hmA := hmem_c A; have hmB := hmem_c B
    generalize hγ : c A = γ
    rw [hγ] at heq
    fin_cases γ
    · exact disjoint_left.mp (hPdisj 0 A.1 (hmA.1 hγ) B.1 (hmB.1 heq.symm) hAB) (mem_inter.mp hmeet.choose_spec).1 (mem_inter.mp hmeet.choose_spec).2
    · exact disjoint_left.mp (hPdisj 1 A.1 (hmA.2.1 hγ) B.1 (hmB.2.1 heq.symm) hAB) (mem_inter.mp hmeet.choose_spec).1 (mem_inter.mp hmeet.choose_spec).2
    · exact disjoint_left.mp (hPdisj 2 A.1 (mem_of_mem_erase (hmA.2.2.1 hγ)) B.1 (mem_of_mem_erase (hmB.2.2.1 heq.symm)) hAB) (mem_inter.mp hmeet.choose_spec).1 (mem_inter.mp hmeet.choose_spec).2
    · exact hAB ((hmA.2.2.2.1 hγ).trans (hmB.2.2.2.1 heq.symm).symm)
    · exact disjoint_left.mp (hPdisj 3 A.1 (mem_of_mem_erase (hmA.2.2.2.2.1 hγ)) B.1 (mem_of_mem_erase (hmB.2.2.2.2.1 heq.symm)) hAB) (mem_inter.mp hmeet.choose_spec).1 (mem_inter.mp hmeet.choose_spec).2
    · exact hAB ((hmA.2.2.2.2.2.1 hγ).trans (hmB.2.2.2.2.2.1 heq.symm).symm)
    · exact hAB ((hmA.2.2.2.2.2.2 hγ).trans (hmB.2.2.2.2.2.2 heq.symm).symm)
  -- Define N : Fin 7 → Space explicitly!
  let N : Fin 7 → Space := fun i =>
    match i with
    | ⟨0, _⟩ => {{v₀, a}}
    | ⟨1, _⟩ => {{v₀, b}}
    | ⟨2, _⟩ => {{a, p1}, {b, p2}, {v₀, p3}}
    | ⟨3, _⟩ => {{a, r1}, {b, r2}, {v₀, r3}}
    | ⟨4, _⟩ => {{a, q1}, {b, q2}, {v₀, q3}}
    | ⟨5, _⟩ => {{a, s1}, {b, s2}, {v₀, s3}}
    | ⟨6, _⟩ => {{v₀, t3}}
  have hnot_v0 : ∀ w ∈ W, w ≠ v₀ := fun w hw h => hv₀W (h ▸ hw)
  have hnot_a : ∀ w ∈ W, w ≠ a := fun w hw h => haW (h ▸ hw)
  have hnot_b : ∀ w ∈ W, w ≠ b := fun w hw h => hbW (h ▸ hw)
  have hN_sub : ∀ i, N i ⊆ PSet L := by
    intro i e he
    fin_cases i <;> simp only [N, mem_insert, mem_singleton] at he
    · rw [he]; exact cone_pair_mem hsize hlin hcov hv₀_deg0 hav₀
    · rw [he]; exact cone_pair_mem hsize hlin hcov hv₀_deg0 hbv₀
    · rcases he with rfl | rfl | rfl
      · exact hpair_a p1 hp1W hp1w
      · exact hpair_b p2 hp2W hp2w
      · exact cone_pair_mem hsize hlin hcov hv₀_deg0 (hnot_v0 p3 hp3W)
    · rcases he with rfl | rfl | rfl
      · exact hpair_a r1 hr1W hr1w
      · exact hpair_b r2 hr2W hr2w
      · exact cone_pair_mem hsize hlin hcov hv₀_deg0 (hnot_v0 r3 hr3W)
    · rcases he with rfl | rfl | rfl
      · exact hpair_a q1 hq1W hq1w
      · exact hpair_b q2 hq2W hq2w
      · exact cone_pair_mem hsize hlin hcov hv₀_deg0 (hnot_v0 q3 hq3W)
    · rcases he with rfl | rfl | rfl
      · exact hpair_a s1 hs1W hs1w
      · exact hpair_b s2 hs2W hs2w
      · exact cone_pair_mem hsize hlin hcov hv₀_deg0 (hnot_v0 s3 hs3W)
    · rw [he]; exact cone_pair_mem hsize hlin hcov hv₀_deg0 (hnot_v0 t3 ht3W)
  have hN_match : ∀ i, ∀ e1 ∈ N i, ∀ e2 ∈ N i, e1 ≠ e2 → Disjoint e1 e2 := by
    intro i e1 he1 e2 he2 hne
    fin_cases i <;> simp only [N, mem_insert, mem_singleton] at he1 he2
    · exact (hne (he1.trans he2.symm)).elim
    · exact (hne (he1.trans he2.symm)).elim
    · rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact disjoint_pair_of_ne hab (hnot_a p2 hp2W).symm (hnot_b p1 hp1W) hp12
      · exact disjoint_pair_of_ne hav₀ (hnot_a p3 hp3W).symm (hnot_v0 p1 hp1W) hp13
      · exact (disjoint_pair_of_ne hab (hnot_a p2 hp2W).symm (hnot_b p1 hp1W) hp12).symm
      · exact (hne rfl).elim
      · exact disjoint_pair_of_ne hbv₀ (hnot_b p3 hp3W).symm (hnot_v0 p2 hp2W) hp23
      · exact (disjoint_pair_of_ne hav₀ (hnot_a p3 hp3W).symm (hnot_v0 p1 hp1W) hp13).symm
      · exact (disjoint_pair_of_ne hbv₀ (hnot_b p3 hp3W).symm (hnot_v0 p2 hp2W) hp23).symm
      · exact (hne rfl).elim
    · rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact disjoint_pair_of_ne hab (hnot_a r2 hr2W).symm (hnot_b r1 hr1W) (Ne.symm hr2_av.2.2)
      · exact disjoint_pair_of_ne hav₀ (hnot_a r3 hr3W).symm (hnot_v0 r1 hr1W) (Ne.symm hr3_av.2.2.1)
      · exact (disjoint_pair_of_ne hab (hnot_a r2 hr2W).symm (hnot_b r1 hr1W) (Ne.symm hr2_av.2.2)).symm
      · exact (hne rfl).elim
      · exact disjoint_pair_of_ne hbv₀ (hnot_b r3 hr3W).symm (hnot_v0 r2 hr2W) (Ne.symm hr3_av.2.2.2)
      · exact (disjoint_pair_of_ne hav₀ (hnot_a r3 hr3W).symm (hnot_v0 r1 hr1W) (Ne.symm hr3_av.2.2.1)).symm
      · exact (disjoint_pair_of_ne hbv₀ (hnot_b r3 hr3W).symm (hnot_v0 r2 hr2W) (Ne.symm hr3_av.2.2.2)).symm
      · exact (hne rfl).elim
    · rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact disjoint_pair_of_ne hab (hnot_a q2 hq2W).symm (hnot_b q1 hq1W) hq12
      · exact disjoint_pair_of_ne hav₀ (hnot_a q3 hq3W).symm (hnot_v0 q1 hq1W) hq13
      · exact (disjoint_pair_of_ne hab (hnot_a q2 hq2W).symm (hnot_b q1 hq1W) hq12).symm
      · exact (hne rfl).elim
      · exact disjoint_pair_of_ne hbv₀ (hnot_b q3 hq3W).symm (hnot_v0 q2 hq2W) hq23
      · exact (disjoint_pair_of_ne hav₀ (hnot_a q3 hq3W).symm (hnot_v0 q1 hq1W) hq13).symm
      · exact (disjoint_pair_of_ne hbv₀ (hnot_b q3 hq3W).symm (hnot_v0 q2 hq2W) hq23).symm
      · exact (hne rfl).elim
    · rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact disjoint_pair_of_ne hab (hnot_a s2 hs2W).symm (hnot_b s1 hs1W) (Ne.symm hs2_av.2.2.2)
      · exact disjoint_pair_of_ne hav₀ (hnot_a s3 hs3W).symm (hnot_v0 s1 hs1W) (Ne.symm hs3_av.2.2.2.1)
      · exact (disjoint_pair_of_ne hab (hnot_a s2 hs2W).symm (hnot_b s1 hs1W) (Ne.symm hs2_av.2.2.2)).symm
      · exact (hne rfl).elim
      · exact disjoint_pair_of_ne hbv₀ (hnot_b s3 hs3W).symm (hnot_v0 s2 hs2W) (Ne.symm hs3_av.2.2.2.2)
      · exact (disjoint_pair_of_ne hav₀ (hnot_a s3 hs3W).symm (hnot_v0 s1 hs1W) (Ne.symm hs3_av.2.2.2.1)).symm
      · exact (disjoint_pair_of_ne hbv₀ (hnot_b s3 hs3W).symm (hnot_v0 s2 hs2W) (Ne.symm hs3_av.2.2.2.2)).symm
      · exact (hne rfl).elim
    · exact (hne (he1.trans he2.symm)).elim
  have hN_avoid : ∀ A : ↑(TSet L), ∀ e ∈ N (c A), Disjoint A.1 e := by
    intro A e he
    have hmA := hmem_c A
    generalize hγ : c A = γ
    rw [hγ] at he
    fin_cases γ <;> simp only [N, mem_insert, mem_singleton] at he
    · have hAW : A.1 ⊆ W := fun x hx => mem_biUnion.mpr ⟨A.1, hPH 0 (hmA.1 hγ), hx⟩
      rw [he, disjoint_left]; intro x hxA hxe
      simp only [mem_insert, mem_singleton] at hxe
      rcases hxe with rfl | rfl
      · exact hv₀W (hAW hxA)
      · exact haW (hAW hxA)
    · have hAW : A.1 ⊆ W := fun x hx => mem_biUnion.mpr ⟨A.1, hPH 1 (hmA.2.1 hγ), hx⟩
      rw [he, disjoint_left]; intro x hxA hxe
      simp only [mem_insert, mem_singleton] at hxe
      rcases hxe with rfl | rfl
      · exact hv₀W (hAW hxA)
      · exact hbW (hAW hxA)
    · have hA2 := hmA.2.2.1 hγ
      have hAW : A.1 ⊆ W := fun x hx => mem_biUnion.mpr ⟨A.1, hPH 2 (mem_of_mem_erase hA2), hx⟩
      have hAL1 : Disjoint A.1 L1 := hPdisj 2 A.1 (mem_of_mem_erase hA2) L1 hL1P (mem_erase.mp hA2).1
      rcases he with rfl | rfl | rfl <;> rw [disjoint_left] <;> intro x hxA hxe <;>
        simp only [mem_insert, mem_singleton] at hxe <;> rcases hxe with rfl | rfl
      · exact haW (hAW hxA)
      · exact disjoint_left.mp hAL1 hxA (hL1_eq ▸ by simp)
      · exact hbW (hAW hxA)
      · exact disjoint_left.mp hAL1 hxA (hL1_eq ▸ by simp)
      · exact hv₀W (hAW hxA)
      · exact disjoint_left.mp hAL1 hxA (hL1_eq ▸ by simp)
    · have hAL1 : A.1 = L1 := hmA.2.2.2.1 hγ
      rw [hAL1]
      rcases he with rfl | rfl | rfl <;> rw [disjoint_left] <;> intro x hxA hxe <;>
        simp only [mem_insert, mem_singleton] at hxe <;> rcases hxe with rfl | rfl
      · exact haW (hL1W hxA)
      · exact hr1L1 hxA
      · exact hbW (hL1W hxA)
      · exact hr2L1 hxA
      · exact hv₀W (hL1W hxA)
      · exact hr3L1 hxA
    · have hA3 := hmA.2.2.2.2.1 hγ
      have hAW : A.1 ⊆ W := fun x hx => mem_biUnion.mpr ⟨A.1, hPH 3 (mem_of_mem_erase hA3), hx⟩
      have hAM1 : Disjoint A.1 M1 := hPdisj 3 A.1 (mem_of_mem_erase hA3) M1 hM1P (mem_erase.mp hA3).1
      rcases he with rfl | rfl | rfl <;> rw [disjoint_left] <;> intro x hxA hxe <;>
        simp only [mem_insert, mem_singleton] at hxe <;> rcases hxe with rfl | rfl
      · exact haW (hAW hxA)
      · exact disjoint_left.mp hAM1 hxA hq1M
      · exact hbW (hAW hxA)
      · exact disjoint_left.mp hAM1 hxA hq2M
      · exact hv₀W (hAW hxA)
      · exact disjoint_left.mp hAM1 hxA hq3M
    · have hAM1 : A.1 = M1 := hmA.2.2.2.2.2.1 hγ
      rw [hAM1]
      rcases he with rfl | rfl | rfl <;> rw [disjoint_left] <;> intro x hxA hxe <;>
        simp only [mem_insert, mem_singleton] at hxe <;> rcases hxe with rfl | rfl
      · exact haW (hM1W hxA)
      · exact hs1M1 hxA
      · exact hbW (hM1W hxA)
      · exact hs2M1 hxA
      · exact hv₀W (hM1W hxA)
      · exact hs3M1 hxA
    · have hAt : A.1 = t₀ := hmA.2.2.2.2.2.2 hγ
      rw [hAt, ht₀_eq, he, disjoint_left]; intro x hxA hxe
      simp only [mem_insert, mem_singleton] at hxA hxe
      rcases hxA with rfl | rfl | rfl <;> rcases hxe with h1 | h2
      · exact hav₀ h1
      · exact hnot_a t3 ht3W h2.symm
      · exact hbv₀ h1
      · exact hnot_b t3 ht3W h2.symm
      · exact hv₀W (h1 ▸ hwstarW)
      · exact ht3w h2.symm
  -- All 7 v₀-edges, 5 a-edges, 5 b-edges are distinct -> every vertex has deg_E ≤ 4 < 5!
  have hdeg_le4 : ∀ v : Point, deg (PSet L \ Absorbed N) v ≤ 4 := by
    intro v
    have hdp := deg_pair_add_two_triple hsize hlin hcov hmax v
    by_cases hv0 : v = v₀
    · subst v
      have h7 : ({({v₀, a} : Block), {v₀, b}, {v₀, p3}, {v₀, q3}, {v₀, r3}, {v₀, s3}, {v₀, t3}} : Space).card = 7 := by
        have hne_list : ∀ x y : Point, x ≠ v₀ → y ≠ v₀ → x ≠ y → ({v₀, x} : Block) ≠ {v₀, y} :=
          fun x y hx hy hxy => pair_ne_of_left_eq hx hy hxy
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
          card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [hne_list s3 t3 (hnot_v0 s3 hs3W) (hnot_v0 t3 ht3W) (Ne.symm ht3_av.2.2.2)]
        · simp [hne_list r3 s3 (hnot_v0 r3 hr3W) (hnot_v0 s3 hs3W) (Ne.symm hs3_av.2.2.1),
            hne_list r3 t3 (hnot_v0 r3 hr3W) (hnot_v0 t3 ht3W) (Ne.symm ht3_av.2.2.1)]
        · simp [hne_list q3 r3 (hnot_v0 q3 hq3W) (hnot_v0 r3 hr3W) (Ne.symm hr3_av.2.1),
            hne_list q3 s3 (hnot_v0 q3 hq3W) (hnot_v0 s3 hs3W) (Ne.symm hs3_av.2.1),
            hne_list q3 t3 (hnot_v0 q3 hq3W) (hnot_v0 t3 ht3W) (Ne.symm ht3_av.2.1)]
        · simp [hne_list p3 q3 (hnot_v0 p3 hp3W) (hnot_v0 q3 hq3W) hqp3.symm,
            hne_list p3 r3 (hnot_v0 p3 hp3W) (hnot_v0 r3 hr3W) (Ne.symm hr3_av.1),
            hne_list p3 s3 (hnot_v0 p3 hp3W) (hnot_v0 s3 hs3W) (Ne.symm hs3_av.1),
            hne_list p3 t3 (hnot_v0 p3 hp3W) (hnot_v0 t3 ht3W) (Ne.symm ht3_av.1)]
        · simp [hne_list b p3 hbv₀ (hnot_v0 p3 hp3W) (hnot_b p3 hp3W).symm,
            hne_list b q3 hbv₀ (hnot_v0 q3 hq3W) (hnot_b q3 hq3W).symm,
            hne_list b r3 hbv₀ (hnot_v0 r3 hr3W) (hnot_b r3 hr3W).symm,
            hne_list b s3 hbv₀ (hnot_v0 s3 hs3W) (hnot_b s3 hs3W).symm,
            hne_list b t3 hbv₀ (hnot_v0 t3 ht3W) (hnot_b t3 ht3W).symm]
        · simp [hne_list a b hav₀ hbv₀ hab,
            hne_list a p3 hav₀ (hnot_v0 p3 hp3W) (hnot_a p3 hp3W).symm,
            hne_list a q3 hav₀ (hnot_v0 q3 hq3W) (hnot_a q3 hq3W).symm,
            hne_list a r3 hav₀ (hnot_v0 r3 hr3W) (hnot_a r3 hr3W).symm,
            hne_list a s3 hav₀ (hnot_v0 s3 hs3W) (hnot_a s3 hs3W).symm,
            hne_list a t3 hav₀ (hnot_v0 t3 ht3W) (hnot_a t3 ht3W).symm]
      have hle := deg_sdiff_ge_of_edges hN_sub v₀
        (E' := {{v₀, a}, {v₀, b}, {v₀, p3}, {v₀, q3}, {v₀, r3}, {v₀, s3}, {v₀, t3}}) (by
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [N]⟩
          · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp [N]⟩
          · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [N]⟩
          · exact mem_biUnion.mpr ⟨4, mem_univ _, by simp [N]⟩
          · exact mem_biUnion.mpr ⟨3, mem_univ _, by simp [N]⟩
          · exact mem_biUnion.mpr ⟨5, mem_univ _, by simp [N]⟩
          · exact mem_biUnion.mpr ⟨6, mem_univ _, by simp [N]⟩) (by
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      rw [h7] at hle; omega
    · by_cases hva : v = a
      · subst v
        have hda : 1 ≤ deg (TSet L) a := card_pos.mpr ⟨t₀, mem_filter.mpr ⟨ht₀T, hat₀⟩⟩
        have h5 : ({({v₀, a} : Block), {a, p1}, {a, q1}, {a, r1}, {a, s1}} : Space).card = 5 := by
          have hne_a : ∀ x y : Point, x ≠ a → y ≠ a → x ≠ y → ({a, x} : Block) ≠ {a, y} :=
            fun x y hx hy hxy => pair_ne_of_left_eq hx hy hxy
          rw [pair_comm' v₀ a, card_insert_of_notMem, card_insert_of_notMem,
            card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [hne_a r1 s1 (hnot_a r1 hr1W) (hnot_a s1 hs1W) (Ne.symm hs1_av.2.2)]
          · simp [hne_a q1 r1 (hnot_a q1 hq1W) (hnot_a r1 hr1W) (Ne.symm hr1_av.2),
              hne_a q1 s1 (hnot_a q1 hq1W) (hnot_a s1 hs1W) (Ne.symm hs1_av.2.1)]
          · simp [hne_a p1 q1 (hnot_a p1 hp1W) (hnot_a q1 hq1W) hqp1.symm,
              hne_a p1 r1 (hnot_a p1 hp1W) (hnot_a r1 hr1W) (Ne.symm hr1_av.1),
              hne_a p1 s1 (hnot_a p1 hp1W) (hnot_a s1 hs1W) (Ne.symm hs1_av.1)]
          · simp [hne_a v₀ p1 hav₀.symm (hnot_a p1 hp1W) (hnot_v0 p1 hp1W).symm,
              hne_a v₀ q1 hav₀.symm (hnot_a q1 hq1W) (hnot_v0 q1 hq1W).symm,
              hne_a v₀ r1 hav₀.symm (hnot_a r1 hr1W) (hnot_v0 r1 hr1W).symm,
              hne_a v₀ s1 hav₀.symm (hnot_a s1 hs1W) (hnot_v0 s1 hs1W).symm]
        have hle := deg_sdiff_ge_of_edges hN_sub a
          (E' := {{v₀, a}, {a, p1}, {a, q1}, {a, r1}, {a, s1}}) (by
            intro e he; simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl | rfl
            · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [N]⟩
            · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [N]⟩
            · exact mem_biUnion.mpr ⟨4, mem_univ _, by simp [N]⟩
            · exact mem_biUnion.mpr ⟨3, mem_univ _, by simp [N]⟩
            · exact mem_biUnion.mpr ⟨5, mem_univ _, by simp [N]⟩) (by
            intro e he; simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl | rfl <;> simp)
        rw [h5] at hle; omega
      · by_cases hvb : v = b
        · subst v
          have hdb : 1 ≤ deg (TSet L) b := card_pos.mpr ⟨t₀, mem_filter.mpr ⟨ht₀T, hbt₀⟩⟩
          have h5 : ({({v₀, b} : Block), {b, p2}, {b, q2}, {b, r2}, {b, s2}} : Space).card = 5 := by
            have hne_b : ∀ x y : Point, x ≠ b → y ≠ b → x ≠ y → ({b, x} : Block) ≠ {b, y} :=
              fun x y hx hy hxy => pair_ne_of_left_eq hx hy hxy
            rw [pair_comm' v₀ b, card_insert_of_notMem, card_insert_of_notMem,
              card_insert_of_notMem, card_insert_of_notMem, card_singleton]
            · simp [hne_b r2 s2 (hnot_b r2 hr2W) (hnot_b s2 hs2W) (Ne.symm hs2_av.2.2.1)]
            · simp [hne_b q2 r2 (hnot_b q2 hq2W) (hnot_b r2 hr2W) (Ne.symm hr2_av.2.1),
                hne_b q2 s2 (hnot_b q2 hq2W) (hnot_b s2 hs2W) (Ne.symm hs2_av.2.1)]
            · simp [hne_b p2 q2 (hnot_b p2 hp2W) (hnot_b q2 hq2W) hqp2.symm,
                hne_b p2 r2 (hnot_b p2 hp2W) (hnot_b r2 hr2W) (Ne.symm hr2_av.1),
                hne_b p2 s2 (hnot_b p2 hp2W) (hnot_b s2 hs2W) (Ne.symm hs2_av.1)]
            · simp [hne_b v₀ p2 hbv₀.symm (hnot_b p2 hp2W) (hnot_v0 p2 hp2W).symm,
                hne_b v₀ q2 hbv₀.symm (hnot_b q2 hq2W) (hnot_v0 q2 hq2W).symm,
                hne_b v₀ r2 hbv₀.symm (hnot_b r2 hr2W) (hnot_v0 r2 hr2W).symm,
                hne_b v₀ s2 hbv₀.symm (hnot_b s2 hs2W) (hnot_v0 s2 hs2W).symm]
          have hle := deg_sdiff_ge_of_edges hN_sub b
            (E' := {{v₀, b}, {b, p2}, {b, q2}, {b, r2}, {b, s2}}) (by
              intro e he; simp only [mem_insert, mem_singleton] at he
              rcases he with rfl | rfl | rfl | rfl | rfl
              · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨4, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨3, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨5, mem_univ _, by simp [N]⟩) (by
              intro e he; simp only [mem_insert, mem_singleton] at he
              rcases he with rfl | rfl | rfl | rfl | rfl <;> simp)
          rw [h5] at hle; omega
        · have hvW : v ∈ W := by
            by_contra hnot
            have hm : v ∈ V11 \ W := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hnot⟩
            rw [hU_eq] at hm; simp only [mem_insert, mem_singleton] at hm
            exact hm.elim hva hvb
          have h4 : 4 ≤ deg (TSet L) v := (hdegH v hvW).symm.le.trans
            (card_le_card (filter_subset_filter _ hHT))
          have hle : deg (PSet L \ Absorbed N) v ≤ deg (PSet L) v :=
            card_le_card (filter_subset_filter _ sdiff_subset)
          omega
  have hN_unique : ∀ i j : Fin 7, i ≠ j → Disjoint (N i) (N j) := by
    let owner (e : Block) : Fin 7 :=
      if v₀ ∈ e then
        if a ∈ e then 0 else if b ∈ e then 1 else if p3 ∈ e then 2 else
        if r3 ∈ e then 3 else if q3 ∈ e then 4 else if s3 ∈ e then 5 else 6
      else if a ∈ e then
        if p1 ∈ e then 2 else if r1 ∈ e then 3 else if q1 ∈ e then 4 else 5
      else
        if p2 ∈ e then 2 else if r2 ∈ e then 3 else if q2 ∈ e then 4 else 5
    have hmem_pair (x y z : Point) : z ∈ ({x, y} : Block) ↔ z = x ∨ z = y := by simp
    have hown : ∀ i : Fin 7, ∀ e ∈ N i, owner e = i := by
      intro i e he
      fin_cases i <;> simp only [N, mem_insert, mem_singleton] at he
      · rw [he]; simp only [owner, hmem_pair, true_or, or_true, ↓reduceIte]; rfl
      · rw [he]; simp only [owner, hmem_pair, true_or, or_true, ↓reduceIte]
        rw [if_neg (by rintro (h | h); exact hav₀ h; exact hab h)]; rfl
      · rcases he with rfl | rfl | rfl
        · simp only [owner, hmem_pair, true_or, or_true, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hav₀ h.symm; exact hnot_v0 p1 hp1W h.symm)]; rfl
        · simp only [owner, hmem_pair, true_or, or_true, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hbv₀ h.symm; exact hnot_v0 p2 hp2W h.symm),
            if_neg (by rintro (h | h); exact hab h; exact hnot_a p2 hp2W h.symm)]; rfl
        · simp only [owner, hmem_pair, true_or, or_true, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hav₀ h; exact hnot_a p3 hp3W h.symm),
            if_neg (by rintro (h | h); exact hbv₀ h; exact hnot_b p3 hp3W h.symm)]; rfl
      · rcases he with rfl | rfl | rfl
        · simp only [owner, hmem_pair, true_or, or_true, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hav₀ h.symm; exact hnot_v0 r1 hr1W h.symm),
            if_neg (by rintro (h | h); exact hnot_a p1 hp1W h; exact hr1_av.1 h.symm)]; rfl
        · simp only [owner, hmem_pair, true_or, or_true, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hbv₀ h.symm; exact hnot_v0 r2 hr2W h.symm),
            if_neg (by rintro (h | h); exact hab h; exact hnot_a r2 hr2W h.symm),
            if_neg (by rintro (h | h); exact hnot_b p2 hp2W h; exact hr2_av.1 h.symm)]; rfl
        · simp only [owner, hmem_pair, true_or, or_true, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hav₀ h; exact hnot_a r3 hr3W h.symm),
            if_neg (by rintro (h | h); exact hbv₀ h; exact hnot_b r3 hr3W h.symm),
            if_neg (by rintro (h | h); exact hnot_v0 p3 hp3W h; exact hr3_av.1 h.symm)]; rfl
      · rcases he with rfl | rfl | rfl
        · simp only [owner, hmem_pair, true_or, or_true, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hav₀ h.symm; exact hnot_v0 q1 hq1W h.symm),
            if_neg (by rintro (h | h); exact hnot_a p1 hp1W h; exact hqp1 h.symm),
            if_neg (by rintro (h | h); exact hnot_a r1 hr1W h; exact hr1_av.2 h)]; rfl
        · simp only [owner, hmem_pair, true_or, or_true, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hbv₀ h.symm; exact hnot_v0 q2 hq2W h.symm),
            if_neg (by rintro (h | h); exact hab h; exact hnot_a q2 hq2W h.symm),
            if_neg (by rintro (h | h); exact hnot_b p2 hp2W h; exact hqp2 h.symm),
            if_neg (by rintro (h | h); exact hnot_b r2 hr2W h; exact hr2_av.2.1 h)]; rfl
        · simp only [owner, hmem_pair, true_or, or_true, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hav₀ h; exact hnot_a q3 hq3W h.symm),
            if_neg (by rintro (h | h); exact hbv₀ h; exact hnot_b q3 hq3W h.symm),
            if_neg (by rintro (h | h); exact hnot_v0 p3 hp3W h; exact hqp3 h.symm),
            if_neg (by rintro (h | h); exact hnot_v0 r3 hr3W h; exact hr3_av.2.1 h)]; rfl
      · rcases he with rfl | rfl | rfl
        · simp only [owner, hmem_pair, true_or, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hav₀ h.symm; exact hnot_v0 s1 hs1W h.symm),
            if_neg (by rintro (h | h); exact hnot_a p1 hp1W h; exact hs1_av.1 h.symm),
            if_neg (by rintro (h | h); exact hnot_a r1 hr1W h; exact hs1_av.2.2 h.symm),
            if_neg (by rintro (h | h); exact hnot_a q1 hq1W h; exact hs1_av.2.1 h.symm)]; rfl
        · simp only [owner, hmem_pair, true_or, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hbv₀ h.symm; exact hnot_v0 s2 hs2W h.symm),
            if_neg (by rintro (h | h); exact hab h; exact hnot_a s2 hs2W h.symm),
            if_neg (by rintro (h | h); exact hnot_b p2 hp2W h; exact hs2_av.1 h.symm),
            if_neg (by rintro (h | h); exact hnot_b r2 hr2W h; exact hs2_av.2.2.1 h.symm),
            if_neg (by rintro (h | h); exact hnot_b q2 hq2W h; exact hs2_av.2.1 h.symm)]; rfl
        · simp only [owner, hmem_pair, true_or, or_true, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hav₀ h; exact hnot_a s3 hs3W h.symm),
            if_neg (by rintro (h | h); exact hbv₀ h; exact hnot_b s3 hs3W h.symm),
            if_neg (by rintro (h | h); exact hnot_v0 p3 hp3W h; exact hs3_av.1 h.symm),
            if_neg (by rintro (h | h); exact hnot_v0 r3 hr3W h; exact hs3_av.2.2.1 h.symm),
            if_neg (by rintro (h | h); exact hnot_v0 q3 hq3W h; exact hs3_av.2.1 h.symm)]; rfl
      · rw [he]; simp only [owner, hmem_pair, true_or, ↓reduceIte]
        rw [if_neg (by rintro (h | h); exact hav₀ h; exact hnot_a t3 ht3W h.symm),
          if_neg (by rintro (h | h); exact hbv₀ h; exact hnot_b t3 ht3W h.symm),
          if_neg (by rintro (h | h); exact hnot_v0 p3 hp3W h; exact ht3_av.1 h.symm),
          if_neg (by rintro (h | h); exact hnot_v0 r3 hr3W h; exact ht3_av.2.2.1 h.symm),
          if_neg (by rintro (h | h); exact hnot_v0 q3 hq3W h; exact ht3_av.2.1 h.symm),
          if_neg (by rintro (h | h); exact hnot_v0 s3 hs3W h; exact ht3_av.2.2.2 h.symm)]
        rfl
    intro i j hij
    rw [disjoint_left]; intro e hei hej
    exact hij ((hown i e hei).symm.trans (hown j e hej))
  exact color_of_simple_seed hsize (by decide) hc_prop
    (Compatible.mk hN_sub hN_match hN_avoid hN_unique)
    (fun v => (hdeg_le4 v).trans (by decide))
    (fun B hB hne => by
      obtain ⟨v, hv⟩ := hne
      have hv5 : deg (PSet L \ Absorbed N) v = 5 := (mem_filter.mp (hB hv)).2
      exact absurd hv5 (by have := hdeg_le4 v; omega))


private def Colorable (L : Space) : Prop :=
  ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

private structure BaseHyp (L : Space) (v₀ : Point) : Prop where
  size : ∀ a ∈ L, 2 ≤ a.card
  linear : Linear L
  covers : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  maxSize : ∀ b ∈ L, b.card ≤ 3
  cone : ∀ a ∈ L, v₀ ∈ a → a.card = 2
  supp : ((TSet L).biUnion id).card = 11
  m_ge12 : 12 ≤ (TSet L).card
  m_le13 : (TSet L).card ≤ 13

private def RigidCase (L : Space) (v₀ : Point) : Prop :=
  ((TSet L).card = 12 ∧ ∃ u₁ u₂ u₃ : Point,
      u₁ ∈ V11 v₀ ∧ u₂ ∈ V11 v₀ ∧ u₃ ∈ V11 v₀ ∧
      u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
      deg (TSet L) u₁ = 2 ∧ deg (TSet L) u₂ = 2 ∧ deg (TSet L) u₃ = 2 ∧
      ({u₁, u₂, u₃} : Block) ∈ TSet L ∧
      ((TSet L).filter fun t => t ⊆ V11 v₀ \ {u₁, u₂, u₃}).card = 8) ∨
  ((TSet L).card = 12 ∧ ∃ u₁ u₂ u₃ : Point,
      u₁ ∈ V11 v₀ ∧ u₂ ∈ V11 v₀ ∧ u₃ ∈ V11 v₀ ∧
      u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
      deg (TSet L) u₁ = 1 ∧ deg (TSet L) u₂ = 1 ∧ deg (TSet L) u₃ = 2 ∧
      ((TSet L).filter fun t => t ⊆ V11 v₀ \ {u₁, u₂, u₃}).card = 8) ∨
  (∃ u₁ u₂ : Point,
      u₁ ∈ V11 v₀ ∧ u₂ ∈ V11 v₀ ∧ u₁ ≠ u₂ ∧
      deg (TSet L) u₁ = 1 ∧ deg (TSet L) u₂ = 1 ∧
      ((TSet L).filter fun t => t ⊆ V11 v₀ \ {u₁, u₂}).card = 11)

end E19H2H4H3Shared

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1

open Finset E19H2H4H3Shared
open scoped Classical

def H1 : Prop := ∀ L v₀, BaseHyp L v₀ → RigidCase L v₀ → E19H2H4H3Shared.Colorable L

def H2 : Prop := ∀ L v₀, BaseHyp L v₀ → ¬ RigidCase L v₀ →
  (∃ c : ↑(TSet L) → Fin 7,
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∧
    (∀ i : Fin 7, ((TSet L).attach.filter fun A => c A = i).card ≤ 2)) →
  E19H2H4H3Shared.Colorable L

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 L hsetup hm12 hm13
  obtain ⟨hsize, hlin, hcov, hmax, _, hsupp, _, _, _⟩ := hsetup
  change 12 ≤ (TSet L).card at hm12
  change (TSet L).card ≤ 13 at hm13
  change ((TSet L).biUnion id).card = 11 at hsupp
  obtain ⟨v₀, hd0, _⟩ := exists_cone hsize hlin hcov hmax hsupp
  have hv₀_T : ∀ a ∈ TSet L, v₀ ∉ a := fun a ha hva => by
    have hpos : 0 < deg (TSet L) v₀ := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hva⟩⟩; omega
  have hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2 := by
    intro a ha hva
    by_contra hne2
    have hge3 : 3 ≤ a.card := by have := hsize a ha; omega
    exact hv₀_T a (mem_filter.mpr ⟨ha, hge3⟩) hva
  have hbase : BaseHyp L v₀ := ⟨hsize, hlin, hcov, hmax, hv₀, hsupp, hm12, hm13⟩
  have hT3 : ∀ a ∈ TSet L, a.card = 3 := fun a ha => triple_card_eq3 hmax ha
  have hTlin : Linear (TSet L) := fun a ha b hb => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
  rcases seven_coloring_or_ag23 (by omega : (TSet L).card ≤ 14) hT3 hTlin with ⟨H, hHT, hH12, hH9⟩ | hcol7
  · exact solve_ag23 hsize hlin hcov hmax hsupp hv₀_T hm13 hHT hH12 hH9
  · by_cases hr : RigidCase L v₀
    · exact h1 L v₀ hbase hr
    · exact h2 L v₀ hbase hr hcol7

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1
