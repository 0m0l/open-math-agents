import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1

/-!
Pair absorption when all high-degree vertices lie in one triple.
Choose distinct two-color sets at the degree-nine vertices. After a maximal extension,
each tight vertex outside the triple then has at most one tight high-degree neighbor.
-/

open Finset
namespace E19ContainedHigh

open scoped Classical

private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Entry := Block × Fin 5
private abbrev Assignment := Finset Entry

private def degree (M : Finset Block) (x : Point) : ℕ :=
  (M.filter fun b => b.card = 2 ∧ x ∈ b).card

private def large (M : Finset Block) : Finset Block := M.filter fun b => 3 ≤ b.card

private def valid (M : Finset Block) (C : Assignment) : Prop :=
  (∀ p ∈ C, p.1 ∈ M) ∧
  (∀ p ∈ C, ∀ q ∈ C, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1))

private lemma insert_valid {M : Finset Block} {C : Assignment} (hC : valid M C)
    (p : Entry) (hp : p.1 ∈ M)
    (hcompat : ∀ q ∈ C, p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)) :
    valid M (insert p C) := by
  constructor
  · intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hp
    · exact hC.1 q hq
  · intro q hq r hr hqr
    rcases mem_insert.mp hq with he | hq
    · subst q
      rcases mem_insert.mp hr with he | hr
      · exact (hqr he.symm).elim
      · exact hcompat r hr
    · rcases mem_insert.mp hr with he | hr
      · subst r
        exact ⟨(hcompat q hq).1.symm, fun hc => ((hcompat q hq).2 hc.symm).symm⟩
      · exact hC.2 q hq r hr hqr

private def neighbors (M : Finset Block) (x : Point) : Block :=
  univ.filter fun y => x ≠ y ∧ ({x, y} : Block) ∈ M

private lemma card_neighbors (M : Finset Block) (x : Point) :
    (neighbors M x).card = degree M x := by
  have hi : Set.InjOn (fun y : Point => ({x, y} : Block)) (neighbors M x : Set Point) := by
    intro y hy z hz he
    have hyx := (mem_filter.mp (show y ∈ neighbors M x from hy)).2.1
    change ({x,y} : Block) = {x,z} at he
    have hm : y ∈ ({x, z} : Block) := by
      rw [← he]
      exact mem_insert_of_mem (mem_singleton_self _)
    exact (show y = x ∨ y = z by simpa only [mem_insert, mem_singleton] using hm).resolve_left
      hyx.symm
  have hEq : (neighbors M x).image (fun y => ({x, y} : Block)) =
      M.filter (fun b => b.card = 2 ∧ x ∈ b) := by
    ext b
    constructor
    · rintro h
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      obtain ⟨_, hne, hM⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hM, card_pair hne, mem_insert_self _ _⟩
    · intro h
      obtain ⟨hb, h2, hx⟩ := mem_filter.mp h
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp h2
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, huv, hb⟩, rfl⟩
      · rw [pair_comm] at hb
        exact mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, huv.symm, hb⟩, pair_comm _ _⟩
  rw [← card_image_of_injOn hi, hEq]
  rfl


private def residual (L : Finset Block) (C : Assignment) :=
  L.filter (fun e => e.card = 2) \ C.image Prod.fst

private lemma residual_degree (L : Finset Block) (C : Assignment) (v : Fin 12) :
    (residual L C).filter (fun e => v ∈ e) =
      (L.filter fun e => e.card = 2 ∧ v ∈ e) \ C.image Prod.fst := by
  ext e
  simp only [residual, mem_filter, mem_sdiff]
  tauto

private lemma incident_large_unique {L M : Finset Block} (hML : M ⊆ L)
    (hsize : ∀ b ∈ L, 2 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Point, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (hle3 : ∀ a ∈ L, a.card ≤ 3)
    (hfull : ((large L).biUnion id).card = 12)
    {x : Point} (hd : 8 ≤ degree M x) :
    ∃ b ∈ large L, x ∈ b ∧ ∀ a ∈ large L, x ∈ a → a = b := by
  have hdL : 8 ≤ degree L x := by
    exact hd.trans (card_le_card (filter_subset_filter (fun e => e.card = 2 ∧ x ∈ e) hML))
  have hdeg := E19H4R1Analytic.deg2_add_two_deg3_eq_11 L hsize hlin hcov hle3 x
  have hpos := E19H4R1Analytic.deg3_pos_of_full_support_12 L hfull x
  have hu : ((large L).filter fun a => x ∈ a).card = 1 := by
    change degree L x + 2 * ((large L).filter fun a => x ∈ a).card = 11 at hdeg
    change 1 ≤ ((large L).filter fun a => x ∈ a).card at hpos
    omega
  obtain ⟨b, hb⟩ := card_eq_one.mp hu
  have hm : b ∈ (large L).filter fun a => x ∈ a := by
    rw [hb]
    exact mem_singleton_self b
  refine ⟨b, (mem_filter.mp hm).1, (mem_filter.mp hm).2, fun a ha hx => ?_⟩
  have ham : a ∈ (large L).filter (fun a => x ∈ a) :=
    mem_filter.mpr ⟨ha, hx⟩
  rw [hb] at ham
  exact mem_singleton.mp ham

private lemma large_eq {L M : Finset Block} (hML : M ⊆ L) (hLM : large L ⊆ M) :
    large M = large L := by
  refine Subset.antisymm (filter_subset_filter _ hML) ?_
  intro b hb
  exact mem_filter.mpr ⟨hLM hb, (mem_filter.mp hb).2⟩

private lemma outside_neighbors {L M : Finset Block} (hML : M ⊆ L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {x : Point} {b : Block} (hb : b ∈ large L) (hx : x ∈ b) :
    Disjoint b (neighbors M x) := by
  rw [disjoint_left]
  intro y hy hyN
  obtain ⟨_, hxy, he⟩ := mem_filter.mp hyN
  have hs : ({x, y} : Block) ⊆ ({x, y} : Block) ∩ b := by
    refine subset_inter Subset.rfl ?_
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hcard := card_le_card hs
  have h2 : ({x, y} : Block).card = 2 := card_pair hxy
  have hb3 := (mem_filter.mp hb).2
  have hne : ({x, y} : Block) ≠ b := by
    intro heq
    rw [heq] at h2
    omega
  have hh := hlin _ (hML he) _ (mem_filter.mp hb).1 hne
  omega

private def nPts (N : Block) (p : Entry) : ℕ := (p.1 ∩ N).card

private def pairMass (N : Block) (S : Finset Entry) : ℕ :=
  ∑ p ∈ S, (nPts N p).choose 2

private def big (C : Assignment) (i : Fin 5) : Finset Entry :=
  C.filter fun p => p.2 = i ∧ 3 ≤ p.1.card

private lemma same_color_disjoint {M : Finset Block} {C : Assignment} (hC : valid M C)
    {i : Fin 5} {S : Finset Entry} (hS : ∀ p ∈ S, p ∈ C ∧ p.2 = i) :
    (S : Set Entry).PairwiseDisjoint Prod.fst := by
  intro p hp q hq hne
  exact (hC.2 p (hS p hp).1 q (hS q hq).1 hne).2
    ((hS p hp).2.trans (hS q hq).2.symm)

private lemma card_biUnion_inter {S : Finset Entry} {N : Block}
    (hS : (S : Set Entry).PairwiseDisjoint Prod.fst) :
    (S.biUnion (fun p => p.1 ∩ N)).card = ∑ p ∈ S, nPts N p := by
  apply card_biUnion
  intro p hp q hq hne
  exact (hS hp hq hne).mono inter_subset_left inter_subset_left

private lemma pair_mass_bound {L M : Finset Block} {C : Assignment} (hML : M ⊆ L)
    (hC : valid M C) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (N : Block) (S : Finset Entry) (hS : S ⊆ C) :
    pairMass N S ≤ N.card.choose 2 := by
  let P (p : Entry) := (p.1 ∩ N).powersetCard 2
  have hdis : (S : Set Entry).PairwiseDisjoint P := by
    intro p hp q hq hne
    change Disjoint (P p) (P q)
    rw [disjoint_left]
    intro e hep heq
    obtain ⟨hsubp, he2⟩ := mem_powersetCard.mp hep
    obtain ⟨hsubq, _⟩ := mem_powersetCard.mp heq
    have hle := card_le_card
      (subset_inter (hsubp.trans inter_subset_left) (hsubq.trans inter_subset_left))
    have hb := hlin _ (hML (hC.1 _ (hS hp))) _ (hML (hC.1 _ (hS hq)))
      (hC.2 p (hS hp) q (hS hq) hne).1
    omega
  have hsub : S.biUnion P ⊆ N.powersetCard 2 := by
    intro e he
    obtain ⟨p, _, hp⟩ := mem_biUnion.mp he
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hp
    exact mem_powersetCard.mpr ⟨hs.trans inter_subset_right, hc⟩
  have hle := card_le_card hsub
  rw [card_biUnion hdis, card_powersetCard] at hle
  simpa only [P, card_powersetCard, pairMass, nPts] using hle

private def selectedBig (C : Assignment) (I : Finset (Fin 5)) : Finset Entry :=
  C.filter fun p => p.2 ∈ I ∧ 3 ≤ p.1.card

private lemma sum_big (C : Assignment) (I : Finset (Fin 5)) (f : Entry → ℕ) :
    (∑ i ∈ I, ∑ p ∈ big C i, f p) = ∑ p ∈ selectedBig C I, f p := by
  rw [← sum_fiberwise_of_maps_to (s := selectedBig C I) (g := Prod.snd) (t := I)
    (fun p hp => (mem_filter.mp hp).2.1)]
  apply sum_congr rfl
  intro i hi
  congr 1
  ext p
  simp only [big, selectedBig, mem_filter]
  constructor
  · rintro ⟨hp, hpi, h3⟩
    exact ⟨⟨hp, hpi.symm ▸ hi, h3⟩, hpi⟩
  · rintro ⟨⟨hp, _, h3⟩, hpi⟩
    exact ⟨hp, hpi, h3⟩

private lemma same_block_color {M : Finset Block} {C : Assignment} (hC : valid M C)
    {p q : Entry} (hp : p ∈ C) (hq : q ∈ C) (he : p.1 = q.1) : p = q := by
  by_contra hn
  exact (hC.2 p hp q hq hn).1 he

private lemma tight_colors {L M : Finset Block} {C : Assignment}
    (hC : valid M C) (hML : M ⊆ L) (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Point, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (h3 : ∀ a ∈ L, a.card ≤ 3)
    (v : Point) (hv : ((residual M C).filter fun e => v ∈ e).card = 7) :
    (((C.filter fun p => v ∈ p.1).image Prod.snd).card) ≤ 2 + (degree M v - 8) := by
  let E := M.filter fun e => e.card = 2 ∧ v ∈ e
  let A := C.filter fun p => p.1.card = 2 ∧ v ∈ p.1
  let T := C.filter fun p => 3 ≤ p.1.card ∧ v ∈ p.1
  have hinj : Set.InjOn Prod.fst (C : Set Entry) :=
    fun _ hp _ hq h => same_block_color hC hp hq h
  have ha : A.image Prod.fst = E ∩ C.image Prod.fst := by
    ext e
    constructor
    · intro he
      obtain ⟨p, hp, rfl⟩ := mem_image.mp he
      obtain ⟨hp, h2, hvp⟩ := mem_filter.mp hp
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨hC.1 _ hp, h2, hvp⟩, mem_image_of_mem _ hp⟩
    · intro he
      obtain ⟨he, hmem⟩ := mem_inter.mp he
      obtain ⟨_, h2, hve⟩ := mem_filter.mp he
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hmem
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hp, h2, hve⟩)
  have hp := card_sdiff_add_card_inter E (C.image Prod.fst)
  rw [← ha, card_image_of_injOn (hinj.mono (filter_subset _ C))] at hp
  rw [residual_degree] at hv
  change (E \ C.image Prod.fst).card = 7 at hv
  rw [hv] at hp
  change 7 + A.card = degree M v at hp
  have hm : E.card = degree M v := rfl
  have hE : E.card ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card :=
    card_le_card (filter_subset_filter _ hML)
  have hT : T.card ≤ ((large L).filter fun e => v ∈ e).card := by
    rw [← card_image_of_injOn (f := Prod.fst) (s := T) (hinj.mono (filter_subset _ C))]
    apply card_le_card
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    obtain ⟨hp, hp3, hvp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hML (hC.1 _ hp), hp3⟩, hvp⟩
  have hel := E19H4R1Analytic.deg2_add_two_deg3_eq_11 L hsize hlin hcov h3 v
  change degree L v + 2 * ((large L).filter fun e => v ∈ e).card = 11 at hel
  change E.card ≤ degree L v at hE
  refine card_image_le.trans ?_
  have hu : C.filter (fun p => v ∈ p.1) = A ∪ T := by
    ext p
    simp only [A, T, mem_filter, mem_union]
    constructor
    · rintro ⟨hp, hvp⟩
      have hs := hsize _ (hML (hC.1 _ hp))
      by_cases h2 : p.1.card = 2
      · exact Or.inl ⟨hp, h2, hvp⟩
      · exact Or.inr ⟨hp, by omega, hvp⟩
    · rintro (⟨hp, _, hvp⟩ | ⟨hp, _, hvp⟩) <;> exact ⟨hp,hvp⟩
  rw [hu]
  have hle := card_union_le A T
  omega


private def used (C : Assignment) (v : Point) : Finset (Fin 5) :=
  (C.filter fun p => v ∈ p.1).image Prod.snd

private lemma used_mono {C D : Assignment} (h : C ⊆ D) (v : Point) :
    used C v ⊆ used D v := image_subset_image (filter_subset_filter _ h)

private abbrev rd (M : Finset Block) (C : Assignment) (v : Point) :=
  ((residual M C).filter (fun e => v ∈ e)).card

private def high (M : Finset Block) : Block := univ.filter (fun v => 8 ≤ degree M v)

private lemma mem_high {M : Finset Block} {v : Point} :
    v ∈ high M ↔ 8 ≤ degree M v := by simp [high]

private lemma finish_degrees {M : Finset Block} {C : Assignment}
    (h9 : ∀ v, degree M v ≤ 9)
    (h8hit : ∀ v ∈ high M, ∃ p ∈ C, p.1.card = 2 ∧ v ∈ p.1 ∧ p.1 ∈ M)
    (h9hit : ∀ v, degree M v = 9 → ∃ p ∈ C, ∃ q ∈ C, p.1 ≠ q.1 ∧
      (p.1.card = 2 ∧ v ∈ p.1 ∧ p.1 ∈ M) ∧ (q.1.card = 2 ∧ v ∈ q.1 ∧ q.1 ∈ M)) :
    ∀ v, rd M C v ≤ 7 := by
  intro v
  change ((residual M C).filter (fun e => v ∈ e)).card ≤ 7
  rw [residual_degree]
  let E := M.filter (fun e => e.card = 2 ∧ v ∈ e)
  let K := C.image Prod.fst
  change (E \ K).card ≤ 7
  have hcount := card_sdiff_add_card_inter E K
  change (E \ K).card + (E ∩ K).card = degree M v at hcount
  by_cases hv : v ∈ high M
  · obtain ⟨p, hp, hp2, hvp, hpM⟩ := h8hit v hv
    have hpEk : p.1 ∈ E ∩ K :=
      mem_inter.mpr ⟨mem_filter.mpr ⟨hpM, hp2, hvp⟩, mem_image_of_mem _ hp⟩
    have hpos := card_pos.mpr ⟨_, hpEk⟩
    by_cases hd : degree M v = 9
    · obtain ⟨a, ha, b, hb, hab, ⟨ha2, hva, haM⟩, hb2, hvb, hbM⟩ := h9hit v hd
      have hs : ({a.1, b.1} : Finset Block) ⊆ E ∩ K := by
        intro e he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨haM, ha2, hva⟩, mem_image_of_mem _ ha⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hbM, hb2, hvb⟩, mem_image_of_mem _ hb⟩
      have hle := card_le_card hs
      rw [card_pair hab] at hle
      omega
    · have := h9 v
      omega
  · have hd : ¬ 8 ≤ degree M v := fun h => hv (mem_high.mpr h)
    omega

private lemma maximal_add {M : Finset Block} {C₀ : Assignment}
    (h₀ : valid M C₀) :
    ∃ C : Assignment, valid M C ∧ C₀ ⊆ C ∧
      ∀ u v : Point, ({u, v} : Block) ∈ residual M C →
        used C u ∪ used C v = univ := by
  let candidates := (M.product (univ : Finset (Fin 5))).powerset.filter
    fun C => valid M C ∧ C₀ ⊆ C
  have hmem (C : Assignment) : C ∈ candidates ↔ valid M C ∧ C₀ ⊆ C := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr
      (fun p hp => mem_product.mpr ⟨h.1.1 p hp, mem_univ _⟩), h⟩
  obtain ⟨C, hCc, hmax⟩ := exists_max_image candidates Finset.card
    ⟨C₀, (hmem _).mpr ⟨h₀, Subset.rfl⟩⟩
  obtain ⟨hC, hsub⟩ := (hmem _).mp hCc
  refine ⟨C, hC, hsub, fun u v he => ?_⟩
  obtain ⟨heM, hno⟩ := mem_sdiff.mp he
  have heM := (mem_filter.mp heM).1
  by_contra hn
  have hsmall := card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hn⟩)
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hsmall
  let p : Entry := ({u,v}, i)
  have hcompat (q : Entry) (hq : q ∈ C) :
      p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1) := by
    refine ⟨fun h => hno (mem_image.mpr ⟨q, hq, h.symm⟩), fun h => ?_⟩
    rw [disjoint_left]
    intro w hw hwq
    have hwc : i ∈ used C w :=
      mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, hwq⟩, h.symm⟩
    simp only [p, mem_insert, mem_singleton] at hw
    exact hi (hw.elim (fun he => mem_union_left _ (he ▸ hwc))
      (fun he => mem_union_right _ (he ▸ hwc)))
  have hnot : p ∉ C := fun hp => (hcompat p hp).1 rfl
  have hbest := hmax _ ((hmem _).mpr
    ⟨insert_valid hC p heM hcompat, hsub.trans (subset_insert _ _)⟩)
  rw [card_insert_of_notMem hnot] at hbest
  omega

private def Separated (M : Finset Block) (C : Assignment) : Prop :=
  ∀ x y, degree M x = 9 → degree M y = 9 → x ≠ y →
    ∃ I J : Finset (Fin 5), I.card = 3 ∧ J.card = 3 ∧ I ≠ J ∧
      I ⊆ used C x ∧ J ⊆ used C y

set_option maxHeartbeats 1000000 in
private lemma finish_forest {L M : Finset Block} {A : Block} {C₀ C : Assignment}
    (hML : M ⊆ L) (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Point, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (h3 : ∀ a ∈ L, a.card ≤ 3) (h9 : ∀ v, degree M v ≤ 9)
    (hA : A ∈ large L) (hV : high M ⊆ A)
    (hC : valid M C) (hsub : C₀ ⊆ C) (hsep : Separated M C₀)
    (hmax : ∀ u v : Point, ({u, v} : Block) ∈ residual M C →
      used C u ∪ used C v = univ) :
    ∀ U : Block, (∀ v ∈ U, rd M C v = 7) → U.Nonempty →
      ∃ x ∈ U, ((residual M C).filter (fun e =>
        (∃ v ∈ e, 7 < degree M v) ∧ x ∈ e ∧ e ⊆ U)).card ≤ 1 := by
  intro U ht hU
  have hbound (v) (hv : v ∈ U) := tight_colors hC hML hsize hlin hcov h3 v (ht _ hv)
  have hnohigh (x y : Point) (hx : x ∈ high M) (hy : y ∈ high M) (hne : x ≠ y) :
      ({x,y} : Block) ∉ residual M C := by
    intro he
    have hp := (mem_filter.mp (mem_sdiff.mp he).1).1
    have hd := outside_neighbors (M := M) hML hlin hA (hV hx)
    exact (Finset.disjoint_left.mp hd) (hV hy) (mem_filter.mpr ⟨mem_univ _, hne, hp⟩)
  by_cases hlow : ∃ x ∈ U, x ∉ high M
  · obtain ⟨x, hx, hxl⟩ := hlow
    have hxd : degree M x ≤ 7 := by have hh : ¬ 8 ≤ degree M x := fun h => hxl (mem_high.mpr h); omega
    refine ⟨x, hx, ?_⟩
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have identify (e : Block) (he : e ∈ ((residual M C).filter (fun e =>
        (∃ v ∈ e, 7 < degree M v) ∧ x ∈ e ∧ e ⊆ U))) :
        ∃ y ∈ U, degree M y = 9 ∧ ({x,y} : Block) = e ∧
          used C y = univ \ used C x := by
      obtain ⟨her, ⟨y, hye, hyhigh⟩, hxe, heU⟩ := mem_filter.mp he
      have hne : x ≠ y := by rintro rfl; omega
      have hp : ({x,y} : Block) ⊆ e := insert_subset_iff.mpr ⟨hxe, singleton_subset_iff.mpr hye⟩
      have hc := (mem_filter.mp (mem_sdiff.mp her).1).2
      have hep := eq_of_subset_of_card_le hp (by rw [hc, card_pair hne])
      have hyU := heU hye
      have huse := hmax x y (hep.symm ▸ her)
      have hxcard : (used C x).card ≤ 2 := by
        have hxbound := hbound x hx
        change (used C x).card ≤ _ at hxbound
        omega
      have hycard := hbound y hyU
      change (used C y).card ≤ _ at hycard
      have hu := card_union_le (used C x) (used C y)
      rw [huse, card_univ, Fintype.card_fin] at hu
      have hyd := h9 y
      have hy9 : degree M y = 9 := by omega
      refine ⟨y, hyU, hy9, hep, ?_⟩
      have hsd := card_sdiff_add_card_inter (used C y) (used C x)
      have heq : used C y \ used C x = univ \ used C x := by
        ext i
        have hi : i ∈ (univ : Finset (Fin 5)) := mem_univ _
        rw [← huse, mem_union] at hi
        simp only [mem_sdiff, mem_univ, true_and]
        tauto
      rw [heq] at hsd
      have hfull := card_sdiff_add_card_inter (univ : Finset (Fin 5)) (used C x)
      rw [univ_inter, card_univ, Fintype.card_fin] at hfull
      apply eq_of_subset_of_card_le
      · intro i hi
        have hzero : (used C y ∩ used C x).card = 0 := by omega
        refine mem_sdiff.mpr ⟨mem_univ _, fun hix => ?_⟩
        have := card_pos.mpr ⟨i, mem_inter.mpr ⟨hi, hix⟩⟩
        omega
      · omega
    obtain ⟨y, hy, hy9, rfl, hycolors⟩ := identify _ ha
    obtain ⟨z, hz, hz9, rfl, hzcolors⟩ := identify _ hb
    by_cases he : y = z
    · rw [he]
    obtain ⟨I, J, hI, hJ, hIJ, hiy, hjz⟩ := hsep y z hy9 hz9 he
    have hyb := hbound y hy
    have hzb := hbound z hz
    change (used C y).card ≤ _ at hyb
    change (used C z).card ≤ _ at hzb
    have hIeq := eq_of_subset_of_card_le (hiy.trans (used_mono hsub y)) (by omega)
    have hJeq := eq_of_subset_of_card_le (hjz.trans (used_mono hsub z)) (by omega)
    exact (hIJ (hIeq.trans (hycolors.trans (hzcolors.symm.trans hJeq.symm)))).elim
  · obtain ⟨x, hx⟩ := hU
    refine ⟨x, hx, ?_⟩
    rw [show (residual M C).filter (fun e =>
        (∃ v ∈ e, 7 < degree M v) ∧ x ∈ e ∧ e ⊆ U) = ∅ by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨her, _, hxe, heU⟩ := mem_filter.mp he
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_sdiff.mp her).1).2
      have hu : u ∈ high M := by by_contra h; exact hlow ⟨u, heU (by simp), h⟩
      have hv : v ∈ high M := by by_contra h; exact hlow ⟨v, heU (by simp), h⟩
      exact hnohigh u v hu hv huv her]
    simp

private def outside (A : Block) : Block := univ \ A

private def cover (C : Assignment) (i : Fin 5) : Block := (big C i).biUnion Prod.fst

private def room (A : Block) (C : Assignment) (i : Fin 5) : Block :=
  outside A \ cover C i

private def colors (j : Fin 5) : Finset (Fin 5) := univ.erase j

private def openColors (A : Block) (C : Assignment) (j : Fin 5) :=
  (colors j).filter (fun i => (room A C i).Nonempty)

private lemma card_colors (j : Fin 5) : (colors j).card = 4 := by
  simp [colors, card_erase_of_mem]

private lemma big_mem {C : Assignment} {i : Fin 5} {p : Entry} :
    p ∈ big C i ↔ p ∈ C ∧ p.2 = i ∧ 3 ≤ p.1.card := mem_filter

private structure Frame (M : Finset Block) (A : Block) (C : Assignment) (j : Fin 5) : Prop where
  valid : valid M C
  triples : ∀ p ∈ C, p.1.card = 3
  covers : large M ⊆ C.image Prod.fst
  central : (A,j) ∈ C
  unique : ∀ v ∈ high M, ∀ p ∈ C, v ∈ p.1 → p = (A,j)

private lemma mem_cover {C : Assignment} {i : Fin 5} {v : Point} :
    v ∈ cover C i ↔ ∃ p ∈ big C i, v ∈ p.1 := mem_biUnion

private lemma card_cover {M : Finset Block} {C : Assignment} {A : Block} {j : Fin 5}
    (h : Frame M A C j) (i : Fin 5) :
    (cover C i).card = 3 * (big C i).card := by
  rw [cover, card_biUnion (same_color_disjoint h.valid
    (fun p hp => ⟨(big_mem.mp hp).1, (big_mem.mp hp).2.1⟩))]
  simp only [sum_congr rfl (fun p (hp : p ∈ big C i) => h.triples p (big_mem.mp hp).1),
    sum_const, smul_eq_mul, Nat.mul_comm]

private lemma outside_card {A : Block} (hA : A.card = 3) : (outside A).card = 9 := by
  have h := card_sdiff_add_card_inter (univ : Block) A
  rw [univ_inter, card_univ, Fintype.card_fin, hA] at h
  exact Nat.eq_sub_of_add_eq h

private lemma room_card_or_small {M : Finset Block} {C : Assignment} {A : Block} {j : Fin 5}
    (h : Frame M A C j) (hne : (high M).Nonempty) {i : Fin 5} (hi : i ≠ j) :
    3 ≤ (room A C i).card ∨ (big C i).card = 3 := by
  obtain ⟨v,hv⟩ := hne
  have hnot : v ∉ cover C i := by
    intro hm
    obtain ⟨p, hp, hvm⟩ := mem_cover.mp hm
    obtain ⟨hp, hpi, _⟩ := big_mem.mp hp
    exact hi (hpi.symm.trans (congrArg Prod.snd (h.unique v hv p hp hvm)))
  have hsub : cover C i ⊆ univ.erase v := fun x hx =>
    mem_erase.mpr ⟨fun he => hnot (he ▸ hx), mem_univ _⟩
  have hc := card_le_card hsub
  rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, card_cover h] at hc
  have hcard := card_sdiff_add_card_inter (outside A) (cover C i)
  rw [outside_card (h.triples _ h.central)] at hcard
  have hle := card_le_card (inter_subset_right (s₁ := outside A) (s₂ := cover C i))
  rw [card_cover h] at hle
  change (room A C i).card + _ = _ at hcard
  omega

private lemma room_avoids_high {M : Finset Block} {A : Block} {C : Assignment} {j : Fin 5}
    (h : Frame M A C j) {i : Fin 5} (hi : i ≠ j) :
    Disjoint (cover C i) (high M) := by
  rw [disjoint_left]
  intro v hv hh
  obtain ⟨p, hp, hvm⟩ := mem_cover.mp hv
  obtain ⟨hp, hpi, _⟩ := big_mem.mp hp
  exact hi (hpi.symm.trans (congrArg Prod.snd (h.unique v hh p hp hvm)))

private lemma heavy_room_bound {M : Finset Block} {A : Block} {C : Assignment} {j : Fin 5}
    (h : Frame M A C j) (hV : high M ⊆ A) {i : Fin 5} (hi : i ≠ j)
    (hheavy : (big C i).card = 3) :
    (room A C i).card + (high M).card ≤ 3 := by
  have hcov := card_cover h i
  rw [hheavy] at hcov
  have hdis : Disjoint (A ∩ cover C i) (high M) :=
    (room_avoids_high h hi).mono inter_subset_right subset_rfl
  have hsub : high M ∪ (A ∩ cover C i) ⊆ A := union_subset hV inter_subset_left
  have hu := card_le_card hsub
  rw [card_union_of_disjoint hdis.symm, h.triples _ h.central] at hu
  have hc := card_sdiff_add_card_inter (cover C i) A
  have he : cover C i \ A = outside A ∩ cover C i := by
    ext x
    simp only [outside, mem_inter, mem_sdiff, mem_univ, true_and]
    tauto
  rw [he, inter_comm (cover C i), hcov] at hc
  have hr := card_sdiff_add_card_inter (outside A) (cover C i)
  rw [outside_card (h.triples _ h.central)] at hr
  change (room A C i).card + _ = _ at hr
  omega

private lemma room_eq_empty_cover {A : Block} {C : Assignment} {i : Fin 5}
    (h : (room A C i) = ∅) : outside A ⊆ cover C i := by
  intro v hv
  by_contra hn
  have hm : v ∈ room A C i := mem_sdiff.mpr ⟨hv, hn⟩
  simpa [h] using hm

private lemma empty_disjoint {M : Finset Block} {A : Block} {C : Assignment} {j : Fin 5}
    (h : Frame M A C j) (hne : (high M).Nonempty) {i : Fin 5} (hi : i ≠ j)
    (hr : room A C i = ∅) : Disjoint A (cover C i) := by
  have hheavy := (room_card_or_small h hne hi).resolve_left (by simp [hr])
  have hc := card_cover h i
  rw [hheavy] at hc
  have he := eq_of_subset_of_card_le (room_eq_empty_cover hr)
    (by rw [outside_card (h.triples _ h.central), hc])
  rw [← he, disjoint_left]
  intro v hv ho
  exact (mem_sdiff.mp ho).2 hv

private lemma neighbors_sub {L M : Finset Block} (hML : M ⊆ L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {A : Block} (hA : A ∈ large L) {v : Point} (hv : v ∈ A) :
    neighbors M v ⊆ outside A := by
  intro y hy
  exact mem_sdiff.mpr ⟨mem_univ _, fun hyA =>
    (disjoint_left.mp (outside_neighbors hML hlin hA hv)) hyA hy⟩

private lemma room_neighbor {M : Finset Block} {A : Block} {C : Assignment} {v : Point}
    {i : Fin 5} (hsub : neighbors M v ⊆ outside A) (hA : A.card = 3)
    (hv : degree M v = 9) :
    room A C i ⊆ neighbors M v := by
  rw [eq_of_subset_of_card_le hsub (by rw [card_neighbors, outside_card hA, hv])]
  exact sdiff_subset

private lemma room_neighbor_big {M : Finset Block} {A : Block} {C : Assignment}
    {v : Point} {i : Fin 5} (hsub : neighbors M v ⊆ outside A)
    (hA : A.card = 3) (hv : 8 ≤ degree M v) (hi : 3 ≤ (room A C i).card) :
    2 ≤ (room A C i ∩ neighbors M v).card := by
  have hle := card_le_card (union_subset
    (show room A C i ⊆ outside A from sdiff_subset) hsub)
  rw [outside_card hA] at hle
  have hc := card_union_add_card_inter (room A C i) (neighbors M v)
  rw [card_neighbors] at hc
  omega

private lemma lane_lower {M : Finset Block} {A N : Block} {C : Assignment} {j : Fin 5}
    (h : Frame M A C j) (i : Fin 5) :
    2 * (cover C i ∩ N).card ≤ pairMass N (big C i) + 3 * (big C i).card := by
  have hd := same_color_disjoint h.valid
    (S := big C i) (fun p hp => ⟨(big_mem.mp hp).1, (big_mem.mp hp).2.1⟩)
  have he : cover C i ∩ N = (big C i).biUnion (fun p => p.1 ∩ N) := by
    ext v
    simp only [mem_inter, mem_cover, mem_biUnion]
    aesop
  rw [he, card_biUnion_inter hd, mul_sum, pairMass,
    show 3 * (big C i).card = ∑ _p ∈ big C i, 3 by simp [Nat.mul_comm],
    ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hb : nPts N p ≤ 3 :=
    (card_le_card inter_subset_left).trans_eq (h.triples p (big_mem.mp hp).1)
  interval_cases nPts N p <;> decide

private lemma lane_cover_lower {A N : Block} {C : Assignment} {i : Fin 5}
    (hN : N ⊆ outside A) :
    N.card ≤ (cover C i ∩ N).card + (room A C i).card := by
  have he := card_sdiff_add_card_inter N (cover C i)
  have hsub : N \ cover C i ⊆ room A C i := by
    intro v hv
    exact mem_sdiff.mpr ⟨hN (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩
  have hle := card_le_card hsub
  change _ ≤ (room A C i).card at hle
  rw [inter_comm N] at he
  omega

private lemma extra_mass {L M : Finset Block} {A N : Block} {C : Assignment} {j : Fin 5}
    (h : Frame M A C j) (hML : M ⊆ L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {D : Assignment} (hD : D ⊆ big C j) :
    (∑ i ∈ colors j, pairMass N (big C i)) + pairMass N D ≤ N.card.choose 2 := by
  have hdis : Disjoint (selectedBig C (colors j)) D := by
    rw [disjoint_left]
    intro p hp hpd
    have hne := (mem_erase.mp (mem_filter.mp hp).2.1).1
    exact hne (big_mem.mp (hD hpd)).2.1
  have hsub : selectedBig C (colors j) ∪ D ⊆ C :=
    union_subset (filter_subset _ _) (hD.trans (filter_subset _ _))
  have hm := pair_mass_bound hML h.valid hlin N _ hsub
  unfold pairMass at hm ⊢
  rw [sum_union hdis, ← sum_big] at hm
  exact hm

private lemma other_big {M : Finset Block} {A : Block} {C : Assignment} {j : Fin 5}
    (h : Frame M A C j) {p : Entry} (hp : p ∈ big C j) (hne : p ≠ (A,j)) :
    p.1 ⊆ outside A := by
  have hq := big_mem.mp hp
  have hd := (h.valid.2 p hq.1 _ h.central hne).2 hq.2.1
  intro x hx
  exact mem_sdiff.mpr ⟨mem_univ _, fun hxa => (disjoint_left.mp hd) hx hxa⟩

private def shifted (S : Assignment) (j i : Fin 5) (p : Entry) : Entry :=
  (p.1, if p ∈ S then Equiv.swap j i p.2 else p.2)

private lemma shift_frame {M : Finset Block} {A : Block} {C S : Assignment} {j i : Fin 5}
    (h : Frame M A C j) (hA : (A,j) ∈ S)
    (hdis : ∀ p ∈ S, ∀ q ∈ C, q ∉ S → Equiv.swap j i p.2 = q.2 → Disjoint p.1 q.1) :
    Frame M A (C.image (shifted S j i)) i := by
  let F := shifted S j i
  have hF : F (A,j) = (A,i) := by simp [F, shifted, hA]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact h.valid.1 q hq
  · intro p hp q hq hne
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hq
    have hab : a ≠ b := fun he => hne (congrArg F he)
    have hv := h.valid.2 a ha b hb hab
    refine ⟨hv.1, fun hc => ?_⟩
    change (if a ∈ S then Equiv.swap j i a.2 else a.2) =
      (if b ∈ S then Equiv.swap j i b.2 else b.2) at hc
    by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S <;>
      simp only [haS, hbS, if_true, if_false] at hc
    · exact hv.2 ((Equiv.swap j i).injective hc)
    · exact hdis a haS b hb hbS hc
    · exact (hdis b hbS a ha haS hc.symm).symm
    · exact hv.2 hc
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact h.triples q hq
  · intro a ha
    obtain ⟨p, hp, hpa⟩ := mem_image.mp (h.covers ha)
    exact mem_image.mpr ⟨F p, mem_image_of_mem F hp, hpa⟩
  · exact mem_image.mpr ⟨(A,j), h.central, hF⟩
  · intro v hv p hp hvp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    rw [h.unique v hv q hq hvp]
    exact hF

private lemma shift_other_eq {C S : Assignment} {j i k : Fin 5} (hki : k ≠ i)
    (hkj : k ≠ j) (hS : ∀ p ∈ S, p.2 = i ∨ p.2 = j) :
    big (C.image (shifted S j i)) k = big C k := by
  ext p
  simp only [big_mem]
  constructor
  · rintro ⟨hp, hpk, h3⟩
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    by_cases hqS : q ∈ S
    · rcases hS q hqS with hc | hc
      · exact (hkj (by simpa [shifted, hqS, hc] using hpk.symm)).elim
      · exact (hki (by simpa [shifted, hqS, hc] using hpk.symm)).elim
    · have hr : shifted S j i q = q := by cases q; simp [shifted, hqS]
      rw [hr] at hpk h3 ⊢
      exact ⟨hq, hpk, h3⟩
  · rintro ⟨hp, hpk, h3⟩
    have hno : p ∉ S := fun h => (hS p h).elim
      (fun he => hki (hpk.symm.trans he)) (fun he => hkj (hpk.symm.trans he))
    exact ⟨mem_image.mpr ⟨p, hp, by cases p; simp [shifted, hno]⟩, hpk, h3⟩

private lemma after_move_big {C : Assignment} {A : Block} {j i : Fin 5} (hij : i ≠ j) :
    big (C.image (shifted {(A,j)} j i)) j ⊆ (big C j).erase (A,j) := by
  intro p hp
  obtain ⟨hp, hc, h3⟩ := big_mem.mp hp
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
  by_cases hqS : q = (A,j)
  · subst q
    exact (hij (by simpa [shifted] using hc)).elim
  · have he : shifted {(A,j)} j i q = q := by
      cases q
      simp [shifted, hqS]
    rw [he] at hc h3 ⊢
    exact mem_erase.mpr ⟨hqS, big_mem.mpr ⟨hq, hc, h3⟩⟩

private lemma room_big_of_card {M : Finset Block} {A : Block} {C : Assignment} {j : Fin 5}
    (h : Frame M A C j) {i : Fin 5} (hi : (big C i).card ≤ 2) :
    3 ≤ (room A C i).card := by
  have hc := card_sdiff_add_card_inter (outside A) (cover C i)
  rw [outside_card (h.triples _ h.central)] at hc
  have hle := card_le_card (inter_subset_right (s₁ := outside A) (s₂ := cover C i))
  rw [card_cover h] at hle
  change (room A C i).card + _ = _ at hc
  omega

private abbrev Slot := Point × Fin 5

private def slotRow (Q : Finset Slot) (x : Point) : Finset (Fin 5) :=
  (Q.filter fun p => p.1 = x).image Prod.snd

private structure Layout (M : Finset Block) (j : Fin 5) (Q : Finset Slot) : Prop where
  touches : ∀ p ∈ Q, p.1 ∈ high M ∧ p.2 ≠ j
  row : ∀ x ∈ high M, (slotRow Q x).card = degree M x - 7
  column : ∀ i, (Q.filter fun p => p.2 = i).card ≤ 2
  distinguish : ∀ x y, degree M x = 9 → degree M y = 9 → x ≠ y →
    slotRow Q x ≠ slotRow Q y

private structure Filling (M : Finset Block) (A : Block) (C : Assignment)
    (Q : Finset Slot) (f : Slot → Point) : Prop where
  allowed : ∀ p ∈ Q, f p ∈ room A C p.2 ∩ neighbors M p.1
  distinct : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → p.1 = q.1 ∨ p.2 = q.2 → f p ≠ f q

private lemma slot_mem {Q : Finset Slot} {x : Point} {i : Fin 5} :
    i ∈ slotRow Q x ↔ (x,i) ∈ Q := by
  constructor
  · intro h
    obtain ⟨⟨v,c⟩, hp, hc⟩ := mem_image.mp h
    obtain ⟨hp, hv⟩ := mem_filter.mp hp
    change v = x at hv
    change c = i at hc
    subst x
    subst i
    exact (mem_filter.mp hp).1
  · intro h
    exact mem_image.mpr ⟨(x,i), mem_filter.mpr ⟨h,rfl⟩, rfl⟩

private lemma slot_filter_card (Q : Finset Slot) (x : Point) :
    (Q.filter fun p => p.1 = x).card = (slotRow Q x).card := by
  symm
  apply card_image_of_injOn
  intro p hp q hq he
  exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he

private lemma filling_insert {M : Finset Block} {A : Block} {C : Assignment}
    {T : Finset Slot} {p : Slot} (hpt : p ∉ T) {f : Slot → Point} {y : Point}
    (hf : Filling M A C T f) (hy : y ∈ room A C p.2 ∩ neighbors M p.1)
    (hd : ∀ q ∈ T, p.1 = q.1 ∨ p.2 = q.2 → y ≠ f q) :
    Filling M A C (insert p T) (Function.update f p y) := by
  have ho (q) (hq : q ∈ T) : q ≠ p := fun e => hpt (e ▸ hq)
  constructor
  · intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simpa using hy
    · simpa [Function.update_of_ne (ho q hq)] using hf.allowed q hq
  · intro q hq r hr hqr he
    rcases mem_insert.mp hq with rfl | hq <;> rcases mem_insert.mp hr with hr | hr
    · exact (hqr hr.symm).elim
    · simpa [Function.update_of_ne (ho r hr)] using hd r hr he
    · subst r
      simpa [Function.update_of_ne (ho q hq)] using
        (hd q hq (he.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))).symm
    · simpa [Function.update_of_ne (ho q hq), Function.update_of_ne (ho r hr)] using
        hf.distinct q hq r hr hqr he

set_option maxHeartbeats 1000000 in
private lemma fill_remaining {M : Finset Block} {A : Block} {C : Assignment} {j : Fin 5}
    {Q T : Finset Slot} (hQ : Layout M j Q) (hdeg : ∀ v, degree M v ≤ 9)
    (hA : A.card = 3) (hsub : ∀ x ∈ high M, neighbors M x ⊆ outside A)
    (hT : T ⊆ Q) (hroom : ∀ p ∈ Q, p ∉ T → 3 ≤ (room A C p.2).card)
    {f : Slot → Point} (hf : Filling M A C T f) :
    ∃ g : Slot → Point, Filling M A C Q g := by
  classical
  generalize hn : (Q \ T).card = n
  induction n generalizing T f with
  | zero =>
    have he : Q \ T = ∅ := card_eq_zero.mp hn
    have hQT : Q ⊆ T := by
      intro p hp
      by_contra h
      have hm : p ∈ Q \ T := mem_sdiff.mpr ⟨hp,h⟩
      rw [he] at hm
      exact notMem_empty _ hm
    exact ⟨f, Subset.antisymm hT hQT ▸ hf⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < (Q \ T).card)
    obtain ⟨hpQ, hpT⟩ := mem_sdiff.mp hp
    have hv := (hQ.touches p hpQ).1
    have hdv : 8 ≤ degree M p.1 := mem_high.mp hv
    let R := T.filter fun q => q.1 = p.1
    let K := T.filter fun q => q.2 = p.2
    have hR : R.card + 1 ≤ degree M p.1 - 7 := by
      have hi : insert p R ⊆ Q.filter (fun q => q.1 = p.1) := by
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact mem_filter.mpr ⟨hpQ,rfl⟩
        · exact mem_filter.mpr ⟨hT (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
      have hh := card_le_card hi
      rw [card_insert_of_notMem (fun h => hpT (mem_filter.mp h).1),
        slot_filter_card Q p.1, hQ.row _ hv] at hh
      exact hh
    have hK : K.card ≤ 1 := by
      have hi : insert p K ⊆ Q.filter (fun q => q.2 = p.2) := by
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact mem_filter.mpr ⟨hpQ,rfl⟩
        · exact mem_filter.mpr ⟨hT (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
      have hh := card_le_card hi
      rw [card_insert_of_notMem (fun h => hpT (mem_filter.mp h).1)] at hh
      have := hQ.column p.2
      change K.card + 1 ≤ _ at hh
      omega
    let B := (R ∪ K).image f
    have hB : B.card ≤ R.card + K.card := card_image_le.trans (card_union_le _ _)
    have hroomp := hroom p hpQ hpT
    have hlt : B.card < (room A C p.2 ∩ neighbors M p.1).card := by
      by_cases he : degree M p.1 = 9
      · rw [inter_eq_left.mpr (room_neighbor (hsub _ hv) hA he)]
        omega
      · have hbig := room_neighbor_big (hsub _ hv) hA hdv hroomp
        have := hdeg p.1
        omega
    obtain ⟨y,hy,hyB⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hNew := filling_insert hpT hf hy (fun q hq he heq =>
      hyB (mem_image.mpr ⟨q, mem_union.mpr (he.elim
        (fun h => Or.inl (mem_filter.mpr ⟨hq,h.symm⟩))
        (fun h => Or.inr (mem_filter.mpr ⟨hq,h.symm⟩))), heq.symm⟩))
    have he : Q \ insert p T = (Q \ T).erase p := by
      ext q
      simp only [mem_sdiff, mem_insert, mem_erase]
      tauto
    have hcard : (Q \ insert p T).card = n := by rw [he, card_erase_of_mem hp, hn]; omega
    exact ih (insert_subset hpQ hT)
      (fun q hq hnq => hroom q hq (fun h => hnq (mem_insert_of_mem h))) hNew hcard

private def entry (p : Slot) (y : Point) : Entry := ({p.1, y}, p.2)

set_option maxHeartbeats 1000000 in
private lemma build_seed {M : Finset Block} {A : Block} {C : Assignment} {j : Fin 5}
    (h : Frame M A C j) (hV : high M ⊆ A) (hdeg : ∀ v, degree M v ≤ 9)
    {Q : Finset Slot} (hQ : Layout M j Q) {f : Slot → Point}
    (hf : Filling M A C Q f) :
    ∃ C₀ : Assignment, valid M C₀ ∧ large M ⊆ C₀.image Prod.fst ∧
      (∀ v, rd M C₀ v ≤ 7) ∧ Separated M C₀ := by
  let E := Q.image (fun p => entry p (f p))
  let D := C ∪ E
  have hb (p) (hp : p ∈ Q) : (entry p (f p)).1.card = 2 ∧
      (entry p (f p)).1 ∈ M :=
    let hh := mem_filter.mp (mem_inter.mp (hf.allowed p hp)).2
    ⟨card_pair hh.2.1, hh.2.2⟩
  have hx (p) (hp : p ∈ Q) : p.1 ∈ A ∧ f p ∉ A :=
    ⟨hV (hQ.touches p hp).1, (mem_sdiff.mp (mem_sdiff.mp
      (mem_inter.mp (hf.allowed p hp)).1).1).2⟩
  have hPC (p) (hp : p ∈ Q) (q) (hq : q ∈ C) :
      (entry p (f p)).1 ≠ q.1 ∧ ((entry p (f p)).2 = q.2 →
        Disjoint (entry p (f p)).1 q.1) := by
    refine ⟨fun he => by have e := congrArg Finset.card he; rw [(hb _ hp).1, h.triples _ hq] at e; omega, ?_⟩
    intro hc
    rw [disjoint_left]
    intro v hv hvq
    simp only [entry, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact (hQ.touches _ hp).2 (hc.trans (congrArg Prod.snd
        (h.unique _ (hQ.touches _ hp).1 q hq hvq)))
    · have hcv : f p ∈ cover C p.2 :=
        mem_cover.mpr ⟨q, big_mem.mpr ⟨hq, hc.symm, by rw [h.triples _ hq]⟩, hvq⟩
      exact (mem_sdiff.mp (mem_inter.mp (hf.allowed p hp)).1).2 hcv
  have hPP (p) (hp : p ∈ Q) (q) (hq : q ∈ Q) (hne : p ≠ q) :
      (entry p (f p)).1 ≠ (entry q (f q)).1 ∧
      ((entry p (f p)).2 = (entry q (f q)).2 →
        Disjoint (entry p (f p)).1 (entry q (f q)).1) := by
    have hcross₁ : p.1 ≠ f q := fun he => (hx q hq).2 (he ▸ (hx p hp).1)
    have hcross₂ : q.1 ≠ f p := fun he => (hx p hp).2 (he ▸ (hx q hq).1)
    constructor
    · intro he
      change ({p.1, f p} : Block) = {q.1, f q} at he
      have hm : p.1 ∈ ({q.1,f q} : Block) := he ▸ mem_insert_self _ _
      have hne' : p.1 = q.1 := (show p.1 = q.1 ∨ p.1 = f q by simpa only [mem_insert, mem_singleton] using hm).resolve_right hcross₁
      have hm : f p ∈ ({q.1,f q} : Block) := he ▸ mem_insert_of_mem (mem_singleton_self _)
      have hf' : f p = f q := (show f p = q.1 ∨ f p = f q by simpa only [mem_insert, mem_singleton] using hm).resolve_left hcross₂.symm
      exact hf.distinct p hp q hq hne (Or.inl hne') hf'
    · intro hc
      have hneq₁ : p.1 ≠ q.1 := fun he => hne (Prod.ext he hc)
      have hneq₂ := hf.distinct p hp q hq hne (Or.inr hc)
      rw [disjoint_left]
      simp only [entry, mem_insert, mem_singleton]
      intro v hv hw
      rcases hv with rfl | rfl
      · exact hw.elim hneq₁ hcross₁
      · exact hw.elim hcross₂.symm hneq₂
  have hD : valid M D := by
    constructor
    · intro p hp
      rcases mem_union.mp hp with hp | hp
      · exact h.valid.1 p hp
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
        exact (hb a ha).2
    · intro p hp q hq hne
      rcases mem_union.mp hp with hp | hp <;> rcases mem_union.mp hq with hq | hq
      · exact h.valid.2 p hp q hq hne
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp hq
        exact ⟨(hPC a ha p hp).1.symm, fun hh => ((hPC a ha p hp).2 hh.symm).symm⟩
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
        exact hPC a ha q hq
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hq
        exact hPP a ha b hb (fun e => hne (congrArg (fun p => entry p (f p)) e))
  have hentry {x i} (hm : i ∈ slotRow Q x) :
      entry (x,i) (f (x,i)) ∈ D ∧ (entry (x,i) (f (x,i))).1.card = 2 ∧
        x ∈ (entry (x,i) (f (x,i))).1 ∧ (entry (x,i) (f (x,i))).1 ∈ M := by
    have hp := slot_mem.mp hm
    exact ⟨mem_union_right _ (mem_image_of_mem _ hp), (hb _ hp).1, mem_insert_self _ _, (hb _ hp).2⟩
  refine ⟨D, hD, h.covers.trans (image_subset_image subset_union_left), ?_, ?_⟩
  · apply finish_degrees hdeg
    · intro v hv
      have hq := hQ.row v hv
      have hv8 := mem_high.mp hv
      obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (slotRow Q v).card)
      exact ⟨_, hentry hi⟩
    · intro v hv
      have hq := hQ.row v (mem_high.mpr (by omega))
      obtain ⟨i,k,hik,hEq⟩ := card_eq_two.mp (by omega : (slotRow Q v).card = 2)
      have hi : i ∈ slotRow Q v := hEq.symm ▸ mem_insert_self _ _
      have hk : k ∈ slotRow Q v := hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      obtain ⟨hiC, hi2⟩ := hentry hi
      obtain ⟨hkC, hk2⟩ := hentry hk
      have hn : (v,i) ≠ (v,k) := fun e => hik (congrArg Prod.snd e)
      exact ⟨_, hiC, _, hkC, (hPP _ (slot_mem.mp hi) _ (slot_mem.mp hk) hn).1, hi2, hk2⟩
  · intro x y hx9 hy9 hxy
    have hnj (v) : j ∉ slotRow Q v := fun hj => (hQ.touches _ (slot_mem.mp hj)).2 rfl
    have hc (v) (hv9 : degree M v = 9) : (insert j (slotRow Q v)).card = 3 := by
      rw [card_insert_of_notMem (hnj v), hQ.row v (mem_high.mpr (by omega)), hv9]
    have huse (v) (hv9 : degree M v = 9) : insert j (slotRow Q v) ⊆ used D v := by
      intro i hi
      rcases mem_insert.mp hi with he | hi
      · subst i
        exact mem_image.mpr ⟨(A,j), mem_filter.mpr
          ⟨mem_union_left _ h.central, hV (mem_high.mpr (by omega))⟩, rfl⟩
      · obtain ⟨hp, _, hv, _⟩ := hentry hi
        exact mem_image.mpr ⟨_, mem_filter.mpr ⟨hp,hv⟩,rfl⟩
    refine ⟨_, _, hc x hx9, hc y hy9, ?_, huse x hx9, huse y hy9⟩
    intro he
    apply hQ.distinguish x y hx9 hy9 hxy
    have hh := congrArg (Finset.erase · j) he
    rwa [erase_insert (hnj x), erase_insert (hnj y)] at hh

private lemma color_membership {A : Block} {C : Assignment} {j i : Fin 5} :
    i ∈ openColors A C j ↔ i ≠ j ∧ (room A C i).Nonempty := by
  simp [openColors, colors]

private lemma move_blocked {M : Finset Block} {A : Block} {C : Assignment} {j i : Fin 5}
    (h : Frame M A C j) (hne : (high M).Nonempty) (hij : i ≠ j)
    (hr : room A C i = ∅) :
    Frame M A (C.image (shifted {(A,j)} j i)) i := by
  apply shift_frame h (mem_singleton_self _)
  intro p hp q hq _ he
  obtain rfl := mem_singleton.mp hp
  have hqi : q.2 = i := by simpa using he.symm
  have hsub : q.1 ⊆ cover C i := fun v hv =>
    mem_cover.mpr ⟨q, big_mem.mpr ⟨hq,hqi,by rw [h.triples _ hq]⟩, hv⟩
  exact (empty_disjoint h hne hij hr).mono subset_rfl hsub

private lemma shifted_open {A : Block} {C S : Assignment} {j i : Fin 5}
    (hij : i ≠ j) (hS : ∀ p ∈ S, p.2 = i ∨ p.2 = j)
    (hj : (room A (C.image (shifted S j i)) j).Nonempty) :
    ((openColors A C j).erase i).card + 1 ≤
      (openColors A (C.image (shifted S j i)) i).card := by
  have hsub : insert j ((openColors A C j).erase i) ⊆
      openColors A (C.image (shifted S j i)) i := by
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact color_membership.mpr ⟨hij.symm,hj⟩
    · obtain ⟨hki, hk⟩ := mem_erase.mp hk
      obtain ⟨hkj, hne⟩ := color_membership.mp hk
      exact color_membership.mpr ⟨hki, by
        simpa only [room, cover, shift_other_eq hki hkj hS] using hne⟩
  have hle := card_le_card hsub
  rw [card_insert_of_notMem (fun h => (color_membership.mp (mem_erase.mp h).2).1 rfl)] at hle
  exact hle

private lemma mass_lower_sum {C : Assignment} {N : Block} {J : Finset (Fin 5)}
    {m : ℕ} (h : ∀ i ∈ J, m ≤ pairMass N (big C i)) :
    m * J.card ≤ ∑ i ∈ J, pairMass N (big C i) := by
  simpa [Nat.mul_comm] using sum_le_sum (f := fun _ => m) h

private lemma other_mass_outside {M : Finset Block} {A : Block} {C : Assignment} {j : Fin 5}
    (h : Frame M A C j) :
    pairMass (outside A) ((big C j).erase (A,j)) = 3 * ((big C j).erase (A,j)).card := by
  unfold pairMass
  have hm (p : Entry) (hp : p ∈ (big C j).erase (A,j)) :
      (nPts (outside A) p).choose 2 = 3 := by
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    rw [nPts, inter_eq_left.mpr (other_big h hp hne), h.triples _ (big_mem.mp hp).1]
    decide
  rw [sum_congr rfl hm, sum_const, smul_eq_mul, Nat.mul_comm]

private lemma no_good_old_small {L M : Finset Block} {A : Block} {C : Assignment} {j : Fin 5}
    (h : Frame M A C j) (hML : M ⊆ L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hne : (high M).Nonempty) (hV : high M ⊆ A) (hV2 : 2 ≤ (high M).card)
    (hbad : ∀ i ∈ colors j, (room A C i).card < 3) :
    ((big C j).erase (A,j)).card ≤ 2 := by
  have hm := extra_mass h hML hlin (N := outside A)
    (D := (big C j).erase (A,j)) (erase_subset _ _)
  rw [outside_card (h.triples _ h.central), other_mass_outside h] at hm
  rw [show Nat.choose 9 2 = 36 by decide] at hm
  have hl (i) (hi : i ∈ colors j) : 7 ≤ pairMass (outside A) (big C i) := by
    have hij := (mem_erase.mp hi).1
    have hh := (room_card_or_small h hne hij).resolve_left (by have := hbad i hi; omega)
    have hbound := heavy_room_bound h hV hij hh
    have hc := lane_cover_lower (A := A) (C := C) (i := i) (N := outside A) subset_rfl
    rw [outside_card (h.triples _ h.central)] at hc
    have hd := lane_lower (N := outside A) h i
    rw [hh] at hd
    omega
  have hs := mass_lower_sum hl
  rw [card_colors] at hs
  omega

private lemma single_room_mass {L M : Finset Block} {A : Block} {C : Assignment}
    {j : Fin 5} {y : Point} (h : Frame M A C j) (hML : M ⊆ L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hne : (high M).Nonempty) (hy : y ∈ outside A)
    {J : Finset (Fin 5)} (hJ : J ⊆ colors j)
    (hr : ∀ i ∈ J, room A C i ⊆ {y}) :
    7 * J.card ≤ ∑ i ∈ J, pairMass ((outside A).erase y) (big C i) := by
  apply mass_lower_sum
  intro i hi
  have hij := (mem_erase.mp (hJ hi)).1
  have hsub := hr i hi
  have hs := card_le_card hsub
  rw [card_singleton] at hs
  have hh := (room_card_or_small h hne hij).resolve_left (by omega)
  let N := (outside A).erase y
  have hNc : N.card = 8 := by
    dsimp only [N]
    rw [card_erase_of_mem hy, outside_card (h.triples _ h.central)]
  have hNs : N ⊆ cover C i := by
    intro v hv
    obtain ⟨hvy, hva⟩ := mem_erase.mp hv
    by_contra hh
    exact hvy (mem_singleton.mp (hsub (mem_sdiff.mpr ⟨hva,hh⟩)))
  have hd := lane_lower (N := N) h i
  rw [hh, inter_eq_right.mpr hNs, hNc] at hd
  change 7 ≤ pairMass N (big C i)
  omega

private lemma leftover_mass {L M : Finset Block} {A N : Block} {C : Assignment}
    {j : Fin 5} (h : Frame M A C j) (hML : M ⊆ L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {p : Entry} (hp : p ∈ big C j) :
    (∑ i ∈ colors j, pairMass N (big C i)) + (nPts N p).choose 2 ≤ N.card.choose 2 := by
  have hm := extra_mass h hML hlin (N := N) (D := {p}) (singleton_subset_iff.mpr hp)
  simpa [pairMass] using hm

private lemma on_erase_at_least_two {M : Finset Block} {A : Block} {C : Assignment}
    {j : Fin 5} (h : Frame M A C j) {y : Point} {p : Entry} (hp : p ∈ big C j)
    (hne : p ≠ (A,j)) :
    2 ≤ nPts ((outside A).erase y) p := by
  have hsub := other_big h hp hne
  have he : p.1 ∩ (outside A).erase y = p.1.erase y := by
    ext x
    simp only [mem_inter, mem_erase]
    constructor
    · exact fun h => ⟨h.2.1,h.1⟩
    · exact fun h => ⟨h.2,h.1,hsub h.2⟩
  rw [nPts, he]
  have hc := h.triples _ (big_mem.mp hp).1
  by_cases hy : y ∈ p.1
  · rw [card_erase_of_mem hy, hc]
  · rw [erase_eq_of_notMem hy, hc]
    decide

private lemma singleton_all_move {L M : Finset Block} {A : Block} {C : Assignment}
    {j : Fin 5} (h : Frame M A C j) (hML : M ⊆ L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hfull : ∀ v : Point, ∃ p ∈ C, v ∈ p.1)
    (hne : (high M).Nonempty) {y : Point} (hy : y ∈ outside A)
    (hr : ∀ i ∈ colors j, room A C i ⊆ {y})
    (hopen₀ : (openColors A C j).Nonempty) :
    ∃ D k, Frame M A D k ∧ (openColors A D k).Nonempty ∧
      ∃ i ∈ openColors A D k, 3 ≤ (room A D i).card ∧
        ∃ l ∈ openColors A D k, l ≠ i := by
  have hm := single_room_mass h hML hlin hne hy (J := colors j) subset_rfl hr
  rw [card_colors] at hm
  let N := (outside A).erase y
  have hNc : N.card = 8 := by
    dsimp only [N]
    rw [card_erase_of_mem hy, outside_card (h.triples _ h.central)]
  have hno (p : Entry) (hp : p ∈ big C j) : p = (A,j) := by
    by_contra hpne
    have hbound := leftover_mass h hML hlin (N := N) hp
    rw [hNc, show Nat.choose 8 2 = 28 by decide] at hbound
    have h2 := on_erase_at_least_two h (y := y) hp hpne
    have h3 : nPts N p ≤ 3 :=
      (card_le_card inter_subset_left).trans_eq (h.triples _ (big_mem.mp hp).1)
    change 2 ≤ nPts N p at h2
    change 7 * 4 ≤ ∑ i ∈ colors j, pairMass N (big C i) at hm
    interval_cases nPts N p <;> norm_num [Nat.choose] at hbound <;> omega
  obtain ⟨p,hp,hyp⟩ := hfull y
  have h3 : 3 ≤ p.1.card := by rw [h.triples _ hp]
  let i := p.2
  have hi : i ≠ j := by
    intro he
    have hpa := hno p (big_mem.mpr ⟨hp,he,h3⟩)
    rw [hpa] at hyp
    exact (mem_sdiff.mp hy).2 hyp
  have hyi : y ∈ cover C i := mem_cover.mpr ⟨p,big_mem.mpr ⟨hp,rfl,h3⟩,hyp⟩
  have hiR : room A C i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain rfl := mem_singleton.mp (hr i (mem_erase.mpr ⟨hi,mem_univ _⟩) hw)
    exact (mem_sdiff.mp hw).2 hyi
  let D := C.image (shifted {(A,j)} j i)
  have hD := move_blocked h hne hi hiR
  have hsmall : (big D j).card ≤ 2 := by
    have hE : (big C j).erase (A,j) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun p hp => (mem_erase.mp hp).1 (hno _ (mem_erase.mp hp).2)
    have hh := card_le_card (after_move_big (C := C) (A := A) hi)
    rw [hE, card_empty] at hh
    exact hh.trans (by decide)
  have hgood : 3 ≤ (room A D j).card := room_big_of_card hD hsmall
  have hjD : (room A D j).Nonempty := card_pos.mp (by omega)
  have hopen := shifted_open (C := C) (A := A) (S := {(A,j)}) hi
    (fun q hq => Or.inr (by rw [mem_singleton.mp hq])) hjD
  have hj : j ∈ openColors A D i := color_membership.mpr ⟨hi.symm,hjD⟩
  refine ⟨D,i,hD, ⟨j,hj⟩, j,hj,hgood, ?_⟩
  -- Any previously open color is distinct from the new center color.
  have he : (openColors A C j).erase i = openColors A C j :=
    erase_eq_of_notMem (fun hx => (color_membership.mp hx).2.ne_empty hiR)
  rw [he] at hopen
  change _ ≤ (openColors A D i).card at hopen
  have hpos := card_pos.mpr hopen₀
  have hh : ({j} : Finset (Fin 5)).card < (openColors A D i).card := by simp; omega
  obtain ⟨k,hk,hkj⟩ := exists_mem_notMem_of_card_lt_card hh
  exact ⟨k,hk,fun he => hkj (mem_singleton.mpr he)⟩

private lemma repeated_mass_small {L M : Finset Block} {A : Block} {C : Assignment}
    {j : Fin 5} (h : Frame M A C j) (hML : M ⊆ L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hne : (high M).Nonempty) (hV : high M ⊆ A) (hV2 : (high M).card = 2)
    (hbad : ∀ i ∈ colors j, (room A C i).card < 3)
    {y : Point} (hy : y ∈ outside A) {J : Finset (Fin 5)} (hJ : J ⊆ colors j)
    (hJ3 : 3 ≤ J.card) (hr : ∀ i ∈ J, room A C i = {y}) :
    ∀ p ∈ (big C j).erase (A,j), y ∈ p.1 := by
  let N := (outside A).erase y
  have hNc : N.card = 8 := by
    dsimp only [N]
    rw [card_erase_of_mem hy, outside_card (h.triples _ h.central)]
  have hmass (i) (hi : i ∈ colors j) : 5 + (if i ∈ J then 2 else 0) ≤
      pairMass N (big C i) := by
    have hij := (mem_erase.mp hi).1
    have hh := (room_card_or_small h hne hij).resolve_left (by have := hbad i hi; omega)
    have hbound := heavy_room_bound h hV hij hh
    have hc := lane_cover_lower (A := A) (C := C) (i := i) (N := N) (erase_subset _ _)
    rw [hNc] at hc
    have hd := lane_lower (N := N) h i
    rw [hh] at hd
    split_ifs with hiJ
    · have hS : N ⊆ cover C i := by
        intro w hw
        obtain ⟨hwy,hwO⟩ := mem_erase.mp hw
        by_contra hn
        have hmem : w ∈ room A C i := mem_sdiff.mpr ⟨hwO,hn⟩
        rw [hr i hiJ] at hmem
        exact hwy (mem_singleton.mp hmem)
      rw [inter_eq_right.mpr hS, hNc] at hd
      omega
    · omega
  have hsum := sum_le_sum hmass
  rw [sum_add_distrib, sum_const, smul_eq_mul, card_colors, ← sum_filter, sum_const, smul_eq_mul] at hsum
  have he' : (colors j).filter (fun i => i ∈ J) = J := by
    ext i
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hJ h,h⟩⟩
  rw [he'] at hsum
  intro p hp
  obtain ⟨hpne,hp⟩ := mem_erase.mp hp
  by_contra hyn
  have hN : p.1 ⊆ N := fun w hw =>
    mem_erase.mpr ⟨fun he => hyn (he ▸ hw), other_big h hp hpne hw⟩
  have hbound := leftover_mass h hML hlin (N := N) hp
  rw [nPts, inter_eq_left.mpr hN, h.triples _ (big_mem.mp hp).1, hNc] at hbound
  rw [show Nat.choose 3 2 = 3 by decide, show Nat.choose 8 2 = 28 by decide] at hbound
  omega

private lemma swap_repeated {L M : Finset Block} {A : Block} {C : Assignment}
    {j : Fin 5} (h : Frame M A C j) (hML : M ⊆ L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hne : (high M).Nonempty) (hV : high M ⊆ A) (hV2 : (high M).card = 2)
    (hbad : ∀ i ∈ colors j, (room A C i).card < 3)
    {y : Point} (hy : y ∈ outside A) {J : Finset (Fin 5)} (hJ : J ⊆ colors j)
    (hJ3 : 3 ≤ J.card) (hr : ∀ i ∈ J, room A C i = {y})
    (hopen : 3 ≤ (openColors A C j).card) :
    ∃ D k, Frame M A D k ∧ 3 ≤ (openColors A D k).card ∧
      ∃ i ∈ openColors A D k, 3 ≤ (room A D i).card := by
  let E := (big C j).erase (A,j)
  have hE := repeated_mass_small h hML hlin hne hV hV2 hbad hy hJ hJ3 hr
  have hEs : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    by_contra hn
    have hp' := big_mem.mp (mem_erase.mp hp).2
    have hq' := big_mem.mp (mem_erase.mp hq).2
    exact (disjoint_left.mp ((h.valid.2 p hp'.1 q hq'.1 hn).2
      (hp'.2.1.trans hq'.2.1.symm))) (hE p hp) (hE q hq)
  let collide (i : Fin 5) := (big C i).filter (fun p => ¬ Disjoint A p.1)
  have hAc : A.card = 3 := h.triples _ h.central
  have hAz : (A \ high M).card = 1 := by
    have hc := card_sdiff_add_card_inter A (high M)
    rw [inter_eq_right.mpr hV, hV2, hAc] at hc
    omega
  obtain ⟨z,hz⟩ := card_eq_one.mp hAz
  have hzmem (i) (hi : i ∈ J) (p) (hp : p ∈ collide i) : z ∈ p.1 := by
    obtain ⟨hp,hdis⟩ := mem_filter.mp hp
    rw [disjoint_left] at hdis
    push Not at hdis
    obtain ⟨v,hvA,hvp⟩ := hdis
    have hi' := (mem_erase.mp (hJ hi)).1
    have hvh : v ∉ high M := fun hv =>
      (disjoint_left.mp (room_avoids_high h hi'))
        (mem_cover.mpr ⟨p,hp,hvp⟩) hv
    have hv : v ∈ A \ high M := mem_sdiff.mpr ⟨hvA,hvh⟩
    rw [hz] at hv
    exact mem_singleton.mp hv ▸ hvp
  have hex : ∃ i ∈ J, ∀ p ∈ collide i, ∀ q ∈ E, Disjoint p.1 q.1 := by
    by_contra! hn
    choose p hp q hq hv using hn
    have hpoint (i : ↑J) : ∃ w, w ∈ (p i i.2).1 ∧ w ∈ (q i i.2).1 := by
      have hh := hv i i.2
      rw [disjoint_left] at hh
      push Not at hh
      exact hh
    choose w hw₁ hw₂ using hpoint
    obtain ⟨i₀,hi₀⟩ := card_pos.mp (by omega : 0 < J.card)
    let q₀ := q i₀ hi₀
    have hq₀ : q₀ ∈ E := hq i₀ hi₀
    have hqeq (i : ↑J) : q i i.2 = q₀ :=
      card_le_one.mp hEs _ (hq i i.2) _ hq₀
    have hw (i : ↑J) : w i ∈ q₀.1.erase y := by
      have hq' := hw₂ i
      rw [hqeq i] at hq'
      refine mem_erase.mpr ⟨fun hwy => ?_, hq'⟩
      have hroom : y ∈ room A C i := by rw [hr i i.2]; exact mem_singleton_self _
      exact (mem_sdiff.mp hroom).2
        (mem_cover.mpr ⟨p i i.2, (mem_filter.mp (hp i i.2)).1, hwy ▸ hw₁ i⟩)
    have hinj : Set.InjOn w (J.attach : Set ↑J) := by
      intro i _ k _ he
      apply Subtype.ext
      by_contra hik
      let a := p i i.2
      let b := p k k.2
      have ha := big_mem.mp (mem_filter.mp (hp i i.2)).1
      have hb := big_mem.mp (mem_filter.mp (hp k k.2)).1
      have hab : a ≠ b := fun hh => hik (ha.2.1.symm.trans ((congrArg Prod.snd hh).trans hb.2.1))
      have hL := hlin _ (hML (h.valid.1 _ ha.1)) _ (hML (h.valid.1 _ hb.1))
        (h.valid.2 _ ha.1 _ hb.1 hab).1
      have hzA : z ∈ A := by
        have hm : z ∈ A \ high M := hz.symm ▸ mem_singleton_self _
        exact (mem_sdiff.mp hm).1
      have hnz : z ≠ w i := fun he => (mem_sdiff.mp
        (other_big h (mem_erase.mp hq₀).2 (mem_erase.mp hq₀).1
          (mem_of_mem_erase (hw i)))).2 (he ▸ hzA)
      have hsub : ({z,w i} : Block) ⊆ a.1 ∩ b.1 := by
        apply insert_subset_iff.mpr
        exact ⟨mem_inter.mpr ⟨hzmem i i.2 a (hp i i.2), hzmem k k.2 b (hp k k.2)⟩,
          singleton_subset_iff.mpr (mem_inter.mpr ⟨hw₁ i, he.symm ▸ hw₁ k⟩)⟩
      have hh := card_le_card hsub
      rw [card_pair hnz] at hh
      change (a.1 ∩ b.1).card ≤ 1 at hL
      omega
    have hsub : J.attach.image w ⊆ q₀.1.erase y := by
      intro v hm
      obtain ⟨i,_,rfl⟩ := mem_image.mp hm
      exact hw i
    have hcard := card_le_card hsub
    rw [card_image_of_injOn hinj, card_attach, card_erase_of_mem (hE q₀ hq₀),
      h.triples _ (big_mem.mp (mem_erase.mp hq₀).2).1] at hcard
    omega
  obtain ⟨i,hi,hsafe⟩ := hex
  have hij := (mem_erase.mp (hJ hi)).1
  have hcoll : (collide i).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    by_contra hn
    have hp' := big_mem.mp (mem_filter.mp hp).1
    have hq' := big_mem.mp (mem_filter.mp hq).1
    exact (disjoint_left.mp ((h.valid.2 p hp'.1 q hq'.1 hn).2
      (hp'.2.1.trans hq'.2.1.symm))) (hzmem i hi p hp) (hzmem i hi q hq)
  let S := insert (A,j) (collide i)
  have hS (p) (hp : p ∈ S) : p.2 = i ∨ p.2 = j := by
    rcases mem_insert.mp hp with rfl | hp
    · exact Or.inr rfl
    · exact Or.inl (big_mem.mp (mem_filter.mp hp).1).2.1
  let D := C.image (shifted S j i)
  have hD : Frame M A D i := by
    apply shift_frame h (mem_insert_self _ _)
    intro p hp q hq hqS he
    rcases mem_insert.mp hp with rfl | hp
    · have hqi : q.2 = i := by simpa using he.symm
      by_contra hn
      exact hqS (mem_insert_of_mem (mem_filter.mpr
        ⟨big_mem.mpr ⟨hq,hqi,by rw [h.triples _ hq]⟩,hn⟩))
    · have hpi := (big_mem.mp (mem_filter.mp hp).1).2.1
      have hqj : q.2 = j := by simpa [hpi] using he.symm
      exact hsafe p hp q (mem_erase.mpr ⟨fun hh => hqS (hh.symm ▸ mem_insert_self _ _),
        big_mem.mpr ⟨hq,hqj,by rw [h.triples _ hq]⟩⟩)
  have hDsmall : (big D j).card ≤ 2 := by
    have hsub : big D j ⊆ (E ∪ collide i).image (shifted S j i) := by
      intro p hp
      obtain ⟨hp,hpj,_⟩ := big_mem.mp hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      refine mem_image_of_mem _ ?_
      by_cases hqS : q ∈ S
      · rcases mem_insert.mp hqS with rfl | hqS
        · exact (hij (by simpa [shifted, S] using hpj)).elim
        · exact mem_union_right _ hqS
      · have hqj : q.2 = j := by simpa [shifted,hqS] using hpj
        exact mem_union_left _ (mem_erase.mpr
          ⟨fun hh => hqS (hh.symm ▸ mem_insert_self _ _),
            big_mem.mpr ⟨hq,hqj,by rw [h.triples _ hq]⟩⟩)
    have hle := card_le_card hsub
    have him := card_image_le (s := E ∪ collide i) (f := shifted S j i)
    have hu := card_union_le E (collide i)
    omega
  have hgood := room_big_of_card hD hDsmall
  have hopenD : (room A D j).Nonempty := card_pos.mp (by omega)
  have hcount := shifted_open hij hS hopenD
  have hiopen : i ∈ openColors A C j :=
    color_membership.mpr ⟨hij,by rw [hr i hi]; exact singleton_nonempty _⟩
  rw [card_erase_of_mem hiopen] at hcount
  change _ ≤ (openColors A D i).card at hcount
  exact ⟨D,i,hD,by omega,j,color_membership.mpr ⟨hij.symm,hopenD⟩,hgood⟩

private def slots (M : Finset Block) (r : Point → Finset (Fin 5)) : Finset Slot :=
  (high M).biUnion fun x => (r x).image (fun i => (x,i))

private lemma mem_slots {M : Finset Block} {r : Point → Finset (Fin 5)} {p : Slot} :
    p ∈ slots M r ↔ p.1 ∈ high M ∧ p.2 ∈ r p.1 := by
  rcases p with ⟨v,i⟩
  simp only [slots, mem_biUnion, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨x,hx,k,hk,rfl,rfl⟩
    exact ⟨hx,hk⟩
  · rintro ⟨hx,hi⟩
    exact ⟨v,hx,i,hi,rfl,rfl⟩

private lemma slots_row {M : Finset Block} (r : Point → Finset (Fin 5))
    {x : Point} (hx : x ∈ high M) : slotRow (slots M r) x = r x := by
  ext i
  rw [slot_mem, mem_slots]
  simp [hx]

private lemma slots_col (M : Finset Block) (r : Point → Finset (Fin 5)) (i : Fin 5) :
    ((slots M r).filter (fun p => p.2 = i)).card =
      ((high M).filter (fun x => i ∈ r x)).card := by
  refine card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hm,rfl⟩ := mem_filter.mp hp
    exact mem_filter.mpr (mem_slots.mp hm)
  · intro p hp q hq he
    exact Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  · intro x hx
    exact ⟨(x,i),mem_filter.mpr ⟨mem_slots.mpr (mem_filter.mp hx),rfl⟩,rfl⟩

private lemma make_layout {M : Finset Block} {j : Fin 5} (r : Point → Finset (Fin 5))
    (hnj : ∀ x ∈ high M, j ∉ r x)
    (hrow : ∀ x ∈ high M, (r x).card = degree M x - 7)
    (hcol : ∀ i, ((high M).filter (fun x => i ∈ r x)).card ≤ 2)
    (hsep : ∀ x y, degree M x = 9 → degree M y = 9 → x ≠ y → r x ≠ r y) :
    Layout M j (slots M r) := by
  refine ⟨?_, ?_, fun i => (slots_col M r i).trans_le (hcol i), ?_⟩
  · intro p hp
    obtain ⟨hv,hi⟩ := mem_slots.mp hp
    exact ⟨hv,fun he => hnj _ hv (he ▸ hi)⟩
  · exact fun x hx => (congrArg Finset.card (slots_row r hx)).trans (hrow x hx)
  · intro x y hx hy hxy
    rw [slots_row r (mem_high.mpr (by omega)), slots_row r (mem_high.mpr (by omega : 8 ≤ degree M y))]
    exact hsep x y hx hy hxy

private lemma build_from_layout {L M : Finset Block} {A : Block} {C : Assignment} {j : Fin 5}
    (h : Frame M A C j) (hV : high M ⊆ A) (hdeg : ∀ v, degree M v ≤ 9)
    (hML : M ⊆ L) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hA : A ∈ large L) {Q T : Finset Slot} (hQ : Layout M j Q) (hT : T ⊆ Q)
    {f : Slot → Point} (hf : Filling M A C T f)
    (hr : ∀ p ∈ Q, p ∉ T → 3 ≤ (room A C p.2).card) :
    ∃ C₀ : Assignment, valid M C₀ ∧ large M ⊆ C₀.image Prod.fst ∧
      (∀ v, rd M C₀ v ≤ 7) ∧ Separated M C₀ := by
  obtain ⟨g,hg⟩ := fill_remaining hQ hdeg (h.triples _ h.central)
    (fun v hv => neighbors_sub hML hlin hA (hV hv)) hT hr hf
  exact build_seed h hV hdeg hQ hg

private lemma exists_three_of_card {α : Type*} [DecidableEq α] {S : Finset α}
    (hS : 3 ≤ S.card) :
    ∃ i ∈ S, ∃ k ∈ S, ∃ l ∈ S, i ≠ k ∧ i ≠ l ∧ k ≠ l := by
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < S.card)
  have hcard := card_erase_of_mem hi
  obtain ⟨k,hk⟩ := card_pos.mp (by omega : 0 < (S.erase i).card)
  have hcard' := card_erase_of_mem hk
  obtain ⟨l,hl⟩ := card_pos.mp (by omega : 0 < ((S.erase i).erase k).card)
  exact ⟨i,hi,k,mem_of_mem_erase hk,l,mem_of_mem_erase (mem_of_mem_erase hl),
    (mem_erase.mp hk).1.symm,(mem_erase.mp (mem_of_mem_erase hl)).1.symm,(mem_erase.mp hl).1.symm⟩

private def Seed (M : Finset Block) : Prop :=
  ∃ C₀ : Assignment, valid M C₀ ∧ large M ⊆ C₀.image Prod.fst ∧
    (∀ v, rd M C₀ v ≤ 7) ∧ Separated M C₀

set_option maxHeartbeats 2000000 in
private lemma plan_three {L M : Finset Block} {A : Block} {C : Assignment} {j : Fin 5}
    (h : Frame M A C j) (hV : high M ⊆ A) (hdeg : ∀ v, degree M v ≤ 9)
    (hML : M ⊆ L) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hA : A ∈ large L) {x y z : Point} (hx : degree M x = 9)
    (hxyz : high M = {x,y,z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hopen : 3 ≤ (openColors A C j).card) : Seed M := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := exists_three_of_card hopen
  obtain ⟨haj,ha⟩ := color_membership.mp ha
  obtain ⟨hbj,hb⟩ := color_membership.mp hb
  obtain ⟨hcj,hc⟩ := color_membership.mp hc
  have hgood (i) (hij : i ≠ j) (hi : (room A C i).Nonempty) : 3 ≤ (room A C i).card := by
    have h3 : (high M).card = 3 := by
      rw [hxyz, card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
    have hv : (high M).Nonempty := ⟨x,mem_high.mpr (by omega)⟩
    rcases room_card_or_small h hv hij with hg | hs
    · exact hg
    have hroom := heavy_room_bound h hV hij hs
    have hpos := card_pos.mpr hi
    omega
  let r (v : Point) : Finset (Fin 5) :=
    if v = x then {a,b}
    else if v = y then if degree M y = 9 then {a,c} else {a}
    else if degree M z = 9 then {b,c} else {b}
  have rx : r x = {a,b} := by simp [r]
  have ry : r y = if degree M y = 9 then {a,c} else {a} := by simp [r,hxy.symm]
  have rz : r z = if degree M z = 9 then {b,c} else {b} := by simp [r,hxz.symm,hyz.symm]
  have hlist (v) (hv : v ∈ high M) : v = x ∨ v = y ∨ v = z := by
    simpa only [hxyz,mem_insert,mem_singleton] using hv
  have hs (v) (hv : v ∈ high M) {i} (hi : i ∈ r v) : i = a ∨ i = b ∨ i = c := by
    rcases hlist v hv with rfl | rfl | rfl
    · simp only [rx,mem_insert,mem_singleton] at hi
      exact hi.elim Or.inl (fun e => Or.inr (Or.inl e))
    · by_cases h : degree M v = 9 <;> simp [ry,h] at hi <;> tauto
    · by_cases h : degree M v = 9 <;> simp [rz,h] at hi <;> tauto
  have hQ : Layout M j (slots M r) := by
    apply make_layout r
    · exact fun v hv hi => (hs v hv hi).elim (fun e => haj e.symm) fun e =>
        e.elim (fun e => hbj e.symm) (fun e => hcj e.symm)
    · intro v hv
      have hv8 := mem_high.mp hv
      have hv9 := hdeg v
      rcases hlist v hv with rfl | rfl | rfl
      · rw [rx, card_pair hab, hx]
      · by_cases h : degree M v = 9 <;> simp [ry,h,card_pair hac] <;> omega
      · by_cases h : degree M v = 9 <;> simp [rz,h,card_pair hbc] <;> omega
    · intro i
      have hn (v) (hv : v ∈ high M) (hi : i ∉ r v) :
          ((high M).filter (fun x => i ∈ r x)).card ≤ 2 := by
        have hsub : (high M).filter (fun x => i ∈ r x) ⊆ (high M).erase v := by
          intro w hw
          exact mem_erase.mpr ⟨fun e => hi (e ▸ (mem_filter.mp hw).2), (mem_filter.mp hw).1⟩
        have hc := card_le_card hsub
        rw [card_erase_of_mem hv,hxyz,card_insert_of_notMem (by simp [hxy,hxz]),card_pair hyz] at hc
        simpa only [hxyz] using (show (({x,y,z} : Block).filter (fun x => i ∈ r x)).card ≤ 2 from by omega)
      by_cases ia : i = a
      · subst i
        apply hn z (by simp [hxyz])
        by_cases h : degree M z = 9 <;> simp [rz,h,hab,hac]
      by_cases ib : i = b
      · subst i
        apply hn y (by simp [hxyz])
        by_cases h : degree M y = 9 <;> simp [ry,h,hab.symm,hbc]
      apply hn x (by simp [hxyz])
      simp [rx,ia,ib]
    · intro v w hv hw hvw
      have e₁ : ({a,b} : Finset (Fin 5)) ≠ {a,c} := by
        intro he
        have hm : b ∈ ({a,c} : Finset (Fin 5)) := he ▸ mem_insert_of_mem (mem_singleton_self _)
        simp [hab.symm,hbc] at hm
      have e₂ : ({a,b} : Finset (Fin 5)) ≠ {b,c} := by
        intro he
        have hm : a ∈ ({b,c} : Finset (Fin 5)) := he ▸ mem_insert_self _ _
        simp [hab,hac] at hm
      have e₃ : ({a,c} : Finset (Fin 5)) ≠ {b,c} := by
        intro he
        have hm : a ∈ ({b,c} : Finset (Fin 5)) := he ▸ mem_insert_self _ _
        simp [hab,hac] at hm
      have hv' := hlist v (mem_high.mpr (by omega))
      have hw' := hlist w (mem_high.mpr (by omega))
      rcases hv' with ev | ev | ev <;> rcases hw' with ew | ew | ew <;> subst v <;> subst w
      all_goals first | contradiction | skip
      all_goals first
        | simpa only [rx,ry,rz,hv,hw,if_true] using e₁
        | simpa only [rx,ry,rz,hv,hw,if_true] using e₁.symm
        | simpa only [rx,ry,rz,hv,hw,if_true] using e₂
        | simpa only [rx,ry,rz,hv,hw,if_true] using e₂.symm
        | simpa only [rx,ry,rz,hv,hw,if_true] using e₃
        | simpa only [rx,ry,rz,hv,hw,if_true] using e₃.symm
  have hE : Filling M A C (∅ : Finset Slot) (fun _ => x) := by
    constructor <;> simp
  refine build_from_layout h hV hdeg hML hlin hA hQ (empty_subset _) hE ?_
  intro p hp _
  obtain ⟨hv,hi⟩ := mem_slots.mp hp
  rcases hs p.1 hv hi with e | e | e
  · rw [e]; exact hgood a haj ha
  · rw [e]; exact hgood b hbj hb
  · rw [e]; exact hgood c hcj hc

private lemma plan_one_direct {L M : Finset Block} {A : Block} {C : Assignment} {j : Fin 5}
    (h : Frame M A C j) (hV : high M ⊆ A) (hdeg : ∀ v, degree M v ≤ 9)
    (hML : M ⊆ L) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hA : A ∈ large L) {x : Point} (hx : degree M x = 9) (hVx : high M = {x})
    {i k : Fin 5} (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k)
    {y z : Point} (hy : y ∈ room A C i) (hz : z ∈ room A C k) (hyz : y ≠ z) : Seed M := by
  let Q : Finset Slot := {(x,i),(x,k)}
  have hxV : x ∈ high M := mem_high.mpr (by omega)
  have hQ : Layout M j Q := by
    constructor
    · intro p hp
      simp only [Q,mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨hxV,hij⟩
      · exact ⟨hxV,hkj⟩
    · intro v hv
      have he : v = x := by simpa [hVx] using hv
      subst v
      have he : slotRow Q x = {i,k} := by
        ext c
        simp [slot_mem,Q]
      rw [he,card_pair hik,hx]
    · intro c
      exact (card_le_card (filter_subset _ _)).trans (by
        dsimp only [Q]
        rw [card_pair (show (x,i) ≠ (x,k) from fun e => hik (congrArg Prod.snd e))])
    · intro a b ha hb hab
      have hva : a ∈ high M := mem_high.mpr (by omega)
      have hvb : b ∈ high M := mem_high.mpr (by omega)
      rw [hVx,mem_singleton] at hva hvb
      exact (hab (hva.trans hvb.symm)).elim
  let f (p : Slot) := if p.2 = i then y else z
  have hsub := neighbors_sub hML hlin hA (hV (mem_high.mpr (by omega : 8 ≤ degree M x)))
  have hf : Filling M A C Q f := by
    constructor
    · intro p hp
      simp only [Q,mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl
      · simpa [f] using mem_inter.mpr ⟨hy, room_neighbor hsub (h.triples _ h.central) hx hy⟩
      · simpa [f,hik.symm] using mem_inter.mpr ⟨hz, room_neighbor hsub (h.triples _ h.central) hx hz⟩
    · intro p hp q hq hne _
      simp only [Q,mem_insert,mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact (hne rfl).elim
      · simpa [f,hik.symm] using hyz
      · simpa [f,hik.symm] using hyz.symm
      · exact (hne rfl).elim
  exact build_seed h hV hdeg hQ hf

private lemma plan_one {L M : Finset Block} {A : Block} {C : Assignment} {j : Fin 5}
    (h : Frame M A C j) (hV : high M ⊆ A) (hdeg : ∀ v, degree M v ≤ 9)
    (hML : M ⊆ L) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hfull : ∀ v : Point, ∃ p ∈ C, v ∈ p.1)
    (hA : A ∈ large L) {x : Point} (hx : degree M x = 9) (hVx : high M = {x})
    (hopen : 3 ≤ (openColors A C j).card) : Seed M := by
  by_cases he : ∃ i ∈ openColors A C j, ∃ k ∈ openColors A C j, i ≠ k ∧
      ∃ y ∈ room A C i, ∃ z ∈ room A C k, y ≠ z
  · obtain ⟨i,hi,k,hk,hik,y,hy,z,hz,hyz⟩ := he
    exact plan_one_direct h hV hdeg hML hlin hA hx hVx
      (color_membership.mp hi).1 (color_membership.mp hk).1 hik hy hz hyz
  push Not at he
  obtain ⟨i,hi,k,hk,l,hl,hik,_,_⟩ := exists_three_of_card hopen
  obtain ⟨y,hy⟩ := (color_membership.mp hi).2
  obtain ⟨z,hz⟩ := (color_membership.mp hk).2
  have heq := he i hi k hk hik y hy z hz
  have hr (c) (hc : c ∈ colors j) : room A C c ⊆ {y} := by
    intro w hw
    have hoo := color_membership.mpr ⟨(mem_erase.mp hc).1,⟨w,hw⟩⟩
    apply mem_singleton.mpr
    by_cases hp : c = i
    · exact (he c hoo k hk (hp.trans_ne hik) w hw z hz).trans heq.symm
    · exact he c hoo i hi hp w hw y hy
  obtain ⟨D,k',hD,_,a,ha,hag,b,hb,hba⟩ := singleton_all_move h hML hlin hfull
    ⟨x,mem_high.mpr (by omega)⟩ (mem_sdiff.mp hy).1 hr ⟨i,hi⟩
  obtain ⟨v,hv⟩ := (color_membership.mp hb).2
  have hc : ({v} : Block).card < (room A D a).card := by rw [card_singleton]; omega
  obtain ⟨w,hw,hne⟩ := exists_mem_notMem_of_card_lt_card hc
  exact plan_one_direct hD hV hdeg hML hlin hA hx hVx
    (color_membership.mp ha).1 (color_membership.mp hb).1 hba.symm
    hw hv (fun e => hne (mem_singleton.mpr e))

private lemma two_layout {M : Finset Block} {j : Fin 5} {x y : Point} (hx : degree M x = 9)
    (hV : high M = {x,y}) (hxy : x ≠ y) (hdeg : ∀ v, degree M v ≤ 9)
    {a b c d : Fin 5} (haj : a ≠ j) (hbj : b ≠ j) (hcj : c ≠ j) (hdj : d ≠ j)
    (hab : a ≠ b) (hcd : c ≠ d) (hsep : ({a,b} : Finset (Fin 5)) ≠ {c,d}) :
    let r (v : Point) : Finset (Fin 5) :=
      if v = x then {a,b} else if degree M y = 9 then {c,d} else {c}
    Layout M j (slots M r) := by
  dsimp only
  let r (v : Point) : Finset (Fin 5) :=
    if v = x then {a,b} else if degree M y = 9 then {c,d} else {c}
  change Layout M j (slots M r)
  have rx : r x = {a,b} := by simp [r]
  have ry : r y = if degree M y = 9 then {c,d} else {c} := by simp [r,hxy.symm]
  apply make_layout r
  · intro v hv
    simp only [hV,mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl
    · simp [rx,haj.symm,hbj.symm]
    · by_cases h : degree M v = 9 <;> simp [ry,h,hcj.symm,hdj.symm]
  · intro v hv
    have hv8 := mem_high.mp hv
    have hv9 := hdeg v
    simp only [hV,mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl
    · rw [rx,card_pair hab,hx]
    · by_cases h : degree M v = 9 <;> simp [ry,h,card_pair hcd] <;> omega
  · intro i
    exact (card_le_card (filter_subset _ _)).trans (by rw [hV,card_pair hxy])
  · intro v w hv hw hvw
    have hvm : v ∈ high M := mem_high.mpr (by omega)
    have hwm : w ∈ high M := mem_high.mpr (by omega)
    simp only [hV,mem_insert,mem_singleton] at hvm hwm
    rcases hvm with rfl | rfl <;> rcases hwm with rfl | rfl
    · exact (hvw rfl).elim
    · simpa [rx,ry,hw] using hsep
    · simpa [rx,ry,hv] using hsep.symm
    · exact (hvw rfl).elim

set_option maxHeartbeats 1500000 in
private lemma plan_two_good {L M : Finset Block} {A : Block} {C : Assignment} {j : Fin 5}
    (h : Frame M A C j) (hV : high M ⊆ A) (hdeg : ∀ v, degree M v ≤ 9)
    (hML : M ⊆ L) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hA : A ∈ large L) {x y : Point} (hx : degree M x = 9)
    (hVxy : high M = {x,y}) (hxy : x ≠ y)
    (hopen : 3 ≤ (openColors A C j).card)
    {g : Fin 5} (hg : g ∈ openColors A C j) (hgood : 3 ≤ (room A C g).card) : Seed M := by
  have hc := card_erase_of_mem hg
  have hEcard : 2 ≤ ((openColors A C j).erase g).card := by omega
  obtain ⟨i,hiE,k,hkE,hik⟩ := one_lt_card.mp hEcard
  obtain ⟨hig,hi⟩ := mem_erase.mp hiE
  obtain ⟨hkg,hk⟩ := mem_erase.mp hkE
  obtain ⟨hij,hi⟩ := color_membership.mp hi
  obtain ⟨hkj,hk⟩ := color_membership.mp hk
  have hgj := (color_membership.mp hg).1
  obtain ⟨u,hu⟩ := hi
  obtain ⟨v,hv⟩ := hk
  have hxV : x ∈ high M := by rw [hVxy]; simp
  have hyV : y ∈ high M := by rw [hVxy]; simp
  have hs : ({i,g} : Finset (Fin 5)) ≠ {g,k} := by
    intro he
    have hm : i ∈ ({g,k} : Finset (Fin 5)) := he ▸ mem_insert_self _ _
    simp [hig,hik] at hm
  let r (w : Point) : Finset (Fin 5) := if w = x then {i,g} else if degree M y = 9 then {g,k} else {g}
  have hQ : Layout M j (slots M r) :=
    two_layout hx hVxy hxy hdeg hij hgj hgj hkj hig hkg.symm hs
  let T : Finset Slot := if degree M y = 9 then {(x,i),(y,k)} else {(x,i)}
  have hY : (y,k) ≠ (x,i) := fun e => hxy (congrArg Prod.fst e).symm
  let f (p : Slot) := if p.1 = x then u else v
  have ht (p) (hp : p ∈ T) : p = (x,i) ∨ p = (y,k) ∧ degree M y = 9 := by
    by_cases hh : degree M y = 9 <;> simp [T,hh] at hp <;> tauto
  have hT : T ⊆ slots M r := by
    intro p hp
    rcases ht p hp with rfl | ⟨rfl,hh⟩
    · exact mem_slots.mpr ⟨hxV,by simp [r]⟩
    · exact mem_slots.mpr ⟨hyV,by simp [r,hxy.symm,hh]⟩
  have hf : Filling M A C T f := by
    constructor
    · intro p hp
      rcases ht p hp with rfl | ⟨rfl,hh⟩
      · simpa [f] using (show u ∈ room A C i ∩ neighbors M x from mem_inter.mpr
          ⟨hu,room_neighbor (neighbors_sub hML hlin hA (hV hxV)) (h.triples _ h.central) hx hu⟩)
      · simpa [f,hxy.symm] using (show v ∈ room A C k ∩ neighbors M y from mem_inter.mpr
          ⟨hv,room_neighbor (neighbors_sub hML hlin hA (hV hyV)) (h.triples _ h.central) hh hv⟩)
    · intro p hp q hq hn he
      rcases ht p hp with rfl | ⟨rfl,_⟩ <;> rcases ht q hq with rfl | ⟨rfl,_⟩
      · exact (hn rfl).elim
      · exact (he.elim hxy hik).elim
      · exact (he.elim hxy.symm hik.symm).elim
      · exact (hn rfl).elim
  refine build_from_layout h hV hdeg hML hlin hA hQ hT hf ?_
  intro ⟨w,l⟩ hp hn
  obtain ⟨hw,hl⟩ := mem_slots.mp hp
  simp only [hVxy,mem_insert,mem_singleton] at hw
  have he : l = g := by
    rcases hw with rfl | rfl
    · have hli : l ≠ i := fun e => hn (by subst l; by_cases hh : degree M y = 9 <;> simp [T,hh])
      simpa [r,hli] using hl
    · by_cases hh : degree M w = 9
      · have hlk : l ≠ k := fun e => hn (by subst l; simp [T,hh])
        simpa [r,hxy.symm,hh,hlk] using hl
      · simpa [r,hxy.symm,hh] using hl
  simpa [he] using hgood

private lemma varied_colors {N : Finset (Fin 5)} {f : Fin 5 → Point} (hN : 3 ≤ N.card)
    (hv : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, a ≠ b → a ≠ c → b ≠ c →
      f a = f b → f a ≠ f c) :
    ∃ a ∈ N, ∃ b ∈ N, f a ≠ f b := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := exists_three_of_card hN
  by_cases he : f a = f b
  · exact ⟨a,ha,c,hc,hv a ha b hb c hc hab hac hbc he⟩
  · exact ⟨a,ha,b,hb,he⟩

private lemma split_colors {N : Finset (Fin 5)} {f : Fin 5 → Point} (hN : 4 ≤ N.card)
    (hv : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, a ≠ b → a ≠ c → b ≠ c →
      f a = f b → f a ≠ f c) :
    ∃ a ∈ N, ∃ b ∈ N, ∃ c ∈ N, ∃ d ∈ N, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧
      b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ f a ≠ f b ∧ f c ≠ f d := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := exists_three_of_card (by omega : 3 ≤ N.card)
  have hm : ({a,b,c} : Finset (Fin 5)).card < N.card := by
    rw [card_insert_of_notMem (by simp [hab,hac]),card_pair hbc]
    omega
  obtain ⟨d,hd,hdN⟩ := exists_mem_notMem_of_card_lt_card hm
  have had : a ≠ d := fun h => hdN (by simp [← h])
  have hbd : b ≠ d := fun h => hdN (by simp [← h])
  have hcd : c ≠ d := fun h => hdN (by simp [← h])
  by_cases eab : f a = f b
  · exact ⟨a,ha,c,hc,b,hb,d,hd,hac,hab,had,hbc.symm,hcd,hbd,
      hv a ha b hb c hc hab hac hbc eab,
      (fun h => hv a ha b hb d hd hab had hbd eab (eab.trans h))⟩
  by_cases ecd : f c = f d
  · exact ⟨a,ha,c,hc,b,hb,d,hd,hac,hab,had,hbc.symm,hcd,hbd,
      (hv c hc d hd a ha hcd hac.symm had.symm ecd).symm,
      (hv d hd c hc b hb hcd.symm hbd.symm hbc.symm ecd.symm).symm⟩
  · exact ⟨a,ha,b,hb,c,hc,d,hd,hab,hac,had,hbc,hbd,hcd,eab,ecd⟩

set_option maxHeartbeats 1600000 in
private lemma plan_two_fixed {L M : Finset Block} {A : Block} {C : Assignment} {j : Fin 5}
    (h : Frame M A C j) (hV : high M ⊆ A) (hdeg : ∀ v, degree M v ≤ 9)
    (hML : M ⊆ L) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hA : A ∈ large L) {x y : Point} (hx : degree M x = 9)
    (hVxy : high M = {x,y}) (hxy : x ≠ y)
    {a b c d : Fin 5} (haj : a ≠ j) (hbj : b ≠ j) (hcj : c ≠ j) (hdj : d ≠ j)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {f : Fin 5 → Point} (ha : f a ∈ room A C a) (hb : f b ∈ room A C b)
    (hc : f c ∈ room A C c ∩ neighbors M y)
    (hd : degree M y = 9 → f d ∈ room A C d)
    (hf₁ : f a ≠ f b) (hf₂ : degree M y = 9 → f c ≠ f d) : Seed M := by
  have hxV : x ∈ high M := by simp [hVxy]
  have hyV : y ∈ high M := by simp [hVxy]
  have hn (v) (hv : v ∈ high M) (hv9 : degree M v = 9) (i) :
      room A C i ⊆ neighbors M v :=
    room_neighbor (neighbors_sub hML hlin hA (hV hv)) (h.triples _ h.central) hv9
  have hs : ({a,b} : Finset (Fin 5)) ≠ {c,d} := by
    intro he
    have hm : a ∈ ({c,d} : Finset (Fin 5)) := he ▸ mem_insert_self _ _
    simp [hac,had] at hm
  let r (w : Point) : Finset (Fin 5) := if w = x then {a,b} else if degree M y = 9 then {c,d} else {c}
  have hQ : Layout M j (slots M r) :=
    two_layout hx hVxy hxy hdeg haj hbj hcj hdj hab hcd hs
  have hc' (p : Slot) (hp : p ∈ slots M r) :
      p = (x,a) ∨ p = (x,b) ∨ p = (y,c) ∨ p = (y,d) ∧ degree M y = 9 := by
    obtain ⟨hpv,hpi⟩ := mem_slots.mp hp
    rcases p with ⟨w,i⟩
    simp only [hVxy,mem_insert,mem_singleton] at hpv
    rcases hpv with hw | hw
    · subst w
      simpa [r,hxy] using hpi
    · subst w
      by_cases hy9 : degree M y = 9
      · simp [r,hxy.symm,hy9] at hpi
        simpa [hxy.symm,hy9]
      · simp [r,hxy.symm,hy9] at hpi
        simp [hpi,hxy.symm,hy9]
  have hF : Filling M A C (slots M r) (fun p => f p.2) := by
    constructor
    · intro p hp
      rcases hc' p hp with e | e | e | ⟨e,hy9⟩ <;> subst p
      · exact mem_inter.mpr ⟨ha,hn x hxV hx a ha⟩
      · exact mem_inter.mpr ⟨hb,hn x hxV hx b hb⟩
      · exact hc
      · exact mem_inter.mpr ⟨hd hy9,hn y hyV hy9 d (hd hy9)⟩
    · intro p hp q hq hne he
      rcases hc' p hp with e | e | e | ⟨e,hy9⟩ <;> subst p <;>
        rcases hc' q hq with e | e | e | ⟨e,hy9'⟩ <;> subst q
      all_goals first
        | exact (hne rfl).elim
        | exact hf₁
        | exact hf₁.symm
        | exact hf₂ hy9
        | exact hf₂ hy9'
        | exact (hf₂ hy9).symm
        | exact (hf₂ hy9').symm
        | exact (he.elim hxy hac).elim
        | exact (he.elim hxy had).elim
        | exact (he.elim hxy hbc).elim
        | exact (he.elim hxy hbd).elim
        | exact (he.elim hxy.symm hac.symm).elim
        | exact (he.elim hxy.symm had.symm).elim
        | exact (he.elim hxy.symm hbc.symm).elim
        | exact (he.elim hxy.symm hbd.symm).elim
  exact build_seed h hV hdeg hQ hF

set_option maxHeartbeats 1500000 in
private lemma plan_two_thin {L M : Finset Block} {A : Block} {C : Assignment} {j : Fin 5}
    (h : Frame M A C j) (hV : high M ⊆ A) (hdeg : ∀ v, degree M v ≤ 9)
    (hML : M ⊆ L) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hA : A ∈ large L) {x y : Point} (hx : degree M x = 9)
    (hVxy : high M = {x,y}) (hxy : x ≠ y)
    {f : Fin 5 → Point} (hf : ∀ i ∈ colors j, room A C i = {f i})
    (hv : ∀ a ∈ colors j, ∀ b ∈ colors j, ∀ c ∈ colors j, a ≠ b → a ≠ c → b ≠ c →
      f a = f b → f a ≠ f c) : Seed M := by
  have hallowed (i) (hi : i ∈ colors j) : f i ∈ room A C i := (hf i hi).symm ▸ mem_singleton_self _
  have hyV : y ∈ high M := by simp [hVxy]
  have hys := neighbors_sub hML hlin hA (hV hyV)
  have hne (i) (hi : i ∈ colors j) : i ≠ j := (mem_erase.mp hi).1
  by_cases hy9 : degree M y = 9
  · obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hac,had,hbc,hbd,hcd,eab,ecd⟩ :=
      split_colors (by rw [card_colors]) hv
    exact plan_two_fixed h hV hdeg hML hlin hA hx hVxy hxy
      (hne a ha) (hne b hb) (hne c hc) (hne d hd) hab hac had hbc hbd hcd
      (hallowed a ha) (hallowed b hb)
      (mem_inter.mpr ⟨hallowed c hc, room_neighbor hys (h.triples _ h.central) hy9 (hallowed c hc)⟩)
      (fun _ => hallowed d hd) eab (fun _ => ecd)
  · have hy8 := mem_high.mp hyV
    have hod := card_sdiff_add_card_inter (outside A) (neighbors M y)
    rw [inter_eq_right.mpr hys, card_neighbors, outside_card (h.triples _ h.central)] at hod
    have hd : (outside A \ neighbors M y).card ≤ 1 := by omega
    obtain ⟨i,hi,k,hk,hik⟩ := varied_colors (by rw [card_colors]; decide) hv
    have hex : ∃ c ∈ colors j, f c ∈ neighbors M y := by
      by_contra! hn
      have hi' := mem_sdiff.mpr ⟨(mem_sdiff.mp (hallowed i hi)).1,hn i hi⟩
      have hk' := mem_sdiff.mpr ⟨(mem_sdiff.mp (hallowed k hk)).1,hn k hk⟩
      exact hik (card_le_one.mp hd _ hi' _ hk')
    obtain ⟨c,hc,hcy⟩ := hex
    have hother : 3 ≤ ((colors j).erase c).card := by rw [card_erase_of_mem hc,card_colors]
    obtain ⟨a,ha,b,hb,eab⟩ := varied_colors hother
      (fun a ha b hb c hc => hv a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hc))
    have hab : a ≠ b := fun he => eab (congrArg f he)
    have hac := (mem_erase.mp ha).1
    have hbc := (mem_erase.mp hb).1
    have ha := mem_of_mem_erase ha
    have hb := mem_of_mem_erase hb
    have hcard : ({a,b,c} : Finset (Fin 5)).card < (colors j).card := by
      rw [card_insert_of_notMem (by simp [hab,hac]),card_pair hbc,card_colors]; decide
    obtain ⟨d,hd,hdN⟩ := exists_mem_notMem_of_card_lt_card hcard
    have had : a ≠ d := fun e => hdN (by simp [← e])
    have hbd : b ≠ d := fun e => hdN (by simp [← e])
    have hcd : c ≠ d := fun e => hdN (by simp [← e])
    exact plan_two_fixed h hV hdeg hML hlin hA hx hVxy hxy
      (hne a ha) (hne b hb) (hne c hc) (hne d hd) hab hac had hbc hbd hcd
      (hallowed a ha) (hallowed b hb) (mem_inter.mpr ⟨hallowed c hc,hcy⟩)
      (fun e => (hy9 e).elim) eab (fun e => (hy9 e).elim)

set_option maxHeartbeats 1600000 in
private lemma plan_two {L M : Finset Block} {A : Block} {C : Assignment} {j : Fin 5}
    (h : Frame M A C j) (hV : high M ⊆ A) (hdeg : ∀ v, degree M v ≤ 9)
    (hML : M ⊆ L) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hA : A ∈ large L) {x y : Point} (hx : degree M x = 9)
    (hVxy : high M = {x,y}) (hxy : x ≠ y)
    (hopen : 3 ≤ (openColors A C j).card) : Seed M := by
  by_cases hg : ∃ i ∈ openColors A C j, 3 ≤ (room A C i).card
  · obtain ⟨i,hi,hg⟩ := hg
    exact plan_two_good h hV hdeg hML hlin hA hx hVxy hxy hopen hi hg
  have hbad (i) (hi : i ∈ colors j) : (room A C i).card < 3 := by
    by_contra! hn
    exact hg ⟨i,color_membership.mpr ⟨(mem_erase.mp hi).1,card_pos.mp (by omega)⟩,hn⟩
  have hne : (high M).Nonempty := ⟨x,mem_high.mpr (by omega)⟩
  have h2 : (high M).card = 2 := by rw [hVxy,card_pair hxy]
  by_cases hb : ∃ i ∈ colors j, room A C i = ∅
  · obtain ⟨i,hi,hr⟩ := hb
    have hij := (mem_erase.mp hi).1
    let D := C.image (shifted {(A,j)} j i)
    have hD : Frame M A D i := move_blocked h hne hij hr
    have hsmall := no_good_old_small h hML hlin hne hV (by omega) hbad
    have hcard := card_le_card (after_move_big (A := A) (C := C) hij)
    change (big D j).card ≤ _ at hcard
    have hg : 3 ≤ (room A D j).card := room_big_of_card hD (hcard.trans hsmall)
    have hj : (room A D j).Nonempty := card_pos.mp (by omega)
    have hopen' := shifted_open (C := C) (A := A) (S := {(A,j)}) hij
      (fun q hq => Or.inr (by rw [mem_singleton.mp hq])) hj
    rw [erase_eq_of_notMem (show i ∉ openColors A C j from
      fun hc => (color_membership.mp hc).2.ne_empty hr)] at hopen'
    change _ ≤ (openColors A D i).card at hopen'
    exact plan_two_good hD hV hdeg hML hlin hA hx hVxy hxy (by omega)
      (color_membership.mpr ⟨hij.symm,hj⟩) hg
  have hsing (i) (hi : i ∈ colors j) : ∃ z, room A C i = {z} := by
    apply card_eq_one.mp
    have hij := (mem_erase.mp hi).1
    have hheavy := (room_card_or_small h hne hij).resolve_left (by have := hbad i hi; omega)
    have hl := heavy_room_bound h hV hij hheavy
    have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr (fun hz => hb ⟨i,hi,hz⟩))
    omega
  let f (i : Fin 5) : Point := if hi : i ∈ colors j then Classical.choose (hsing i hi) else x
  have hf (i) (hi : i ∈ colors j) : room A C i = {f i} := by
    simpa only [f, dif_pos hi] using Classical.choose_spec (hsing i hi)
  by_cases hv : ∀ a ∈ colors j, ∀ b ∈ colors j, ∀ c ∈ colors j, a ≠ b → a ≠ c → b ≠ c →
      f a = f b → f a ≠ f c
  · exact plan_two_thin h hV hdeg hML hlin hA hx hVxy hxy hf hv
  push Not at hv
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,eab,eac⟩ := hv
  let J : Finset (Fin 5) := {a,b,c}
  have hJ : J ⊆ colors j := by
    intro i hi
    simp only [J,mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  have hJ3 : 3 ≤ J.card := by
    rw [show J = {a,b,c} from rfl,card_insert_of_notMem (by simp [hab,hac]),card_pair hbc]
  have hEq (i) (hi : i ∈ J) : room A C i = {f a} := by
    rw [hf i (hJ hi)]
    simp only [J,mem_insert,mem_singleton] at hi
    exact congrArg singleton (hi.elim (congrArg f) (fun e =>
      e.elim (fun e => (congrArg f e).trans eab.symm) (fun e => (congrArg f e).trans eac.symm)))
  have hy : f a ∈ outside A := by
    have hm : f a ∈ room A C a := (hf a ha).symm ▸ mem_singleton_self _
    exact (mem_sdiff.mp hm).1
  obtain ⟨D,k,hD,ho,i,hi,hgood⟩ := swap_repeated h hML hlin hne hV h2 hbad hy hJ hJ3 hEq hopen
  exact plan_two_good hD hV hdeg hML hlin hA hx hVxy hxy ho hi hgood

private lemma plan_all {L M : Finset Block} {A : Block} {C : Assignment} {j : Fin 5}
    (h : Frame M A C j) (hV : high M ⊆ A) (hdeg : ∀ v, degree M v ≤ 9)
    (hML : M ⊆ L) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hfull : ∀ v : Point, ∃ p ∈ C, v ∈ p.1)
    (hA : A ∈ large L) {x : Point} (hx : degree M x = 9)
    (hopen : 3 ≤ (openColors A C j).card) : Seed M := by
  have hxV : x ∈ high M := mem_high.mpr (by omega)
  have hcard := card_le_card hV
  rw [h.triples _ h.central] at hcard
  let R := (high M).erase x
  have hR : R.card ≤ 2 := by
    dsimp only [R]
    rw [card_erase_of_mem hxV]
    omega
  have he : high M = insert x R := (insert_erase hxV).symm
  interval_cases hRc : R.card
  · rw [card_eq_zero.mp hRc] at he
    exact plan_one h hV hdeg hML hlin hfull hA hx he hopen
  · obtain ⟨y,hy⟩ := card_eq_one.mp hRc
    have hyx : y ≠ x := (mem_erase.mp (hy.symm ▸ mem_singleton_self y)).1
    rw [hy] at he
    exact plan_two h hV hdeg hML hlin hA hx he hyx.symm hopen
  · obtain ⟨y,z,hyz,hRyz⟩ := card_eq_two.mp hRc
    have hyx : y ≠ x := (mem_erase.mp (hRyz.symm ▸ mem_insert_self y ({z} : Block))).1
    have hzR : z ∈ R := hRyz.symm ▸ (show z ∈ ({y,z} : Block) from mem_insert_of_mem (mem_singleton_self z))
    have hzx : z ≠ x := (mem_erase.mp hzR).1
    rw [hRyz] at he
    exact plan_three h hV hdeg hML hlin hA hx he hyx.symm hzx.symm hyz hopen

private lemma deg_le_nine (L M : Finset Block) (hML : M ⊆ L)
    (hs : ∀ b ∈ L, 2 ≤ b.card) (hl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hc : ∀ x y : Point, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (h3 : ∀ a ∈ L, a.card ≤ 3) (hf : ((large L).biUnion id).card = 12) :
    ∀ v, degree M v ≤ 9 := by
  intro v
  have hdeg := E19H4R1Analytic.deg2_add_two_deg3_eq_11 L hs hl hc h3 v
  have hpos := E19H4R1Analytic.deg3_pos_of_full_support_12 L hf v
  have hle : degree M v ≤ degree L v := card_le_card (filter_subset_filter _ hML)
  change degree L v + 2 * ((large L).filter fun b => v ∈ b).card = 11 at hdeg
  change 1 ≤ ((large L).filter fun b => v ∈ b).card at hpos
  omega

private lemma degree_filtered (M : Finset Block) (v : Point) :
    degree M v = ((M.filter (fun e => e.card = 2)).filter (fun e => v ∈ e)).card := by
  unfold degree
  rw [filter_filter]

end E19ContainedHigh

open Finset E19ContainedHigh in
set_option maxHeartbeats 2800000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  classical
  intro L M
  dsimp only
  intro c
  intro hsize hl hc hcards _ hML hLM hproper h9 hblocked hV
  have hs (a) (ha : a ∈ L) : 2 ≤ a.card := (hsize a ha).1
  have h3 (a) (ha : a ∈ L) : a.card ≤ 3 := (hsize a ha).2
  have hf : ((large L).biUnion id).card = 12 := hcards.2.2.2
  obtain ⟨A,hV⟩ := hV
  have hAVA : high M ⊆ A.val := by
    simpa only [high,degree_filtered] using hV
  obtain ⟨x,hx⟩ := h9
  have hx : degree M x = 9 := (degree_filtered M x).trans hx
  have hdeg := deg_le_nine L M hML hs hl hc h3 hf
  let j := c A
  let C : Assignment := (large L).attach.image (fun a => (a.val,c a))
  have hmem : ∀ p ∈ C, ∃ a : ↑(large L), p = (a.val,c a) := by
    intro p hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    exact ⟨a,rfl⟩
  have hcol (a : ↑(large L)) : (a.val,c a) ∈ C := mem_image_of_mem _ (mem_attach _ _)
  have hA : A.val ∈ large L := A.property
  have hframe : Frame M A.val C j := by
    constructor
    · constructor
      · intro p hp
        obtain ⟨a,rfl⟩ := hmem p hp
        exact hLM a.property
      · intro p hp q hq hpq
        obtain ⟨a,rfl⟩ := hmem p hp
        obtain ⟨b,rfl⟩ := hmem q hq
        have hne : a ≠ b := fun he => hpq (by rw [he])
        refine ⟨fun he => hne (Subtype.ext he), fun he => ?_⟩
        rw [disjoint_left]
        exact fun w hwa hwb => (hproper a b hne ⟨w,mem_inter.mpr ⟨hwa,hwb⟩⟩) he
    · intro p hp
      obtain ⟨a,rfl⟩ := hmem p hp
      have hm := mem_filter.mp a.property
      have hle := h3 _ hm.1
      change a.val.card = 3
      omega
    · intro a ha
      have hEq : large M = large L := large_eq hML hLM
      have haL : a ∈ large L := hEq ▸ ha
      exact mem_image.mpr ⟨(a,c ⟨a,haL⟩),hcol ⟨a,haL⟩,rfl⟩
    · exact hcol A
    · intro v hv p hp hvp
      obtain ⟨a,rfl⟩ := hmem p hp
      obtain ⟨b,hb,hvb,hu⟩ := incident_large_unique hML hs hl hc h3 hf (mem_high.mp hv)
      have hae := hu _ a.property hvp
      have hAe := hu _ A.property (hAVA hv)
      have he : a = A := Subtype.ext (hae.trans hAe.symm)
      exact congrArg (fun a : ↑(large L) => (a.val,c a)) he
  have hfull (v : Point) : ∃ p ∈ C, v ∈ p.1 := by
    have he : (large L).biUnion id = (univ : Block) := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [hf,card_univ,Fintype.card_fin]
    obtain ⟨a,ha,hva⟩ := mem_biUnion.mp (he.symm ▸ mem_univ v)
    exact ⟨(a,c ⟨a,ha⟩),hcol ⟨a,ha⟩,hva⟩
  have hxL : degree L x = 9 := by
    have hle : degree M x ≤ degree L x := card_le_card (filter_subset_filter _ hML)
    have hge := deg_le_nine L L subset_rfl hs hl hc h3 hf x
    omega
  have hcov_eq (i : Fin 5) : cover C i =
      (((large L).attach.filter (fun a => c a = i)).image Subtype.val).biUnion id := by
    ext v
    constructor
    · intro hv
      obtain ⟨p,hp,hvp⟩ := mem_cover.mp hv
      obtain ⟨hp,he,_⟩ := big_mem.mp hp
      obtain ⟨a,rfl⟩ := hmem p hp
      exact mem_biUnion.mpr ⟨a.val,mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_attach _ _,he⟩,rfl⟩,hvp⟩
    · intro hv
      obtain ⟨e,he,hve⟩ := mem_biUnion.mp hv
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      exact mem_cover.mpr ⟨(a.val,c a),big_mem.mpr
        ⟨hcol a,(mem_filter.mp ha).2,(mem_filter.mp a.property).2⟩,hve⟩
  have hopen : 3 ≤ (openColors A.val C j).card := by
    let B := (univ : Finset (Fin 5)).filter (fun i =>
      ∀ a : ↑(large L), x ∈ a.val → c a ≠ i ∧ (univ : Block) \ a.val ⊆
        (((large L).attach.filter (fun d => c d = i)).image Subtype.val).biUnion id)
    have hB : B.card < 2 := by
      by_contra! hn
      refine hblocked ⟨x,(degree_filtered L x) ▸ hxL,hn.trans (card_le_card ?_)⟩
      intro i hi
      exact mem_filter.mpr (mem_filter.mp hi)
    have hinc : colors j \ openColors A.val C j ⊆ B := by
      intro i hi
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      have hij := (mem_erase.mp hi).1
      have hr : room A.val C i = ∅ := by
        by_contra he
        exact hn (color_membership.mpr ⟨hij,nonempty_iff_ne_empty.mpr he⟩)
      refine mem_filter.mpr ⟨mem_univ _,fun a hxa => ?_⟩
      have he := hframe.unique x (mem_high.mpr (by omega)) _ (hcol a) hxa
      have hae : a = A := Subtype.ext (congrArg Prod.fst he)
      subst a
      rw [← hcov_eq]
      exact ⟨hij.symm,room_eq_empty_cover hr⟩
    have hle := card_le_card hinc
    have hd := card_sdiff_add_card_inter (colors j) (openColors A.val C j)
    have hOS : openColors A.val C j ⊆ colors j := filter_subset _ _
    rw [inter_eq_right.mpr hOS,card_colors] at hd
    omega
  obtain ⟨C₀,hC₀,hcover,hdegree,hsep⟩ := plan_all hframe hAVA hdeg hML hl hfull hA hx hopen
  obtain ⟨D,hD,hsub,hmax⟩ := maximal_add hC₀
  have hdegree' (v : Point) : rd M D v ≤ 7 := by
    have hh : E19ContainedHigh.residual M D ⊆ E19ContainedHigh.residual M C₀ := fun e he =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,fun h => (mem_sdiff.mp he).2 (image_subset_image hsub h)⟩
    exact (card_le_card (filter_subset_filter _ hh)).trans (hdegree v)
  have hforest := finish_forest hML hs hl hc h3 hdeg hA hAVA hD hsub hsep hmax
  have hex (a : ↑(large M)) : ∃ i : Fin 5, (a.val, i) ∈ D := by
    obtain ⟨⟨e,i⟩, he, hei⟩ := mem_image.mp (hcover a.property)
    change e = a.val at hei
    subst e
    exact ⟨i, hsub he⟩
  choose c hcolor using hex
  let N (i : Fin 5) : Finset Block :=
    (D.filter fun q => q.1.card = 2 ∧ q.2 = i).image Prod.fst
  have hn (i : Fin 5) (e : Block) : e ∈ N i ↔ (e,i) ∈ D ∧ e.card = 2 := by
    simp only [N, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨a,j⟩, ⟨h, h2, rfl⟩, rfl⟩
      exact ⟨h, h2⟩
    · rintro ⟨h,h2⟩
      exact ⟨(e,i), ⟨h,h2,rfl⟩, rfl⟩
  have hres : (M.filter (fun e => e.card = 2)) \ univ.biUnion N = E19ContainedHigh.residual M D := by
    ext e
    simp only [E19ContainedHigh.residual, mem_sdiff, mem_filter, mem_biUnion, mem_univ, true_and, hn, mem_image]
    constructor
    · rintro ⟨⟨he, h2⟩, hno⟩
      refine ⟨⟨he,h2⟩, ?_⟩
      rintro ⟨⟨a,i⟩, ha, rfl⟩
      exact hno ⟨i,ha,h2⟩
    · rintro ⟨⟨he,h2⟩, hno⟩
      exact ⟨⟨he,h2⟩, fun ⟨i,hi,_⟩ => hno ⟨(e,i),hi,rfl⟩⟩
  refine ⟨c, N, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hne ⟨v, hv⟩ hcol
    have hab : (a.val,c a) ≠ (b.val,c b) :=
      fun he => hne (Subtype.ext (congrArg Prod.fst he))
    exact disjoint_left.mp ((hD.2 _ (hcolor a) _ (hcolor b) hab).2 hcol)
      (mem_inter.mp hv).1 (mem_inter.mp hv).2
  · intro i e he
    obtain ⟨heC, h2⟩ := (hn i e).mp he
    exact mem_filter.mpr ⟨hD.1 _ heC,h2⟩
  · intro i a ha b hb hab
    exact (hD.2 _ ((hn i a).mp ha).1 _ ((hn i b).mp hb).1
      (fun he => hab (congrArg Prod.fst he))).2 rfl
  · intro a e he
    obtain ⟨heC, h2⟩ := (hn (c a) e).mp he
    have ha3 := (mem_filter.mp a.property).2
    have hne : (a.val,c a) ≠ (e,c a) := by
      intro he
      have hh := congrArg (fun p : Entry => p.1.card) he
      change a.val.card = e.card at hh
      omega
    exact (hD.2 _ (hcolor a) _ heC hne).2 rfl
  · intro v
    change (((M.filter (fun e => e.card = 2)) \ univ.biUnion N).filter fun e => v ∈ e).card ≤ 7
    rw [hres]
    exact hdegree' v
  · intro U hU hUn
    have hUt : ∀ v ∈ U, rd M D v = 7 := by
      intro v hv
      have hh := (mem_filter.mp (hU hv)).2
      rw [hres] at hh
      exact hh
    obtain ⟨x,hx,hbound⟩ := hforest U hUt hUn
    refine ⟨x,hx,?_⟩
    rw [hres]
    simpa only [degree_filtered] using hbound
