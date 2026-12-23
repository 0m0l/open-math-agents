import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1

/-! Pure combinatorial discharge of all 122 narrow profiles for degree-nine H2. -/

open private Block Assignment large degree Valid residual rdeg tight highTight
  E19NineNormalize.high highPoints shape members members_iff insert_valid add_pair_deg
  residual_le_degree unique_high_block
  Shape Shape.mk Shape.size Shape.high Lane Profile lanes profiles casesFor
  laneKey narrowCases Refines
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1

namespace E19NarrowExact

open Finset E19Profile E19NineNormalize E19NineAbsorption E19NineReplay
open scoped Classical

private abbrev Goal (L : Finset Block) : Prop :=
  (∃ c : ↑(large L) → Fin 4,
    ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∨
  ∃ D : Assignment, Valid L D ∧ large L ⊆ D.image Prod.fst ∧
    (∀ x : Fin 12, rdeg L D x ≤ 7) ∧ (highTight L D).card ≤ 2

private structure Ctx (L : Finset Block) where
  hsize : ∀ b ∈ L, 2 ≤ b.card
  hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  hcov : ∀ x y : Fin 12, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b
  hfull : ((large L).biUnion id).card = 12

private structure AssignOK (L : Finset Block) (C : Assignment) : Prop where
  valid : Valid L C
  cover : large L ⊆ C.image Prod.fst
  onlyLarge : ∀ q ∈ C, q.1 ∈ large L

private def low (L : Finset Block) : Block := univ \ highPoints L

private def supp (C : Assignment) (i : Fin 5) : Block := (members C i).biUnion id

private def freeIn (C : Assignment) (i : Fin 5) (S : Block) : Block := S \ supp C i

private lemma mem_supp {C : Assignment} {i : Fin 5} {x : Fin 12} :
    x ∈ supp C i ↔ ∃ b ∈ members C i, x ∈ b := by
  simp [supp, mem_biUnion]

private lemma not_mem_supp_disjoint {C : Assignment} {i : Fin 5} {e : Block}
    (h : ∀ x ∈ e, x ∉ supp C i) : ∀ b ∈ members C i, Disjoint e b := by
  intro b hb
  rw [disjoint_left]
  intro x hxe hxb
  exact h x hxe (mem_supp.mpr ⟨b, hb, hxb⟩)

private lemma mem_large_iff {L : Finset Block} {b : Block} :
    b ∈ large L ↔ b ∈ L ∧ 3 ≤ b.card := mem_filter

private lemma large_of_mem {L : Finset Block} {C : Assignment} (hC : AssignOK L C)
    {i : Fin 5} {b : Block} (hb : b ∈ members C i) : b ∈ large L :=
  hC.onlyLarge (b, i) (members_iff.mp hb)

private lemma pairwise_disjoint_members {L : Finset Block} {C : Assignment}
    (hV : Valid L C) (i : Fin 5) :
    (members C i : Set Block).PairwiseDisjoint id := by
  intro a ha b hb hab
  have ha' : (a, i) ∈ C := members_iff.mp ha
  have hb' : (b, i) ∈ C := members_iff.mp hb
  have hne : (a, i) ≠ (b, i) := fun h => hab (congrArg Prod.fst h)
  exact (hV.2 (a, i) ha' (b, i) hb' hne).2 rfl

private lemma supp_inter_card {L : Finset Block} {C : Assignment} (hV : Valid L C)
    (i : Fin 5) (S : Block) :
    (supp C i ∩ S).card = ∑ b ∈ members C i, (b ∩ S).card := by
  have heq : supp C i ∩ S = (members C i).biUnion (fun b => b ∩ S) := by
    ext x; simp only [supp, mem_inter, mem_biUnion]; tauto
  rw [heq, card_biUnion]
  intro a ha b hb hab
  exact (pairwise_disjoint_members hV i ha hb hab).mono inter_subset_left inter_subset_left

private lemma supp_card {L : Finset Block} {C : Assignment} (hV : Valid L C) (i : Fin 5) :
    (supp C i).card = ∑ b ∈ members C i, b.card := by
  have h := supp_inter_card hV i univ
  simpa using h

private lemma freeIn_card_eq {C : Assignment} (i : Fin 5) (S : Block) :
    (freeIn C i S).card + (supp C i ∩ S).card = S.card := by
  unfold freeIn
  rw [card_sdiff]
  have hle : (supp C i ∩ S).card ≤ S.card := card_le_card inter_subset_right
  omega

private lemma high_unique {L : Finset Block} (h : Ctx L) {x : Fin 12} (hx : x ∈ highPoints L)
    {a b : Block} (ha : a ∈ large L) (hb : b ∈ large L) (hxa : x ∈ a) (hxb : x ∈ b) :
    a = b :=
  unique_high_block h.hsize h.hlin h.hcov h.hfull hx ha hb hxa hxb

private lemma pair_of_not_mem_high {L : Finset Block} (h : Ctx L) {x y : Fin 12}
    (hx : x ∈ highPoints L) {b : Block} (hb : b ∈ large L) (hxb : x ∈ b) (hyb : y ∉ b) :
    ({x, y} : Block) ∈ L := by
  have hxy : x ≠ y := fun he => hyb (he ▸ hxb)
  obtain ⟨e, heL, hxe, hye⟩ := h.hcov x y hxy
  have he2 : e.card = 2 := by
    have hge := h.hsize e heL
    by_contra hne
    have h3 : 3 ≤ e.card := by omega
    have heq := high_unique h hx (mem_large_iff.mpr ⟨heL, h3⟩) hb hxe hxb
    exact hyb (heq ▸ hye)
  have hsub : ({x, y} : Block) ⊆ e := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hxe
    · exact (mem_singleton.mp hz) ▸ hye
  have hcard : ({x, y} : Block).card = 2 := card_pair hxy
  have heq : ({x, y} : Block) = e := eq_of_subset_of_card_le hsub (by omega)
  exact heq ▸ heL

private lemma degree_high_eq {L : Finset Block} (h : Ctx L) {x : Fin 12} (hx : x ∈ highPoints L)
    {b : Block} (hb : b ∈ large L) (hxb : x ∈ b) :
    degree L x + b.card = 12 := by
  have hbi : (L.filter fun e => e.card = 2 ∧ x ∈ e) = (univ \ b).image (fun y => ({x, y} : Block)) := by
    ext e
    simp only [mem_filter, mem_image, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro ⟨heL, he2, hxe⟩
      have hex : ∃ y, x ≠ y ∧ e = {x, y} := by
        obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he2
        rcases mem_insert.mp hxe with rfl | hxe
        · exact ⟨v, huv, rfl⟩
        · have hv := mem_singleton.mp hxe; subst hv; exact ⟨u, huv.symm, pair_comm u x⟩
      obtain ⟨y, hxy, rfl⟩ := hex
      refine ⟨y, ?_, rfl⟩
      intro hyb
      have hne : ({x, y} : Block) ≠ b := by
        intro heq; have h3 := (mem_large_iff.mp hb).2; rw [← heq, card_pair hxy] at h3; omega
      have hle := h.hlin ({x, y} : Block) heL b (mem_large_iff.mp hb).1 hne
      have hsub : ({x, y} : Block) ⊆ ({x, y} : Block) ∩ b := by
        intro z hz; simp only [mem_inter]; refine ⟨hz, ?_⟩
        rcases mem_insert.mp hz with rfl | hz
        · exact hxb
        · exact (mem_singleton.mp hz) ▸ hyb
      have h2 := card_le_card hsub
      rw [card_pair hxy] at h2
      omega
    · rintro ⟨y, hyb, rfl⟩
      have hxy : x ≠ y := fun he => hyb (he ▸ hxb)
      exact ⟨pair_of_not_mem_high h hx hb hxb hyb, card_pair hxy, mem_insert_self x {y}⟩
  have hinj : Set.InjOn (fun y : Fin 12 => ({x, y} : Block)) (↑(univ \ b) : Set (Fin 12)) := by
    intro y₁ hy₁ y₂ hy₂ heq
    have hy₁' : y₁ ≠ x := fun h0 => (mem_sdiff.mp (mem_coe.mp hy₁)).2 (h0 ▸ hxb)
    have hmem : y₁ ∈ ({x, y₂} : Block) := by
      have heq' : ({x, y₁} : Block) = ({x, y₂} : Block) := heq
      rw [← heq']; exact mem_insert_of_mem (mem_singleton_self y₁)
    rcases mem_insert.mp hmem with h0 | h0
    · exact (hy₁' h0).elim
    · exact mem_singleton.mp h0
  unfold degree
  rw [hbi, card_image_of_injOn hinj, card_sdiff, inter_univ, card_univ, Fintype.card_fin]
  have hle : b.card ≤ 12 := by simpa using card_le_univ b
  omega

private lemma move_block {L : Finset Block} {C : Assignment} (hC : AssignOK L C)
    {b : Block} {i j : Fin 5} (hb : b ∈ members C i) (hij : i ≠ j)
    (hdis : ∀ d ∈ members C j, Disjoint b d) :
    let C' : Assignment := insert (b, j) (C.erase (b, i))
    AssignOK L C' ∧
    members C' i = (members C i).erase b ∧
    members C' j = insert b (members C j) ∧
    (∀ k, k ≠ i → k ≠ j → members C' k = members C k) := by
  intro C'
  have hbi : (b, i) ∈ C := members_iff.mp hb
  have hno_other : ∀ q ∈ C.erase (b, i), q.1 ≠ b := by
    intro q hq heq
    obtain ⟨hne, hqC⟩ := mem_erase.mp hq
    exact (hC.valid.2 q hqC (b, i) hbi hne).1 heq
  have hV' : Valid L C' := by
    apply insert_valid
    · exact ⟨fun q hq => hC.valid.1 q (mem_of_mem_erase hq),
        fun q hq r hr hne => hC.valid.2 q (mem_of_mem_erase hq) r (mem_of_mem_erase hr) hne⟩
    · exact hC.valid.1 (b, i) hbi
    · rintro ⟨a, k⟩ hq
      refine ⟨(hno_other (a, k) hq).symm, fun hjq => ?_⟩
      dsimp only at hjq
      subst hjq
      exact hdis a (members_iff.mpr (mem_of_mem_erase hq))
  have hcov' : large L ⊆ C'.image Prod.fst := by
    intro a ha
    by_cases hab : a = b
    · subst hab; exact mem_image.mpr ⟨(a, j), mem_insert_self _ _, rfl⟩
    · obtain ⟨q, hqC, hqa⟩ := mem_image.mp (hC.cover ha)
      have hne : q ≠ (b, i) := fun he => hab (hqa.symm.trans (congrArg Prod.fst he))
      exact mem_image.mpr ⟨q, mem_insert_of_mem (mem_erase.mpr ⟨hne, hqC⟩), hqa⟩
  have honly' : ∀ q ∈ C', q.1 ∈ large L := by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hC.onlyLarge (b, i) hbi
    · exact hC.onlyLarge q (mem_of_mem_erase hq)
  refine ⟨⟨hV', hcov', honly'⟩, ?_, ?_, ?_⟩
  · ext a
    simp only [members_iff, C', mem_insert, mem_erase, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, he⟩ | ⟨hne, haC⟩)
      · exact (hij he).elim
      · exact ⟨fun hab => hne (Prod.ext hab rfl), haC⟩
    · rintro ⟨hab, haC⟩
      exact Or.inr ⟨fun h => hab (congrArg Prod.fst h), haC⟩
  · ext a
    simp only [members_iff, C', mem_insert, mem_erase, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨_, haC⟩)
      · exact Or.inl rfl
      · exact Or.inr haC
    · rintro (rfl | haC)
      · exact Or.inl ⟨rfl, trivial⟩
      · exact Or.inr ⟨fun h => hij (congrArg Prod.snd h).symm, haC⟩
  · intro k hki hkj
    ext a
    simp only [members_iff, C', mem_insert, mem_erase, Prod.mk.injEq]
    constructor
    · rintro (⟨_, hk⟩ | ⟨_, haC⟩)
      · exact (hkj hk).elim
      · exact haC
    · intro haC
      exact Or.inr ⟨fun h => hki (congrArg Prod.snd h), haC⟩

private lemma supp_erase {L : Finset Block} {C : Assignment} (hV : Valid L C)
    {b : Block} {i : Fin 5} (hb : b ∈ members C i) :
    ((members C i).erase b).biUnion id = supp C i \ b := by
  ext x
  simp only [supp, mem_sdiff, mem_biUnion, mem_erase, id_eq]
  constructor
  · rintro ⟨a, ⟨hab, ha⟩, hxa⟩
    refine ⟨⟨a, ha, hxa⟩, fun hxb => ?_⟩
    exact disjoint_left.mp (pairwise_disjoint_members hV i ha hb hab) hxa hxb
  · rintro ⟨⟨a, ha, hxa⟩, hxb⟩
    exact ⟨a, ⟨fun he => hxb (he ▸ hxa), ha⟩, hxa⟩

private lemma four_color_of_empty {L : Finset Block} {C : Assignment} (hC : AssignOK L C)
    {i : Fin 5} (he : members C i = ∅) : Goal L := by
  left
  have hcol : ∀ A : ↑(large L), ∃ j : Fin 5, (A.1, j) ∈ C := by
    intro A
    obtain ⟨⟨a, j⟩, hq, ha⟩ := mem_image.mp (hC.cover A.2)
    simp only at ha; subst ha; exact ⟨j, hq⟩
  choose f hf using hcol
  have hne (A : ↑(large L)) : f A ≠ i := by
    intro hfi
    have hm : A.1 ∈ members C i := members_iff.mpr (hfi ▸ hf A)
    rw [he] at hm; exact Finset.notMem_empty _ hm
  have hs (A : ↑(large L)) : ∃ j : Fin 4, i.succAbove j = f A :=
    Fin.exists_succAbove_eq (hne A)
  choose g hg using hs
  refine ⟨g, fun A B hAB hmeet hge => ?_⟩
  have hfe : f A = f B := (hg A).symm.trans ((congrArg i.succAbove hge).trans (hg B))
  have hne' : (A.1, f A) ≠ (B.1, f B) := fun h => hAB (Subtype.ext (congrArg Prod.fst h))
  exact not_disjoint_iff_nonempty_inter.mpr hmeet ((hC.valid.2 _ (hf A) _ (hf B) hne').2 hfe)

private def PairsOK (L : Finset Block) (C : Assignment) (ps : List ((Fin 12 × Fin 12) × Fin 5)) : Prop :=
  (∀ p ∈ ps, p.1.1 ≠ p.1.2 ∧ ({p.1.1, p.1.2} : Block) ∈ L ∧
    p.1.1 ∉ supp C p.2 ∧ p.1.2 ∉ supp C p.2) ∧
  ps.Pairwise (fun p q =>
    ({p.1.1, p.1.2} : Block) ≠ ({q.1.1, q.1.2} : Block) ∧
    (p.2 = q.2 → Disjoint ({p.1.1, p.1.2} : Block) ({q.1.1, q.1.2} : Block)))

private def applyPairs (C : Assignment) : List ((Fin 12 × Fin 12) × Fin 5) → Assignment
  | [] => C
  | ((x, y), i) :: ps => insert (({x, y} : Block), i) (applyPairs C ps)

private lemma applyPairs_mem_iff {C : Assignment} {ps : List ((Fin 12 × Fin 12) × Fin 5)}
    {q : Block × Fin 5} :
    q ∈ applyPairs C ps ↔ q ∈ C ∨ ∃ p ∈ ps, q = (({p.1.1, p.1.2} : Block), p.2) := by
  induction ps with
  | nil => simp [applyPairs]
  | cons p ps ih =>
    simp only [applyPairs, mem_insert, ih, List.mem_cons]
    constructor
    · rintro (rfl | hC | ⟨r, hr, rfl⟩)
      · exact Or.inr ⟨p, Or.inl rfl, rfl⟩
      · exact Or.inl hC
      · exact Or.inr ⟨r, Or.inr hr, rfl⟩
    · rintro (hC | ⟨r, (rfl | hr), rfl⟩)
      · exact Or.inr (Or.inl hC)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨r, hr, rfl⟩)

private lemma applyPairs_spec {L : Finset Block} {C : Assignment} (hC : AssignOK L C)
    {ps : List ((Fin 12 × Fin 12) × Fin 5)} (hp : PairsOK L C ps) :
    Valid L (applyPairs C ps) ∧
    large L ⊆ (applyPairs C ps).image Prod.fst ∧
    ∀ x : Fin 12, rdeg L (applyPairs C ps) x +
      ps.countP (fun p => decide (x = p.1.1 ∨ x = p.1.2)) = degree L x := by
  induction ps with
  | nil =>
    refine ⟨hC.valid, hC.cover, fun x => ?_⟩
    simp only [applyPairs, List.countP_nil, add_zero]
    unfold rdeg degree
    congr 1
    ext e
    simp only [mem_filter]
    have hr : e ∈ (L.filter (fun e => e.card = 2) \ C.image Prod.fst) ↔
        (e ∈ L ∧ e.card = 2) ∧ e ∉ C.image Prod.fst := by
      simp [mem_sdiff, mem_filter]
    change (e ∈ (L.filter (fun e => e.card = 2) \ C.image Prod.fst) ∧ x ∈ e) ↔ (e ∈ L ∧ e.card = 2 ∧ x ∈ e)
    rw [hr]
    constructor
    · rintro ⟨⟨⟨heL, he2⟩, _⟩, hxe⟩; exact ⟨heL, he2, hxe⟩
    · rintro ⟨heL, he2, hxe⟩
      refine ⟨⟨⟨heL, he2⟩, ?_⟩, hxe⟩
      rintro hmem
      obtain ⟨q, hqC, hqe⟩ := mem_image.mp hmem
      have h3 := (mem_large_iff.mp (hC.onlyLarge q hqC)).2
      rw [hqe] at h3; omega
  | cons p ps ih =>
    rcases p with ⟨⟨u, v⟩, i⟩
    have hp_head := hp.1 ((u, v), i) (by simp)
    have hp_tail : PairsOK L C ps :=
      ⟨fun q hq => hp.1 q (List.mem_cons_of_mem _ hq), (List.pairwise_cons.mp hp.2).2⟩
    have hp_rel := (List.pairwise_cons.mp hp.2).1
    obtain ⟨hV, hcov, hdeg⟩ := ih hp_tail
    have hcompat : ∀ q ∈ applyPairs C ps, ({u, v} : Block) ≠ q.1 ∧
        (i = q.2 → Disjoint ({u, v} : Block) q.1) := by
      intro q hq
      rcases applyPairs_mem_iff.mp hq with hqC | ⟨r, hr, rfl⟩
      · have hne : ({u, v} : Block) ≠ q.1 := by
          intro he
          have h3 := (mem_large_iff.mp (hC.onlyLarge q hqC)).2
          rw [← he, card_pair hp_head.1] at h3; omega
        refine ⟨hne, fun hiq => ?_⟩
        apply not_mem_supp_disjoint (C := C) (i := i)
        · intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact hp_head.2.2.1
          · exact (mem_singleton.mp hz) ▸ hp_head.2.2.2
        · exact members_iff.mpr (hiq ▸ hqC)
      · exact hp_rel r hr
    refine ⟨insert_valid hV (({u, v} : Block), i) hp_head.2.1 hcompat, ?_, ?_⟩
    · intro a ha
      obtain ⟨q, hq, hqa⟩ := mem_image.mp (hcov ha)
      exact mem_image.mpr ⟨q, mem_insert_of_mem hq, hqa⟩
    · intro x
      have hadd := add_pair_deg (C := applyPairs C ps) (e := {u, v}) (i := i)
        hp_head.2.1 (card_pair hp_head.1) (fun q hq => (hcompat q hq).1) x
      have hx_iff : x ∈ ({u, v} : Block) ↔ x = u ∨ x = v := by simp
      simp only [applyPairs, List.countP_cons, decide_eq_true_eq]
      have hdegx := hdeg x
      by_cases hx : x = u ∨ x = v
      · rw [if_pos (hx_iff.mpr hx)] at hadd
        simp only [hx, ↓reduceIte]
        omega
      · rw [if_neg (fun hm => hx (hx_iff.mp hm))] at hadd
        simp only [hx, ↓reduceIte]
        omega

private lemma goal_of_pairs {L : Finset Block} {C : Assignment} (hC : AssignOK L C)
    {ps : List ((Fin 12 × Fin 12) × Fin 5)} (hp : PairsOK L C ps)
    (hdeg : ∀ x ∈ highPoints L, degree L x ≤ 7 + ps.countP (fun p => decide (x = p.1.1 ∨ x = p.1.2)))
    (htight : ((highPoints L).filter fun x => degree L x = 9 ∧
      ps.countP (fun p => decide (x = p.1.1 ∨ x = p.1.2)) = 2).card ≤ 2) :
    Goal L := by
  right
  obtain ⟨hV, hcov, hrd⟩ := applyPairs_spec hC hp
  refine ⟨applyPairs C ps, hV, hcov, ?_, ?_⟩
  · intro x
    have hrx := hrd x
    by_cases hx : x ∈ highPoints L
    · have := hdeg x hx; omega
    · have hlt : degree L x < 8 := by
        by_contra hge
        exact hx (mem_filter.mpr ⟨mem_univ x, by omega⟩)
      omega
  · refine (card_le_card ?_).trans htight
    intro x hx
    simp only [highTight, tight, mem_filter, mem_univ, true_and] at hx
    have hrx := hrd x
    simp only [mem_filter]
    exact ⟨mem_filter.mpr ⟨mem_univ x, by omega⟩, hx.2, by omega⟩

private lemma pair_count_in_S {L : Finset Block} (h : Ctx L) {B : Finset Block}
    (hB : B ⊆ large L) (S : Block) :
    ∑ b ∈ B, (b ∩ S).card.choose 2 ≤ S.card.choose 2 := by
  have hdis : (B : Set Block).PairwiseDisjoint (fun b => (b ∩ S).powersetCard 2) := by
    intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    intro e hea heb
    have he2 : e.card = 2 := (mem_powersetCard.mp hea).2
    have hsub : e ⊆ a ∩ b := by
      intro z hz
      exact mem_inter.mpr ⟨(mem_inter.mp ((mem_powersetCard.mp hea).1 hz)).1,
        (mem_inter.mp ((mem_powersetCard.mp heb).1 hz)).1⟩
    have hle := h.hlin a (mem_large_iff.mp (hB ha)).1 b (mem_large_iff.mp (hB hb)).1 hab
    have h2 := card_le_card hsub
    omega
  have hsub : B.biUnion (fun b => (b ∩ S).powersetCard 2) ⊆ S.powersetCard 2 := by
    intro e he
    obtain ⟨b, _, heb⟩ := mem_biUnion.mp he
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp heb
    exact mem_powersetCard.mpr ⟨hs.trans inter_subset_right, hc⟩
  have hcard := card_le_card hsub
  rw [card_biUnion hdis, card_powersetCard] at hcard
  simpa only [card_powersetCard] using hcard

private lemma no_K9_quad_10_triples {L : Finset Block} (h : Ctx L) {S : Block} (hS : S.card = 9)
    {Q : Block} (hQL : Q ∈ large L) (hQS : Q ⊆ S) (hQ4 : Q.card = 4)
    {T : Finset Block} (hTL : T ⊆ large L) (hQT : Q ∉ T) (hT10 : T.card = 10)
    (hTS : ∀ t ∈ T, t ⊆ S ∧ t.card = 3) : False := by
  have hQne : Q.Nonempty := card_pos.mp (by omega)
  obtain ⟨v, hvQ⟩ := hQne
  have hvS : v ∈ S := hQS hvQ
  let Tv := T.filter fun t => v ∈ t
  have hdis : (↑(insert Q Tv) : Set Block).PairwiseDisjoint (fun b => b.erase v) := by
    intro a ha b hb hab
    have ha' := mem_coe.mp ha
    have hb' := mem_coe.mp hb
    rw [Function.onFun, disjoint_left]
    intro w hwa hwb
    have hwa' := mem_erase.mp hwa
    have hwb' := mem_erase.mp hwb
    have haL : a ∈ L := by
      rcases mem_insert.mp ha' with rfl | ha'
      · exact (mem_large_iff.mp hQL).1
      · exact (mem_large_iff.mp (hTL (mem_filter.mp ha').1)).1
    have hbL : b ∈ L := by
      rcases mem_insert.mp hb' with rfl | hb'
      · exact (mem_large_iff.mp hQL).1
      · exact (mem_large_iff.mp (hTL (mem_filter.mp hb').1)).1
    have hva : v ∈ a := by
      rcases mem_insert.mp ha' with rfl | ha'
      · exact hvQ
      · exact (mem_filter.mp ha').2
    have hvb : v ∈ b := by
      rcases mem_insert.mp hb' with rfl | hb'
      · exact hvQ
      · exact (mem_filter.mp hb').2
    have hsub : ({v, w} : Block) ⊆ a ∩ b := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_inter.mpr ⟨hva, hvb⟩
      · have hz' := mem_singleton.mp hz; subst hz'
        exact mem_inter.mpr ⟨hwa'.2, hwb'.2⟩
    have hle := h.hlin a haL b hbL hab
    have h2 := card_le_card hsub
    rw [card_pair hwa'.1.symm] at h2
    omega
  have hsub_v : (insert Q Tv).biUnion (fun b => b.erase v) ⊆ S.erase v := by
    intro w hw
    obtain ⟨b, hb, hwb⟩ := mem_biUnion.mp hw
    obtain ⟨hwv, hwb'⟩ := mem_erase.mp hwb
    refine mem_erase.mpr ⟨hwv, ?_⟩
    rcases mem_insert.mp hb with rfl | hb
    · exact hQS hwb'
    · exact (hTS b (mem_filter.mp hb).1).1 hwb'
  have hcard_v := card_le_card hsub_v
  rw [card_biUnion hdis, card_erase_of_mem hvS, hS] at hcard_v
  have hQ_not_Tv : Q ∉ Tv := fun hmem => hQT (mem_filter.mp hmem).1
  rw [sum_insert hQ_not_Tv, card_erase_of_mem hvQ, hQ4] at hcard_v
  have hsum_Tv : ∑ t ∈ Tv, (t.erase v).card = 2 * Tv.card := by
    have heq : ∀ t ∈ Tv, (t.erase v).card = 2 := by
      intro t ht
      rw [card_erase_of_mem (mem_filter.mp ht).2, (hTS t (mem_filter.mp ht).1).2]
    rw [sum_congr rfl heq, sum_const, smul_eq_mul, mul_comm]
  rw [hsum_Tv] at hcard_v
  have hlt : ((insert Q Tv).biUnion (fun b => b.erase v)).card < (S.erase v).card := by
    rw [card_biUnion hdis, sum_insert hQ_not_Tv, card_erase_of_mem hvQ, hQ4, hsum_Tv,
      card_erase_of_mem hvS, hS]
    omega
  have hmiss : ∃ w ∈ S.erase v, w ∉ (insert Q Tv).biUnion (fun b => b.erase v) := by
    by_contra! hall
    have hle := card_le_card (show S.erase v ⊆ (insert Q Tv).biUnion (fun b => b.erase v) from hall)
    omega
  obtain ⟨w, hwS, hw_not⟩ := hmiss
  have hwv : w ≠ v := (mem_erase.mp hwS).1
  have hpair_in : ({v, w} : Block) ∈ S.powersetCard 2 :=
    mem_powersetCard.mpr ⟨by intro z hz; rcases mem_insert.mp hz with rfl | hz
                             · exact hvS
                             · exact (mem_singleton.mp hz) ▸ (mem_erase.mp hwS).2, card_pair hwv.symm⟩
  have hpair_not : ({v, w} : Block) ∉ (insert Q T).biUnion (fun b => b.powersetCard 2) := by
    intro hmem
    obtain ⟨b, hb, heb⟩ := mem_biUnion.mp hmem
    have hsub := (mem_powersetCard.mp heb).1
    have hvb : v ∈ b := hsub (mem_insert_self v {w})
    have hwb : w ∈ b := hsub (mem_insert_of_mem (mem_singleton_self w))
    apply hw_not
    refine mem_biUnion.mpr ⟨b, ?_, mem_erase.mpr ⟨hwv, hwb⟩⟩
    rcases mem_insert.mp hb with rfl | hb
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hb, hvb⟩)
  have hdis_all : (↑(insert Q T) : Set Block).PairwiseDisjoint (fun b => b.powersetCard 2) := by
    intro a ha b hb hab
    have ha' := mem_coe.mp ha
    have hb' := mem_coe.mp hb
    rw [Function.onFun, disjoint_left]
    intro e hea heb
    have he2 := (mem_powersetCard.mp hea).2
    have hsub : e ⊆ a ∩ b := fun z hz =>
      mem_inter.mpr ⟨(mem_powersetCard.mp hea).1 hz, (mem_powersetCard.mp heb).1 hz⟩
    have haL : a ∈ L := (mem_insert.mp ha').elim (fun e => e ▸ (mem_large_iff.mp hQL).1)
      (fun h' => (mem_large_iff.mp (hTL h')).1)
    have hbL : b ∈ L := (mem_insert.mp hb').elim (fun e => e ▸ (mem_large_iff.mp hQL).1)
      (fun h' => (mem_large_iff.mp (hTL h')).1)
    have hle := h.hlin a haL b hbL hab
    have h2 := card_le_card hsub
    omega
  have hsub_all : (insert Q T).biUnion (fun b => b.powersetCard 2) ⊆ (S.powersetCard 2).erase {v, w} := by
    intro e he
    refine mem_erase.mpr ⟨fun heq => hpair_not (heq ▸ he), ?_⟩
    obtain ⟨b, hb, heb⟩ := mem_biUnion.mp he
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp heb
    refine mem_powersetCard.mpr ⟨hs.trans ?_, hc⟩
    rcases mem_insert.mp hb with rfl | hb
    · exact hQS
    · exact (hTS b hb).1
  have hcard_all := card_le_card hsub_all
  rw [card_biUnion hdis_all, sum_insert hQT, card_powersetCard, hQ4,
    card_erase_of_mem hpair_in, card_powersetCard, hS] at hcard_all
  have hsumT : ∑ t ∈ T, (t.powersetCard 2).card = 30 := by
    have heq : ∀ t ∈ T, (t.powersetCard 2).card = 3 := by
      intro t ht; rw [card_powersetCard, (hTS t ht).2]; decide
    rw [sum_congr rfl heq, sum_const, hT10]; decide
  rw [hsumT] at hcard_all
  have h4 : Nat.choose 4 2 = 6 := by decide
  have h9 : Nat.choose 9 2 = 36 := by decide
  omega

/-- Pick a distinct element of a Finset outside a forbidden Finset. -/
private lemma exists_mem_sdiff_of_lt {A B : Block} (h : B.card < A.card) : ∃ y ∈ A, y ∉ B := by
  have hpos : 0 < (A \ B).card := by
    have := card_sdiff_add_card_inter A B
    have hle : (A ∩ B).card ≤ B.card := card_le_card inter_subset_right
    omega
  obtain ⟨y, hy⟩ := card_pos.mp hpos
  exact ⟨y, (mem_sdiff.mp hy).1, (mem_sdiff.mp hy).2⟩

/-- In a 3-block lane contained in `low L`, if `|b ∩ low L| ≤ 2` then some block is disjoint from `b`. -/
private lemma exists_disjoint_of_3lane {L : Finset Block} {C : Assignment} (hC : AssignOK L C)
    {c : Fin 5} (hcard3 : (members C c).card = 3) (hsub : supp C c ⊆ low L)
    {b : Block} (hb_low : (b ∩ low L).card ≤ 2) :
    ∃ t ∈ members C c, Disjoint t b := by
  by_contra! hall
  have hpick : ∀ t ∈ members C c, ∃ a, a ∈ t ∩ b := fun t ht =>
    not_disjoint_iff_nonempty_inter.mp (hall t ht)
  choose f hf using hpick
  have hinj : ∀ t₁ (h₁ : t₁ ∈ members C c) t₂ (h₂ : t₂ ∈ members C c), f t₁ h₁ = f t₂ h₂ → t₁ = t₂ := by
    intro t₁ h₁ t₂ h₂ heq
    by_contra hne
    have hdis := pairwise_disjoint_members hC.valid c h₁ h₂ hne
    exact disjoint_left.mp hdis (mem_inter.mp (hf t₁ h₁)).1 (heq ▸ (mem_inter.mp (hf t₂ h₂)).1)
  let S := (members C c).attach.image (fun t => f t.1 t.2)
  have hScard : S.card = 3 := by
    rw [card_image_of_injective]
    · rw [card_attach, hcard3]
    · intro a b hab; exact Subtype.ext (hinj a.1 a.2 b.1 b.2 hab)
  have hSsub : S ⊆ b ∩ low L := by
    intro x hx
    obtain ⟨⟨t, ht⟩, _, rfl⟩ := mem_image.mp hx
    have hmem := mem_inter.mp (hf t ht)
    exact mem_inter.mpr ⟨hmem.2, hsub (mem_supp.mpr ⟨t, ht, hmem.1⟩)⟩
  have := card_le_card hSsub
  omega

/-- If a low lane of support size 9 covers all 9 points of `low L \ b`, it is disjoint from `b`. -/
private lemma disjoint_of_covers_nine {L : Finset Block} {C : Assignment}
    {c : Fin 5} (hcard : (supp C c).card = 9)
    {b : Block} (hS : (low L \ b).card = 9) (hcov : low L \ b ⊆ supp C c) :
    ∀ d ∈ members C c, Disjoint b d := by
  have heq : supp C c = low L \ b := (eq_of_subset_of_card_le hcov (by omega)).symm
  intro d hd
  rw [disjoint_left]
  intro x hxb hxd
  have hxs : x ∈ supp C c := mem_supp.mpr ⟨d, hd, hxd⟩
  rw [heq] at hxs
  exact (mem_sdiff.mp hxs).2 hxb

/-- A point `x ∈ highPoints L` is not in any purely low lane `supp C c ⊆ low L`. -/
private lemma high_not_mem_low_supp {L : Finset Block} {C : Assignment} {c : Fin 5}
    (hsub : supp C c ⊆ low L) {x : Fin 12} (hx : x ∈ highPoints L) : x ∉ supp C c :=
  fun hxm => (mem_sdiff.mp (hsub hxm)).2 hx

private lemma pair_ne_of_left_ne {a b c d : Fin 12} (ha : a ≠ c) (hb : a ≠ d) :
    ({a, b} : Block) ≠ ({c, d} : Block) := by
  intro he
  have hm : a ∈ ({c, d} : Block) := he ▸ mem_insert_self a {b}
  rcases mem_insert.mp hm with rfl | hm
  · exact ha rfl
  · exact hb (mem_singleton.mp hm)

private lemma pair_ne_of_same_left {x y₁ y₂ : Fin 12} (hy : y₁ ≠ y₂) (hx₁ : x ≠ y₁) :
    ({x, y₁} : Block) ≠ ({x, y₂} : Block) := by
  intro he
  have hm : y₁ ∈ ({x, y₂} : Block) := he ▸ mem_insert_of_mem (mem_singleton_self y₁)
  rcases mem_insert.mp hm with h1 | h2
  · exact hx₁ h1.symm
  · exact hy (mem_singleton.mp h2)

private lemma disjoint_pairs_of_all_ne {a b c d : Fin 12}
    (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    Disjoint ({a, b} : Block) ({c, d} : Block) := by
  rw [disjoint_left]
  intro z hz1 hz2
  rcases mem_insert.mp hz1 with rfl | hz1
  · rcases mem_insert.mp hz2 with rfl | hz2
    · exact h1 rfl
    · exact h2 (mem_singleton.mp hz2)
  · have hzb := mem_singleton.mp hz1; subst hzb
    rcases mem_insert.mp hz2 with rfl | hz2
    · exact h3 rfl
    · exact h4 (mem_singleton.mp hz2)

/-- Matching Lemma 1: When `highPoints L ⊆ b` with `b.card = 4`, a single lane with `h` free points in `univ \ b` solves `Goal L`. -/
private lemma absorb_quad_high {L : Finset Block} (h : Ctx L) {C : Assignment} (hC : AssignOK L C)
    {b : Block} (hbL : b ∈ large L) (hb4 : b.card = 4) (hhsub : highPoints L ⊆ b)
    {c : Fin 5} (hclow : supp C c ⊆ low L) (hfree : (highPoints L).card ≤ (freeIn C c (univ \ b)).card) :
    Goal L := by
  let H := highPoints L
  let F := freeIn C c (univ \ b)
  obtain ⟨F', hF'sub, hF'card⟩ := exists_subset_card_eq hfree
  let e : ↑H ≃ ↑F' := Fintype.equivOfCardEq (by simp [H, hF'card])
  let ps : List ((Fin 12 × Fin 12) × Fin 5) :=
    H.attach.toList.map fun x => ((x.1, (e x).1), c)
  have hps_ok : PairsOK L C ps := by
    constructor
    · intro p hp
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
      have hyF : (e x).1 ∈ F := hF'sub (e x).2
      have hy_not_b : (e x).1 ∉ b := (mem_sdiff.mp (mem_sdiff.mp hyF).1).2
      have hxb : x.1 ∈ b := hhsub x.2
      have hxy : x.1 ≠ (e x).1 := fun he => hy_not_b (he ▸ hxb)
      exact ⟨hxy, pair_of_not_mem_high h x.2 hbL hxb hy_not_b,
        high_not_mem_low_supp hclow x.2, (mem_sdiff.mp hyF).2⟩
    · rw [List.pairwise_map]
      refine (H.attach.nodup_toList).imp ?_
      intro x y hxy
      have hne_x : x.1 ≠ y.1 := fun he => hxy (Subtype.ext he)
      have hne_y : (e x).1 ≠ (e y).1 := fun he => hxy (e.injective (Subtype.ext he))
      have hxb : x.1 ∈ b := hhsub x.2
      have hyb : y.1 ∈ b := hhsub y.2
      have hfx : (e x).1 ∉ b := (mem_sdiff.mp (mem_sdiff.mp (hF'sub (e x).2)).1).2
      have hfy : (e y).1 ∉ b := (mem_sdiff.mp (mem_sdiff.mp (hF'sub (e y).2)).1).2
      have hx_fy : x.1 ≠ (e y).1 := fun he => hfy (he ▸ hxb)
      have hfx_y : (e x).1 ≠ y.1 := fun he => hfx (he.symm ▸ hyb)
      exact ⟨pair_ne_of_left_ne hne_x hx_fy, fun _ => disjoint_pairs_of_all_ne hne_x hx_fy hfx_y hne_y⟩
  apply goal_of_pairs hC hps_ok
  · intro x hx
    have hdeg := degree_high_eq h hx hbL (hhsub hx)
    have hmem : ((x, (e ⟨x, hx⟩).1), c) ∈ ps :=
      List.mem_map.mpr ⟨⟨x, hx⟩, mem_toList.mpr (mem_attach _ _), rfl⟩
    have hpos : 0 < ps.countP (fun p => decide (x = p.1.1 ∨ x = p.1.2)) :=
      List.countP_pos_iff.mpr ⟨_, hmem, by simp⟩
    omega
  · have hemp : ((highPoints L).filter fun x => degree L x = 9 ∧
        ps.countP (fun p => decide (x = p.1.1 ∨ x = p.1.2)) = 2) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxH, h9, _⟩ := mem_filter.mp hx
      have hdeg := degree_high_eq h hxH hbL (hhsub hxH)
      omega
    rw [hemp, card_empty]; omega

/-- Matching Lemma 2: `h = 1`, `highPoints L = {x}`, `b.card = 3`, two distinct low points in two distinct low lanes. -/
private lemma absorb_1_2hits {L : Finset Block} (h : Ctx L) {C : Assignment} (hC : AssignOK L C)
    {x : Fin 12} (hH : highPoints L = {x}) {b : Block} (hbL : b ∈ large L) (hb3 : b.card = 3) (hxb : x ∈ b)
    {c₁ c₂ : Fin 5} (hc : c₁ ≠ c₂) (h1low : supp C c₁ ⊆ low L) (h2low : supp C c₂ ⊆ low L)
    {y₁ y₂ : Fin 12} (hy₁ : y₁ ∈ freeIn C c₁ (univ \ b)) (hy₂ : y₂ ∈ freeIn C c₂ (univ \ b))
    (hy : y₁ ≠ y₂) : Goal L := by
  have hxH : x ∈ highPoints L := hH ▸ mem_singleton_self x
  have hy₁b : y₁ ∉ b := (mem_sdiff.mp (mem_sdiff.mp hy₁).1).2
  have hy₂b : y₂ ∉ b := (mem_sdiff.mp (mem_sdiff.mp hy₂).1).2
  have hxy₁ : x ≠ y₁ := fun he => hy₁b (he ▸ hxb)
  have hxy₂ : x ≠ y₂ := fun he => hy₂b (he ▸ hxb)
  let ps : List ((Fin 12 × Fin 12) × Fin 5) := [((x, y₁), c₁), ((x, y₂), c₂)]
  have hps : PairsOK L C ps := by
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨hxy₁, pair_of_not_mem_high h hxH hbL hxb hy₁b, high_not_mem_low_supp h1low hxH, (mem_sdiff.mp hy₁).2⟩
      · exact ⟨hxy₂, pair_of_not_mem_high h hxH hbL hxb hy₂b, high_not_mem_low_supp h2low hxH, (mem_sdiff.mp hy₂).2⟩
    · simp [ps]
      exact ⟨pair_ne_of_same_left hy hxy₁, fun h0 => (hc h0).elim⟩
  apply goal_of_pairs hC hps
  · intro z hz
    have rfl_z : z = x := mem_singleton.mp (hH ▸ hz)
    subst rfl_z
    have hd := degree_high_eq h hxH hbL hxb
    simp [ps]; omega
  · refine (card_filter_le _ _).trans ?_
    rw [hH, card_singleton]; omega

/-- Matching Lemma 3: `h = 2`, `highPoints L = {x₁, x₂} ⊆ b`, `b.card = 3`, two lanes each with ≥ 2 free points in `S`. -/
private lemma absorb_2_2lanes {L : Finset Block} (h : Ctx L) {C : Assignment} (hC : AssignOK L C)
    {x₁ x₂ : Fin 12} (hx12 : x₁ ≠ x₂) (hH : highPoints L = {x₁, x₂})
    {b : Block} (hbL : b ∈ large L) (hb3 : b.card = 3) (hx₁b : x₁ ∈ b) (hx₂b : x₂ ∈ b)
    {c₁ c₂ : Fin 5} (hc : c₁ ≠ c₂) (h1low : supp C c₁ ⊆ low L) (h2low : supp C c₂ ⊆ low L)
    (hf₁ : 2 ≤ (freeIn C c₁ (univ \ b)).card) (hf₂ : 2 ≤ (freeIn C c₂ (univ \ b)).card) :
    Goal L := by
  obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := one_lt_card.mp (by omega : 1 < (freeIn C c₁ (univ \ b)).card)
  obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := one_lt_card.mp (by omega : 1 < (freeIn C c₂ (univ \ b)).card)
  -- Choose permutation (b₁, b₂) of (z₁, z₂) so b₁ ≠ a₁ and b₂ ≠ a₂!
  have hperm : ∃ b₁ b₂, b₁ ∈ freeIn C c₂ (univ \ b) ∧ b₂ ∈ freeIn C c₂ (univ \ b) ∧
      b₁ ≠ b₂ ∧ b₁ ≠ a₁ ∧ b₂ ≠ a₂ := by
    by_cases h1 : z₁ ≠ a₁ ∧ z₂ ≠ a₂
    · exact ⟨z₁, z₂, hz₁, hz₂, hz12, h1.1, h1.2⟩
    · refine ⟨z₂, z₁, hz₂, hz₁, hz12.symm, ?_, ?_⟩
      · intro h2; subst h2; rcases not_and_or.mp h1 with h3 | h3
        · exact hz12 (not_ne_iff.mp h3)
        · exact ha12 (not_ne_iff.mp h3)
      · intro h2; subst h2; rcases not_and_or.mp h1 with h3 | h3
        · exact ha12 (not_ne_iff.mp h3).symm
        · exact hz12 (not_ne_iff.mp h3).symm
  obtain ⟨b₁, b₂, hb₁, hb₂, hb12, hba₁, hba₂⟩ := hperm
  have hx₁H : x₁ ∈ highPoints L := hH ▸ mem_insert_self _ _
  have hx₂H : x₂ ∈ highPoints L := hH ▸ mem_insert_of_mem (mem_singleton_self _)
  have ha₁b : a₁ ∉ b := (mem_sdiff.mp (mem_sdiff.mp ha₁).1).2
  have ha₂b : a₂ ∉ b := (mem_sdiff.mp (mem_sdiff.mp ha₂).1).2
  have hb₁b : b₁ ∉ b := (mem_sdiff.mp (mem_sdiff.mp hb₁).1).2
  have hb₂b : b₂ ∉ b := (mem_sdiff.mp (mem_sdiff.mp hb₂).1).2
  have hx₁a₁ : x₁ ≠ a₁ := fun e => ha₁b (e ▸ hx₁b)
  have hx₁a₂ : x₁ ≠ a₂ := fun e => ha₂b (e ▸ hx₁b)
  have hx₂a₁ : x₂ ≠ a₁ := fun e => ha₁b (e ▸ hx₂b)
  have hx₂a₂ : x₂ ≠ a₂ := fun e => ha₂b (e ▸ hx₂b)
  have hx₁b₁ : x₁ ≠ b₁ := fun e => hb₁b (e ▸ hx₁b)
  have hx₁b₂ : x₁ ≠ b₂ := fun e => hb₂b (e ▸ hx₁b)
  have hx₂b₁ : x₂ ≠ b₁ := fun e => hb₁b (e ▸ hx₂b)
  have hx₂b₂ : x₂ ≠ b₂ := fun e => hb₂b (e ▸ hx₂b)
  let ps : List ((Fin 12 × Fin 12) × Fin 5) :=
    [((x₁, a₁), c₁), ((x₂, a₂), c₁), ((x₁, b₁), c₂), ((x₂, b₂), c₂)]
  have hps : PairsOK L C ps := by
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨hx₁a₁, pair_of_not_mem_high h hx₁H hbL hx₁b ha₁b, high_not_mem_low_supp h1low hx₁H, (mem_sdiff.mp ha₁).2⟩
      · exact ⟨hx₂a₂, pair_of_not_mem_high h hx₂H hbL hx₂b ha₂b, high_not_mem_low_supp h1low hx₂H, (mem_sdiff.mp ha₂).2⟩
      · exact ⟨hx₁b₁, pair_of_not_mem_high h hx₁H hbL hx₁b hb₁b, high_not_mem_low_supp h2low hx₁H, (mem_sdiff.mp hb₁).2⟩
      · exact ⟨hx₂b₂, pair_of_not_mem_high h hx₂H hbL hx₂b hb₂b, high_not_mem_low_supp h2low hx₂H, (mem_sdiff.mp hb₂).2⟩
    · simp only [ps, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, forall_const, and_true]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · exact ⟨pair_ne_of_left_ne hx12 hx₁a₂, disjoint_pairs_of_all_ne hx12 hx₁a₂ hx₂a₁.symm ha12⟩
      · exact ⟨pair_ne_of_same_left hba₁.symm hx₁a₁, fun h0 => (hc h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx12 hx₁b₂, fun h0 => (hc h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx12.symm hx₂b₁, fun h0 => (hc h0).elim⟩
      · exact ⟨pair_ne_of_same_left hba₂.symm hx₂a₂, fun h0 => (hc h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx12 hx₁b₂, disjoint_pairs_of_all_ne hx12 hx₁b₂ hx₂b₁.symm hb12⟩
  apply goal_of_pairs hC hps
  · intro z hz
    rw [hH] at hz
    rcases mem_insert.mp hz with hzx | hz
    · rw [hzx]
      have hd := degree_high_eq h hx₁H hbL hx₁b
      have hcnt : 2 ≤ ps.countP (fun p => decide (x₁ = p.1.1 ∨ x₁ = p.1.2)) := by
        simp [ps, List.countP_cons]; omega
      omega
    · rw [mem_singleton.mp hz]
      have hd := degree_high_eq h hx₂H hbL hx₂b
      have hcnt : 2 ≤ ps.countP (fun p => decide (x₂ = p.1.1 ∨ x₂ = p.1.2)) := by
        simp [ps, List.countP_cons]; omega
      omega
  · refine (card_filter_le _ _).trans ?_
    rw [hH, card_pair hx12]

/-- Matching Lemma 4: `h = 2`, `highPoints L = {x₁, x₂} ⊆ b`, `b.card = 3`, lane `c₁` with ≥ 2 free pts, lanes `c₂, c₃` with `y₂, y₃` such that `y₂ ≠ y₃ ∨ y₂ ∉ F₁ ∨ |F₁| ≥ 3`. -/
private lemma absorb_2_one_two_small {L : Finset Block} (h : Ctx L) {C : Assignment} (hC : AssignOK L C)
    {x₁ x₂ : Fin 12} (hx12 : x₁ ≠ x₂) (hH : highPoints L = {x₁, x₂})
    {b : Block} (hbL : b ∈ large L) (hb3 : b.card = 3) (hx₁b : x₁ ∈ b) (hx₂b : x₂ ∈ b)
    {c₁ c₂ c₃ : Fin 5} (hc12 : c₁ ≠ c₂) (hc13 : c₁ ≠ c₃) (hc23 : c₂ ≠ c₃)
    (h1low : supp C c₁ ⊆ low L) (h2low : supp C c₂ ⊆ low L) (h3low : supp C c₃ ⊆ low L)
    (hf₁ : 2 ≤ (freeIn C c₁ (univ \ b)).card)
    {y₂ y₃ : Fin 12} (hy₂ : y₂ ∈ freeIn C c₂ (univ \ b)) (hy₃ : y₃ ∈ freeIn C c₃ (univ \ b))
    (hsep : y₂ ≠ y₃ ∨ y₂ ∉ freeIn C c₁ (univ \ b) ∨ 3 ≤ (freeIn C c₁ (univ \ b)).card) :
    Goal L := by
  let F₁ := freeIn C c₁ (univ \ b)
  have hF₁ : 2 ≤ F₁.card := hf₁
  have hpick : ∃ a₁ a₂, a₁ ∈ F₁ ∧ a₂ ∈ F₁ ∧ a₁ ≠ a₂ ∧ a₁ ≠ y₂ ∧ a₂ ≠ y₃ := by
    rcases hsep with hne | hnot | h3
    · obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := one_lt_card.mp (by omega : 1 < F₁.card)
      by_cases h1 : z₁ ≠ y₂ ∧ z₂ ≠ y₃
      · exact ⟨z₁, z₂, hz₁, hz₂, hz12, h1.1, h1.2⟩
      · refine ⟨z₂, z₁, hz₂, hz₁, hz12.symm, ?_, ?_⟩
        · intro h2; subst h2; rcases not_and_or.mp h1 with h3 | h3
          · exact hz12 (not_ne_iff.mp h3)
          · exact hne (not_ne_iff.mp h3)
        · intro h2; subst h2; rcases not_and_or.mp h1 with h3 | h3
          · exact hne (not_ne_iff.mp h3).symm
          · exact hz12 (not_ne_iff.mp h3).symm
    · obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := one_lt_card.mp (by omega : 1 < F₁.card)
      have hz₁y : z₁ ≠ y₂ := fun e => hnot (e ▸ hz₁)
      have hz₂y : z₂ ≠ y₂ := fun e => hnot (e ▸ hz₂)
      by_cases h2 : z₂ ≠ y₃
      · exact ⟨z₁, z₂, hz₁, hz₂, hz12, hz₁y, h2⟩
      · exact ⟨z₂, z₁, hz₂, hz₁, hz12.symm, hz₂y, fun e => hz12 (e.trans (not_ne_iff.mp h2).symm)⟩
    · have hF₁3 : 3 ≤ F₁.card := h3
      obtain ⟨a₁, ha₁, ha₁y⟩ := exists_mem_sdiff_of_lt (A := F₁) (B := {y₂}) (by simp; omega)
      obtain ⟨a₂, ha₂, ha₂not⟩ := exists_mem_sdiff_of_lt (A := F₁) (B := {a₁, y₃}) (by
        have hle : ({a₁, y₃} : Block).card ≤ 2 := card_le_two
        omega)
      exact ⟨a₁, a₂, ha₁, ha₂, fun e => ha₂not (e ▸ mem_insert_self _ _),
        fun e => ha₁y (mem_singleton.mpr e), fun e => ha₂not (mem_insert_of_mem (mem_singleton.mpr e))⟩
  obtain ⟨a₁, a₂, ha₁, ha₂, ha12, hay₂, hay₃⟩ := hpick
  have hx₁H : x₁ ∈ highPoints L := hH ▸ mem_insert_self _ _
  have hx₂H : x₂ ∈ highPoints L := hH ▸ mem_insert_of_mem (mem_singleton_self _)
  have ha₁b : a₁ ∉ b := (mem_sdiff.mp (mem_sdiff.mp ha₁).1).2
  have ha₂b : a₂ ∉ b := (mem_sdiff.mp (mem_sdiff.mp ha₂).1).2
  have hy₂b : y₂ ∉ b := (mem_sdiff.mp (mem_sdiff.mp hy₂).1).2
  have hy₃b : y₃ ∉ b := (mem_sdiff.mp (mem_sdiff.mp hy₃).1).2
  have hx₁a₁ : x₁ ≠ a₁ := fun e => ha₁b (e ▸ hx₁b)
  have hx₁a₂ : x₁ ≠ a₂ := fun e => ha₂b (e ▸ hx₁b)
  have hx₂a₁ : x₂ ≠ a₁ := fun e => ha₁b (e ▸ hx₂b)
  have hx₂a₂ : x₂ ≠ a₂ := fun e => ha₂b (e ▸ hx₂b)
  have hx₁y₂ : x₁ ≠ y₂ := fun e => hy₂b (e ▸ hx₁b)
  have hx₁y₃ : x₁ ≠ y₃ := fun e => hy₃b (e ▸ hx₁b)
  have hx₂y₂ : x₂ ≠ y₂ := fun e => hy₂b (e ▸ hx₂b)
  have hx₂y₃ : x₂ ≠ y₃ := fun e => hy₃b (e ▸ hx₂b)
  let ps : List ((Fin 12 × Fin 12) × Fin 5) :=
    [((x₁, a₁), c₁), ((x₂, a₂), c₁), ((x₁, y₂), c₂), ((x₂, y₃), c₃)]
  have hps : PairsOK L C ps := by
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨hx₁a₁, pair_of_not_mem_high h hx₁H hbL hx₁b ha₁b, high_not_mem_low_supp h1low hx₁H, (mem_sdiff.mp ha₁).2⟩
      · exact ⟨hx₂a₂, pair_of_not_mem_high h hx₂H hbL hx₂b ha₂b, high_not_mem_low_supp h1low hx₂H, (mem_sdiff.mp ha₂).2⟩
      · exact ⟨hx₁y₂, pair_of_not_mem_high h hx₁H hbL hx₁b hy₂b, high_not_mem_low_supp h2low hx₁H, (mem_sdiff.mp hy₂).2⟩
      · exact ⟨hx₂y₃, pair_of_not_mem_high h hx₂H hbL hx₂b hy₃b, high_not_mem_low_supp h3low hx₂H, (mem_sdiff.mp hy₃).2⟩
    · simp only [ps, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, forall_const, and_true]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · exact ⟨pair_ne_of_left_ne hx12 hx₁a₂, disjoint_pairs_of_all_ne hx12 hx₁a₂ hx₂a₁.symm ha12⟩
      · exact ⟨pair_ne_of_same_left hay₂ hx₁a₁, fun h0 => (hc12 h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx12 hx₁y₃, fun h0 => (hc13 h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx12.symm hx₂y₂, fun h0 => (hc12 h0).elim⟩
      · exact ⟨pair_ne_of_same_left hay₃ hx₂a₂, fun h0 => (hc13 h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx12 hx₁y₃, fun h0 => (hc23 h0).elim⟩
  apply goal_of_pairs hC hps
  · intro z hz
    rw [hH] at hz
    rcases mem_insert.mp hz with hzx | hz
    · rw [hzx]
      have hd := degree_high_eq h hx₁H hbL hx₁b
      have hcnt : 2 ≤ ps.countP (fun p => decide (x₁ = p.1.1 ∨ x₁ = p.1.2)) := by
        simp [ps, List.countP_cons]; omega
      omega
    · rw [mem_singleton.mp hz]
      have hd := degree_high_eq h hx₂H hbL hx₂b
      have hcnt : 2 ≤ ps.countP (fun p => decide (x₂ = p.1.1 ∨ x₂ = p.1.2)) := by
        simp [ps, List.countP_cons]; omega
      omega
  · refine (card_filter_le _ _).trans ?_
    rw [hH, card_pair hx12]

/-- Matching Lemma 5: `h = 3`, `highPoints L = {x₁, x₂, x₃} = b`, three lanes with free sizes ≥ 5, ≥ 3, ≥ 1. -/
private lemma absorb_3_531 {L : Finset Block} (h : Ctx L) {C : Assignment} (hC : AssignOK L C)
    {x₁ x₂ x₃ : Fin 12} (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃)
    (hH : highPoints L = {x₁, x₂, x₃}) {b : Block} (hbL : b ∈ large L) (hb_eq : b = {x₁, x₂, x₃})
    {c₁ c₂ c₃ : Fin 5} (hc12 : c₁ ≠ c₂) (hc13 : c₁ ≠ c₃) (hc23 : c₂ ≠ c₃)
    (h1low : supp C c₁ ⊆ low L) (h2low : supp C c₂ ⊆ low L) (h3low : supp C c₃ ⊆ low L)
    (hf₁ : 5 ≤ (freeIn C c₁ (low L)).card) (hf₂ : 3 ≤ (freeIn C c₂ (low L)).card)
    (hf₃ : 1 ≤ (freeIn C c₃ (low L)).card) : Goal L := by
  let F₁ := freeIn C c₁ (low L)
  let F₂ := freeIn C c₂ (low L)
  let F₃ := freeIn C c₃ (low L)
  have hF1 : 5 ≤ F₁.card := hf₁
  have hF2 : 3 ≤ F₂.card := hf₂
  have hF3 : 1 ≤ F₃.card := hf₃
  obtain ⟨a₃, ha₃⟩ := card_pos.mp (by omega : 0 < F₃.card)
  obtain ⟨a₂, ha₂, ha23⟩ := exists_mem_sdiff_of_lt (A := F₂) (B := {a₃}) (by simp; omega)
  obtain ⟨b₂, hb₂, hb2_ne⟩ := exists_mem_sdiff_of_lt (A := F₂) (B := {a₂}) (by simp; omega)
  obtain ⟨d₂, hd₂, hd2_ne⟩ := exists_mem_sdiff_of_lt (A := F₂) (B := {a₂, b₂}) (by
    have : ({a₂, b₂} : Block).card ≤ 2 := card_le_two; omega)
  obtain ⟨a₁, ha₁, ha1_ne⟩ := exists_mem_sdiff_of_lt (A := F₁) (B := {a₃, a₂}) (by
    have : ({a₃, a₂} : Block).card ≤ 2 := card_le_two; omega)
  obtain ⟨b₁, hb₁, hb1_ne⟩ := exists_mem_sdiff_of_lt (A := F₁) (B := {a₁, b₂}) (by
    have : ({a₁, b₂} : Block).card ≤ 2 := card_le_two; omega)
  obtain ⟨d₁, hd₁, hd1_ne⟩ := exists_mem_sdiff_of_lt (A := F₁) (B := {a₁, b₁, d₂}) (by
    have : ({a₁, b₁, d₂} : Block).card ≤ 3 := by
      exact (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
    omega)
  have hb3 : b.card = 3 := by
    rw [hb_eq, card_insert_of_notMem (by simp [hx12, hx13]), card_pair hx23]
  have hx₁H : x₁ ∈ highPoints L := hH ▸ by simp
  have hx₂H : x₂ ∈ highPoints L := hH ▸ by simp
  have hx₃H : x₃ ∈ highPoints L := hH ▸ by simp
  have hx₁b : x₁ ∈ b := hb_eq ▸ by simp
  have hx₂b : x₂ ∈ b := hb_eq ▸ by simp
  have hx₃b : x₃ ∈ b := hb_eq ▸ by simp
  have not_b_of_low : ∀ {y}, y ∈ low L → y ∉ b := fun {y} hy => by
    rw [hb_eq, ← hH]; exact (mem_sdiff.mp hy).2
  have ha₁b := not_b_of_low (mem_sdiff.mp ha₁).1
  have hb₁b := not_b_of_low (mem_sdiff.mp hb₁).1
  have hd₁b := not_b_of_low (mem_sdiff.mp hd₁).1
  have ha₂b := not_b_of_low (mem_sdiff.mp ha₂).1
  have hb₂b := not_b_of_low (mem_sdiff.mp hb₂).1
  have hd₂b := not_b_of_low (mem_sdiff.mp hd₂).1
  have ha₃b := not_b_of_low (mem_sdiff.mp ha₃).1
  have hne_hl : ∀ {x y}, x ∈ b → y ∉ b → x ≠ y := fun hxb hyb e => hyb (e ▸ hxb)
  have ha2_ne_a3 : a₂ ≠ a₃ := fun e => ha23 (mem_singleton.mpr e)
  have hb2_ne_a2 : b₂ ≠ a₂ := fun e => hb2_ne (mem_singleton.mpr e)
  have hd2_ne_a2 : d₂ ≠ a₂ := fun e => hd2_ne (by simp [e])
  have hd2_ne_b2 : d₂ ≠ b₂ := fun e => hd2_ne (by simp [e])
  have ha1_ne_a3 : a₁ ≠ a₃ := fun e => ha1_ne (by simp [e])
  have ha1_ne_a2 : a₁ ≠ a₂ := fun e => ha1_ne (by simp [e])
  have hb1_ne_a1 : b₁ ≠ a₁ := fun e => hb1_ne (by simp [e])
  have hb1_ne_b2 : b₁ ≠ b₂ := fun e => hb1_ne (by simp [e])
  have hd1_ne_a1 : d₁ ≠ a₁ := fun e => hd1_ne (by simp [e])
  have hd1_ne_b1 : d₁ ≠ b₁ := fun e => hd1_ne (by simp [e])
  have hd1_ne_d2 : d₁ ≠ d₂ := fun e => hd1_ne (by simp [e])
  let ps : List ((Fin 12 × Fin 12) × Fin 5) :=
    [((x₁, a₁), c₁), ((x₂, b₁), c₁), ((x₃, d₁), c₁),
     ((x₁, a₂), c₂), ((x₂, b₂), c₂), ((x₃, d₂), c₂),
     ((x₁, a₃), c₃)]
  have hps : PairsOK L C ps := by
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hne_hl hx₁b ha₁b, pair_of_not_mem_high h hx₁H hbL hx₁b ha₁b, high_not_mem_low_supp h1low hx₁H, (mem_sdiff.mp ha₁).2⟩
      · exact ⟨hne_hl hx₂b hb₁b, pair_of_not_mem_high h hx₂H hbL hx₂b hb₁b, high_not_mem_low_supp h1low hx₂H, (mem_sdiff.mp hb₁).2⟩
      · exact ⟨hne_hl hx₃b hd₁b, pair_of_not_mem_high h hx₃H hbL hx₃b hd₁b, high_not_mem_low_supp h1low hx₃H, (mem_sdiff.mp hd₁).2⟩
      · exact ⟨hne_hl hx₁b ha₂b, pair_of_not_mem_high h hx₁H hbL hx₁b ha₂b, high_not_mem_low_supp h2low hx₁H, (mem_sdiff.mp ha₂).2⟩
      · exact ⟨hne_hl hx₂b hb₂b, pair_of_not_mem_high h hx₂H hbL hx₂b hb₂b, high_not_mem_low_supp h2low hx₂H, (mem_sdiff.mp hb₂).2⟩
      · exact ⟨hne_hl hx₃b hd₂b, pair_of_not_mem_high h hx₃H hbL hx₃b hd₂b, high_not_mem_low_supp h2low hx₃H, (mem_sdiff.mp hd₂).2⟩
      · exact ⟨hne_hl hx₁b ha₃b, pair_of_not_mem_high h hx₁H hbL hx₁b ha₃b, high_not_mem_low_supp h3low hx₁H, (mem_sdiff.mp ha₃).2⟩
    · simp only [ps, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, forall_const, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · exact ⟨pair_ne_of_left_ne hx12 (hne_hl hx₁b hb₁b), disjoint_pairs_of_all_ne hx12 (hne_hl hx₁b hb₁b) (hne_hl hx₂b ha₁b).symm hb1_ne_a1.symm⟩
      · exact ⟨pair_ne_of_left_ne hx13 (hne_hl hx₁b hd₁b), disjoint_pairs_of_all_ne hx13 (hne_hl hx₁b hd₁b) (hne_hl hx₃b ha₁b).symm hd1_ne_a1.symm⟩
      · exact ⟨pair_ne_of_same_left ha1_ne_a2 (hne_hl hx₁b ha₁b), fun h0 => (hc12 h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx12 (hne_hl hx₁b hb₂b), fun h0 => (hc12 h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx13 (hne_hl hx₁b hd₂b), fun h0 => (hc12 h0).elim⟩
      · exact ⟨pair_ne_of_same_left ha1_ne_a3 (hne_hl hx₁b ha₁b), fun h0 => (hc13 h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx23 (hne_hl hx₂b hd₁b), disjoint_pairs_of_all_ne hx23 (hne_hl hx₂b hd₁b) (hne_hl hx₃b hb₁b).symm hd1_ne_b1.symm⟩
      · exact ⟨pair_ne_of_left_ne hx12.symm (hne_hl hx₂b ha₂b), fun h0 => (hc12 h0).elim⟩
      · exact ⟨pair_ne_of_same_left hb1_ne_b2 (hne_hl hx₂b hb₁b), fun h0 => (hc12 h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx23 (hne_hl hx₂b hd₂b), fun h0 => (hc12 h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx12.symm (hne_hl hx₂b ha₃b), fun h0 => (hc13 h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx13.symm (hne_hl hx₃b ha₂b), fun h0 => (hc12 h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx23.symm (hne_hl hx₃b hb₂b), fun h0 => (hc12 h0).elim⟩
      · exact ⟨pair_ne_of_same_left hd1_ne_d2 (hne_hl hx₃b hd₁b), fun h0 => (hc12 h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx13.symm (hne_hl hx₃b ha₃b), fun h0 => (hc13 h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx12 (hne_hl hx₁b hb₂b), disjoint_pairs_of_all_ne hx12 (hne_hl hx₁b hb₂b) (hne_hl hx₂b ha₂b).symm hb2_ne_a2.symm⟩
      · exact ⟨pair_ne_of_left_ne hx13 (hne_hl hx₁b hd₂b), disjoint_pairs_of_all_ne hx13 (hne_hl hx₁b hd₂b) (hne_hl hx₃b ha₂b).symm hd2_ne_a2.symm⟩
      · exact ⟨pair_ne_of_same_left ha2_ne_a3 (hne_hl hx₁b ha₂b), fun h0 => (hc23 h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx23 (hne_hl hx₂b hd₂b), disjoint_pairs_of_all_ne hx23 (hne_hl hx₂b hd₂b) (hne_hl hx₃b hb₂b).symm hd2_ne_b2.symm⟩
      · exact ⟨pair_ne_of_left_ne hx12.symm (hne_hl hx₂b ha₃b), fun h0 => (hc23 h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx13.symm (hne_hl hx₃b ha₃b), fun h0 => (hc23 h0).elim⟩
  apply goal_of_pairs hC hps
  · intro z hz
    rw [hH] at hz
    rcases mem_insert.mp hz with hzx | hz
    · rw [hzx]
      have hd := degree_high_eq h hx₁H hbL hx₁b
      have hcnt : ps.countP (fun p => decide (x₁ = p.1.1 ∨ x₁ = p.1.2)) ≥ 3 := by
        simp [ps, List.countP_cons]; omega
      omega
    · rcases mem_insert.mp hz with hzx | hz
      · rw [hzx]
        have hd := degree_high_eq h hx₂H hbL hx₂b
        have hcnt : ps.countP (fun p => decide (x₂ = p.1.1 ∨ x₂ = p.1.2)) ≥ 2 := by
          simp [ps, List.countP_cons]; omega
        omega
      · rw [mem_singleton.mp hz]
        have hd := degree_high_eq h hx₃H hbL hx₃b
        have hcnt : ps.countP (fun p => decide (x₃ = p.1.1 ∨ x₃ = p.1.2)) ≥ 2 := by
          simp [ps, List.countP_cons]; omega
        omega
  · have hsub : ((highPoints L).filter fun x => degree L x = 9 ∧
        ps.countP (fun p => decide (x = p.1.1 ∨ x = p.1.2)) = 2) ⊆ {x₂, x₃} := by
      intro z hz
      obtain ⟨hzH, _, hcnt⟩ := mem_filter.mp hz
      rw [hH] at hzH
      rcases mem_insert.mp hzH with hzx | hzH
      · exfalso
        rw [hzx] at hcnt
        have : ps.countP (fun p => decide (x₁ = p.1.1 ∨ x₁ = p.1.2)) ≥ 3 := by
          simp [ps, List.countP_cons]; omega
        omega
      · exact hzH
    exact (card_le_card hsub).trans card_le_two

/- ### Section 3: Key Decoding, Lane Extractors, and 19 Case Discharges -/

private def usedKeys : List Nat :=
  [20001, 20002, 20003, 20004, 40011, 40012, 40013, 40014, 40022, 50005, 50006, 50007, 50008,
   60111, 60112, 60113, 60114, 70015, 70018, 70025, 70035, 70045, 81114, 90115, 90116, 90125,
   90135, 90145, 100055, 100056, 120155, 120455]

private abbrev mkS (a b : Nat) : Shape := Shape.mk a b

private def laneOfKey : Nat → Lane
  | 20001 => [mkS 3 0]
  | 20002 => [mkS 3 1]
  | 20003 => [mkS 3 2]
  | 20004 => [mkS 3 3]
  | 40011 => [mkS 3 0, mkS 3 0]
  | 40012 => [mkS 3 0, mkS 3 1]
  | 40013 => [mkS 3 0, mkS 3 2]
  | 40014 => [mkS 3 0, mkS 3 3]
  | 40022 => [mkS 3 1, mkS 3 1]
  | 50005 => [mkS 4 0]
  | 50006 => [mkS 4 1]
  | 50007 => [mkS 4 2]
  | 50008 => [mkS 4 3]
  | 60111 => [mkS 3 0, mkS 3 0, mkS 3 0]
  | 60112 => [mkS 3 0, mkS 3 0, mkS 3 1]
  | 60113 => [mkS 3 0, mkS 3 0, mkS 3 2]
  | 60114 => [mkS 3 0, mkS 3 0, mkS 3 3]
  | 70015 => [mkS 3 0, mkS 4 0]
  | 70018 => [mkS 3 0, mkS 4 3]
  | 70025 => [mkS 3 1, mkS 4 0]
  | 70035 => [mkS 3 2, mkS 4 0]
  | 70045 => [mkS 3 3, mkS 4 0]
  | 81114 => [mkS 3 0, mkS 3 0, mkS 3 0, mkS 3 3]
  | 90115 => [mkS 3 0, mkS 3 0, mkS 4 0]
  | 90116 => [mkS 3 0, mkS 3 0, mkS 4 1]
  | 90125 => [mkS 3 0, mkS 3 1, mkS 4 0]
  | 90135 => [mkS 3 0, mkS 3 2, mkS 4 0]
  | 90145 => [mkS 3 0, mkS 3 3, mkS 4 0]
  | 100055 => [mkS 4 0, mkS 4 0]
  | 100056 => [mkS 4 0, mkS 4 1]
  | 120155 => [mkS 3 0, mkS 4 0, mkS 4 0]
  | 120455 => [mkS 3 3, mkS 4 0, mkS 4 0]
  | _ => []

private def keyLowPts (k : Nat) : Nat :=
  ((laneOfKey k).map fun s => Shape.size s - Shape.high s).sum

private def keyRestLow (k : Nat) : Nat :=
  (((laneOfKey k).filter fun s => Shape.high s == 0).map Shape.size).sum

private def keyTotalSize (k : Nat) : Nat :=
  ((laneOfKey k).map Shape.size).sum

private def keyHighCount (k : Nat) : Nat :=
  (laneOfKey k).countP fun s => decide (0 < Shape.high s)

private def keyHighShape (k : Nat) : Shape :=
  ((laneOfKey k).filter fun s => decide (0 < Shape.high s)).headD (mkS 0 0)

private def keyQuads (k : Nat) : Nat :=
  (laneOfKey k).countP fun s => decide (Shape.size s = 4)

private def keyTriples (k : Nat) : Nat :=
  (laneOfKey k).countP fun s => decide (Shape.size s = 3)

private lemma laneKey_inj_used :
    lanes.all (fun l => !decide (laneKey l ∈ usedKeys) || decide (l = laneOfKey (laneKey l))) = true := by
  decide +kernel

private lemma mem_lanes_of_profiles {lo n h m w k : Nat} {q : Bool} {p : Profile}
    (hp : p ∈ profiles lo n h m w k q) : ∀ l ∈ p, l ∈ lanes := by
  induction n generalizing h m w k q p with
  | zero =>
    unfold profiles at hp
    split at hp
    · simp only [List.mem_singleton] at hp; subst hp; simp
    · simp at hp
  | succ n ih =>
    unfold profiles at hp
    obtain ⟨l, hl, hmem⟩ := List.mem_flatMap.mp hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hmem
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (List.mem_filter.mp hl).1
    · exact ih hp' a ha

private lemma high_eq_highPoints (L : Finset Block) : E19NineNormalize.high L = highPoints L := rfl

private structure LaneCtx (L : Finset Block) (C : Assignment) (ls : List (Fin 5 × List Block))
    (ks : List Nat) : Prop where
  hlen : ls.length = 5
  hks_len : ks.length = 5
  hcolors : ls.Pairwise (fun a b => a.1 ≠ b.1)
  hblocks : ∀ q ∈ ls, q.2.Nodup ∧ q.2.toFinset = members C q.1
  hspec : ∀ i : Fin 5, (ls.get ⟨i.val, by omega⟩).2.map (shape L) = laneOfKey (ks.get ⟨i.val, by omega⟩)

private abbrev lcol {ls : List (Fin 5 × List Block)} (hlen : ls.length = 5) (i : Fin 5) : Fin 5 :=
  (ls.get ⟨i.val, by omega⟩).1

private abbrev lblks {ls : List (Fin 5 × List Block)} (hlen : ls.length = 5) (i : Fin 5) : List Block :=
  (ls.get ⟨i.val, by omega⟩).2

private abbrev lkey {ks : List Nat} (hlen : ks.length = 5) (i : Fin 5) : Nat :=
  ks.get ⟨i.val, by omega⟩

private lemma lcol_inj {L C ls ks} (hl : LaneCtx L C ls ks) {i j : Fin 5} (hij : i ≠ j) :
    lcol hl.hlen i ≠ lcol hl.hlen j := by
  have hlen := hl.hlen
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact (List.pairwise_iff_get.mp hl.hcolors) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hlt
  · exact ((List.pairwise_iff_get.mp hl.hcolors) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ hgt).symm

private lemma lblks_nodup {L C ls ks} (hl : LaneCtx L C ls ks) (i : Fin 5) :
    (lblks hl.hlen i).Nodup :=
  (hl.hblocks _ (List.get_mem _ _)).1

private lemma lblks_toFinset {L C ls ks} (hl : LaneCtx L C ls ks) (i : Fin 5) :
    (lblks hl.hlen i).toFinset = members C (lcol hl.hlen i) :=
  (hl.hblocks _ (List.get_mem _ _)).2

private lemma members_card_eq {L C ls ks} (hl : LaneCtx L C ls ks) (i : Fin 5) :
    (members C (lcol hl.hlen i)).card = (laneOfKey (lkey hl.hks_len i)).length := by
  rw [← lblks_toFinset hl i, List.toFinset_card_of_nodup (lblks_nodup hl i),
    ← List.length_map (f := shape L), hl.hspec i]

private lemma supp_card_of_ctx {L C ls ks} (hC : AssignOK L C) (hl : LaneCtx L C ls ks) (i : Fin 5) :
    (supp C (lcol hl.hlen i)).card = keyTotalSize (lkey hl.hks_len i) := by
  rw [supp_card hC.valid, ← lblks_toFinset hl i, List.sum_toFinset _ (lblks_nodup hl i)]
  have h1 : ((lblks hl.hlen i).map Finset.card).sum =
      (((lblks hl.hlen i).map (shape L)).map Shape.size).sum := by
    rw [List.map_map]; rfl
  rw [h1, hl.hspec i]; rfl

private lemma supp_sub_low_of_zero {L C ls ks} (hl : LaneCtx L C ls ks) (i : Fin 5)
    (hz : keyHighCount (lkey hl.hks_len i) = 0) :
    supp C (lcol hl.hlen i) ⊆ low L := by
  intro x hx
  obtain ⟨b, hb, hxb⟩ := mem_supp.mp hx
  have hbl : b ∈ lblks hl.hlen i := List.mem_toFinset.mp (lblks_toFinset hl i ▸ hb)
  have hs : shape L b ∈ laneOfKey (lkey hl.hks_len i) := hl.hspec i ▸ List.mem_map_of_mem hbl
  have h0 : ¬ 0 < Shape.high (shape L b) := by
    have := (List.countP_eq_zero.mp hz) (shape L b) hs
    simpa using this
  have hcard0 : (b ∩ highPoints L).card = 0 := by
    have h0' : Shape.high (shape L b) = 0 := by omega
    exact h0'
  refine mem_sdiff.mpr ⟨mem_univ x, fun hxH => ?_⟩
  have hpos : 0 < (b ∩ highPoints L).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxb, hxH⟩⟩
  omega

private lemma lane_60111 {L C ls ks} (hC : AssignOK L C) (hl : LaneCtx L C ls ks) (i : Fin 5)
    (hk : lkey hl.hks_len i = 60111) :
    supp C (lcol hl.hlen i) ⊆ low L ∧
    (supp C (lcol hl.hlen i)).card = 9 ∧
    (members C (lcol hl.hlen i)).card = 3 ∧
    (∀ t ∈ members C (lcol hl.hlen i), t.card = 3) := by
  refine ⟨supp_sub_low_of_zero hl i (by rw [hk]; rfl),
    (supp_card_of_ctx hC hl i).trans (by rw [hk]; rfl),
    (members_card_eq hl i).trans (by rw [hk]; rfl), ?_⟩
  intro t ht
  have htl : t ∈ lblks hl.hlen i := List.mem_toFinset.mp (lblks_toFinset hl i ▸ ht)
  have hs : shape L t ∈ laneOfKey 60111 := hk ▸ (hl.hspec i ▸ List.mem_map_of_mem htl)
  simp only [laneOfKey, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with hs | hs | hs <;> exact congrArg Shape.size hs

private lemma lane_one_high {L C ls ks} (hC : AssignOK L C) (hl : LaneCtx L C ls ks) (i : Fin 5)
    (hc1 : keyHighCount (lkey hl.hks_len i) = 1) :
    let sh := keyHighShape (lkey hl.hks_len i)
    ∃ b ∈ members C (lcol hl.hlen i),
      b ∈ large L ∧ b.card = Shape.size sh ∧ (b ∩ highPoints L).card = Shape.high sh ∧
      ((members C (lcol hl.hlen i)).erase b).biUnion id ⊆ low L ∧
      (((members C (lcol hl.hlen i)).erase b).biUnion id).card = keyRestLow (lkey hl.hks_len i) := by
  intro sh
  have hspec := hl.hspec i
  let k := lkey hl.hks_len i
  have hfilt_len : ((laneOfKey k).filter fun s => decide (0 < Shape.high s)).length = 1 := by
    rw [← List.countP_eq_length_filter]; exact hc1
  have hsh_mem : sh ∈ (laneOfKey k).filter (fun s => decide (0 < Shape.high s)) := by
    cases hfl : (laneOfKey k).filter (fun s => decide (0 < Shape.high s)) with
    | nil => simp [hfl] at hfilt_len
    | cons a as =>
      have : sh = a := by
        show ((laneOfKey k).filter fun s => decide (0 < Shape.high s)).headD (mkS 0 0) = a
        rw [hfl]; rfl
      rw [this]; exact List.mem_cons_self
  have hsh_pos : 0 < Shape.high sh := by simpa using (List.mem_filter.mp hsh_mem).2
  have hsh_in : sh ∈ laneOfKey k := (List.mem_filter.mp hsh_mem).1
  rw [← hspec] at hsh_in
  obtain ⟨b, hbl, hsb⟩ := List.mem_map.mp hsh_in
  have hbm : b ∈ members C (lcol hl.hlen i) := lblks_toFinset hl i ▸ List.mem_toFinset.mpr hbl
  have hrest_zero : ∀ a ∈ (members C (lcol hl.hlen i)).erase b, Shape.high (shape L a) = 0 := by
    intro a ha
    obtain ⟨hab, ham⟩ := mem_erase.mp ha
    have hal : a ∈ lblks hl.hlen i := List.mem_toFinset.mp (lblks_toFinset hl i ▸ ham)
    by_contra hne0
    have hpos_a : 0 < Shape.high (shape L a) := Nat.pos_of_ne_zero hne0
    have hcnt2 : 2 ≤ ((lblks hl.hlen i).filter fun x => decide (0 < Shape.high (shape L x))).length := by
      have hsub : ({a, b} : Finset Block) ⊆ ((lblks hl.hlen i).filter fun x => decide (0 < Shape.high (shape L x))).toFinset := by
        intro x hx
        rw [List.mem_toFinset, List.mem_filter]
        rcases mem_insert.mp hx with rfl | hx
        · exact ⟨hal, by simpa using hpos_a⟩
        · rw [mem_singleton.mp hx]; exact ⟨hbl, by simpa [hsb] using hsh_pos⟩
      have hc := (card_le_card hsub).trans (List.toFinset_card_le _)
      rw [card_pair hab] at hc; exact hc
    have hlen1 : ((lblks hl.hlen i).filter fun x => decide (0 < Shape.high (shape L x))).length = 1 := by
      have h1 : (((lblks hl.hlen i).filter fun x => decide (0 < Shape.high (shape L x))).map (shape L)) =
          (laneOfKey k).filter (fun s => decide (0 < Shape.high s)) := by
        rw [← hspec, List.filter_map]; rfl
      have := congrArg List.length h1
      rw [List.length_map, hfilt_len] at this
      exact this
    omega
  have hsz_b : b.card = Shape.size sh := congrArg Shape.size hsb
  refine ⟨b, hbm, large_of_mem hC hbm, hsz_b, congrArg Shape.high hsb, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
    have h0 := hrest_zero a ha
    refine mem_sdiff.mpr ⟨mem_univ x, fun hxH => ?_⟩
    have hpos : 0 < (a ∩ highPoints L).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxa, hxH⟩⟩
    change (a ∩ highPoints L).card = 0 at h0
    omega
  · have hcard_supp := supp_card_of_ctx hC hl i
    rw [supp_erase hC.valid hbm, card_sdiff]
    have hsub_b : b ⊆ supp C (lcol hl.hlen i) := fun x hx => mem_supp.mpr ⟨b, hbm, hx⟩
    rw [inter_eq_left.mpr hsub_b, hcard_supp, hsz_b]
    have harith : keyTotalSize k - Shape.size sh = keyRestLow k := by
      have hsplit : ∀ xs : List Shape,
          (xs.map Shape.size).sum =
          ((xs.filter fun s => Shape.high s == 0).map Shape.size).sum +
          ((xs.filter fun s => decide (0 < Shape.high s)).map Shape.size).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ih =>
          cases hxh : Shape.high x with
          | zero => simp [hxh, ih]; omega
          | succ m => simp [hxh, ih]; omega
      have hfl_eq : (laneOfKey k).filter (fun s => decide (0 < Shape.high s)) = [sh] := by
        cases hfl : (laneOfKey k).filter (fun s => decide (0 < Shape.high s)) with
        | nil => simp [hfl] at hfilt_len
        | cons a as =>
          cases as with
          | nil =>
            have : sh = a := by
              show ((laneOfKey k).filter fun s => decide (0 < Shape.high s)).headD (mkS 0 0) = a
              rw [hfl]; rfl
            rw [this]
          | cons _ _ => simp [hfl] at hfilt_len
      have hs := hsplit (laneOfKey k)
      rw [hfl_eq] at hs
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
      change ((laneOfKey k).map Shape.size).sum - Shape.size sh =
        (((laneOfKey k).filter fun s => Shape.high s == 0).map Shape.size).sum
      omega
    exact harith

private lemma high_sub_of_card_eq {L : Finset Block} {b : Block}
    (hcard : (b ∩ highPoints L).card = (highPoints L).card) : highPoints L ⊆ b := by
  have heq : b ∩ highPoints L = highPoints L := eq_of_subset_of_card_le inter_subset_right (by omega)
  intro x hx; rw [← heq] at hx; exact (mem_inter.mp hx).1

private lemma pair_of_diff_high {L : Finset Block} (h : Ctx L)
    {x₁ x₂ : Fin 12} (hx₁ : x₁ ∈ highPoints L) (hx₂ : x₂ ∈ highPoints L)
    {b₁ b₂ : Block} (hb₁ : b₁ ∈ large L) (hb₂ : b₂ ∈ large L)
    (hx₁b : x₁ ∈ b₁) (hx₂b : x₂ ∈ b₂) (hne : b₁ ≠ b₂) :
    x₁ ≠ x₂ ∧ ({x₁, x₂} : Block) ∈ L := by
  have hx12 : x₁ ≠ x₂ := fun e => hne (high_unique h hx₁ hb₁ hb₂ hx₁b (e ▸ hx₂b))
  have hx₂_not_b₁ : x₂ ∉ b₁ := fun hmem => hne (high_unique h hx₂ hb₁ hb₂ hmem hx₂b)
  exact ⟨hx12, pair_of_not_mem_high h hx₁ hb₁ hx₁b hx₂_not_b₁⟩

private lemma high_eq_union_two {L : Finset Block} (h : Ctx L)
    {b₁ b₂ : Block} (hb₁ : b₁ ∈ large L) (hb₂ : b₂ ∈ large L) (hne : b₁ ≠ b₂)
    (hsum : (b₁ ∩ highPoints L).card + (b₂ ∩ highPoints L).card = (highPoints L).card) :
    highPoints L = (b₁ ∩ highPoints L) ∪ (b₂ ∩ highPoints L) := by
  have hdis : Disjoint (b₁ ∩ highPoints L) (b₂ ∩ highPoints L) := by
    rw [disjoint_left]
    intro x hx1 hx2
    exact hne (high_unique h (mem_inter.mp hx1).2 hb₁ hb₂ (mem_inter.mp hx1).1 (mem_inter.mp hx2).1)
  have hsub : (b₁ ∩ highPoints L) ∪ (b₂ ∩ highPoints L) ⊆ highPoints L :=
    union_subset inter_subset_right inter_subset_right
  exact (eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint hdis]; omega)).symm

private lemma pairs_60111_with_u {L : Finset Block} {C : Assignment} (hC : AssignOK L C)
    {c : Fin 5} (hcard3 : (members C c).card = 3) (ht3 : ∀ t ∈ members C c, t.card = 3)
    {u : Fin 12} {S : Block} (huS : u ∉ S) (hsub : supp C c ⊆ insert u S) (hu : u ∈ supp C c) :
    ∑ t ∈ members C c, (t ∩ S).card.choose 2 = 7 := by
  obtain ⟨t₀, ht₀, hut₀⟩ := mem_supp.mp hu
  have hsum : ∑ t ∈ members C c, (t ∩ S).card.choose 2 =
      (t₀ ∩ S).card.choose 2 + ∑ t ∈ (members C c).erase t₀, (t ∩ S).card.choose 2 := by
    rw [← add_sum_erase _ _ ht₀]
  rw [hsum]
  have ht₀_inter : t₀ ∩ S = t₀.erase u := by
    ext x
    simp only [mem_inter, mem_erase]
    constructor
    · rintro ⟨hxt, hxS⟩; exact ⟨fun e => huS (e ▸ hxS), hxt⟩
    · rintro ⟨hxu, hxt⟩
      have hxin := hsub (mem_supp.mpr ⟨t₀, ht₀, hxt⟩)
      exact ⟨hxt, (mem_insert.mp hxin).resolve_left hxu⟩
  have hc0 : (t₀ ∩ S).card = 2 := by
    rw [ht₀_inter, card_erase_of_mem hut₀, ht3 t₀ ht₀]
  have hrest : ∀ t ∈ (members C c).erase t₀, (t ∩ S).card.choose 2 = 3 := by
    intro t ht
    obtain ⟨hne, htm⟩ := mem_erase.mp ht
    have hunot : u ∉ t := fun hut =>
      disjoint_left.mp (pairwise_disjoint_members hC.valid c htm ht₀ hne) hut hut₀
    have htsub : t ⊆ S := by
      intro x hxt
      have hxin := hsub (mem_supp.mpr ⟨t, htm, hxt⟩)
      exact (mem_insert.mp hxin).resolve_left (fun e => hunot (e ▸ hxt))
    rw [inter_eq_left.mpr htsub, ht3 t htm]; decide
  rw [hc0, sum_congr rfl hrest, sum_const, card_erase_of_mem ht₀, hcard3]
  decide

private lemma low_sdiff_b_eq {L : Finset Block} {b : Block} (hsub : highPoints L ⊆ b) :
    low L \ b = univ \ b := by
  ext x
  simp only [low, mem_sdiff, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨fun hxH => h (hsub hxH), h⟩⟩

private lemma univ_sdiff_b_card {b : Block} : (univ \ b).card = 12 - b.card := by
  rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]

private lemma freeIn_ge_of_low {C : Assignment} {c : Fin 5} {S : Block} :
    S.card - (supp C c).card ≤ (freeIn C c S).card := by
  have h1 := freeIn_card_eq (C := C) c S
  have h2 : (supp C c ∩ S).card ≤ (supp C c).card := card_le_card inter_subset_left
  omega

/-- Case C1: `h = 1`, `own = 50006` (`{b}` quad with 1 high pt), `d = 60111`. -/
private lemma case_c1 {L C ls ks} (h : Ctx L) (hC : AssignOK L C) (hl : LaneCtx L C ls ks)
    (hh1 : (highPoints L).card = 1) {own d : Fin 5} (hne : own ≠ d)
    (hown : lkey hl.hks_len own = 50006) (hd : lkey hl.hks_len d = 60111) : Goal L := by
  obtain ⟨b, hbm, hbL, hb4, hbH, _, _⟩ := lane_one_high hC hl own (by rw [hown]; rfl)
  rw [hown] at hb4 hbH; change b.card = 4 at hb4; change (b ∩ highPoints L).card = 1 at hbH
  have hhsub : highPoints L ⊆ b := high_sub_of_card_eq (by omega)
  have hsing : members C (lcol hl.hlen own) = {b} := by
    have hc1 : (members C (lcol hl.hlen own)).card = 1 := (members_card_eq hl own).trans (by rw [hown]; rfl)
    obtain ⟨a, ha⟩ := card_eq_one.mp hc1
    rw [ha] at hbm ⊢; rw [mem_singleton.mp hbm]
  obtain ⟨hd_low, hd_card, hd_mcard, hd_t3⟩ := lane_60111 hC hl d hd
  let S := univ \ b
  have hS8 : S.card = 8 := by rw [univ_sdiff_b_card, hb4]
  by_cases hf : 1 ≤ (freeIn C (lcol hl.hlen d) S).card
  · exact absorb_quad_high h hC hbL hb4 hhsub hd_low (by change (highPoints L).card ≤ (freeIn C (lcol hl.hlen d) S).card; omega)
  · have hcov : S ⊆ supp C (lcol hl.hlen d) := by
      intro x hx
      by_contra hxnot
      have hpos : 0 < (freeIn C (lcol hl.hlen d) S).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hx, hxnot⟩⟩
      omega
    have hdis_cnt : (b ∩ supp C (lcol hl.hlen d)).card = 1 := by
      have heq : supp C (lcol hl.hlen d) = (supp C (lcol hl.hlen d) ∩ b) ∪ S := by
        ext x; simp only [S, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
        by_cases hxb : x ∈ b
        · simp [hxb]
        · exact ⟨fun _ => Or.inr hxb, fun _ => hcov (mem_sdiff.mpr ⟨mem_univ x, hxb⟩)⟩
      have hdis : Disjoint (supp C (lcol hl.hlen d) ∩ b) S := by
        rw [disjoint_left]; intro x hx1 hx2; exact (mem_sdiff.mp hx2).2 (mem_inter.mp hx1).2
      have hc := congrArg Finset.card heq
      rw [hd_card, card_union_of_disjoint hdis, hS8, inter_comm] at hc
      omega
    -- Among 3 disjoint triples in d, at most 1 meets b, so some t ∈ members C (col d) is disjoint from b!
    have hex : ∃ t ∈ members C (lcol hl.hlen d), Disjoint t b := by
      by_contra! hall
      have hpick : ∀ t ∈ members C (lcol hl.hlen d), ∃ a, a ∈ t ∩ b :=
        fun t ht => not_disjoint_iff_nonempty_inter.mp (hall t ht)
      choose f hf using hpick
      let A := (members C (lcol hl.hlen d)).attach.image fun t => f t.1 t.2
      have hAcard : A.card = 3 := by
        rw [card_image_of_injective, card_attach, hd_mcard]
        intro t1 t2 heq
        apply Subtype.ext
        by_contra hne_t
        have heq' : f t1.1 t1.2 = f t2.1 t2.2 := heq
        exact disjoint_left.mp (pairwise_disjoint_members hC.valid _ t1.2 t2.2 hne_t)
          (mem_inter.mp (hf t1.1 t1.2)).1 (heq' ▸ (mem_inter.mp (hf t2.1 t2.2)).1)
      have hAsub : A ⊆ b ∩ supp C (lcol hl.hlen d) := by
        intro x hx
        obtain ⟨⟨t, ht⟩, _, rfl⟩ := mem_image.mp hx
        exact mem_inter.mpr ⟨(mem_inter.mp (hf t ht)).2, mem_supp.mpr ⟨t, ht, (mem_inter.mp (hf t ht)).1⟩⟩
      have := card_le_card hAsub; omega
    obtain ⟨t, htm, htdis⟩ := hex
    have hdis_own : ∀ a ∈ members C (lcol hl.hlen own), Disjoint t a := by
      intro a ha; rw [hsing, mem_singleton] at ha; subst ha; exact htdis
    obtain ⟨hC', hmd', _, _⟩ := move_block hC htm (lcol_inj hl hne.symm) hdis_own
    have hd_low' : supp (insert (t, lcol hl.hlen own) (C.erase (t, lcol hl.hlen d))) (lcol hl.hlen d) ⊆ low L := by
      intro x hx
      obtain ⟨a, ha, hxa⟩ := mem_supp.mp hx
      rw [hmd'] at ha
      exact hd_low (mem_supp.mpr ⟨a, mem_of_mem_erase ha, hxa⟩)
    have hfree' : 1 ≤ (freeIn (insert (t, lcol hl.hlen own) (C.erase (t, lcol hl.hlen d))) (lcol hl.hlen d) S).card := by
      have htsub : t ⊆ freeIn (insert (t, lcol hl.hlen own) (C.erase (t, lcol hl.hlen d))) (lcol hl.hlen d) S := by
        intro x hxt
        refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ x, fun hxb => disjoint_left.mp htdis hxt hxb⟩, ?_⟩
        intro hxsup
        obtain ⟨a, ha, hxa⟩ := mem_supp.mp hxsup
        rw [hmd'] at ha
        exact disjoint_left.mp (pairwise_disjoint_members hC.valid _ htm (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm) hxt hxa
      have := card_le_card htsub; rw [hd_t3 t htm] at this; omega
    exact absorb_quad_high h hC' hbL hb4 hhsub hd_low' (by change (highPoints L).card ≤ (freeIn _ _ S).card; omega)

/-- Case C2a: `h = 1`, `own = 20002`, `d = 60111`, and another lane `o` (`o ≠ own, o ≠ d`) is `60111` or has `low ≤ 8`. -/
private lemma case_c2a {L C ls ks} (h : Ctx L) (hC : AssignOK L C) (hl : LaneCtx L C ls ks)
    (hh1 : (highPoints L).card = 1) {own d o : Fin 5} (hnd : own ≠ d) (hno : own ≠ o) (hdo : d ≠ o)
    (hown : lkey hl.hks_len own = 20002) (hd : lkey hl.hks_len d = 60111)
    (ho_low0 : keyHighCount (lkey hl.hks_len o) = 0)
    (ho_ok : lkey hl.hks_len o = 60111 ∨ keyTotalSize (lkey hl.hks_len o) ≤ 8) : Goal L := by
  obtain ⟨b, hbm, hbL, hb3, hbH, _, _⟩ := lane_one_high hC hl own (by rw [hown]; rfl)
  rw [hown] at hb3 hbH; change b.card = 3 at hb3; change (b ∩ highPoints L).card = 1 at hbH
  have hhsub : highPoints L ⊆ b := high_sub_of_card_eq (by omega)
  obtain ⟨x, hxH_eq⟩ := card_eq_one.mp hh1
  have hxb : x ∈ b := hhsub (hxH_eq ▸ mem_singleton_self x)
  have hsing : members C (lcol hl.hlen own) = {b} := by
    have hc1 : (members C (lcol hl.hlen own)).card = 1 := (members_card_eq hl own).trans (by rw [hown]; rfl)
    obtain ⟨a, ha⟩ := card_eq_one.mp hc1
    rw [ha] at hbm ⊢; rw [mem_singleton.mp hbm]
  obtain ⟨hd_low, hd_card, hd_mcard, hd_t3⟩ := lane_60111 hC hl d hd
  have ho_low : supp C (lcol hl.hlen o) ⊆ low L := supp_sub_low_of_zero hl o ho_low0
  let S := univ \ b
  have hS_eq : low L \ b = S := low_sdiff_b_eq hhsub
  have hS9 : S.card = 9 := by rw [univ_sdiff_b_card, hb3]
  have hblow2 : (b ∩ low L).card = 2 := by
    have hdis : Disjoint (b ∩ highPoints L) (b ∩ low L) :=
      disjoint_left.mpr fun z hz1 hz2 => (mem_sdiff.mp (mem_inter.mp hz2).2).2 (mem_inter.mp hz1).2
    have hun : (b ∩ highPoints L) ∪ (b ∩ low L) = b := by
      ext z; simp only [low, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    have := congrArg Finset.card hun
    rw [card_union_of_disjoint hdis, hbH, hb3] at this; omega
  -- Helper: if any 60111 lane covers S, move b into it -> empty own lane -> 4-colorable!
  have hcover_win : ∀ c : Fin 5, c ≠ own → (supp C (lcol hl.hlen c)).card = 9 → S ⊆ supp C (lcol hl.hlen c) → Goal L := by
    intro c hco hcc hcov
    have hdis := disjoint_of_covers_nine hcc (by rw [hS_eq, hS9]) (hS_eq.symm ▸ hcov)
    obtain ⟨hC', hm_own', _, _⟩ := move_block hC hbm (lcol_inj hl hco.symm) hdis
    apply four_color_of_empty hC' (i := lcol hl.hlen own)
    rw [hm_own', hsing]; simp
  by_cases hcov_d : S ⊆ supp C (lcol hl.hlen d)
  · exact hcover_win d hnd.symm hd_card hcov_d
  -- Check if o has a free point in S!
  have ho_free : 1 ≤ (freeIn C (lcol hl.hlen o) S).card ∨ Goal L := by
    rcases ho_ok with ho6 | ho8
    · obtain ⟨_, ho_card, _, _⟩ := lane_60111 hC hl o ho6
      by_cases hcov_o : S ⊆ supp C (lcol hl.hlen o)
      · exact Or.inr (hcover_win o hno.symm ho_card hcov_o)
      · left
        obtain ⟨y, hyS, hy_not⟩ := Finset.not_subset.mp hcov_o
        exact card_pos.mpr ⟨y, mem_sdiff.mpr ⟨hyS, hy_not⟩⟩
    · left
      have hsc := supp_card_of_ctx hC hl o
      have hf := freeIn_ge_of_low (C := C) (c := lcol hl.hlen o) (S := S)
      omega
  rcases ho_free with ho_f1 | hwin
  · obtain ⟨t, htm, htdis⟩ := exists_disjoint_of_3lane hC hd_mcard hd_low (b := b) (by omega)
    have hdis_own : ∀ a ∈ members C (lcol hl.hlen own), Disjoint t a := by
      intro a ha; rw [hsing, mem_singleton] at ha; subst ha; exact htdis
    obtain ⟨hC', hmd', _, hmo'⟩ := move_block hC htm (lcol_inj hl hnd.symm) hdis_own
    let C' := insert (t, lcol hl.hlen own) (C.erase (t, lcol hl.hlen d))
    have hmo_eq : members C' (lcol hl.hlen o) = members C (lcol hl.hlen o) :=
      hmo' (lcol hl.hlen o) (lcol_inj hl hdo.symm) (lcol_inj hl hno.symm)
    have hsupp_o : supp C' (lcol hl.hlen o) = supp C (lcol hl.hlen o) := by
      unfold supp; rw [hmo_eq]
    have hd_low' : supp C' (lcol hl.hlen d) ⊆ low L := by
      intro z hz; obtain ⟨a, ha, hza⟩ := mem_supp.mp hz
      rw [hmd'] at ha; exact hd_low (mem_supp.mpr ⟨a, mem_of_mem_erase ha, hza⟩)
    have ho_low' : supp C' (lcol hl.hlen o) ⊆ low L := hsupp_o ▸ ho_low
    have hf_d' : 3 ≤ (freeIn C' (lcol hl.hlen d) S).card := by
      have htsub : t ⊆ freeIn C' (lcol hl.hlen d) S := by
        intro z hzt
        refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ z, fun hzb => disjoint_left.mp htdis hzt hzb⟩, ?_⟩
        intro hzsup; obtain ⟨a, ha, hza⟩ := mem_supp.mp hzsup
        rw [hmd'] at ha
        exact disjoint_left.mp (pairwise_disjoint_members hC.valid _ htm (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm) hzt hza
      exact (hd_t3 t htm) ▸ card_le_card htsub
    have ho_f1' : 0 < (freeIn C' (lcol hl.hlen o) S).card := by
      have heq : freeIn C' (lcol hl.hlen o) S = freeIn C (lcol hl.hlen o) S := by unfold freeIn; rw [hsupp_o]
      rw [heq]; omega
    obtain ⟨y₁, hy₁⟩ := card_pos.mp ho_f1'
    obtain ⟨y₂, hy₂, hy21⟩ := exists_mem_sdiff_of_lt (A := freeIn C' (lcol hl.hlen d) S) (B := {y₁}) (by simp; omega)
    exact absorb_1_2hits h hC' hxH_eq hbL hb3 hxb (lcol_inj hl hdo.symm) ho_low' hd_low' hy₁ hy₂
      (fun e => hy21 (mem_singleton.mpr e.symm))
  · exact hwin

/-- Case C2b: `h = 1`, `own` has 1 high triple and `restLow ≤ 7`, `d = 60111`, `s` has `low ≤ 7`. -/
private lemma case_c2b {L C ls ks} (h : Ctx L) (hC : AssignOK L C) (hl : LaneCtx L C ls ks)
    (hh1 : (highPoints L).card = 1) {own d s : Fin 5} (hnd : own ≠ d) (hns : own ≠ s) (hds : d ≠ s)
    (hown_hc : keyHighCount (lkey hl.hks_len own) = 1)
    (hown_sz : Shape.size (keyHighShape (lkey hl.hks_len own)) = 3)
    (hown_bh : Shape.high (keyHighShape (lkey hl.hks_len own)) = 1)
    (hown_rest : keyRestLow (lkey hl.hks_len own) ≤ 7)
    (hd : lkey hl.hks_len d = 60111)
    (hs_low0 : keyHighCount (lkey hl.hks_len s) = 0)
    (hs_sz : keyTotalSize (lkey hl.hks_len s) ≤ 7) : Goal L := by
  obtain ⟨b, hbm, hbL, hb3, hbH, hrest_low, hrest_card⟩ := lane_one_high hC hl own hown_hc
  rw [hown_sz] at hb3; rw [hown_bh] at hbH
  have hhsub : highPoints L ⊆ b := high_sub_of_card_eq (by omega)
  obtain ⟨x, hxH_eq⟩ := card_eq_one.mp hh1
  have hxb : x ∈ b := hhsub (hxH_eq ▸ mem_singleton_self x)
  obtain ⟨hd_low, hd_card, _, _⟩ := lane_60111 hC hl d hd
  have hs_low : supp C (lcol hl.hlen s) ⊆ low L := supp_sub_low_of_zero hl s hs_low0
  let S := univ \ b
  have hS_eq : low L \ b = S := low_sdiff_b_eq hhsub
  have hS9 : S.card = 9 := by rw [univ_sdiff_b_card, hb3]
  have hs_f2 : 2 ≤ (freeIn C (lcol hl.hlen s) S).card := by
    have := supp_card_of_ctx hC hl s
    have := freeIn_ge_of_low (C := C) (c := lcol hl.hlen s) (S := S); omega
  by_cases hcov : S ⊆ supp C (lcol hl.hlen d)
  · have hdis := disjoint_of_covers_nine hd_card (by rw [hS_eq, hS9]) (hS_eq.symm ▸ hcov)
    obtain ⟨hC', hm_own', _, hms'⟩ := move_block hC hbm (lcol_inj hl hnd) hdis
    let C' := insert (b, lcol hl.hlen d) (C.erase (b, lcol hl.hlen own))
    have hms_eq : members C' (lcol hl.hlen s) = members C (lcol hl.hlen s) :=
      hms' (lcol hl.hlen s) (lcol_inj hl hns.symm) (lcol_inj hl hds.symm)
    have hsupp_s : supp C' (lcol hl.hlen s) = supp C (lcol hl.hlen s) := by unfold supp; rw [hms_eq]
    have hown_low' : supp C' (lcol hl.hlen own) ⊆ low L := by unfold supp; rw [hm_own']; exact hrest_low
    have hown_card' : (supp C' (lcol hl.hlen own)).card ≤ 7 := by unfold supp; rw [hm_own']; omega
    have hown_f2 : 2 ≤ (freeIn C' (lcol hl.hlen own) S).card := by
      have := freeIn_ge_of_low (C := C') (c := lcol hl.hlen own) (S := S); omega
    have hs_f1' : 0 < (freeIn C' (lcol hl.hlen s) S).card := by
      have heq : freeIn C' (lcol hl.hlen s) S = freeIn C (lcol hl.hlen s) S := by unfold freeIn; rw [hsupp_s]
      rw [heq]; omega
    obtain ⟨y₁, hy₁⟩ := card_pos.mp hs_f1'
    obtain ⟨y₂, hy₂, hy21⟩ := exists_mem_sdiff_of_lt (A := freeIn C' (lcol hl.hlen own) S) (B := {y₁}) (by simp; omega)
    exact absorb_1_2hits h hC' hxH_eq hbL hb3 hxb (lcol_inj hl hns.symm) (hsupp_s ▸ hs_low) hown_low' hy₁ hy₂
      (fun e => hy21 (mem_singleton.mpr e.symm))
  · obtain ⟨y₁, hy₁S, hy₁_not⟩ := Finset.not_subset.mp hcov
    have hy₁ : y₁ ∈ freeIn C (lcol hl.hlen d) S := mem_sdiff.mpr ⟨hy₁S, hy₁_not⟩
    obtain ⟨y₂, hy₂, hy21⟩ := exists_mem_sdiff_of_lt (A := freeIn C (lcol hl.hlen s) S) (B := {y₁}) (by simp; omega)
    exact absorb_1_2hits h hC hxH_eq hbL hb3 hxb (lcol_inj hl hds) hd_low hs_low hy₁ hy₂
      (fun e => hy21 (mem_singleton.mpr e.symm))

/-- Case C3a: `h = 2`, `own = 40022` (two disjoint high triples `{b₁, b₂}`), `d = 60111`, `s` has `low ≤ 7`. -/
private lemma case_c3a {L C ls ks} (h : Ctx L) (hC : AssignOK L C) (hl : LaneCtx L C ls ks)
    (hh2 : (highPoints L).card = 2) {own d s : Fin 5} (hnd : own ≠ d) (hns : own ≠ s) (hds : d ≠ s)
    (hown : lkey hl.hks_len own = 40022) (hd : lkey hl.hks_len d = 60111)
    (hs_low0 : keyHighCount (lkey hl.hks_len s) = 0)
    (hs_sz : keyTotalSize (lkey hl.hks_len s) ≤ 7) : Goal L := by
  have hspec : (lblks hl.hlen own).map (shape L) = laneOfKey 40022 :=
    (hl.hspec own).trans (congrArg laneOfKey hown)
  cases hbl : lblks hl.hlen own with
  | nil => simp [hbl, laneOfKey] at hspec
  | cons b₁ r1 =>
    cases r1 with
    | nil => simp [hbl, laneOfKey] at hspec
    | cons b₂ r2 =>
      cases r2 with
      | cons _ _ => simp [hbl, laneOfKey] at hspec
      | nil =>
        simp only [hbl, laneOfKey, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hspec
        have hnod := lblks_nodup hl own
        rw [hbl, List.nodup_cons, List.mem_singleton] at hnod
        have hb12 : b₁ ≠ b₂ := hnod.1
        have hb₁m : b₁ ∈ members C (lcol hl.hlen own) := lblks_toFinset hl own ▸ by simp [hbl]
        have hb₂m : b₂ ∈ members C (lcol hl.hlen own) := lblks_toFinset hl own ▸ by simp [hbl]
        have hb₁L := large_of_mem hC hb₁m
        have hb₂L := large_of_mem hC hb₂m
        have hb₁3 : b₁.card = 3 := congrArg Shape.size hspec.1
        have hb₂3 : b₂.card = 3 := congrArg Shape.size hspec.2
        have hb₁H : (b₁ ∩ highPoints L).card = 1 := congrArg Shape.high hspec.1
        have hb₂H : (b₂ ∩ highPoints L).card = 1 := congrArg Shape.high hspec.2
        obtain ⟨x₁, hx₁_eq⟩ := card_eq_one.mp hb₁H
        obtain ⟨x₂, hx₂_eq⟩ := card_eq_one.mp hb₂H
        have hx₁m := mem_inter.mp (hx₁_eq ▸ mem_singleton_self x₁)
        have hx₂m := mem_inter.mp (hx₂_eq ▸ mem_singleton_self x₂)
        have hH_eq : highPoints L = {x₁, x₂} := by
          have hu := high_eq_union_two h hb₁L hb₂L hb12 (by omega)
          rw [hx₁_eq, hx₂_eq] at hu; simpa using hu
        obtain ⟨hx12, hpair12⟩ := pair_of_diff_high h hx₁m.2 hx₂m.2 hb₁L hb₂L hx₁m.1 hx₂m.1 hb12
        have hdis12 : Disjoint b₁ b₂ := pairwise_disjoint_members hC.valid _ hb₁m hb₂m hb12
        obtain ⟨hd_low, _, _, _⟩ := lane_60111 hC hl d hd
        have hs_low : supp C (lcol hl.hlen s) ⊆ low L := supp_sub_low_of_zero hl s hs_low0
        have hs_card : (supp C (lcol hl.hlen s)).card ≤ 7 := (supp_card_of_ctx hC hl s).trans_le hs_sz
        let F := freeIn C (lcol hl.hlen s) (low L)
        have hlow10 : (low L).card = 10 := by
          unfold low; rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hh2]
        have hF3 : 3 ≤ F.card := by
          have := freeIn_ge_of_low (C := C) (c := lcol hl.hlen s) (S := low L)
          change 3 ≤ (freeIn C (lcol hl.hlen s) (low L)).card; omega
        -- Pick y₁ ∈ F \ b₁ and y₂ ∈ F \ (insert y₁ b₂), using Disjoint b₁ b₂!
        have hb₁_low : (b₁ ∩ low L).card = 2 := by
          have hun : (b₁ ∩ highPoints L) ∪ (b₁ ∩ low L) = b₁ := by
            ext z; simp only [low, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
          have hd' : Disjoint (b₁ ∩ highPoints L) (b₁ ∩ low L) :=
            disjoint_left.mpr fun z hz1 hz2 => (mem_sdiff.mp (mem_inter.mp hz2).2).2 (mem_inter.mp hz1).2
          have := congrArg Finset.card hun; rw [card_union_of_disjoint hd', hb₁H, hb₁3] at this; omega
        have hb₂_low : (b₂ ∩ low L).card = 2 := by
          have hun : (b₂ ∩ highPoints L) ∪ (b₂ ∩ low L) = b₂ := by
            ext z; simp only [low, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
          have hd' : Disjoint (b₂ ∩ highPoints L) (b₂ ∩ low L) :=
            disjoint_left.mpr fun z hz1 hz2 => (mem_sdiff.mp (mem_inter.mp hz2).2).2 (mem_inter.mp hz1).2
          have := congrArg Finset.card hun; rw [card_union_of_disjoint hd', hb₂H, hb₂3] at this; omega
        -- At least 1 element of F is outside b₁ (|F \ b₁| ≥ 3 - 2 = 1). Even better:
        -- If ∃ y₁ ∈ F ∩ b₂, then y₁ ∉ b₁ (disjoint!), and |F \ b₂| ≥ 3 - 2 = 1 gives y₂ ∈ F \ b₂ (y₂ ≠ y₁)!
        -- Else F is disjoint from b₂, pick y₁ ∈ F \ b₁ (|F \ b₁| ≥ 1) and y₂ ∈ F \ {y₁} (|F| ≥ 3 ≥ 2)!
        have hpick : ∃ y₁ y₂, y₁ ∈ F ∧ y₂ ∈ F ∧ y₁ ≠ y₂ ∧ y₁ ∉ b₁ ∧ y₂ ∉ b₂ := by
          by_cases hmb : (F ∩ b₂).Nonempty
          · obtain ⟨y₁, hy₁⟩ := hmb
            obtain ⟨hy₁F, hy₁b₂⟩ := mem_inter.mp hy₁
            have hy₁notb₁ : y₁ ∉ b₁ := fun h1 => disjoint_left.mp hdis12 h1 hy₁b₂
            have hlt : (b₂ ∩ low L).card < F.card := by omega
            obtain ⟨y₂, hy₂F, hy₂not⟩ := exists_mem_sdiff_of_lt hlt
            have hy₂notb₂ : y₂ ∉ b₂ := fun h2 => hy₂not (mem_inter.mpr ⟨h2, (mem_sdiff.mp hy₂F).1⟩)
            exact ⟨y₁, y₂, hy₁F, hy₂F, fun e => hy₂notb₂ (e ▸ hy₁b₂), hy₁notb₁, hy₂notb₂⟩
          · obtain ⟨y₁, hy₁F, hy₁not⟩ := exists_mem_sdiff_of_lt (A := F) (B := b₁ ∩ low L) (by omega)
            have hy₁notb₁ : y₁ ∉ b₁ := fun h1 => hy₁not (mem_inter.mpr ⟨h1, (mem_sdiff.mp hy₁F).1⟩)
            obtain ⟨y₂, hy₂F, hy₂ne⟩ := exists_mem_sdiff_of_lt (A := F) (B := {y₁}) (by simp; omega)
            have hy₂notb₂ : y₂ ∉ b₂ := fun h2 => hmb ⟨y₂, mem_inter.mpr ⟨hy₂F, h2⟩⟩
            exact ⟨y₁, y₂, hy₁F, hy₂F, fun e => hy₂ne (mem_singleton.mpr e.symm), hy₁notb₁, hy₂notb₂⟩
        obtain ⟨y₁, y₂, hy₁F, hy₂F, hy12, hy₁b₁, hy₂b₂⟩ := hpick
        have hx₁y₁ : x₁ ≠ y₁ := fun e => hy₁b₁ (e ▸ hx₁m.1)
        have hx₂y₂ : x₂ ≠ y₂ := fun e => hy₂b₂ (e ▸ hx₂m.1)
        have hx₁y₂ : x₁ ≠ y₂ := fun e => (mem_sdiff.mp (mem_sdiff.mp hy₂F).1).2 (e ▸ hx₁m.2)
        have hx₂y₁ : x₂ ≠ y₁ := fun e => (mem_sdiff.mp (mem_sdiff.mp hy₁F).1).2 (e ▸ hx₂m.2)
        let ps : List ((Fin 12 × Fin 12) × Fin 5) :=
          [((x₁, x₂), lcol hl.hlen d), ((x₁, y₁), lcol hl.hlen s), ((x₂, y₂), lcol hl.hlen s)]
        have hps : PairsOK L C ps := by
          refine ⟨?_, ?_⟩
          · intro p hp
            simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl
            · exact ⟨hx12, hpair12, high_not_mem_low_supp hd_low hx₁m.2, high_not_mem_low_supp hd_low hx₂m.2⟩
            · exact ⟨hx₁y₁, pair_of_not_mem_high h hx₁m.2 hb₁L hx₁m.1 hy₁b₁,
                high_not_mem_low_supp hs_low hx₁m.2, (mem_sdiff.mp hy₁F).2⟩
            · exact ⟨hx₂y₂, pair_of_not_mem_high h hx₂m.2 hb₂L hx₂m.1 hy₂b₂,
                high_not_mem_low_supp hs_low hx₂m.2, (mem_sdiff.mp hy₂F).2⟩
          · simp only [ps, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, forall_const, and_true]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · exact ⟨pair_ne_of_same_left hx₂y₁ hx12, fun h0 => (lcol_inj hl hds h0).elim⟩
            · exact ⟨pair_ne_of_left_ne hx12 hx₁y₂, fun h0 => (lcol_inj hl hds h0).elim⟩
            · exact ⟨pair_ne_of_left_ne hx12 hx₁y₂, disjoint_pairs_of_all_ne hx12 hx₁y₂ hx₂y₁.symm hy12⟩
        apply goal_of_pairs hC hps
        · intro z hz
          rw [hH_eq] at hz
          rcases mem_insert.mp hz with hzx | hz
          · rw [hzx]
            have hdeg := degree_high_eq h hx₁m.2 hb₁L hx₁m.1
            have hcnt : 2 ≤ ps.countP (fun p => decide (x₁ = p.1.1 ∨ x₁ = p.1.2)) := by
              simp [ps, List.countP_cons]
            omega
          · rw [mem_singleton.mp hz]
            have hdeg := degree_high_eq h hx₂m.2 hb₂L hx₂m.1
            have hcnt : 2 ≤ ps.countP (fun p => decide (x₂ = p.1.1 ∨ x₂ = p.1.2)) := by
              simp [ps, List.countP_cons]
            omega
        · refine (card_filter_le _ _).trans ?_
          rw [hH_eq, card_pair hx12]

/-- Case C3b: `h = 2`, two high lanes: `i1 = 20002`, `i2` has 1 high block, and two `60111` lanes `d1, d2`. -/
private lemma case_c3b {L C ls ks} (h : Ctx L) (hC : AssignOK L C) (hl : LaneCtx L C ls ks)
    (hh2 : (highPoints L).card = 2) {i1 i2 d1 d2 : Fin 5}
    (h12 : i1 ≠ i2) (h1d1 : i1 ≠ d1) (h1d2 : i1 ≠ d2) (h2d1 : i2 ≠ d1) (h2d2 : i2 ≠ d2) (hd12 : d1 ≠ d2)
    (hi1 : lkey hl.hks_len i1 = 20002)
    (hi2_hc : keyHighCount (lkey hl.hks_len i2) = 1)
    (hi2_bh : Shape.high (keyHighShape (lkey hl.hks_len i2)) = 1)
    (hi2_sz : Shape.size (keyHighShape (lkey hl.hks_len i2)) ≤ 4)
    (hd1 : lkey hl.hks_len d1 = 60111) (hd2 : lkey hl.hks_len d2 = 60111) : Goal L := by
  obtain ⟨b₁, hb₁m, hb₁L, hb₁3, hb₁H, _, _⟩ := lane_one_high hC hl i1 (by rw [hi1]; rfl)
  rw [hi1] at hb₁3 hb₁H; change b₁.card = 3 at hb₁3; change (b₁ ∩ highPoints L).card = 1 at hb₁H
  obtain ⟨b₂, hb₂m, hb₂L, hb₂sz, hb₂H, _, _⟩ := lane_one_high hC hl i2 hi2_hc
  rw [hi2_bh] at hb₂H
  have hb12 : b₁ ≠ b₂ := by
    intro he; subst he
    have hq1 := members_iff.mp hb₁m; have hq2 := members_iff.mp hb₂m
    have hne : (b₁, lcol hl.hlen i1) ≠ (b₁, lcol hl.hlen i2) :=
      fun e => lcol_inj hl h12 (congrArg Prod.snd e)
    exact (hC.valid.2 _ hq1 _ hq2 hne).1 rfl
  obtain ⟨x₁, hx₁_eq⟩ := card_eq_one.mp hb₁H
  obtain ⟨x₂, hx₂_eq⟩ := card_eq_one.mp hb₂H
  have hx₁m := mem_inter.mp (hx₁_eq ▸ mem_singleton_self x₁)
  have hx₂m := mem_inter.mp (hx₂_eq ▸ mem_singleton_self x₂)
  have hH_eq : highPoints L = {x₁, x₂} := by
    have hu := high_eq_union_two h hb₁L hb₂L hb12 (by omega)
    rw [hx₁_eq, hx₂_eq] at hu; simpa using hu
  obtain ⟨hx12, hpair12⟩ := pair_of_diff_high h hx₁m.2 hx₂m.2 hb₁L hb₂L hx₁m.1 hx₂m.1 hb12
  have hsing1 : members C (lcol hl.hlen i1) = {b₁} := by
    have hc1 : (members C (lcol hl.hlen i1)).card = 1 := (members_card_eq hl i1).trans (by rw [hi1]; rfl)
    obtain ⟨a, ha⟩ := card_eq_one.mp hc1
    rw [ha] at hb₁m ⊢; rw [mem_singleton.mp hb₁m]
  obtain ⟨hd1_low, _, _, _⟩ := lane_60111 hC hl d1 hd1
  obtain ⟨hd2_low, _, hd2_mcard, hd2_t3⟩ := lane_60111 hC hl d2 hd2
  have hb₁_low : (b₁ ∩ low L).card = 2 := by
    have hun : (b₁ ∩ highPoints L) ∪ (b₁ ∩ low L) = b₁ := by
      ext z; simp only [low, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    have hd' : Disjoint (b₁ ∩ highPoints L) (b₁ ∩ low L) :=
      disjoint_left.mpr fun z hz1 hz2 => (mem_sdiff.mp (mem_inter.mp hz2).2).2 (mem_inter.mp hz1).2
    have := congrArg Finset.card hun; rw [card_union_of_disjoint hd', hb₁H, hb₁3] at this; omega
  obtain ⟨t, htm, htdis⟩ := exists_disjoint_of_3lane hC hd2_mcard hd2_low (b := b₁) (by omega)
  have hdis_i1 : ∀ a ∈ members C (lcol hl.hlen i1), Disjoint t a := by
    intro a ha; rw [hsing1, mem_singleton] at ha; subst ha; exact htdis
  obtain ⟨hC', hmd2', hmi1', hmo'⟩ := move_block hC htm (lcol_inj hl h1d2.symm) hdis_i1
  let C' := insert (t, lcol hl.hlen i1) (C.erase (t, lcol hl.hlen d2))
  have hmd1_eq : members C' (lcol hl.hlen d1) = members C (lcol hl.hlen d1) :=
    hmo' (lcol hl.hlen d1) (lcol_inj hl hd12) (lcol_inj hl h1d1.symm)
  have hsupp_d1 : supp C' (lcol hl.hlen d1) = supp C (lcol hl.hlen d1) := by unfold supp; rw [hmd1_eq]
  have hd2_low' : supp C' (lcol hl.hlen d2) ⊆ low L := by
    intro z hz; obtain ⟨a, ha, hza⟩ := mem_supp.mp hz
    rw [hmd2'] at ha; exact hd2_low (mem_supp.mpr ⟨a, mem_of_mem_erase ha, hza⟩)
  -- Pick y₁ ∈ t (in low L \ b₁, not in supp C' (col d2))
  have ht_pos : 0 < t.card := by rw [hd2_t3 t htm]; decide
  obtain ⟨y₁, hy₁t⟩ := card_pos.mp ht_pos
  have hy₁_low : y₁ ∈ low L := hd2_low (mem_supp.mpr ⟨t, htm, hy₁t⟩)
  have hy₁_not_b₁ : y₁ ∉ b₁ := fun h1 => disjoint_left.mp htdis hy₁t h1
  have hy₁_not_d2 : y₁ ∉ supp C' (lcol hl.hlen d2) := by
    intro hz; obtain ⟨a, ha, hza⟩ := mem_supp.mp hz; rw [hmd2'] at ha
    exact disjoint_left.mp (pairwise_disjoint_members hC.valid _ htm (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm) hy₁t hza
  -- Pick y₂ ∈ low L \ (b₁ ∪ t ∪ b₂): |low L| = 10, |b₁ ∩ low| = 2, |t| = 3, |b₂ ∩ low| ≤ 3 -> 10 - 8 = 2 ≥ 1!
  have hsupp_i1 : supp C' (lcol hl.hlen i1) = t ∪ b₁ := by
    unfold supp; rw [hmi1', hsing1]; simp
  have hlow10 : (low L).card = 10 := by
    unfold low; rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hh2]
  have hlt_low : ((b₁ ∩ low L) ∪ t ∪ (b₂ ∩ low L)).card < (low L).card := by
    have hb₂_low : (b₂ ∩ low L).card ≤ 3 := by
      have hun : (b₂ ∩ highPoints L) ∪ (b₂ ∩ low L) = b₂ := by
        ext z; simp only [low, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
      have hd' : Disjoint (b₂ ∩ highPoints L) (b₂ ∩ low L) :=
        disjoint_left.mpr fun z hz1 hz2 => (mem_sdiff.mp (mem_inter.mp hz2).2).2 (mem_inter.mp hz1).2
      have := congrArg Finset.card hun; rw [card_union_of_disjoint hd', hb₂H] at this; omega
    have h1 := (card_union_le ((b₁ ∩ low L) ∪ t) (b₂ ∩ low L)).trans
      (Nat.add_le_add_right (card_union_le (b₁ ∩ low L) t) _)
    rw [hb₁_low, hd2_t3 t htm] at h1; omega
  obtain ⟨y₂, hy₂_low, hy₂_not⟩ := exists_mem_sdiff_of_lt hlt_low
  have hy₂_not_b₂ : y₂ ∉ b₂ := fun h2 => hy₂_not (mem_union_right _ (mem_inter.mpr ⟨h2, hy₂_low⟩))
  have hy₂_not_i1 : y₂ ∉ supp C' (lcol hl.hlen i1) := by
    rw [hsupp_i1]; intro hm; rcases mem_union.mp hm with h1 | h1
    · exact hy₂_not (mem_union_left _ (mem_union_right _ h1))
    · exact hy₂_not (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨h1, hy₂_low⟩)))
  have hx₂_not_i1 : x₂ ∉ supp C' (lcol hl.hlen i1) := by
    rw [hsupp_i1]; intro hm; rcases mem_union.mp hm with h1 | h1
    · exact (mem_sdiff.mp (hd2_low (mem_supp.mpr ⟨t, htm, h1⟩))).2 hx₂m.2
    · exact hb12 (high_unique h hx₂m.2 hb₁L hb₂L h1 hx₂m.1)
  have hx₁y₁ : x₁ ≠ y₁ := fun e => hy₁_not_b₁ (e ▸ hx₁m.1)
  have hx₂y₂ : x₂ ≠ y₂ := fun e => hy₂_not_b₂ (e ▸ hx₂m.1)
  have hx₁y₂ : x₁ ≠ y₂ := fun e => (mem_sdiff.mp hy₂_low).2 (e ▸ hx₁m.2)
  have hx₂y₁ : x₂ ≠ y₁ := fun e => (mem_sdiff.mp hy₁_low).2 (e ▸ hx₂m.2)
  let ps : List ((Fin 12 × Fin 12) × Fin 5) :=
    [((x₁, x₂), lcol hl.hlen d1), ((x₁, y₁), lcol hl.hlen d2), ((x₂, y₂), lcol hl.hlen i1)]
  have hps : PairsOK L C' ps := by
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨hx12, hpair12, high_not_mem_low_supp (hsupp_d1 ▸ hd1_low) hx₁m.2,
          high_not_mem_low_supp (hsupp_d1 ▸ hd1_low) hx₂m.2⟩
      · exact ⟨hx₁y₁, pair_of_not_mem_high h hx₁m.2 hb₁L hx₁m.1 hy₁_not_b₁,
          high_not_mem_low_supp hd2_low' hx₁m.2, hy₁_not_d2⟩
      · exact ⟨hx₂y₂, pair_of_not_mem_high h hx₂m.2 hb₂L hx₂m.1 hy₂_not_b₂,
          hx₂_not_i1, hy₂_not_i1⟩
    · simp only [ps, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, forall_const, and_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact ⟨pair_ne_of_same_left hx₂y₁ hx12, fun h0 => (lcol_inj hl hd12 h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx12 hx₁y₂, fun h0 => (lcol_inj hl h1d1.symm h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx12 hx₁y₂, fun h0 => (lcol_inj hl h1d2.symm h0).elim⟩
  apply goal_of_pairs hC' hps
  · intro z hz
    rw [hH_eq] at hz
    rcases mem_insert.mp hz with hzx | hz
    · rw [hzx]
      have hdeg := degree_high_eq h hx₁m.2 hb₁L hx₁m.1
      have hcnt : 2 ≤ ps.countP (fun p => decide (x₁ = p.1.1 ∨ x₁ = p.1.2)) := by
        simp [ps, List.countP_cons]
      omega
    · rw [mem_singleton.mp hz]
      have hdeg := degree_high_eq h hx₂m.2 hb₂L hx₂m.1
      have h3le : 3 ≤ b₂.card := (mem_large_iff.mp hb₂L).2
      have hcnt : 2 ≤ ps.countP (fun p => decide (x₂ = p.1.1 ∨ x₂ = p.1.2)) := by
        simp [ps, List.countP_cons]
      omega
  · refine (card_filter_le _ _).trans ?_
    rw [hH_eq, card_pair hx12]

/-- Case C4: `h = 2`, `own = 50007` (`{b}` quad with 2 high pts), `d = 60111`. -/
private lemma case_c4 {L C ls ks} (h : Ctx L) (hC : AssignOK L C) (hl : LaneCtx L C ls ks)
    (hh2 : (highPoints L).card = 2) {own d : Fin 5} (hne : own ≠ d)
    (hown : lkey hl.hks_len own = 50007) (hd : lkey hl.hks_len d = 60111) : Goal L := by
  obtain ⟨b, hbm, hbL, hb4, hbH, _, _⟩ := lane_one_high hC hl own (by rw [hown]; rfl)
  rw [hown] at hb4 hbH; change b.card = 4 at hb4; change (b ∩ highPoints L).card = 2 at hbH
  have hhsub : highPoints L ⊆ b := high_sub_of_card_eq (by omega)
  have hsing : members C (lcol hl.hlen own) = {b} := by
    have hc1 : (members C (lcol hl.hlen own)).card = 1 := (members_card_eq hl own).trans (by rw [hown]; rfl)
    obtain ⟨a, ha⟩ := card_eq_one.mp hc1
    rw [ha] at hbm ⊢; rw [mem_singleton.mp hbm]
  obtain ⟨hd_low, _, hd_mcard, hd_t3⟩ := lane_60111 hC hl d hd
  have hblow2 : (b ∩ low L).card = 2 := by
    have hun : (b ∩ highPoints L) ∪ (b ∩ low L) = b := by
      ext z; simp only [low, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    have hd' : Disjoint (b ∩ highPoints L) (b ∩ low L) :=
      disjoint_left.mpr fun z hz1 hz2 => (mem_sdiff.mp (mem_inter.mp hz2).2).2 (mem_inter.mp hz1).2
    have := congrArg Finset.card hun; rw [card_union_of_disjoint hd', hbH, hb4] at this; omega
  obtain ⟨t, htm, htdis⟩ := exists_disjoint_of_3lane hC hd_mcard hd_low (b := b) (by omega)
  have hdis_own : ∀ a ∈ members C (lcol hl.hlen own), Disjoint t a := by
    intro a ha; rw [hsing, mem_singleton] at ha; subst ha; exact htdis
  obtain ⟨hC', hmd', _, _⟩ := move_block hC htm (lcol_inj hl hne.symm) hdis_own
  let C' := insert (t, lcol hl.hlen own) (C.erase (t, lcol hl.hlen d))
  have hd_low' : supp C' (lcol hl.hlen d) ⊆ low L := by
    intro z hz; obtain ⟨a, ha, hza⟩ := mem_supp.mp hz
    rw [hmd'] at ha; exact hd_low (mem_supp.mpr ⟨a, mem_of_mem_erase ha, hza⟩)
  have htsub : t ⊆ freeIn C' (lcol hl.hlen d) (univ \ b) := by
    intro z hzt
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ z, fun hzb => disjoint_left.mp htdis hzt hzb⟩, ?_⟩
    intro hzsup; obtain ⟨a, ha, hza⟩ := mem_supp.mp hzsup; rw [hmd'] at ha
    exact disjoint_left.mp (pairwise_disjoint_members hC.valid _ htm (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm) hzt hza
  have hfree : (highPoints L).card ≤ (freeIn C' (lcol hl.hlen d) (univ \ b)).card := by
    have := card_le_card htsub; rw [hd_t3 t htm] at this; omega
  exact absorb_quad_high h hC' hbL hb4 hhsub hd_low' hfree

/-- Helper for `h = 2` with a single high triple `(3, 2)`. -/
private lemma extract_h2_triple {L C ls ks} (hC : AssignOK L C) (hl : LaneCtx L C ls ks)
    (hh2 : (highPoints L).card = 2) {own : Fin 5}
    (hown_hc : keyHighCount (lkey hl.hks_len own) = 1)
    (hown_sz : Shape.size (keyHighShape (lkey hl.hks_len own)) = 3)
    (hown_bh : Shape.high (keyHighShape (lkey hl.hks_len own)) = 2) :
    ∃ b x₁ x₂, b ∈ members C (lcol hl.hlen own) ∧ b ∈ large L ∧ b.card = 3 ∧
      x₁ ≠ x₂ ∧ highPoints L = {x₁, x₂} ∧ x₁ ∈ b ∧ x₂ ∈ b ∧
      (b ∩ low L).card = 1 ∧ low L \ b = univ \ b ∧ (univ \ b).card = 9 ∧
      ((members C (lcol hl.hlen own)).erase b).biUnion id ⊆ low L ∧
      (((members C (lcol hl.hlen own)).erase b).biUnion id).card = keyRestLow (lkey hl.hks_len own) := by
  obtain ⟨b, hbm, hbL, hb3, hbH, hrl, hrc⟩ := lane_one_high hC hl own hown_hc
  rw [hown_sz] at hb3; rw [hown_bh] at hbH
  have hhsub : highPoints L ⊆ b := high_sub_of_card_eq (by omega)
  obtain ⟨x₁, x₂, hx12, hH_eq⟩ := card_eq_two.mp hh2
  have hx₁b : x₁ ∈ b := hhsub (hH_eq ▸ mem_insert_self x₁ {x₂})
  have hx₂b : x₂ ∈ b := hhsub (hH_eq ▸ mem_insert_of_mem (mem_singleton_self x₂))
  have hblow1 : (b ∩ low L).card = 1 := by
    have hun : (b ∩ highPoints L) ∪ (b ∩ low L) = b := by
      ext z; simp only [low, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    have hd' : Disjoint (b ∩ highPoints L) (b ∩ low L) :=
      disjoint_left.mpr fun z hz1 hz2 => (mem_sdiff.mp (mem_inter.mp hz2).2).2 (mem_inter.mp hz1).2
    have := congrArg Finset.card hun; rw [card_union_of_disjoint hd', hbH, hb3] at this; omega
  exact ⟨b, x₁, x₂, hbm, hbL, hb3, hx12, hH_eq, hx₁b, hx₂b, hblow1,
    low_sdiff_b_eq hhsub, by rw [univ_sdiff_b_card, hb3], hrl, hrc⟩

/-- Case C5a (with `s` having `low ≤ 7`): `h = 2`, `own = 20003`, `d = 60111`, `s` has `low ≤ 7`. -/
private lemma case_c5a_le7 {L C ls ks} (h : Ctx L) (hC : AssignOK L C) (hl : LaneCtx L C ls ks)
    (hh2 : (highPoints L).card = 2) {own d s : Fin 5} (hnd : own ≠ d) (hns : own ≠ s) (hds : d ≠ s)
    (hown : lkey hl.hks_len own = 20003) (hd : lkey hl.hks_len d = 60111)
    (hs_low0 : keyHighCount (lkey hl.hks_len s) = 0)
    (hs_sz : keyTotalSize (lkey hl.hks_len s) ≤ 7) : Goal L := by
  obtain ⟨b, x₁, x₂, hbm, hbL, hb3, hx12, hH_eq, hx₁b, hx₂b, hblow1, hS_eq, hS9, _, _⟩ :=
    extract_h2_triple hC hl hh2 (by rw [hown]; rfl) (by rw [hown]; rfl) (by rw [hown]; rfl)
  have hsing : members C (lcol hl.hlen own) = {b} := by
    have hc1 : (members C (lcol hl.hlen own)).card = 1 := (members_card_eq hl own).trans (by rw [hown]; rfl)
    obtain ⟨a, ha⟩ := card_eq_one.mp hc1
    rw [ha] at hbm ⊢; rw [mem_singleton.mp hbm]
  obtain ⟨hd_low, hd_card, hd_mcard, hd_t3⟩ := lane_60111 hC hl d hd
  have hs_low : supp C (lcol hl.hlen s) ⊆ low L := supp_sub_low_of_zero hl s hs_low0
  by_cases hcov : univ \ b ⊆ supp C (lcol hl.hlen d)
  · have hdis := disjoint_of_covers_nine hd_card (by rw [hS_eq, hS9]) (hS_eq.symm ▸ hcov)
    obtain ⟨hC', hm_own', _, _⟩ := move_block hC hbm (lcol_inj hl hnd) hdis
    apply four_color_of_empty hC' (i := lcol hl.hlen own)
    rw [hm_own', hsing]; simp
  · obtain ⟨t, htm, htdis⟩ := exists_disjoint_of_3lane hC hd_mcard hd_low (b := b) (by omega)
    have hdis_own : ∀ a ∈ members C (lcol hl.hlen own), Disjoint t a := by
      intro a ha; rw [hsing, mem_singleton] at ha; subst ha; exact htdis
    obtain ⟨hC', hmd', _, hmo'⟩ := move_block hC htm (lcol_inj hl hnd.symm) hdis_own
    let C' := insert (t, lcol hl.hlen own) (C.erase (t, lcol hl.hlen d))
    have hms_eq : members C' (lcol hl.hlen s) = members C (lcol hl.hlen s) :=
      hmo' (lcol hl.hlen s) (lcol_inj hl hds.symm) (lcol_inj hl hns.symm)
    have hsupp_s : supp C' (lcol hl.hlen s) = supp C (lcol hl.hlen s) := by unfold supp; rw [hms_eq]
    have hd_low' : supp C' (lcol hl.hlen d) ⊆ low L := by
      intro z hz; obtain ⟨a, ha, hza⟩ := mem_supp.mp hz
      rw [hmd'] at ha; exact hd_low (mem_supp.mpr ⟨a, mem_of_mem_erase ha, hza⟩)
    have hf_d' : 2 ≤ (freeIn C' (lcol hl.hlen d) (univ \ b)).card := by
      have htsub : t ⊆ freeIn C' (lcol hl.hlen d) (univ \ b) := by
        intro z hzt
        refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ z, fun hzb => disjoint_left.mp htdis hzt hzb⟩, ?_⟩
        intro hzsup; obtain ⟨a, ha, hza⟩ := mem_supp.mp hzsup; rw [hmd'] at ha
        exact disjoint_left.mp (pairwise_disjoint_members hC.valid _ htm (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm) hzt hza
      have := card_le_card htsub; rw [hd_t3 t htm] at this; omega
    have hf_s' : 2 ≤ (freeIn C' (lcol hl.hlen s) (univ \ b)).card := by
      have h1 := supp_card_of_ctx hC hl s
      have h2 := freeIn_ge_of_low (C := C') (c := lcol hl.hlen s) (S := univ \ b)
      rw [hsupp_s] at h2; omega
    exact absorb_2_2lanes h hC' hx12 hH_eq hbL hb3 hx₁b hx₂b (lcol_inj hl hds) hd_low' (hsupp_s ▸ hs_low) hf_d' hf_s'

/-- Case C5a (with 3 `60111` lanes): `h = 2`, `own = 20003`, `d1, d2, d3 = 60111`. -/
private lemma case_c5a_3x {L C ls ks} (h : Ctx L) (hC : AssignOK L C) (hl : LaneCtx L C ls ks)
    (hh2 : (highPoints L).card = 2) {own d1 d2 d3 : Fin 5}
    (hn1 : own ≠ d1) (hn2 : own ≠ d2) (hn3 : own ≠ d3)
    (h12 : d1 ≠ d2) (h13 : d1 ≠ d3) (h23 : d2 ≠ d3)
    (hown : lkey hl.hks_len own = 20003)
    (hd1 : lkey hl.hks_len d1 = 60111) (hd2 : lkey hl.hks_len d2 = 60111) (hd3 : lkey hl.hks_len d3 = 60111) :
    Goal L := by
  obtain ⟨b, x₁, x₂, hbm, hbL, hb3, hx12, hH_eq, hx₁b, hx₂b, hblow1, hS_eq, hS9, _, _⟩ :=
    extract_h2_triple hC hl hh2 (by rw [hown]; rfl) (by rw [hown]; rfl) (by rw [hown]; rfl)
  have hsing : members C (lcol hl.hlen own) = {b} := by
    have hc1 : (members C (lcol hl.hlen own)).card = 1 := (members_card_eq hl own).trans (by rw [hown]; rfl)
    obtain ⟨a, ha⟩ := card_eq_one.mp hc1
    rw [ha] at hbm ⊢; rw [mem_singleton.mp hbm]
  obtain ⟨hd1_low, hd1_card, hd1_mcard, hd1_t3⟩ := lane_60111 hC hl d1 hd1
  obtain ⟨hd2_low, hd2_card, _, _⟩ := lane_60111 hC hl d2 hd2
  obtain ⟨hd3_low, hd3_card, _, _⟩ := lane_60111 hC hl d3 hd3
  have hcover_win : ∀ c : Fin 5, c ≠ own → (supp C (lcol hl.hlen c)).card = 9 → univ \ b ⊆ supp C (lcol hl.hlen c) → Goal L := by
    intro c hco hcc hcov
    have hdis := disjoint_of_covers_nine hcc (by rw [hS_eq, hS9]) (hS_eq.symm ▸ hcov)
    obtain ⟨hC', hm_own', _, _⟩ := move_block hC hbm (lcol_inj hl hco.symm) hdis
    apply four_color_of_empty hC' (i := lcol hl.hlen own)
    rw [hm_own', hsing]; simp
  by_cases hc2 : univ \ b ⊆ supp C (lcol hl.hlen d2)
  · exact hcover_win d2 hn2.symm hd2_card hc2
  by_cases hc3 : univ \ b ⊆ supp C (lcol hl.hlen d3)
  · exact hcover_win d3 hn3.symm hd3_card hc3
  obtain ⟨y₂, hy₂S, hy₂_not⟩ := Finset.not_subset.mp hc2
  obtain ⟨y₃, hy₃S, hy₃_not⟩ := Finset.not_subset.mp hc3
  obtain ⟨t, htm, htdis⟩ := exists_disjoint_of_3lane hC hd1_mcard hd1_low (b := b) (by omega)
  have hdis_own : ∀ a ∈ members C (lcol hl.hlen own), Disjoint t a := by
    intro a ha; rw [hsing, mem_singleton] at ha; subst ha; exact htdis
  obtain ⟨hC', hmd1', _, hmo'⟩ := move_block hC htm (lcol_inj hl hn1.symm) hdis_own
  let C' := insert (t, lcol hl.hlen own) (C.erase (t, lcol hl.hlen d1))
  have hmd2_eq : members C' (lcol hl.hlen d2) = members C (lcol hl.hlen d2) :=
    hmo' (lcol hl.hlen d2) (lcol_inj hl h12.symm) (lcol_inj hl hn2.symm)
  have hmd3_eq : members C' (lcol hl.hlen d3) = members C (lcol hl.hlen d3) :=
    hmo' (lcol hl.hlen d3) (lcol_inj hl h13.symm) (lcol_inj hl hn3.symm)
  have hsupp2 : supp C' (lcol hl.hlen d2) = supp C (lcol hl.hlen d2) := by unfold supp; rw [hmd2_eq]
  have hsupp3 : supp C' (lcol hl.hlen d3) = supp C (lcol hl.hlen d3) := by unfold supp; rw [hmd3_eq]
  have hd1_low' : supp C' (lcol hl.hlen d1) ⊆ low L := by
    intro z hz; obtain ⟨a, ha, hza⟩ := mem_supp.mp hz
    rw [hmd1'] at ha; exact hd1_low (mem_supp.mpr ⟨a, mem_of_mem_erase ha, hza⟩)
  have hf1_3 : 3 ≤ (freeIn C' (lcol hl.hlen d1) (univ \ b)).card := by
    have htsub : t ⊆ freeIn C' (lcol hl.hlen d1) (univ \ b) := by
      intro z hzt
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ z, fun hzb => disjoint_left.mp htdis hzt hzb⟩, ?_⟩
      intro hzsup; obtain ⟨a, ha, hza⟩ := mem_supp.mp hzsup; rw [hmd1'] at ha
      exact disjoint_left.mp (pairwise_disjoint_members hC.valid _ htm (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm) hzt hza
    exact (hd1_t3 t htm) ▸ card_le_card htsub
  have hy₂' : y₂ ∈ freeIn C' (lcol hl.hlen d2) (univ \ b) := mem_sdiff.mpr ⟨hy₂S, hsupp2 ▸ hy₂_not⟩
  have hy₃' : y₃ ∈ freeIn C' (lcol hl.hlen d3) (univ \ b) := mem_sdiff.mpr ⟨hy₃S, hsupp3 ▸ hy₃_not⟩
  exact absorb_2_one_two_small h hC' hx12 hH_eq hbL hb3 hx₁b hx₂b
    (lcol_inj hl h12) (lcol_inj hl h13) (lcol_inj hl h23)
    hd1_low' (hsupp2 ▸ hd2_low) (hsupp3 ▸ hd3_low) (Nat.le_of_succ_le hf1_3) hy₂' hy₃' (Or.inr (Or.inr hf1_3))

/-- Case C5b: `h = 2`, 1 high triple `(3,2)`, two low lanes `s1, s2` each with `low ≤ 7`. -/
private lemma case_c5b {L C ls ks} (h : Ctx L) (hC : AssignOK L C) (hl : LaneCtx L C ls ks)
    (hh2 : (highPoints L).card = 2) {own s1 s2 : Fin 5} (hs12 : s1 ≠ s2)
    (hown_hc : keyHighCount (lkey hl.hks_len own) = 1)
    (hown_sz : Shape.size (keyHighShape (lkey hl.hks_len own)) = 3)
    (hown_bh : Shape.high (keyHighShape (lkey hl.hks_len own)) = 2)
    (hs1_low0 : keyHighCount (lkey hl.hks_len s1) = 0) (hs1_sz : keyTotalSize (lkey hl.hks_len s1) ≤ 7)
    (hs2_low0 : keyHighCount (lkey hl.hks_len s2) = 0) (hs2_sz : keyTotalSize (lkey hl.hks_len s2) ≤ 7) :
    Goal L := by
  obtain ⟨b, x₁, x₂, _, hbL, hb3, hx12, hH_eq, hx₁b, hx₂b, _, _, hS9, _, _⟩ :=
    extract_h2_triple hC hl hh2 hown_hc hown_sz hown_bh
  have hf1 : 2 ≤ (freeIn C (lcol hl.hlen s1) (univ \ b)).card := by
    have := supp_card_of_ctx hC hl s1
    have := freeIn_ge_of_low (C := C) (c := lcol hl.hlen s1) (S := univ \ b); omega
  have hf2 : 2 ≤ (freeIn C (lcol hl.hlen s2) (univ \ b)).card := by
    have := supp_card_of_ctx hC hl s2
    have := freeIn_ge_of_low (C := C) (c := lcol hl.hlen s2) (S := univ \ b); omega
  exact absorb_2_2lanes h hC hx12 hH_eq hbL hb3 hx₁b hx₂b (lcol_inj hl hs12)
    (supp_sub_low_of_zero hl s1 hs1_low0) (supp_sub_low_of_zero hl s2 hs2_low0) hf1 hf2

/-- Case C5c: `h = 2`, 1 high triple `(3,2)` with `restLow ≤ 7`, two `60111` lanes `d1, d2`, one lane `s` with `low ≤ 6`. -/
private lemma case_c5c {L C ls ks} (h : Ctx L) (hC : AssignOK L C) (hl : LaneCtx L C ls ks)
    (hh2 : (highPoints L).card = 2) {own d1 d2 s : Fin 5}
    (hn1 : own ≠ d1) (hn2 : own ≠ d2) (hns : own ≠ s) (h12 : d1 ≠ d2) (h1s : d1 ≠ s) (h2s : d2 ≠ s)
    (hown_hc : keyHighCount (lkey hl.hks_len own) = 1)
    (hown_sz : Shape.size (keyHighShape (lkey hl.hks_len own)) = 3)
    (hown_bh : Shape.high (keyHighShape (lkey hl.hks_len own)) = 2)
    (hown_rest : keyRestLow (lkey hl.hks_len own) ≤ 7)
    (hd1 : lkey hl.hks_len d1 = 60111) (hd2 : lkey hl.hks_len d2 = 60111)
    (hs_low0 : keyHighCount (lkey hl.hks_len s) = 0) (hs_sz : keyTotalSize (lkey hl.hks_len s) ≤ 6) :
    Goal L := by
  obtain ⟨b, x₁, x₂, hbm, hbL, hb3, hx12, hH_eq, hx₁b, hx₂b, _, hS_eq, hS9, hrl, hrc⟩ :=
    extract_h2_triple hC hl hh2 hown_hc hown_sz hown_bh
  obtain ⟨hd1_low, hd1_card, _, _⟩ := lane_60111 hC hl d1 hd1
  obtain ⟨hd2_low, hd2_card, _, _⟩ := lane_60111 hC hl d2 hd2
  have hs_low : supp C (lcol hl.hlen s) ⊆ low L := supp_sub_low_of_zero hl s hs_low0
  have hf_s3 : 3 ≤ (freeIn C (lcol hl.hlen s) (univ \ b)).card := by
    have := supp_card_of_ctx hC hl s
    have := freeIn_ge_of_low (C := C) (c := lcol hl.hlen s) (S := univ \ b); omega
  have hcover_win : ∀ c : Fin 5, c ≠ own → c ≠ s → (supp C (lcol hl.hlen c)).card = 9 → univ \ b ⊆ supp C (lcol hl.hlen c) → Goal L := by
    intro c hco hcs hcc hcov
    have hdis := disjoint_of_covers_nine hcc (by rw [hS_eq, hS9]) (hS_eq.symm ▸ hcov)
    obtain ⟨hC', hm_own', _, hmo'⟩ := move_block hC hbm (lcol_inj hl hco.symm) hdis
    let C' := insert (b, lcol hl.hlen c) (C.erase (b, lcol hl.hlen own))
    have hms_eq : members C' (lcol hl.hlen s) = members C (lcol hl.hlen s) :=
      hmo' (lcol hl.hlen s) (lcol_inj hl hns.symm) (lcol_inj hl hcs.symm)
    have hsupp_s : supp C' (lcol hl.hlen s) = supp C (lcol hl.hlen s) := by unfold supp; rw [hms_eq]
    have hown_low' : supp C' (lcol hl.hlen own) ⊆ low L := by unfold supp; rw [hm_own']; exact hrl
    have hown_card' : (supp C' (lcol hl.hlen own)).card ≤ 7 := by unfold supp; rw [hm_own']; omega
    have hf_own' : 2 ≤ (freeIn C' (lcol hl.hlen own) (univ \ b)).card := by
      have := freeIn_ge_of_low (C := C') (c := lcol hl.hlen own) (S := univ \ b); omega
    have hf_s' : 2 ≤ (freeIn C' (lcol hl.hlen s) (univ \ b)).card := by
      have heq : freeIn C' (lcol hl.hlen s) (univ \ b) = freeIn C (lcol hl.hlen s) (univ \ b) := by
        unfold freeIn; rw [hsupp_s]
      rw [heq]; omega
    exact absorb_2_2lanes h hC' hx12 hH_eq hbL hb3 hx₁b hx₂b (lcol_inj hl hns) hown_low' (hsupp_s ▸ hs_low) hf_own' hf_s'
  by_cases hc1 : univ \ b ⊆ supp C (lcol hl.hlen d1)
  · exact hcover_win d1 hn1.symm h1s hd1_card hc1
  by_cases hc2 : univ \ b ⊆ supp C (lcol hl.hlen d2)
  · exact hcover_win d2 hn2.symm h2s hd2_card hc2
  obtain ⟨y₁, hy₁S, hy₁_not⟩ := Finset.not_subset.mp hc1
  obtain ⟨y₂, hy₂S, hy₂_not⟩ := Finset.not_subset.mp hc2
  exact absorb_2_one_two_small h hC hx12 hH_eq hbL hb3 hx₁b hx₂b
    (lcol_inj hl h1s.symm) (lcol_inj hl h2s.symm) (lcol_inj hl h12)
    hs_low hd1_low hd2_low (by omega)
    (mem_sdiff.mpr ⟨hy₁S, hy₁_not⟩) (mem_sdiff.mpr ⟨hy₂S, hy₂_not⟩) (Or.inr (Or.inr hf_s3))

/-- Case C5d: `h = 2`, `ks = [40013, 60111, 60111, 60111, 70015]`. -/
private lemma case_c5d {L C ls ks} (h : Ctx L) (hC : AssignOK L C) (hl : LaneCtx L C ls ks)
    (hh2 : (highPoints L).card = 2)
    (hks : ks = [40013, 60111, 60111, 60111, 70015]) : Goal L := by
  have hk0 : lkey hl.hks_len 0 = 40013 := by simp [lkey, hks]
  have hk1 : lkey hl.hks_len 1 = 60111 := by simp [lkey, hks]
  have hk2 : lkey hl.hks_len 2 = 60111 := by simp [lkey, hks]
  have hk3 : lkey hl.hks_len 3 = 60111 := by simp [lkey, hks]
  have hk4 : lkey hl.hks_len 4 = 70015 := by simp [lkey, hks]
  obtain ⟨b, x₁, x₂, hbm, hbL, hb3, hx12, hH_eq, hx₁b, hx₂b, hblow1, hS_eq, hS9, hrl, hrc⟩ :=
    extract_h2_triple hC hl hh2 (by rw [hk0]; rfl) (by rw [hk0]; rfl) (by rw [hk0]; rfl)
  rw [hk0] at hrc; change (((members C (lcol hl.hlen 0)).erase b).biUnion id).card = 3 at hrc
  obtain ⟨hd1_low, hd1_card, hd1_mcard, hd1_t3⟩ := lane_60111 hC hl 1 hk1
  obtain ⟨hd2_low, hd2_card, hd2_mcard, hd2_t3⟩ := lane_60111 hC hl 2 hk2
  obtain ⟨hd3_low, hd3_card, hd3_mcard, hd3_t3⟩ := lane_60111 hC hl 3 hk3
  have hs_low : supp C (lcol hl.hlen 4) ⊆ low L := supp_sub_low_of_zero hl 4 (by rw [hk4]; rfl)
  have hs_card : (supp C (lcol hl.hlen 4)).card = 7 := (supp_card_of_ctx hC hl 4).trans (by rw [hk4]; rfl)
  have hf4_2 : 2 ≤ (freeIn C (lcol hl.hlen 4) (univ \ b)).card := by
    have := freeIn_ge_of_low (C := C) (c := lcol hl.hlen 4) (S := univ \ b); omega
  have hcover_win : ∀ c : Fin 5, c ≠ 0 → c ≠ 4 → (supp C (lcol hl.hlen c)).card = 9 → univ \ b ⊆ supp C (lcol hl.hlen c) → Goal L := by
    intro c hc0 hc4 hcc hcov
    have hdis := disjoint_of_covers_nine hcc (by rw [hS_eq, hS9]) (hS_eq.symm ▸ hcov)
    obtain ⟨hC', hm0', _, hmo'⟩ := move_block hC hbm (lcol_inj hl hc0.symm) hdis
    let C' := insert (b, lcol hl.hlen c) (C.erase (b, lcol hl.hlen 0))
    have hm4_eq : members C' (lcol hl.hlen 4) = members C (lcol hl.hlen 4) :=
      hmo' (lcol hl.hlen 4) (lcol_inj hl (by decide)) (lcol_inj hl hc4.symm)
    have hsupp4 : supp C' (lcol hl.hlen 4) = supp C (lcol hl.hlen 4) := by unfold supp; rw [hm4_eq]
    have h0_low' : supp C' (lcol hl.hlen 0) ⊆ low L := by unfold supp; rw [hm0']; exact hrl
    have hf0' : 2 ≤ (freeIn C' (lcol hl.hlen 0) (univ \ b)).card := by
      have hcard0' : (supp C' (lcol hl.hlen 0)).card = 3 := by unfold supp; rw [hm0']; exact hrc
      have := freeIn_ge_of_low (C := C') (c := lcol hl.hlen 0) (S := univ \ b); omega
    have hf4' : 2 ≤ (freeIn C' (lcol hl.hlen 4) (univ \ b)).card := by
      have heq : freeIn C' (lcol hl.hlen 4) (univ \ b) = freeIn C (lcol hl.hlen 4) (univ \ b) := by
        unfold freeIn; rw [hsupp4]
      rw [heq]; exact hf4_2
    exact absorb_2_2lanes h hC' hx12 hH_eq hbL hb3 hx₁b hx₂b (lcol_inj hl (by decide)) h0_low' (hsupp4 ▸ hs_low) hf0' hf4'
  by_cases hc1 : univ \ b ⊆ supp C (lcol hl.hlen 1)
  · exact hcover_win 1 (by decide) (by decide) hd1_card hc1
  by_cases hc2 : univ \ b ⊆ supp C (lcol hl.hlen 2)
  · exact hcover_win 2 (by decide) (by decide) hd2_card hc2
  by_cases hc3 : univ \ b ⊆ supp C (lcol hl.hlen 3)
  · exact hcover_win 3 (by decide) (by decide) hd3_card hc3
  obtain ⟨y₁, hy₁S, hy₁_not⟩ := Finset.not_subset.mp hc1
  obtain ⟨y₂, hy₂S, hy₂_not⟩ := Finset.not_subset.mp hc2
  obtain ⟨y₃, hy₃S, hy₃_not⟩ := Finset.not_subset.mp hc3
  have hy₁ : y₁ ∈ freeIn C (lcol hl.hlen 1) (univ \ b) := mem_sdiff.mpr ⟨hy₁S, hy₁_not⟩
  have hy₂ : y₂ ∈ freeIn C (lcol hl.hlen 2) (univ \ b) := mem_sdiff.mpr ⟨hy₂S, hy₂_not⟩
  have hy₃ : y₃ ∈ freeIn C (lcol hl.hlen 3) (univ \ b) := mem_sdiff.mpr ⟨hy₃S, hy₃_not⟩
  by_cases h3 : 3 ≤ (freeIn C (lcol hl.hlen 4) (univ \ b)).card
  · exact absorb_2_one_two_small h hC hx12 hH_eq hbL hb3 hx₁b hx₂b
      (lcol_inj hl (by decide)) (lcol_inj hl (by decide)) (lcol_inj hl (by decide))
      hs_low hd1_low hd2_low hf4_2 hy₁ hy₂ (Or.inr (Or.inr h3))
  by_cases h12 : y₁ ≠ y₂
  · exact absorb_2_one_two_small h hC hx12 hH_eq hbL hb3 hx₁b hx₂b
      (lcol_inj hl (by decide)) (lcol_inj hl (by decide)) (lcol_inj hl (by decide))
      hs_low hd1_low hd2_low hf4_2 hy₁ hy₂ (Or.inl h12)
  by_cases h13 : y₁ ≠ y₃
  · exact absorb_2_one_two_small h hC hx12 hH_eq hbL hb3 hx₁b hx₂b
      (lcol_inj hl (by decide)) (lcol_inj hl (by decide)) (lcol_inj hl (by decide))
      hs_low hd1_low hd3_low hf4_2 hy₁ hy₃ (Or.inl h13)
  by_cases hnot4 : y₁ ∉ freeIn C (lcol hl.hlen 4) (univ \ b)
  · exact absorb_2_one_two_small h hC hx12 hH_eq hbL hb3 hx₁b hx₂b
      (lcol_inj hl (by decide)) (lcol_inj hl (by decide)) (lcol_inj hl (by decide))
      hs_low hd1_low hd2_low hf4_2 hy₁ hy₂ (Or.inr (Or.inl hnot4))
  -- Now y₁ = y₂ = y₃ ∈ freeIn C (col 4) (univ \ b) and |freeIn C (col 4) (univ \ b)| = 2!
  -- Count pairs inside T = (univ \ b).erase y₁ (card 8, C(8,2) = 28): 7 + 7 + 7 + 9 = 30 > 28!
  exfalso
  push_neg at h12 h13 hnot4
  obtain ⟨u, hu_eq⟩ := card_eq_one.mp hblow1
  have hu_mem := mem_inter.mp (hu_eq ▸ mem_singleton_self u)
  let T := (univ \ b).erase y₁
  have hT8 : T.card = 8 := by rw [card_erase_of_mem hy₁S, hS9]
  have hu_not_T : u ∉ T := fun huT => (mem_sdiff.mp (mem_erase.mp huT).2).2 hu_mem.1
  have hlow_eq : low L = insert u (univ \ b) := by
    ext z; simp only [mem_insert, mem_sdiff, mem_univ, true_and]
    constructor
    · intro hz
      by_cases hzb : z ∈ b
      · left; exact mem_singleton.mp (hu_eq ▸ mem_inter.mpr ⟨hzb, hz⟩)
      · exact Or.inr hzb
    · rintro (rfl | hzb)
      · exact hu_mem.2
      · have hzS : z ∈ univ \ b := mem_sdiff.mpr ⟨mem_univ z, hzb⟩
        rw [← hS_eq] at hzS; exact (mem_sdiff.mp hzS).1
  have h60111_sub : ∀ j : Fin 5, supp C (lcol hl.hlen j) ⊆ low L → (supp C (lcol hl.hlen j)).card = 9 →
      y₁ ∉ supp C (lcol hl.hlen j) → supp C (lcol hl.hlen j) ⊆ insert u T ∧ u ∈ supp C (lcol hl.hlen j) := by
    intro j hj_low hj_card hj_noty
    have hsub_uT : supp C (lcol hl.hlen j) ⊆ insert u T := by
      intro z hz
      have hzl := hlow_eq ▸ hj_low hz
      rcases mem_insert.mp hzl with hzu | hzS
      · exact hzu ▸ mem_insert_self u T
      · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => hj_noty (e ▸ hz), hzS⟩)
    have hcard_uT : (insert u T).card = 9 := by rw [card_insert_of_notMem hu_not_T, hT8]
    have heq : supp C (lcol hl.hlen j) = insert u T := eq_of_subset_of_card_le hsub_uT (by omega)
    exact ⟨hsub_uT, heq ▸ mem_insert_self u T⟩
  obtain ⟨hs1_sub, hs1_u⟩ := h60111_sub 1 hd1_low hd1_card hy₁_not
  obtain ⟨hs2_sub, hs2_u⟩ := h60111_sub 2 hd2_low hd2_card (h12 ▸ hy₂_not)
  obtain ⟨hs3_sub, hs3_u⟩ := h60111_sub 3 hd3_low hd3_card (h13 ▸ hy₃_not)
  have hp1 := pairs_60111_with_u hC hd1_mcard hd1_t3 hu_not_T hs1_sub hs1_u
  have hp2 := pairs_60111_with_u hC hd2_mcard hd2_t3 hu_not_T hs2_sub hs2_u
  have hp3 := pairs_60111_with_u hC hd3_mcard hd3_t3 hu_not_T hs3_sub hs3_u
  -- For lane 4 (70015): |freeIn C (col 4) (univ \ b)| = 2, |supp| = 7, so supp ⊆ univ \ b, and y₁ ∉ supp -> supp ⊆ T!
  have hs4_sub_S : supp C (lcol hl.hlen 4) ⊆ univ \ b := by
    have h1 := freeIn_card_eq (C := C) (lcol hl.hlen 4) (univ \ b)
    have hcard_inter : (supp C (lcol hl.hlen 4) ∩ (univ \ b)).card = 7 := by
      have : (supp C (lcol hl.hlen 4) ∩ (univ \ b)).card ≤ 7 := hs_card ▸ card_le_card inter_subset_left
      omega
    have heq : supp C (lcol hl.hlen 4) ∩ (univ \ b) = supp C (lcol hl.hlen 4) :=
      eq_of_subset_of_card_le inter_subset_left (by omega)
    intro z hz; rw [← heq] at hz; exact (mem_inter.mp hz).2
  have hs4_sub_T : supp C (lcol hl.hlen 4) ⊆ T := fun z hz =>
    mem_erase.mpr ⟨fun e => (mem_sdiff.mp hnot4).2 (e ▸ hz), hs4_sub_S hz⟩
  have hp4 : ∑ t ∈ members C (lcol hl.hlen 4), (t ∩ T).card.choose 2 = 9 := by
    have hspec4 : (lblks hl.hlen 4).map (shape L) = laneOfKey 70015 :=
      (hl.hspec 4).trans (congrArg laneOfKey hk4)
    cases hbl : lblks hl.hlen 4 with
    | nil => simp [hbl, laneOfKey] at hspec4
    | cons a1 r1 =>
      cases r1 with
      | nil => simp [hbl, laneOfKey] at hspec4
      | cons a2 r2 =>
        cases r2 with
        | cons _ _ => simp [hbl, laneOfKey] at hspec4
        | nil =>
          simp only [hbl, laneOfKey, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hspec4
          have hnod := lblks_nodup hl 4; rw [hbl, List.nodup_cons, List.mem_singleton] at hnod
          have hm4 : members C (lcol hl.hlen 4) = {a1, a2} := by rw [← lblks_toFinset hl 4, hbl]; simp
          have ha1T : a1 ⊆ T := fun z hz => hs4_sub_T (mem_supp.mpr ⟨a1, hm4 ▸ mem_insert_self _ _, hz⟩)
          have ha2T : a2 ⊆ T := fun z hz => hs4_sub_T (mem_supp.mpr ⟨a2, hm4 ▸ mem_insert_of_mem (mem_singleton_self _), hz⟩)
          have hc1 : a1.card = 3 := congrArg Shape.size hspec4.1
          have hc2 : a2.card = 4 := congrArg Shape.size hspec4.2
          rw [hm4, sum_pair hnod.1, inter_eq_left.mpr ha1T, inter_eq_left.mpr ha2T, hc1, hc2]; decide
  -- Disjointness of members across distinct lanes 1, 2, 3, 4
  have hdis_lanes : ∀ i j : Fin 5, i ≠ j → Disjoint (members C (lcol hl.hlen i)) (members C (lcol hl.hlen j)) := by
    intro i j hij
    rw [disjoint_left]; intro a hai haj
    have hne : (a, lcol hl.hlen i) ≠ (a, lcol hl.hlen j) := fun e => lcol_inj hl hij (congrArg Prod.snd e)
    exact (hC.valid.2 _ (members_iff.mp hai) _ (members_iff.mp haj) hne).1 rfl
  let B := members C (lcol hl.hlen 1) ∪ members C (lcol hl.hlen 2) ∪ members C (lcol hl.hlen 3) ∪ members C (lcol hl.hlen 4)
  have hBL : B ⊆ large L := by
    intro a ha
    have hm : ∃ j : Fin 5, a ∈ members C (lcol hl.hlen j) := by
      simp only [B, mem_union] at ha
      rcases ha with ((h1 | h2) | h3) | h4
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
      · exact ⟨3, h3⟩
      · exact ⟨4, h4⟩
    obtain ⟨j, hj⟩ := hm
    exact large_of_mem hC hj
  have hpc := pair_count_in_S h hBL T
  have hsumB : ∑ a ∈ B, (a ∩ T).card.choose 2 = 30 := by
    simp only [B]
    rw [sum_union (by simp [disjoint_union_left, hdis_lanes]),
      sum_union (by simp [disjoint_union_left, hdis_lanes]),
      sum_union (hdis_lanes 1 2 (by decide)), hp1, hp2, hp3, hp4]
  rw [hsumB, hT8] at hpc
  have : Nat.choose 8 2 = 28 := by decide
  omega

/-- Case C5e: `h = 2`, `ks = [20001, 40013, 60111, 90115, 90115]`. -/
private lemma case_c5e {L C ls ks} (h : Ctx L) (hC : AssignOK L C) (hl : LaneCtx L C ls ks)
    (hh2 : (highPoints L).card = 2)
    (hks : ks = [20001, 40013, 60111, 90115, 90115]) : Goal L := by
  have hk0 : lkey hl.hks_len 0 = 20001 := by simp [lkey, hks]
  have hk1 : lkey hl.hks_len 1 = 40013 := by simp [lkey, hks]
  have hk2 : lkey hl.hks_len 2 = 60111 := by simp [lkey, hks]
  have hk3 : lkey hl.hks_len 3 = 90115 := by simp [lkey, hks]
  have hk4 : lkey hl.hks_len 4 = 90115 := by simp [lkey, hks]
  obtain ⟨b, x₁, x₂, hbm, hbL, hb3, hx12, hH_eq, hx₁b, hx₂b, hblow1, hS_eq, hS9, hrl1, hrc1⟩ :=
    extract_h2_triple hC hl hh2 (by rw [hk1]; rfl) (by rw [hk1]; rfl) (by rw [hk1]; rfl)
  rw [hk1] at hrc1; change (((members C (lcol hl.hlen 1)).erase b).biUnion id).card = 3 at hrc1
  have h0_low : supp C (lcol hl.hlen 0) ⊆ low L := supp_sub_low_of_zero hl 0 (by rw [hk0]; rfl)
  have h0_card : (supp C (lcol hl.hlen 0)).card = 3 := (supp_card_of_ctx hC hl 0).trans (by rw [hk0]; rfl)
  have h0_mcard : (members C (lcol hl.hlen 0)).card = 1 := (members_card_eq hl 0).trans (by rw [hk0]; rfl)
  obtain ⟨t₁, ht₁_eq⟩ := card_eq_one.mp h0_mcard
  have ht₁m : t₁ ∈ members C (lcol hl.hlen 0) := ht₁_eq ▸ mem_singleton_self t₁
  have ht₁3 : t₁.card = 3 := by
    have := supp_card hC.valid (lcol hl.hlen 0); rw [ht₁_eq, sum_singleton] at this; omega
  have ht₁_low : t₁ ⊆ low L := fun z hz => h0_low (mem_supp.mpr ⟨t₁, ht₁m, hz⟩)
  obtain ⟨hd2_low, hd2_card, hd2_mcard, hd2_t3⟩ := lane_60111 hC hl 2 hk2
  have h3_low : supp C (lcol hl.hlen 3) ⊆ low L := supp_sub_low_of_zero hl 3 (by rw [hk3]; rfl)
  have h4_low : supp C (lcol hl.hlen 4) ⊆ low L := supp_sub_low_of_zero hl 4 (by rw [hk4]; rfl)
  have h3_mcard : (members C (lcol hl.hlen 3)).card = 3 := (members_card_eq hl 3).trans (by rw [hk3]; rfl)
  have h4_mcard : (members C (lcol hl.hlen 4)).card = 3 := (members_card_eq hl 4).trans (by rw [hk4]; rfl)
  -- Subcase 1: col 2 covers S = univ \ b -> move b into col 2 -> absorb_2_2lanes on col 0 and col 1!
  by_cases hcov2 : univ \ b ⊆ supp C (lcol hl.hlen 2)
  · have hdis := disjoint_of_covers_nine hd2_card (by rw [hS_eq, hS9]) (hS_eq.symm ▸ hcov2)
    obtain ⟨hC', hm1', _, hmo'⟩ := move_block hC hbm (lcol_inj hl (by decide)) hdis
    let C' := insert (b, lcol hl.hlen 2) (C.erase (b, lcol hl.hlen 1))
    have hm0_eq : members C' (lcol hl.hlen 0) = members C (lcol hl.hlen 0) :=
      hmo' (lcol hl.hlen 0) (lcol_inj hl (by decide)) (lcol_inj hl (by decide))
    have hsupp0 : supp C' (lcol hl.hlen 0) = supp C (lcol hl.hlen 0) := by unfold supp; rw [hm0_eq]
    have hf0' : 2 ≤ (freeIn C' (lcol hl.hlen 0) (univ \ b)).card := by
      have := freeIn_ge_of_low (C := C') (c := lcol hl.hlen 0) (S := univ \ b); rw [hsupp0] at this; omega
    have hf1' : 2 ≤ (freeIn C' (lcol hl.hlen 1) (univ \ b)).card := by
      have hcard1' : (supp C' (lcol hl.hlen 1)).card = 3 := by unfold supp; rw [hm1']; exact hrc1
      have := freeIn_ge_of_low (C := C') (c := lcol hl.hlen 1) (S := univ \ b); omega
    have h1_low' : supp C' (lcol hl.hlen 1) ⊆ low L := by unfold supp; rw [hm1']; exact hrl1
    exact absorb_2_2lanes h hC' hx12 hH_eq hbL hb3 hx₁b hx₂b (lcol_inj hl (by decide)) (hsupp0 ▸ h0_low) h1_low' hf0' hf1'
  -- Helper for Subcase 2: if any block B in j ∈ {2, 3, 4} is disjoint from t₁, move B into col 0 -> absorb_2_2lanes on col 0 and col j!
  have hmove_B : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → supp C (lcol hl.hlen j) ⊆ low L →
      (∃ B ∈ members C (lcol hl.hlen j), Disjoint B t₁ ∧ B.card ≤ 4) → Goal L := by
    intro j hj0 hj1 hj_low ⟨B, hBm, hBdis, hB4⟩
    have hdis0 : ∀ a ∈ members C (lcol hl.hlen 0), Disjoint B a := by
      intro a ha; rw [ht₁_eq, mem_singleton] at ha; subst ha; exact hBdis
    obtain ⟨hC', hmj', hm0', _⟩ := move_block hC hBm (lcol_inj hl hj0) hdis0
    let C' := insert (B, lcol hl.hlen 0) (C.erase (B, lcol hl.hlen j))
    have h0_low' : supp C' (lcol hl.hlen 0) ⊆ low L := by
      intro z hz; obtain ⟨a, ha, hza⟩ := mem_supp.mp hz
      rw [hm0', ht₁_eq] at ha
      rcases mem_insert.mp ha with haB | ha
      · exact hj_low (mem_supp.mpr ⟨B, hBm, haB ▸ hza⟩)
      · rw [mem_singleton.mp ha] at hza; exact ht₁_low hza
    have hj_low' : supp C' (lcol hl.hlen j) ⊆ low L := by
      intro z hz; obtain ⟨a, ha, hza⟩ := mem_supp.mp hz
      rw [hmj'] at ha; exact hj_low (mem_supp.mpr ⟨a, mem_of_mem_erase ha, hza⟩)
    have h0_card' : (supp C' (lcol hl.hlen 0)).card ≤ 7 := by
      have hsub : supp C' (lcol hl.hlen 0) ⊆ B ∪ t₁ := by
        intro z hz; obtain ⟨a, ha, hza⟩ := mem_supp.mp hz; rw [hm0', ht₁_eq] at ha
        rcases mem_insert.mp ha with rfl | ha
        · exact mem_union_left _ hza
        · exact mem_union_right _ ((mem_singleton.mp ha) ▸ hza)
      have := (card_le_card hsub).trans (card_union_le B t₁); omega
    have hf0' : 2 ≤ (freeIn C' (lcol hl.hlen 0) (univ \ b)).card := by
      have := freeIn_ge_of_low (C := C') (c := lcol hl.hlen 0) (S := univ \ b); omega
    have hf_j' : 2 ≤ (freeIn C' (lcol hl.hlen j) (univ \ b)).card := by
      have hB3 : 3 ≤ B.card := (mem_large_iff.mp (large_of_mem hC hBm)).2
      have hB_in_low : B ⊆ low L := fun z hz => hj_low (mem_supp.mpr ⟨B, hBm, hz⟩)
      have hBsub : B \ (b ∩ low L) ⊆ freeIn C' (lcol hl.hlen j) (univ \ b) := by
        intro z hz
        obtain ⟨hzB, hz_not_bl⟩ := mem_sdiff.mp hz
        refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ z, fun hzb => hz_not_bl (mem_inter.mpr ⟨hzb, hB_in_low hzB⟩)⟩, ?_⟩
        intro hzsup; obtain ⟨a, ha, hza⟩ := mem_supp.mp hzsup; rw [hmj'] at ha
        exact disjoint_left.mp (pairwise_disjoint_members hC.valid _ hBm (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm) hzB hza
      have h1 := card_le_card hBsub
      have h2 := card_sdiff_add_card_inter B (b ∩ low L)
      have h3 : (B ∩ (b ∩ low L)).card ≤ (b ∩ low L).card := card_le_card inter_subset_right
      omega
    exact absorb_2_2lanes h hC' hx12 hH_eq hbL hb3 hx₁b hx₂b (lcol_inj hl hj0.symm) h0_low' hj_low' hf0' hf_j'
  have hall_le4 : ∀ j : Fin 5, lkey hl.hks_len j = 60111 ∨ lkey hl.hks_len j = 90115 →
      ∀ B ∈ members C (lcol hl.hlen j), B.card ≤ 4 := by
    intro j hj B hBm
    have hBl : B ∈ lblks hl.hlen j := List.mem_toFinset.mp (lblks_toFinset hl j ▸ hBm)
    have hsh : shape L B ∈ laneOfKey (lkey hl.hks_len j) := hl.hspec j ▸ List.mem_map_of_mem hBl
    rcases hj with hj | hj <;> rw [hj] at hsh
    · simp only [laneOfKey, List.mem_cons, List.not_mem_nil, or_false] at hsh
      rcases hsh with hs | hs | hs <;> (have := congrArg Shape.size hs; change B.card = 3 at this; omega)
    · simp only [laneOfKey, List.mem_cons, List.not_mem_nil, or_false] at hsh
      rcases hsh with hs | hs | hs
      · have := congrArg Shape.size hs; change B.card = 3 at this; omega
      · have := congrArg Shape.size hs; change B.card = 3 at this; omega
      · have := congrArg Shape.size hs; change B.card = 4 at this; omega
  by_cases h2dis : ∃ B ∈ members C (lcol hl.hlen 2), Disjoint B t₁
  · obtain ⟨B, hBm, hBd⟩ := h2dis
    exact hmove_B 2 (by decide) (by decide) hd2_low ⟨B, hBm, hBd, hall_le4 2 (Or.inl hk2) B hBm⟩
  by_cases h3dis : ∃ B ∈ members C (lcol hl.hlen 3), Disjoint B t₁
  · obtain ⟨B, hBm, hBd⟩ := h3dis
    exact hmove_B 3 (by decide) (by decide) h3_low ⟨B, hBm, hBd, hall_le4 3 (Or.inr hk3) B hBm⟩
  by_cases h4dis : ∃ B ∈ members C (lcol hl.hlen 4), Disjoint B t₁
  · obtain ⟨B, hBm, hBd⟩ := h4dis
    exact hmove_B 4 (by decide) (by decide) h4_low ⟨B, hBm, hBd, hall_le4 4 (Or.inr hk4) B hBm⟩
  -- Subcase 3: every block in lanes 2, 3, 4 meets t₁! Then each w ∈ t₁ lies in 1 block of each of lanes 2, 3, 4!
  push_neg at h2dis h3dis h4dis
  have hcover_t1 : ∀ j : Fin 5, (members C (lcol hl.hlen j)).card = 3 →
      (∀ B ∈ members C (lcol hl.hlen j), ¬ Disjoint B t₁) →
      ∀ w ∈ t₁, ∃ B ∈ members C (lcol hl.hlen j), w ∈ B := by
    intro j hj3 hjmeet w hw
    have hpick : ∀ B ∈ members C (lcol hl.hlen j), ∃ a, a ∈ B ∩ t₁ :=
      fun B hB => not_disjoint_iff_nonempty_inter.mp (hjmeet B hB)
    choose f hf using hpick
    let A := (members C (lcol hl.hlen j)).attach.image fun B => f B.1 B.2
    have hAsub : A ⊆ t₁ := by
      intro z hz; obtain ⟨⟨B, hB⟩, _, rfl⟩ := mem_image.mp hz; exact (mem_inter.mp (hf B hB)).2
    have hAcard : A.card = 3 := by
      rw [card_image_of_injective, card_attach, hj3]
      intro a1 a2 heq
      apply Subtype.ext; by_contra hne
      have heq' : f a1.1 a1.2 = f a2.1 a2.2 := heq
      exact disjoint_left.mp (pairwise_disjoint_members hC.valid _ a1.2 a2.2 hne)
        (mem_inter.mp (hf a1.1 a1.2)).1 (heq' ▸ (mem_inter.mp (hf a2.1 a2.2)).1)
    have hAeq : A = t₁ := eq_of_subset_of_card_le hAsub (by omega)
    rw [← hAeq] at hw
    obtain ⟨⟨B, hB⟩, _, rfl⟩ := mem_image.mp hw
    exact ⟨B, hB, (mem_inter.mp (hf B hB)).1⟩
  -- Extract t₀ from col 1 (`members C (col 1) = {b, t₀}`)
  have hm1_card : (members C (lcol hl.hlen 1)).card = 2 := (members_card_eq hl 1).trans (by rw [hk1]; rfl)
  have hm1_er : ((members C (lcol hl.hlen 1)).erase b).card = 1 := by rw [card_erase_of_mem hbm, hm1_card]
  obtain ⟨t₀, ht₀_eq⟩ := card_eq_one.mp hm1_er
  have ht₀m_er : t₀ ∈ (members C (lcol hl.hlen 1)).erase b := ht₀_eq ▸ mem_singleton_self t₀
  have ht₀m : t₀ ∈ members C (lcol hl.hlen 1) := mem_of_mem_erase ht₀m_er
  have ht₀_low : t₀ ⊆ low L := fun z hz => hrl1 (mem_biUnion.mpr ⟨t₀, ht₀m_er, hz⟩)
  have ht₀3 : t₀.card = 3 := by
    have : ((members C (lcol hl.hlen 1)).erase b).biUnion id = t₀ := by rw [ht₀_eq]; simp
    rw [← this]; exact hrc1
  -- Prove Disjoint t₀ t₁ by counting neighbors of w ∈ t₀ ∩ t₁ inside low L \ t₁ (card 7)!
  have hdis_t01 : Disjoint t₀ t₁ := by
    rw [disjoint_left]
    intro w hwt₀ hwt₁
    obtain ⟨B2, hB2m, hwB2⟩ := hcover_t1 2 hd2_mcard h2dis w hwt₁
    obtain ⟨B3, hB3m, hwB3⟩ := hcover_t1 3 h3_mcard h3dis w hwt₁
    obtain ⟨B4, hB4m, hwB4⟩ := hcover_t1 4 h4_mcard h4dis w hwt₁
    have hne_lane : ∀ (i j : Fin 5) {a₁ a₂}, i ≠ j → a₁ ∈ members C (lcol hl.hlen i) → a₂ ∈ members C (lcol hl.hlen j) → a₁ ≠ a₂ := by
      intro i j a₁ a₂ hij h1 h2 he; subst he
      exact (hC.valid.2 _ (members_iff.mp h1) _ (members_iff.mp h2) (fun e => lcol_inj hl hij (congrArg Prod.snd e))).1 rfl
    have hlow_nb : ∀ (j : Fin 5) {B}, j ≠ 0 → supp C (lcol hl.hlen j) ⊆ low L → B ∈ members C (lcol hl.hlen j) → w ∈ B →
        B \ {w} ⊆ low L \ t₁ ∧ 2 ≤ (B \ {w}).card := by
      intro j B hj0 hj_low hBm hwB
      have hBne : B ≠ t₁ := hne_lane j 0 hj0 hBm ht₁m
      have hB3 : 3 ≤ B.card := (mem_large_iff.mp (large_of_mem hC hBm)).2
      refine ⟨fun z hz => ?_, by rw [card_sdiff, singleton_inter_of_mem hwB, card_singleton]; omega⟩
      obtain ⟨hzB, hzw⟩ := mem_sdiff.mp hz
      have hne_w : z ≠ w := fun e => hzw (mem_singleton.mpr e)
      refine mem_sdiff.mpr ⟨hj_low (mem_supp.mpr ⟨B, hBm, hzB⟩), fun hzt₁ => ?_⟩
      have hle := h.hlin B (mem_large_iff.mp (large_of_mem hC hBm)).1 t₁ (mem_large_iff.mp (large_of_mem hC ht₁m)).1 hBne
      have h2 : ({w, z} : Block) ⊆ B ∩ t₁ := by
        intro q hq; rcases mem_insert.mp hq with rfl | hq
        · exact mem_inter.mpr ⟨hwB, hwt₁⟩
        · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨hzB, hzt₁⟩
      have hc := card_le_card h2; rw [card_pair hne_w.symm] at hc; omega
    obtain ⟨hB2_sub, hB2_c⟩ := hlow_nb 2 (by decide) hd2_low hB2m hwB2
    obtain ⟨hB3_sub, hB3_c⟩ := hlow_nb 3 (by decide) h3_low hB3m hwB3
    obtain ⟨hB4_sub, hB4_c⟩ := hlow_nb 4 (by decide) h4_low hB4m hwB4
    have ht0_sub : t₀ \ {w} ⊆ low L \ t₁ := by
      intro z hz
      obtain ⟨hzt, hzw⟩ := mem_sdiff.mp hz
      have hne_w : z ≠ w := fun e => hzw (mem_singleton.mpr e)
      refine mem_sdiff.mpr ⟨ht₀_low hzt, fun hzt₁ => ?_⟩
      have hne01 : t₀ ≠ t₁ := hne_lane 1 0 (by decide) ht₀m ht₁m
      have hle := h.hlin t₀ (mem_large_iff.mp (large_of_mem hC ht₀m)).1 t₁ (mem_large_iff.mp (large_of_mem hC ht₁m)).1 hne01
      have h2 : ({w, z} : Block) ⊆ t₀ ∩ t₁ := by
        intro q hq; rcases mem_insert.mp hq with rfl | hq
        · exact mem_inter.mpr ⟨hwt₀, hwt₁⟩
        · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨hzt, hzt₁⟩
      have hc := card_le_card h2; rw [card_pair hne_w.symm] at hc; omega
    have ht0_c : 2 ≤ (t₀ \ {w}).card := by
      rw [card_sdiff, singleton_inter_of_mem hwt₀, card_singleton, ht₀3]
    have hdis_nb : ∀ {A₁ A₂ : Block}, A₁ ∈ large L → A₂ ∈ large L → A₁ ≠ A₂ → w ∈ A₁ → w ∈ A₂ → Disjoint (A₁ \ {w}) (A₂ \ {w}) := by
      intro A₁ A₂ h1 h2 hne hw1 hw2
      rw [disjoint_left]; intro z hz1 hz2
      obtain ⟨hzA1, hzw⟩ := mem_sdiff.mp hz1
      have hne_w : z ≠ w := fun e => hzw (mem_singleton.mpr e)
      have hle := h.hlin A₁ (mem_large_iff.mp h1).1 A₂ (mem_large_iff.mp h2).1 hne
      have h2sub : ({w, z} : Block) ⊆ A₁ ∩ A₂ := by
        intro q hq; rcases mem_insert.mp hq with rfl | hq
        · exact mem_inter.mpr ⟨hw1, hw2⟩
        · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨hzA1, (mem_sdiff.mp hz2).1⟩
      have hc := card_le_card h2sub; rw [card_pair hne_w.symm] at hc; omega
    have hU_sub : (t₀ \ {w}) ∪ (B2 \ {w}) ∪ (B3 \ {w}) ∪ (B4 \ {w}) ⊆ low L \ t₁ :=
      union_subset (union_subset (union_subset ht0_sub hB2_sub) hB3_sub) hB4_sub
    have hd_02 := hdis_nb (large_of_mem hC ht₀m) (large_of_mem hC hB2m) (hne_lane 1 2 (by decide) ht₀m hB2m) hwt₀ hwB2
    have hd_03 := hdis_nb (large_of_mem hC ht₀m) (large_of_mem hC hB3m) (hne_lane 1 3 (by decide) ht₀m hB3m) hwt₀ hwB3
    have hd_04 := hdis_nb (large_of_mem hC ht₀m) (large_of_mem hC hB4m) (hne_lane 1 4 (by decide) ht₀m hB4m) hwt₀ hwB4
    have hd_23 := hdis_nb (large_of_mem hC hB2m) (large_of_mem hC hB3m) (hne_lane 2 3 (by decide) hB2m hB3m) hwB2 hwB3
    have hd_24 := hdis_nb (large_of_mem hC hB2m) (large_of_mem hC hB4m) (hne_lane 2 4 (by decide) hB2m hB4m) hwB2 hwB4
    have hd_34 := hdis_nb (large_of_mem hC hB3m) (large_of_mem hC hB4m) (hne_lane 3 4 (by decide) hB3m hB4m) hwB3 hwB4
    have hcard_U := card_le_card hU_sub
    rw [card_union_of_disjoint (by simp [disjoint_union_left, hd_04, hd_24, hd_34]),
      card_union_of_disjoint (by simp [disjoint_union_left, hd_03, hd_23]),
      card_union_of_disjoint hd_02] at hcard_U
    have hlow7 : (low L \ t₁).card = 7 := by
      have hlow10 : (low L).card = 10 := by
        unfold low; rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hh2]
      rw [card_sdiff, inter_eq_left.mpr ht₁_low, hlow10, ht₁3]
    omega
  -- Move t₀ from col 1 to col 0, then move a b-disjoint triple t from col 2 to col 1!
  have hdis0 : ∀ a ∈ members C (lcol hl.hlen 0), Disjoint t₀ a := by
    intro a ha; rw [ht₁_eq, mem_singleton] at ha; subst ha; exact hdis_t01
  obtain ⟨hC1, hm1_1, hm0_1, hmo_1⟩ := move_block hC ht₀m (lcol_inj hl (by decide)) hdis0
  let C1 := insert (t₀, lcol hl.hlen 0) (C.erase (t₀, lcol hl.hlen 1))
  have hm2_1 : members C1 (lcol hl.hlen 2) = members C (lcol hl.hlen 2) :=
    hmo_1 (lcol hl.hlen 2) (lcol_inj hl (by decide)) (lcol_inj hl (by decide))
  have hm1_sing : members C1 (lcol hl.hlen 1) = {b} := by
    rw [hm1_1]
    have hsub : members C (lcol hl.hlen 1) = {b, t₀} := by
      have := insert_erase hbm; rw [ht₀_eq] at this; exact this.symm
    have hne_bt0 : b ≠ t₀ := (mem_erase.mp ht₀m_er).1.symm
    rw [hsub]; ext z
    simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · exact rfl
      · exact (hne rfl).elim
    · rintro rfl; exact ⟨hne_bt0, Or.inl rfl⟩
  obtain ⟨t, htm, htdis⟩ := exists_disjoint_of_3lane hC hd2_mcard hd2_low (b := b) (by omega)
  have htm1 : t ∈ members C1 (lcol hl.hlen 2) := hm2_1.symm ▸ htm
  have hdis1 : ∀ a ∈ members C1 (lcol hl.hlen 1), Disjoint t a := by
    intro a ha; rw [hm1_sing, mem_singleton] at ha; subst ha; exact htdis
  obtain ⟨hC2, hm2_2, _, hmo_2⟩ := move_block hC1 htm1 (lcol_inj hl (by decide)) hdis1
  let C2 := insert (t, lcol hl.hlen 1) (C1.erase (t, lcol hl.hlen 2))
  have hm0_2 : members C2 (lcol hl.hlen 0) = {t₀, t₁} := by
    have := hmo_2 (lcol hl.hlen 0) (lcol_inj hl (by decide)) (lcol_inj hl (by decide))
    rw [this, hm0_1, ht₁_eq]
  have h0_low2 : supp C2 (lcol hl.hlen 0) ⊆ low L := by
    intro z hz; obtain ⟨a, ha, hza⟩ := mem_supp.mp hz; rw [hm0_2] at ha
    rcases mem_insert.mp ha with rfl | ha
    · exact ht₀_low hza
    · rw [mem_singleton.mp ha] at hza; exact ht₁_low hza
  have h2_low2 : supp C2 (lcol hl.hlen 2) ⊆ low L := by
    intro z hz; obtain ⟨a, ha, hza⟩ := mem_supp.mp hz; rw [hm2_2, hm2_1] at ha
    exact hd2_low (mem_supp.mpr ⟨a, mem_of_mem_erase ha, hza⟩)
  have hf0_2 : 2 ≤ (freeIn C2 (lcol hl.hlen 0) (univ \ b)).card := by
    have h0c : (supp C2 (lcol hl.hlen 0)).card ≤ 6 := by
      have hsub : supp C2 (lcol hl.hlen 0) ⊆ t₀ ∪ t₁ := by
        intro z hz; obtain ⟨a, ha, hza⟩ := mem_supp.mp hz; rw [hm0_2] at ha
        rcases mem_insert.mp ha with rfl | ha
        · exact mem_union_left _ hza
        · exact mem_union_right _ ((mem_singleton.mp ha) ▸ hza)
      have := (card_le_card hsub).trans (card_union_le t₀ t₁); omega
    have := freeIn_ge_of_low (C := C2) (c := lcol hl.hlen 0) (S := univ \ b); omega
  have hf2_2 : 2 ≤ (freeIn C2 (lcol hl.hlen 2) (univ \ b)).card := by
    have htsub : t ⊆ freeIn C2 (lcol hl.hlen 2) (univ \ b) := by
      intro z hzt
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ z, fun hzb => disjoint_left.mp htdis hzt hzb⟩, ?_⟩
      intro hzsup; obtain ⟨a, ha, hza⟩ := mem_supp.mp hzsup; rw [hm2_2, hm2_1] at ha
      exact disjoint_left.mp (pairwise_disjoint_members hC.valid _ htm (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm) hzt hza
    have := card_le_card htsub; rw [hd2_t3 t htm] at this; omega
  exact absorb_2_2lanes h hC2 hx12 hH_eq hbL hb3 hx₁b hx₂b (lcol_inj hl (by decide)) h0_low2 h2_low2 hf0_2 hf2_2

/-- Case C6a: `h = 3`, `i1 = 20003` (`{b₁}`, shape `(3,2)`), `i2` has 1 high block `b₂` with `bh=1, sz≤4`,
`d1 = 60111`, and `d2, d3` have `keyHighCount = 0`. -/
private lemma case_c6a {L C ls ks} (h : Ctx L) (hC : AssignOK L C) (hl : LaneCtx L C ls ks)
    (hh3 : (highPoints L).card = 3) {i1 i2 d1 d2 d3 : Fin 5}
    (h12 : i1 ≠ i2) (h1d1 : i1 ≠ d1) (h1d2 : i1 ≠ d2) (h1d3 : i1 ≠ d3)
    (hd12 : d1 ≠ d2) (hd13 : d1 ≠ d3) (hd23 : d2 ≠ d3)
    (hi1 : lkey hl.hks_len i1 = 20003)
    (hi2_hc : keyHighCount (lkey hl.hks_len i2) = 1)
    (hi2_bh : Shape.high (keyHighShape (lkey hl.hks_len i2)) = 1)
    (hi2_sz : Shape.size (keyHighShape (lkey hl.hks_len i2)) ≤ 4)
    (hd1 : lkey hl.hks_len d1 = 60111)
    (hd2_low0 : keyHighCount (lkey hl.hks_len d2) = 0)
    (hd3_low0 : keyHighCount (lkey hl.hks_len d3) = 0) : Goal L := by
  obtain ⟨b₁, hb₁m, hb₁L, hb₁3, hb₁H, _, _⟩ := lane_one_high hC hl i1 (by rw [hi1]; rfl)
  rw [hi1] at hb₁3 hb₁H; change b₁.card = 3 at hb₁3; change (b₁ ∩ highPoints L).card = 2 at hb₁H
  obtain ⟨b₂, hb₂m, hb₂L, hb₂sz, hb₂H, _, _⟩ := lane_one_high hC hl i2 hi2_hc
  rw [hi2_bh] at hb₂H
  have hb12 : b₁ ≠ b₂ := by
    intro he; subst he
    exact (hC.valid.2 _ (members_iff.mp hb₁m) _ (members_iff.mp hb₂m)
      (fun e => lcol_inj hl h12 (congrArg Prod.snd e))).1 rfl
  obtain ⟨x₁, x₂, hx12, hx12_eq⟩ := card_eq_two.mp hb₁H
  obtain ⟨x₃, hx3_eq⟩ := card_eq_one.mp hb₂H
  have hx₁m := mem_inter.mp (hx12_eq ▸ mem_insert_self x₁ {x₂})
  have hx₂m := mem_inter.mp (hx12_eq ▸ mem_insert_of_mem (mem_singleton_self x₂))
  have hx₃m := mem_inter.mp (hx3_eq ▸ mem_singleton_self x₃)
  have hH_eq : highPoints L = {x₁, x₂, x₃} := by
    have hu := high_eq_union_two h hb₁L hb₂L hb12 (by omega)
    rw [hx12_eq, hx3_eq] at hu
    ext z; rw [hu]; simp
  obtain ⟨hx13, hpair13⟩ := pair_of_diff_high h hx₁m.2 hx₃m.2 hb₁L hb₂L hx₁m.1 hx₃m.1 hb12
  obtain ⟨hx23, hpair23⟩ := pair_of_diff_high h hx₂m.2 hx₃m.2 hb₁L hb₂L hx₂m.1 hx₃m.1 hb12
  have hsing1 : members C (lcol hl.hlen i1) = {b₁} := by
    have hc1 : (members C (lcol hl.hlen i1)).card = 1 := (members_card_eq hl i1).trans (by rw [hi1]; rfl)
    obtain ⟨a, ha⟩ := card_eq_one.mp hc1
    rw [ha] at hb₁m ⊢; rw [mem_singleton.mp hb₁m]
  obtain ⟨hd1_low, _, hd1_mcard, hd1_t3⟩ := lane_60111 hC hl d1 hd1
  have hd2_low : supp C (lcol hl.hlen d2) ⊆ low L := supp_sub_low_of_zero hl d2 hd2_low0
  have hd3_low : supp C (lcol hl.hlen d3) ⊆ low L := supp_sub_low_of_zero hl d3 hd3_low0
  have hb₁_low : (b₁ ∩ low L).card = 1 := by
    have hun : (b₁ ∩ highPoints L) ∪ (b₁ ∩ low L) = b₁ := by
      ext z; simp only [low, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    have hd' : Disjoint (b₁ ∩ highPoints L) (b₁ ∩ low L) :=
      disjoint_left.mpr fun z hz1 hz2 => (mem_sdiff.mp (mem_inter.mp hz2).2).2 (mem_inter.mp hz1).2
    have := congrArg Finset.card hun; rw [card_union_of_disjoint hd', hb₁H, hb₁3] at this; omega
  obtain ⟨t, htm, htdis⟩ := exists_disjoint_of_3lane hC hd1_mcard hd1_low (b := b₁) (by omega)
  have hdis_i1 : ∀ a ∈ members C (lcol hl.hlen i1), Disjoint t a := by
    intro a ha; rw [hsing1, mem_singleton] at ha; subst ha; exact htdis
  obtain ⟨hC', hmd1', hmi1', hmo'⟩ := move_block hC htm (lcol_inj hl h1d1.symm) hdis_i1
  let C' := insert (t, lcol hl.hlen i1) (C.erase (t, lcol hl.hlen d1))
  have hsupp_d2 : supp C' (lcol hl.hlen d2) = supp C (lcol hl.hlen d2) := by
    unfold supp; rw [hmo' (lcol hl.hlen d2) (lcol_inj hl hd12.symm) (lcol_inj hl h1d2.symm)]
  have hsupp_d3 : supp C' (lcol hl.hlen d3) = supp C (lcol hl.hlen d3) := by
    unfold supp; rw [hmo' (lcol hl.hlen d3) (lcol_inj hl hd13.symm) (lcol_inj hl h1d3.symm)]
  have hd1_low' : supp C' (lcol hl.hlen d1) ⊆ low L := by
    intro z hz; obtain ⟨a, ha, hza⟩ := mem_supp.mp hz; rw [hmd1'] at ha
    exact hd1_low (mem_supp.mpr ⟨a, mem_of_mem_erase ha, hza⟩)
  -- Pick distinct y₁, y₂ ∈ t (⊆ low L \ b₁, not in supp C' (col d1))
  obtain ⟨y₁, hy₁t, y₂, hy₂t, hy12⟩ := one_lt_card.mp (by rw [hd1_t3 t htm]; decide : 1 < t.card)
  have hy₁_low : y₁ ∈ low L := hd1_low (mem_supp.mpr ⟨t, htm, hy₁t⟩)
  have hy₂_low : y₂ ∈ low L := hd1_low (mem_supp.mpr ⟨t, htm, hy₂t⟩)
  have hy₁_not_b₁ : y₁ ∉ b₁ := fun h1 => disjoint_left.mp htdis hy₁t h1
  have hy₂_not_b₁ : y₂ ∉ b₁ := fun h1 => disjoint_left.mp htdis hy₂t h1
  have hy_not_d1 : ∀ {y}, y ∈ t → y ∉ supp C' (lcol hl.hlen d1) := by
    intro y hyt hz; obtain ⟨a, ha, hya⟩ := mem_supp.mp hz; rw [hmd1'] at ha
    exact disjoint_left.mp (pairwise_disjoint_members hC.valid _ htm (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm) hyt hya
  -- Pick y₃ ∈ low L \ ((b₁ ∩ low L) ∪ t ∪ (b₂ ∩ low L)): |low L| = 9, 1 + 3 + 3 = 7 < 9!
  have hsupp_i1 : supp C' (lcol hl.hlen i1) = t ∪ b₁ := by unfold supp; rw [hmi1', hsing1]; simp
  have hlow9 : (low L).card = 9 := by
    unfold low; rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hh3]
  have hlt_low : ((b₁ ∩ low L) ∪ t ∪ (b₂ ∩ low L)).card < (low L).card := by
    have hb₂_low : (b₂ ∩ low L).card ≤ 3 := by
      have hun : (b₂ ∩ highPoints L) ∪ (b₂ ∩ low L) = b₂ := by
        ext z; simp only [low, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
      have hd' : Disjoint (b₂ ∩ highPoints L) (b₂ ∩ low L) :=
        disjoint_left.mpr fun z hz1 hz2 => (mem_sdiff.mp (mem_inter.mp hz2).2).2 (mem_inter.mp hz1).2
      have := congrArg Finset.card hun; rw [card_union_of_disjoint hd', hb₂H] at this; omega
    have h1 := (card_union_le ((b₁ ∩ low L) ∪ t) (b₂ ∩ low L)).trans
      (Nat.add_le_add_right (card_union_le (b₁ ∩ low L) t) _)
    rw [hb₁_low, hd1_t3 t htm] at h1; omega
  obtain ⟨y₃, hy₃_low, hy₃_not⟩ := exists_mem_sdiff_of_lt hlt_low
  have hy₃_not_b₂ : y₃ ∉ b₂ := fun h2 => hy₃_not (mem_union_right _ (mem_inter.mpr ⟨h2, hy₃_low⟩))
  have hy₃_not_i1 : y₃ ∉ supp C' (lcol hl.hlen i1) := by
    rw [hsupp_i1]; intro hm; rcases mem_union.mp hm with h1 | h1
    · exact hy₃_not (mem_union_left _ (mem_union_right _ h1))
    · exact hy₃_not (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨h1, hy₃_low⟩)))
  have hx₃_not_i1 : x₃ ∉ supp C' (lcol hl.hlen i1) := by
    rw [hsupp_i1]; intro hm; rcases mem_union.mp hm with h1 | h1
    · exact (mem_sdiff.mp (hd1_low (mem_supp.mpr ⟨t, htm, h1⟩))).2 hx₃m.2
    · exact hb12 (high_unique h hx₃m.2 hb₁L hb₂L h1 hx₃m.1)
  have hne_hl : ∀ {x y}, x ∈ highPoints L → y ∈ low L → x ≠ y := fun hx hy e => (mem_sdiff.mp hy).2 (e ▸ hx)
  let ps : List ((Fin 12 × Fin 12) × Fin 5) :=
    [((x₁, x₃), lcol hl.hlen d2), ((x₂, x₃), lcol hl.hlen d3),
     ((x₁, y₁), lcol hl.hlen d1), ((x₂, y₂), lcol hl.hlen d1),
     ((x₃, y₃), lcol hl.hlen i1)]
  have hps : PairsOK L C' ps := by
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact ⟨hx13, hpair13, high_not_mem_low_supp (hsupp_d2 ▸ hd2_low) hx₁m.2,
          high_not_mem_low_supp (hsupp_d2 ▸ hd2_low) hx₃m.2⟩
      · exact ⟨hx23, hpair23, high_not_mem_low_supp (hsupp_d3 ▸ hd3_low) hx₂m.2,
          high_not_mem_low_supp (hsupp_d3 ▸ hd3_low) hx₃m.2⟩
      · exact ⟨hne_hl hx₁m.2 hy₁_low, pair_of_not_mem_high h hx₁m.2 hb₁L hx₁m.1 hy₁_not_b₁,
          high_not_mem_low_supp hd1_low' hx₁m.2, hy_not_d1 hy₁t⟩
      · exact ⟨hne_hl hx₂m.2 hy₂_low, pair_of_not_mem_high h hx₂m.2 hb₁L hx₂m.1 hy₂_not_b₁,
          high_not_mem_low_supp hd1_low' hx₂m.2, hy_not_d1 hy₂t⟩
      · exact ⟨hne_hl hx₃m.2 hy₃_low, pair_of_not_mem_high h hx₃m.2 hb₂L hx₃m.1 hy₃_not_b₂,
          hx₃_not_i1, hy₃_not_i1⟩
    · simp only [ps, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, forall_const, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · exact ⟨pair_ne_of_left_ne hx12 hx13, fun h0 => (lcol_inj hl hd23 h0).elim⟩
      · exact ⟨pair_ne_of_same_left (hne_hl hx₃m.2 hy₁_low) hx13, fun h0 => (lcol_inj hl hd12.symm h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx12 (hne_hl hx₁m.2 hy₂_low), fun h0 => (lcol_inj hl hd12.symm h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx13 (hne_hl hx₁m.2 hy₃_low), fun h0 => (lcol_inj hl h1d2.symm h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx12.symm (hne_hl hx₂m.2 hy₁_low), fun h0 => (lcol_inj hl hd13.symm h0).elim⟩
      · exact ⟨pair_ne_of_same_left (hne_hl hx₃m.2 hy₂_low) hx23, fun h0 => (lcol_inj hl hd13.symm h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx23 (hne_hl hx₂m.2 hy₃_low), fun h0 => (lcol_inj hl h1d3.symm h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx12 (hne_hl hx₁m.2 hy₂_low),
          disjoint_pairs_of_all_ne hx12 (hne_hl hx₁m.2 hy₂_low) (hne_hl hx₂m.2 hy₁_low).symm hy12⟩
      · exact ⟨pair_ne_of_left_ne hx13 (hne_hl hx₁m.2 hy₃_low), fun h0 => (lcol_inj hl h1d1.symm h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx23 (hne_hl hx₂m.2 hy₃_low), fun h0 => (lcol_inj hl h1d1.symm h0).elim⟩
  apply goal_of_pairs hC' hps
  · intro z hz
    rw [hH_eq] at hz
    rcases mem_insert.mp hz with hzx | hz
    · rw [hzx]
      have hdeg := degree_high_eq h hx₁m.2 hb₁L hx₁m.1
      have hcnt : 2 ≤ ps.countP (fun p => decide (x₁ = p.1.1 ∨ x₁ = p.1.2)) := by
        simp [ps, List.countP_cons]; omega
      omega
    · rcases mem_insert.mp hz with hzx | hz
      · rw [hzx]
        have hdeg := degree_high_eq h hx₂m.2 hb₁L hx₂m.1
        have hcnt : 2 ≤ ps.countP (fun p => decide (x₂ = p.1.1 ∨ x₂ = p.1.2)) := by
          simp [ps, List.countP_cons]; omega
        omega
      · rw [mem_singleton.mp hz]
        have hdeg := degree_high_eq h hx₃m.2 hb₂L hx₃m.1
        have h3le : 3 ≤ b₂.card := (mem_large_iff.mp hb₂L).2
        have hcnt : 3 ≤ ps.countP (fun p => decide (x₃ = p.1.1 ∨ x₃ = p.1.2)) := by
          simp [ps, List.countP_cons]; omega
        omega
  · have hsub : ((highPoints L).filter fun x => degree L x = 9 ∧
        ps.countP (fun p => decide (x = p.1.1 ∨ x = p.1.2)) = 2) ⊆ {x₁, x₂} := by
      intro z hz
      obtain ⟨hzH, _, hcnt⟩ := mem_filter.mp hz
      rw [hH_eq] at hzH
      rcases mem_insert.mp hzH with hzx | hzH
      · exact hzx ▸ mem_insert_self _ _
      · rcases mem_insert.mp hzH with hzx | hzH
        · exact hzx ▸ mem_insert_of_mem (mem_singleton_self _)
        · exfalso
          rw [mem_singleton.mp hzH] at hcnt
          have h3 : 3 ≤ ps.countP (fun p => decide (x₃ = p.1.1 ∨ x₃ = p.1.2)) := by
            simp [ps, List.countP_cons]; omega
          omega
    exact (card_le_card hsub).trans card_le_two

/-- Case C6b1: `h = 3`, `own = 50008` (`{b}` quad with 3 high pts), `d = 60111`. -/
private lemma case_c6b1 {L C ls ks} (h : Ctx L) (hC : AssignOK L C) (hl : LaneCtx L C ls ks)
    (hh3 : (highPoints L).card = 3) {own d : Fin 5} (hne : own ≠ d)
    (hown : lkey hl.hks_len own = 50008) (hd : lkey hl.hks_len d = 60111) : Goal L := by
  obtain ⟨b, hbm, hbL, hb4, hbH, _, _⟩ := lane_one_high hC hl own (by rw [hown]; rfl)
  rw [hown] at hb4 hbH; change b.card = 4 at hb4; change (b ∩ highPoints L).card = 3 at hbH
  have hhsub : highPoints L ⊆ b := high_sub_of_card_eq (by omega)
  have hsing : members C (lcol hl.hlen own) = {b} := by
    have hc1 : (members C (lcol hl.hlen own)).card = 1 := (members_card_eq hl own).trans (by rw [hown]; rfl)
    obtain ⟨a, ha⟩ := card_eq_one.mp hc1
    rw [ha] at hbm ⊢; rw [mem_singleton.mp hbm]
  obtain ⟨hd_low, _, hd_mcard, hd_t3⟩ := lane_60111 hC hl d hd
  have hblow1 : (b ∩ low L).card = 1 := by
    have hun : (b ∩ highPoints L) ∪ (b ∩ low L) = b := by
      ext z; simp only [low, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    have hd' : Disjoint (b ∩ highPoints L) (b ∩ low L) :=
      disjoint_left.mpr fun z hz1 hz2 => (mem_sdiff.mp (mem_inter.mp hz2).2).2 (mem_inter.mp hz1).2
    have := congrArg Finset.card hun; rw [card_union_of_disjoint hd', hbH, hb4] at this; omega
  obtain ⟨t, htm, htdis⟩ := exists_disjoint_of_3lane hC hd_mcard hd_low (b := b) (by omega)
  have hdis_own : ∀ a ∈ members C (lcol hl.hlen own), Disjoint t a := by
    intro a ha; rw [hsing, mem_singleton] at ha; subst ha; exact htdis
  obtain ⟨hC', hmd', _, _⟩ := move_block hC htm (lcol_inj hl hne.symm) hdis_own
  let C' := insert (t, lcol hl.hlen own) (C.erase (t, lcol hl.hlen d))
  have hd_low' : supp C' (lcol hl.hlen d) ⊆ low L := by
    intro z hz; obtain ⟨a, ha, hza⟩ := mem_supp.mp hz; rw [hmd'] at ha
    exact hd_low (mem_supp.mpr ⟨a, mem_of_mem_erase ha, hza⟩)
  have htsub : t ⊆ freeIn C' (lcol hl.hlen d) (univ \ b) := by
    intro z hzt
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ z, fun hzb => disjoint_left.mp htdis hzt hzb⟩, ?_⟩
    intro hzsup; obtain ⟨a, ha, hza⟩ := mem_supp.mp hzsup; rw [hmd'] at ha
    exact disjoint_left.mp (pairwise_disjoint_members hC.valid _ htm (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm) hzt hza
  have hfree : (highPoints L).card ≤ (freeIn C' (lcol hl.hlen d) (univ \ b)).card := by
    have := card_le_card htsub; rw [hd_t3 t htm] at this; omega
  exact absorb_quad_high h hC' hbL hb4 hhsub hd_low' hfree

/-- Case C6b2: `h = 3`, `ks = [40011, 60111, 60111, 60111, 70018]`. -/
private lemma case_c6b2 {L C ls ks} (h : Ctx L) (hC : AssignOK L C) (hl : LaneCtx L C ls ks)
    (hh3 : (highPoints L).card = 3)
    (hks : ks = [40011, 60111, 60111, 60111, 70018]) : Goal L := by
  have hk0 : lkey hl.hks_len 0 = 40011 := by simp [lkey, hks]
  have hk1 : lkey hl.hks_len 1 = 60111 := by simp [lkey, hks]
  have hk2 : lkey hl.hks_len 2 = 60111 := by simp [lkey, hks]
  have hk3 : lkey hl.hks_len 3 = 60111 := by simp [lkey, hks]
  have hk4 : lkey hl.hks_len 4 = 70018 := by simp [lkey, hks]
  obtain ⟨b, hbm, hbL, hb4, hbH, hrl4, hrc4⟩ := lane_one_high hC hl 4 (by rw [hk4]; rfl)
  rw [hk4] at hb4 hbH hrc4
  change b.card = 4 at hb4; change (b ∩ highPoints L).card = 3 at hbH
  change (((members C (lcol hl.hlen 4)).erase b).biUnion id).card = 3 at hrc4
  have hhsub : highPoints L ⊆ b := high_sub_of_card_eq (by omega)
  have hS_eq : low L \ b = univ \ b := low_sdiff_b_eq hhsub
  have hS8 : (univ \ b).card = 8 := by rw [univ_sdiff_b_card, hb4]
  have hblow1 : (b ∩ low L).card = 1 := by
    have hun : (b ∩ highPoints L) ∪ (b ∩ low L) = b := by
      ext z; simp only [low, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    have hd' : Disjoint (b ∩ highPoints L) (b ∩ low L) :=
      disjoint_left.mpr fun z hz1 hz2 => (mem_sdiff.mp (mem_inter.mp hz2).2).2 (mem_inter.mp hz1).2
    have := congrArg Finset.card hun; rw [card_union_of_disjoint hd', hbH, hb4] at this; omega
  obtain ⟨u, hu_eq⟩ := card_eq_one.mp hblow1
  have hu_mem := mem_inter.mp (hu_eq ▸ mem_singleton_self u)
  have h0_low : supp C (lcol hl.hlen 0) ⊆ low L := supp_sub_low_of_zero hl 0 (by rw [hk0]; rfl)
  have h0_card : (supp C (lcol hl.hlen 0)).card = 6 := (supp_card_of_ctx hC hl 0).trans (by rw [hk0]; rfl)
  by_cases hu0 : u ∈ supp C (lcol hl.hlen 0)
  · have hinter5 : (supp C (lcol hl.hlen 0) ∩ (univ \ b)).card ≤ 5 := by
      have hsub : supp C (lcol hl.hlen 0) ∩ (univ \ b) ⊆ (supp C (lcol hl.hlen 0)).erase u := by
        intro z hz; obtain ⟨hz0, hzS⟩ := mem_inter.mp hz
        exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hzS).2 (e ▸ hu_mem.1), hz0⟩
      have := card_le_card hsub; rw [card_erase_of_mem hu0, h0_card] at this; exact this
    have hf3 : (highPoints L).card ≤ (freeIn C (lcol hl.hlen 0) (univ \ b)).card := by
      have := freeIn_card_eq (C := C) (lcol hl.hlen 0) (univ \ b); omega
    exact absorb_quad_high h hC hbL hb4 hhsub h0_low hf3
  -- Otherwise u ∉ supp C (col 0): count pairs in S = univ \ b (card 8, C(8,2) = 28): 6 + 7 + 7 + 7 + 3 = 30 > 28!
  exfalso
  have hlow_eq : low L = insert u (univ \ b) := by
    ext z; simp only [mem_insert, mem_sdiff, mem_univ, true_and]
    constructor
    · intro hz
      by_cases hzb : z ∈ b
      · left; exact mem_singleton.mp (hu_eq ▸ mem_inter.mpr ⟨hzb, hz⟩)
      · exact Or.inr hzb
    · rintro (rfl | hzb)
      · exact hu_mem.2
      · have hzS : z ∈ univ \ b := mem_sdiff.mpr ⟨mem_univ z, hzb⟩
        rw [← hS_eq] at hzS; exact (mem_sdiff.mp hzS).1
  have hu_not_S : u ∉ (univ \ b) := fun hS => (mem_sdiff.mp hS).2 hu_mem.1
  have hlow9 : (low L).card = 9 := by
    unfold low; rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hh3]
  obtain ⟨hd1_low, hd1_card, hd1_mcard, hd1_t3⟩ := lane_60111 hC hl 1 hk1
  obtain ⟨hd2_low, hd2_card, hd2_mcard, hd2_t3⟩ := lane_60111 hC hl 2 hk2
  obtain ⟨hd3_low, hd3_card, hd3_mcard, hd3_t3⟩ := lane_60111 hC hl 3 hk3
  have hu_in_60111 : ∀ j : Fin 5, supp C (lcol hl.hlen j) ⊆ low L → (supp C (lcol hl.hlen j)).card = 9 →
      u ∈ supp C (lcol hl.hlen j) := by
    intro j hj_low hj_card
    have heq : supp C (lcol hl.hlen j) = low L := eq_of_subset_of_card_le hj_low (by omega)
    exact heq ▸ hu_mem.2
  have hp1 := pairs_60111_with_u hC hd1_mcard hd1_t3 hu_not_S (hlow_eq ▸ hd1_low) (hu_in_60111 1 hd1_low hd1_card)
  have hp2 := pairs_60111_with_u hC hd2_mcard hd2_t3 hu_not_S (hlow_eq ▸ hd2_low) (hu_in_60111 2 hd2_low hd2_card)
  have hp3 := pairs_60111_with_u hC hd3_mcard hd3_t3 hu_not_S (hlow_eq ▸ hd3_low) (hu_in_60111 3 hd3_low hd3_card)
  have h0_sub_S : supp C (lcol hl.hlen 0) ⊆ univ \ b := by
    intro z hz
    have hzl : z ∈ insert u (univ \ b) := hlow_eq ▸ h0_low hz
    exact (mem_insert.mp hzl).resolve_left (fun e => hu0 (e ▸ hz))
  have hp0 : ∑ t ∈ members C (lcol hl.hlen 0), (t ∩ (univ \ b)).card.choose 2 = 6 := by
    have hspec0 : (lblks hl.hlen 0).map (shape L) = laneOfKey 40011 :=
      (hl.hspec 0).trans (congrArg laneOfKey hk0)
    cases hbl : lblks hl.hlen 0 with
    | nil => simp [hbl, laneOfKey] at hspec0
    | cons a1 r1 =>
      cases r1 with
      | nil => simp [hbl, laneOfKey] at hspec0
      | cons a2 r2 =>
        cases r2 with
        | cons _ _ => simp [hbl, laneOfKey] at hspec0
        | nil =>
          simp only [hbl, laneOfKey, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hspec0
          have hnod := lblks_nodup hl 0; rw [hbl, List.nodup_cons, List.mem_singleton] at hnod
          have hm0 : members C (lcol hl.hlen 0) = {a1, a2} := by rw [← lblks_toFinset hl 0, hbl]; simp
          have ha1S : a1 ⊆ univ \ b := fun z hz => h0_sub_S (mem_supp.mpr ⟨a1, hm0 ▸ mem_insert_self _ _, hz⟩)
          have ha2S : a2 ⊆ univ \ b := fun z hz => h0_sub_S (mem_supp.mpr ⟨a2, hm0 ▸ mem_insert_of_mem (mem_singleton_self _), hz⟩)
          have hc1 : a1.card = 3 := congrArg Shape.size hspec0.1
          have hc2 : a2.card = 3 := congrArg Shape.size hspec0.2
          rw [hm0, sum_pair hnod.1, inter_eq_left.mpr ha1S, inter_eq_left.mpr ha2S, hc1, hc2]; decide
  have hm4_card : (members C (lcol hl.hlen 4)).card = 2 := (members_card_eq hl 4).trans (by rw [hk4]; rfl)
  have hm4_er : ((members C (lcol hl.hlen 4)).erase b).card = 1 := by rw [card_erase_of_mem hbm, hm4_card]
  obtain ⟨t₄, ht₄_eq⟩ := card_eq_one.mp hm4_er
  have ht₄m_er : t₄ ∈ (members C (lcol hl.hlen 4)).erase b := ht₄_eq ▸ mem_singleton_self t₄
  have ht₄m : t₄ ∈ members C (lcol hl.hlen 4) := mem_of_mem_erase ht₄m_er
  have ht₄S : t₄ ⊆ univ \ b := fun z hz =>
    mem_sdiff.mpr ⟨mem_univ z, fun hzb =>
      disjoint_left.mp (pairwise_disjoint_members hC.valid _ ht₄m hbm (mem_erase.mp ht₄m_er).1) hz hzb⟩
  have ht₄3 : t₄.card = 3 := by
    have : ((members C (lcol hl.hlen 4)).erase b).biUnion id = t₄ := by rw [ht₄_eq]; simp
    rw [← this]; exact hrc4
  have hdis_lanes : ∀ i j : Fin 5, i ≠ j → Disjoint (members C (lcol hl.hlen i)) (members C (lcol hl.hlen j)) := by
    intro i j hij; rw [disjoint_left]; intro a hai haj
    exact (hC.valid.2 _ (members_iff.mp hai) _ (members_iff.mp haj)
      (fun e => lcol_inj hl hij (congrArg Prod.snd e))).1 rfl
  let B := members C (lcol hl.hlen 0) ∪ members C (lcol hl.hlen 1) ∪ members C (lcol hl.hlen 2) ∪
    members C (lcol hl.hlen 3) ∪ {t₄}
  have hBL : B ⊆ large L := by
    intro a ha; simp only [B, mem_union, mem_singleton] at ha
    rcases ha with (((h0 | h1) | h2) | h3) | rfl
    · exact large_of_mem hC h0
    · exact large_of_mem hC h1
    · exact large_of_mem hC h2
    · exact large_of_mem hC h3
    · exact large_of_mem hC ht₄m
  have ht₄_not : ∀ j : Fin 5, j ≠ 4 → t₄ ∉ members C (lcol hl.hlen j) := fun j hj hm =>
    disjoint_left.mp (hdis_lanes j 4 hj) hm ht₄m
  have hpc := pair_count_in_S h hBL (univ \ b)
  have hsumB : ∑ a ∈ B, (a ∩ (univ \ b)).card.choose 2 = 30 := by
    simp only [B]
    have hd4 : Disjoint (members C (lcol hl.hlen 0) ∪ members C (lcol hl.hlen 1) ∪
        members C (lcol hl.hlen 2) ∪ members C (lcol hl.hlen 3)) {t₄} := by
      simp [disjoint_singleton_right, ht₄_not]
    rw [sum_union hd4, sum_union (by simp [disjoint_union_left, hdis_lanes]),
      sum_union (by simp [disjoint_union_left, hdis_lanes]),
      sum_union (hdis_lanes 0 1 (by decide)), hp0, hp1, hp2, hp3, sum_singleton,
      inter_eq_left.mpr ht₄S, ht₄3]
    decide
  rw [hsumB, hS8] at hpc
  have : Nat.choose 8 2 = 28 := by decide
  omega

/-- Case C6c1: `h = 3`, `own = 20004` (`{b}` with `b = highPoints L`), `d = 60111`. -/
private lemma case_c6c1 {L C ls ks} (hC : AssignOK L C) (hl : LaneCtx L C ls ks)
    (hh3 : (highPoints L).card = 3) {own d : Fin 5} (hne : own ≠ d)
    (hown : lkey hl.hks_len own = 20004) (hd : lkey hl.hks_len d = 60111) : Goal L := by
  obtain ⟨b, hbm, _, hb3, hbH, _, _⟩ := lane_one_high hC hl own (by rw [hown]; rfl)
  rw [hown] at hb3 hbH; change b.card = 3 at hb3; change (b ∩ highPoints L).card = 3 at hbH
  have hb_eq : b = highPoints L := (eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (by omega))
  have hsing : members C (lcol hl.hlen own) = {b} := by
    have hc1 : (members C (lcol hl.hlen own)).card = 1 := (members_card_eq hl own).trans (by rw [hown]; rfl)
    obtain ⟨a, ha⟩ := card_eq_one.mp hc1
    rw [ha] at hbm ⊢; rw [mem_singleton.mp hbm]
  obtain ⟨hd_low, _, _, _⟩ := lane_60111 hC hl d hd
  have hdis : ∀ a ∈ members C (lcol hl.hlen d), Disjoint b a := by
    intro a ha; rw [disjoint_left]; intro z hzb hza
    exact (mem_sdiff.mp (hd_low (mem_supp.mpr ⟨a, ha, hza⟩))).2 (hb_eq ▸ hzb)
  obtain ⟨hC', hm_own', _, _⟩ := move_block hC hbm (lcol_inj hl hne) hdis
  apply four_color_of_empty hC' (i := lcol hl.hlen own)
  rw [hm_own', hsing]; simp

/-- Helper for `C6c2`: given 4 lanes with 2-element free sets in `low L` and a 7-pair matching witness, discharge `Goal L`. -/
private lemma absorb_c6c2_from_7 {L : Finset Block} (h : Ctx L) {C : Assignment} (hC : AssignOK L C)
    {x₁ x₂ x₃ : Fin 12} (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃)
    (hH : highPoints L = {x₁, x₂, x₃}) {b : Block} (hbL : b ∈ large L) (hb_eq : b = {x₁, x₂, x₃})
    {ca cb cc cd : Fin 5} (hab : ca ≠ cb) (hac : ca ≠ cc) (had : ca ≠ cd)
    (hbc : cb ≠ cc) (hbd : cb ≠ cd) (hcd : cc ≠ cd)
    (ha_low : supp C ca ⊆ low L) (hb_low : supp C cb ⊆ low L)
    (hc_low : supp C cc ⊆ low L) (hd_low : supp C cd ⊆ low L)
    {p₁ p₂ q₁ q₂ r s t : Fin 12}
    (hp₁ : p₁ ∈ freeIn C ca (low L)) (hp₂ : p₂ ∈ freeIn C ca (low L)) (hp12 : p₁ ≠ p₂)
    (hq₁ : q₁ ∈ freeIn C cb (low L)) (hq₂ : q₂ ∈ freeIn C cb (low L)) (hq12 : q₁ ≠ q₂)
    (hr : r ∈ freeIn C cc (low L))
    (hs : s ∈ freeIn C cd (low L)) (ht : t ∈ freeIn C cd (low L)) (hst : s ≠ t)
    (hpq : p₁ ≠ q₁) (hpr : p₁ ≠ r) (hqr : q₁ ≠ r) (hsp : s ≠ p₂) (htq : t ≠ q₂) : Goal L := by
  have hx₁H : x₁ ∈ highPoints L := hH ▸ by simp
  have hx₂H : x₂ ∈ highPoints L := hH ▸ by simp
  have hx₃H : x₃ ∈ highPoints L := hH ▸ by simp
  have hx₁b : x₁ ∈ b := hb_eq ▸ by simp
  have hx₂b : x₂ ∈ b := hb_eq ▸ by simp
  have hx₃b : x₃ ∈ b := hb_eq ▸ by simp
  have hb3 : b.card = 3 := by rw [hb_eq, card_insert_of_notMem (by simp [hx12, hx13]), card_pair hx23]
  have not_b : ∀ {y}, y ∈ low L → y ∉ b := fun hy => by rw [hb_eq, ← hH]; exact (mem_sdiff.mp hy).2
  have hne_hl : ∀ {x y}, x ∈ b → y ∉ b → x ≠ y := fun hxb hyb e => hyb (e ▸ hxb)
  have hp₁b := not_b (mem_sdiff.mp hp₁).1; have hp₂b := not_b (mem_sdiff.mp hp₂).1
  have hq₁b := not_b (mem_sdiff.mp hq₁).1; have hq₂b := not_b (mem_sdiff.mp hq₂).1
  have hrb := not_b (mem_sdiff.mp hr).1
  have hsb := not_b (mem_sdiff.mp hs).1; have htb := not_b (mem_sdiff.mp ht).1
  let ps : List ((Fin 12 × Fin 12) × Fin 5) :=
    [((x₁, p₁), ca), ((x₂, p₂), ca), ((x₁, q₁), cb), ((x₃, q₂), cb),
     ((x₁, r), cc), ((x₂, s), cd), ((x₃, t), cd)]
  have hps : PairsOK L C ps := by
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hne_hl hx₁b hp₁b, pair_of_not_mem_high h hx₁H hbL hx₁b hp₁b, high_not_mem_low_supp ha_low hx₁H, (mem_sdiff.mp hp₁).2⟩
      · exact ⟨hne_hl hx₂b hp₂b, pair_of_not_mem_high h hx₂H hbL hx₂b hp₂b, high_not_mem_low_supp ha_low hx₂H, (mem_sdiff.mp hp₂).2⟩
      · exact ⟨hne_hl hx₁b hq₁b, pair_of_not_mem_high h hx₁H hbL hx₁b hq₁b, high_not_mem_low_supp hb_low hx₁H, (mem_sdiff.mp hq₁).2⟩
      · exact ⟨hne_hl hx₃b hq₂b, pair_of_not_mem_high h hx₃H hbL hx₃b hq₂b, high_not_mem_low_supp hb_low hx₃H, (mem_sdiff.mp hq₂).2⟩
      · exact ⟨hne_hl hx₁b hrb, pair_of_not_mem_high h hx₁H hbL hx₁b hrb, high_not_mem_low_supp hc_low hx₁H, (mem_sdiff.mp hr).2⟩
      · exact ⟨hne_hl hx₂b hsb, pair_of_not_mem_high h hx₂H hbL hx₂b hsb, high_not_mem_low_supp hd_low hx₂H, (mem_sdiff.mp hs).2⟩
      · exact ⟨hne_hl hx₃b htb, pair_of_not_mem_high h hx₃H hbL hx₃b htb, high_not_mem_low_supp hd_low hx₃H, (mem_sdiff.mp ht).2⟩
    · simp only [ps, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, forall_const, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · exact ⟨pair_ne_of_left_ne hx12 (hne_hl hx₁b hp₂b), disjoint_pairs_of_all_ne hx12 (hne_hl hx₁b hp₂b) (hne_hl hx₂b hp₁b).symm hp12⟩
      · exact ⟨pair_ne_of_same_left hpq (hne_hl hx₁b hp₁b), fun h0 => (hab h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx13 (hne_hl hx₁b hq₂b), fun h0 => (hab h0).elim⟩
      · exact ⟨pair_ne_of_same_left hpr (hne_hl hx₁b hp₁b), fun h0 => (hac h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx12 (hne_hl hx₁b hsb), fun h0 => (had h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx13 (hne_hl hx₁b htb), fun h0 => (had h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx12.symm (hne_hl hx₂b hq₁b), fun h0 => (hab h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx23 (hne_hl hx₂b hq₂b), fun h0 => (hab h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx12.symm (hne_hl hx₂b hrb), fun h0 => (hac h0).elim⟩
      · exact ⟨pair_ne_of_same_left hsp.symm (hne_hl hx₂b hp₂b), fun h0 => (had h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx23 (hne_hl hx₂b htb), fun h0 => (had h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx13 (hne_hl hx₁b hq₂b), disjoint_pairs_of_all_ne hx13 (hne_hl hx₁b hq₂b) (hne_hl hx₃b hq₁b).symm hq12⟩
      · exact ⟨pair_ne_of_same_left hqr (hne_hl hx₁b hq₁b), fun h0 => (hbc h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx12 (hne_hl hx₁b hsb), fun h0 => (hbd h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx13 (hne_hl hx₁b htb), fun h0 => (hbd h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx13.symm (hne_hl hx₃b hrb), fun h0 => (hbc h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx23.symm (hne_hl hx₃b hsb), fun h0 => (hbd h0).elim⟩
      · exact ⟨pair_ne_of_same_left htq.symm (hne_hl hx₃b hq₂b), fun h0 => (hbd h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx12 (hne_hl hx₁b hsb), fun h0 => (hcd h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx13 (hne_hl hx₁b htb), fun h0 => (hcd h0).elim⟩
      · exact ⟨pair_ne_of_left_ne hx23 (hne_hl hx₂b htb), disjoint_pairs_of_all_ne hx23 (hne_hl hx₂b htb) (hne_hl hx₃b hsb).symm hst⟩
  apply goal_of_pairs hC hps
  · intro z hz
    rw [hH] at hz
    rcases mem_insert.mp hz with hzx | hz
    · rw [hzx]; have hdeg := degree_high_eq h hx₁H hbL hx₁b
      have : 3 ≤ ps.countP (fun p => decide (x₁ = p.1.1 ∨ x₁ = p.1.2)) := by simp [ps, List.countP_cons]; omega
      omega
    · rcases mem_insert.mp hz with hzx | hz
      · rw [hzx]; have hdeg := degree_high_eq h hx₂H hbL hx₂b
        have : 2 ≤ ps.countP (fun p => decide (x₂ = p.1.1 ∨ x₂ = p.1.2)) := by simp [ps, List.countP_cons]; omega
        omega
      · rw [mem_singleton.mp hz]; have hdeg := degree_high_eq h hx₃H hbL hx₃b
        have : 2 ≤ ps.countP (fun p => decide (x₃ = p.1.1 ∨ x₃ = p.1.2)) := by simp [ps, List.countP_cons]; omega
        omega
  · have hsub : ((highPoints L).filter fun x => degree L x = 9 ∧
        ps.countP (fun p => decide (x = p.1.1 ∨ x = p.1.2)) = 2) ⊆ {x₂, x₃} := by
      intro z hz
      obtain ⟨hzH, _, hcnt⟩ := mem_filter.mp hz
      rw [hH] at hzH
      rcases mem_insert.mp hzH with hzx | hzH
      · exfalso; rw [hzx] at hcnt
        have : 3 ≤ ps.countP (fun p => decide (x₁ = p.1.1 ∨ x₁ = p.1.2)) := by simp [ps, List.countP_cons]; omega
        omega
      · exact hzH
    exact (card_le_card hsub).trans card_le_two

/-- Case C6c2: `h = 3`, `ks = [20004, 70015, 70015, 70015, 70015]`. -/
private lemma case_c6c2 {L C ls ks} (h : Ctx L) (hC : AssignOK L C) (hl : LaneCtx L C ls ks)
    (hh3 : (highPoints L).card = 3)
    (hks : ks = [20004, 70015, 70015, 70015, 70015]) : Goal L := by
  have hk0 : lkey hl.hks_len 0 = 20004 := by simp [lkey, hks]
  have hk1 : lkey hl.hks_len 1 = 70015 := by simp [lkey, hks]
  have hk2 : lkey hl.hks_len 2 = 70015 := by simp [lkey, hks]
  have hk3 : lkey hl.hks_len 3 = 70015 := by simp [lkey, hks]
  have hk4 : lkey hl.hks_len 4 = 70015 := by simp [lkey, hks]
  obtain ⟨b, _, hbL, hb3, hbH, _, _⟩ := lane_one_high hC hl 0 (by rw [hk0]; rfl)
  rw [hk0] at hb3 hbH; change b.card = 3 at hb3; change (b ∩ highPoints L).card = 3 at hbH
  have hb_eq_H : b = highPoints L := (eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (by omega))
  obtain ⟨x₁, hx₁⟩ := card_pos.mp (by omega : 0 < (highPoints L).card)
  obtain ⟨x₂, x₃, hx23, her⟩ := card_eq_two.mp (by rw [card_erase_of_mem hx₁, hh3] : ((highPoints L).erase x₁).card = 2)
  have hx12 : x₁ ≠ x₂ := (mem_erase.mp (her ▸ mem_insert_self _ _)).1.symm
  have hx13 : x₁ ≠ x₃ := (mem_erase.mp (her ▸ mem_insert_of_mem (mem_singleton_self _))).1.symm
  have hH_eq : highPoints L = {x₁, x₂, x₃} := by rw [← insert_erase hx₁, her]
  have hb_eq : b = {x₁, x₂, x₃} := hb_eq_H.trans hH_eq
  have hlow9 : (low L).card = 9 := by
    unfold low; rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hh3]
  have hj_low : ∀ j : Fin 5, j ≠ 0 → supp C (lcol hl.hlen j) ⊆ low L := fun j hj =>
    supp_sub_low_of_zero hl j (by fin_cases j <;> simp_all [hk1, hk2, hk3, hk4] <;> rfl)
  have hj_card7 : ∀ j : Fin 5, j ≠ 0 → (supp C (lcol hl.hlen j)).card = 7 := fun j hj =>
    (supp_card_of_ctx hC hl j).trans (by fin_cases j <;> simp_all [hk1, hk2, hk3, hk4] <;> rfl)
  let F : Fin 5 → Block := fun j => freeIn C (lcol hl.hlen j) (low L)
  have hF_card : ∀ j : Fin 5, j ≠ 0 → (F j).card = 2 := by
    intro j hj
    have h1 := freeIn_card_eq (C := C) (lcol hl.hlen j) (low L)
    rw [inter_eq_left.mpr (hj_low j hj), hj_card7 j hj, hlow9] at h1
    change (freeIn C (lcol hl.hlen j) (low L)).card = 2; omega
  -- Not all four F 1, F 2, F 3, F 4 are equal (else 4 * 9 = 36 > 21 = C(7,2))!
  have hnot_all_eq : ¬ (F 1 = F 2 ∧ F 1 = F 3 ∧ F 1 = F 4) := by
    rintro ⟨he12, he13, he14⟩
    let T := low L \ F 1
    have hT7 : T.card = 7 := by
      have hsub : F 1 ⊆ low L := sdiff_subset
      rw [card_sdiff, inter_eq_left.mpr hsub, hlow9, hF_card 1 (by decide)]
    have hsupp_T : ∀ j : Fin 5, j ≠ 0 → supp C (lcol hl.hlen j) ⊆ T := by
      intro j hj z hz
      have hFj : F j = F 1 := by fin_cases j <;> simp_all
      exact mem_sdiff.mpr ⟨hj_low j hj hz, fun hzF => (mem_sdiff.mp (hFj ▸ hzF)).2 hz⟩
    have hpj : ∀ j : Fin 5, j ≠ 0 → ∑ a ∈ members C (lcol hl.hlen j), (a ∩ T).card.choose 2 = 9 := by
      intro j hj
      have hkj : lkey hl.hks_len j = 70015 := by fin_cases j <;> simp_all
      have hspecj : (lblks hl.hlen j).map (shape L) = laneOfKey 70015 :=
        (hl.hspec j).trans (congrArg laneOfKey hkj)
      cases hbl : lblks hl.hlen j with
      | nil => simp [hbl, laneOfKey] at hspecj
      | cons a1 r1 =>
        cases r1 with
        | nil => simp [hbl, laneOfKey] at hspecj
        | cons a2 r2 =>
          cases r2 with
          | cons _ _ => simp [hbl, laneOfKey] at hspecj
          | nil =>
            simp only [hbl, laneOfKey, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hspecj
            have hnod := lblks_nodup hl j; rw [hbl, List.nodup_cons, List.mem_singleton] at hnod
            have hmj : members C (lcol hl.hlen j) = {a1, a2} := by rw [← lblks_toFinset hl j, hbl]; simp
            have ha1T : a1 ⊆ T := fun z hz => hsupp_T j hj (mem_supp.mpr ⟨a1, hmj ▸ mem_insert_self _ _, hz⟩)
            have ha2T : a2 ⊆ T := fun z hz => hsupp_T j hj (mem_supp.mpr ⟨a2, hmj ▸ mem_insert_of_mem (mem_singleton_self _), hz⟩)
            have hc1 : a1.card = 3 := congrArg Shape.size hspecj.1
            have hc2 : a2.card = 4 := congrArg Shape.size hspecj.2
            rw [hmj, sum_pair hnod.1, inter_eq_left.mpr ha1T, inter_eq_left.mpr ha2T, hc1, hc2]; decide
    have hdis_lanes : ∀ i j : Fin 5, i ≠ j → Disjoint (members C (lcol hl.hlen i)) (members C (lcol hl.hlen j)) := by
      intro i j hij; rw [disjoint_left]; intro a hai haj
      exact (hC.valid.2 _ (members_iff.mp hai) _ (members_iff.mp haj)
        (fun e => lcol_inj hl hij (congrArg Prod.snd e))).1 rfl
    let B := members C (lcol hl.hlen 1) ∪ members C (lcol hl.hlen 2) ∪ members C (lcol hl.hlen 3) ∪ members C (lcol hl.hlen 4)
    have hBL : B ⊆ large L := by
      intro a ha; simp only [B, mem_union] at ha
      rcases ha with ((h1 | h2) | h3) | h4 <;> exact large_of_mem hC ‹_›
    have hpc := pair_count_in_S h hBL T
    have hsumB : ∑ a ∈ B, (a ∩ T).card.choose 2 = 36 := by
      simp only [B]
      rw [sum_union (by simp [disjoint_union_left, hdis_lanes]),
        sum_union (by simp [disjoint_union_left, hdis_lanes]),
        sum_union (hdis_lanes 1 2 (by decide)),
        hpj 1 (by decide), hpj 2 (by decide), hpj 3 (by decide), hpj 4 (by decide)]
    rw [hsumB, hT7] at hpc
    have : Nat.choose 7 2 = 21 := by decide
    omega
  -- Helper: given a permutation (i0, i1, i2, i3) of {1,2,3,4} with F i0 ≠ F i1, solve Goal L!
  have hsolve : ∀ i0 i1 i2 i3 : Fin 5,
      i0 ≠ 0 → i1 ≠ 0 → i2 ≠ 0 → i3 ≠ 0 →
      i0 ≠ i1 → i0 ≠ i2 → i0 ≠ i3 → i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
      F i0 ≠ F i1 → Goal L := by
    intro i0 i1 i2 i3 h0 h1 h2 h3 h01 h02 h03 h12 h13 h23 hneq
    -- Helper: from any (a,b,c,d) distinct in {1..4} and (p1,p2) in F a, (q1,q2) in F b with p2 ≠ q2,
    -- r in F c \ {p1, q1}, and F d ≠ {p2, q2} -> Goal L!
    have hfinish : ∀ a b c d : Fin 5,
        a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ∀ p₁ p₂ q₁ q₂ r,
          p₁ ∈ F a → p₂ ∈ F a → p₁ ≠ p₂ →
          q₁ ∈ F b → q₂ ∈ F b → q₁ ≠ q₂ →
          r ∈ F c → p₁ ≠ q₁ → p₁ ≠ r → q₁ ≠ r →
          p₂ ≠ q₂ → F d ≠ {p₂, q₂} → Goal L := by
      intro a b c d ha hb hc hd hab hac had hbc hbd hcd p₁ p₂ q₁ q₂ r hp1 hp2 hp12 hq1 hq2 hq12 hr hpq hpr hqr hp2q2 hFd_ne
      obtain ⟨s, t, hst, hFd⟩ := card_eq_two.mp (hF_card d hd)
      have hs_in : s ∈ freeIn C (lcol hl.hlen d) (low L) := by
        change s ∈ F d; rw [hFd]; exact mem_insert_self s {t}
      have ht_in : t ∈ freeIn C (lcol hl.hlen d) (low L) := by
        change t ∈ F d; rw [hFd]; exact mem_insert_of_mem (mem_singleton_self t)
      have hst_ok : (s ≠ p₂ ∧ t ≠ q₂) ∨ (t ≠ p₂ ∧ s ≠ q₂) := by
        by_cases hsp : s = p₂
        · exact Or.inr ⟨fun e => hst (hsp.trans e.symm), hsp ▸ hp2q2⟩
        · by_cases htq : t = q₂
          · exact Or.inr ⟨htq ▸ hp2q2.symm, fun e => hst (e.trans htq.symm)⟩
          · exact Or.inl ⟨hsp, htq⟩
      rcases hst_ok with ⟨hsp, htq⟩ | ⟨htp, hsq⟩
      · exact absorb_c6c2_from_7 h hC hx12 hx13 hx23 hH_eq hbL hb_eq
          (lcol_inj hl hab) (lcol_inj hl hac) (lcol_inj hl had)
          (lcol_inj hl hbc) (lcol_inj hl hbd) (lcol_inj hl hcd)
          (hj_low a ha) (hj_low b hb) (hj_low c hc) (hj_low d hd)
          hp1 hp2 hp12 hq1 hq2 hq12 hr hs_in ht_in hst hpq hpr hqr hsp htq
      · exact absorb_c6c2_from_7 h hC hx12 hx13 hx23 hH_eq hbL hb_eq
          (lcol_inj hl hab) (lcol_inj hl hac) (lcol_inj hl had)
          (lcol_inj hl hbc) (lcol_inj hl hbd) (lcol_inj hl hcd)
          (hj_low a ha) (hj_low b hb) (hj_low c hc) (hj_low d hd)
          hp1 hp2 hp12 hq1 hq2 hq12 hr ht_in hs_in hst.symm hpq hpr hqr htp hsq
    by_cases hdis : Disjoint (F i0) (F i1)
    · -- F i0 and F i1 are disjoint! Pick r ∈ F i2; either r ∉ F i0 or r ∉ F i1!
      obtain ⟨r, hr⟩ := card_pos.mp (by rw [hF_card i2 h2]; decide : 0 < (F i2).card)
      have hdis_case : ∀ a b : Fin 5, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ i2 → a ≠ i3 → b ≠ i2 → b ≠ i3 →
          Disjoint (F a) (F b) → r ∉ F a → Goal L := by
        intro a b ha hb hab ha2 ha3 hb2 hb3 hdisab hrna
        obtain ⟨u, v, huv, hFa⟩ := card_eq_two.mp (hF_card a ha)
        obtain ⟨q₁, hq₁, hq₁r⟩ := exists_mem_sdiff_of_lt (A := F b) (B := {r}) (by simp [hF_card b hb])
        obtain ⟨q₂, hq₂, hq₂ne⟩ := exists_mem_sdiff_of_lt (A := F b) (B := {q₁}) (by simp [hF_card b hb])
        have hq12 : q₁ ≠ q₂ := fun e => hq₂ne (mem_singleton.mpr e.symm)
        have hqr : q₁ ≠ r := fun e => hq₁r (mem_singleton.mpr e)
        have hu_in : u ∈ F a := hFa ▸ mem_insert_self _ _
        have hv_in : v ∈ F a := hFa ▸ mem_insert_of_mem (mem_singleton_self _)
        have hu_nq1 : u ≠ q₁ := fun e => disjoint_left.mp hdisab hu_in (e ▸ hq₁)
        have hv_nq1 : v ≠ q₁ := fun e => disjoint_left.mp hdisab hv_in (e ▸ hq₁)
        have hu_nq2 : u ≠ q₂ := fun e => disjoint_left.mp hdisab hu_in (e ▸ hq₂)
        have hv_nq2 : v ≠ q₂ := fun e => disjoint_left.mp hdisab hv_in (e ▸ hq₂)
        have hu_nr : u ≠ r := fun e => hrna (e ▸ hu_in)
        have hv_nr : v ≠ r := fun e => hrna (e ▸ hv_in)
        by_cases hFd : F i3 = {v, q₂}
        · have hne' : F i3 ≠ {u, q₂} := by
            intro he; rw [hFd] at he
            have hum : u ∈ ({v, q₂} : Block) := he ▸ mem_insert_self _ _
            rcases mem_insert.mp hum with h1 | h2
            · exact huv h1
            · exact hu_nq2 (mem_singleton.mp h2)
          exact hfinish a b i2 i3 ha hb h2 h3 hab ha2 ha3 hb2 hb3 h23
            v u q₁ q₂ r hv_in hu_in huv.symm hq₁ hq₂ hq12 hr hv_nq1 hv_nr hqr hu_nq2 hne'
        · exact hfinish a b i2 i3 ha hb h2 h3 hab ha2 ha3 hb2 hb3 h23
            u v q₁ q₂ r hu_in hv_in huv hq₁ hq₂ hq12 hr hu_nq1 hu_nr hqr hv_nq2 hFd
      by_cases hr0 : r ∉ F i0
      · exact hdis_case i0 i1 h0 h1 h01 h02 h03 h12 h13 hdis hr0
      · push_neg at hr0
        exact hdis_case i1 i0 h1 h0 h01.symm h12 h13 h02 h03 hdis.symm (fun hr1 => disjoint_left.mp hdis hr0 hr1)
    · -- F i0 ∩ F i1 = {w}, F i0 = {u, w}, F i1 = {v, w} with u, v, w distinct!
      obtain ⟨w, hw⟩ := not_disjoint_iff_nonempty_inter.mp hdis
      obtain ⟨hw0, hw1⟩ := mem_inter.mp hw
      obtain ⟨u, hu0, huw⟩ := exists_mem_sdiff_of_lt (A := F i0) (B := {w}) (by simp [hF_card i0 h0])
      obtain ⟨v, hv1, hvw⟩ := exists_mem_sdiff_of_lt (A := F i1) (B := {w}) (by simp [hF_card i1 h1])
      have hu_nw : u ≠ w := fun e => huw (mem_singleton.mpr e)
      have hv_nw : v ≠ w := fun e => hvw (mem_singleton.mpr e)
      have hFi0 : F i0 = {u, w} := (eq_of_subset_of_card_le (by intro z hz; rcases mem_insert.mp hz with rfl | hz; exact hu0; rw [mem_singleton.mp hz]; exact hw0) (by rw [card_pair hu_nw, hF_card i0 h0])).symm
      have hFi1 : F i1 = {v, w} := (eq_of_subset_of_card_le (by intro z hz; rcases mem_insert.mp hz with rfl | hz; exact hv1; rw [mem_singleton.mp hz]; exact hw1) (by rw [card_pair hv_nw, hF_card i1 h1])).symm
      have huv : u ≠ v := fun e => hneq (by rw [hFi0, hFi1, e])
      have hex_not_eq : ∀ j : Fin 5, j ≠ 0 → ∀ A : Block, A.card = 2 → F j ≠ A → ∃ r ∈ F j, r ∉ A := by
        intro j hj A hA hne; by_contra! hsub
        exact hne (eq_of_subset_of_card_le hsub (by rw [hF_card j hj, hA]))
      -- Check the 4 non-degenerate (c,d) assignments, else F i2 = F i3 = F i0 or F i2 = F i3 = F i1!
      by_cases hc1 : F i2 ≠ F i1 ∧ F i3 ≠ F i0
      · obtain ⟨r, hr, hr_not⟩ := hex_not_eq i2 h2 (F i1) (hF_card i1 h1) hc1.1
        rw [hFi1] at hr_not
        exact hfinish i0 i1 i2 i3 h0 h1 h2 h3 h01 h02 h03 h12 h13 h23
          w u v w r hw0 hu0 hu_nw.symm hv1 hw1 hv_nw hr hv_nw.symm
          (fun e => hr_not (e ▸ mem_insert_of_mem (mem_singleton_self w)))
          (fun e => hr_not (e ▸ mem_insert_self v {w})) hu_nw (hFi0 ▸ hc1.2)
      by_cases hc2 : F i2 ≠ F i0 ∧ F i3 ≠ F i1
      · obtain ⟨r, hr, hr_not⟩ := hex_not_eq i2 h2 (F i0) (hF_card i0 h0) hc2.1
        rw [hFi0] at hr_not
        exact hfinish i0 i1 i2 i3 h0 h1 h2 h3 h01 h02 h03 h12 h13 h23
          u w w v r hu0 hw0 hu_nw hw1 hv1 hv_nw.symm hr hu_nw
          (fun e => hr_not (e ▸ mem_insert_self u {w}))
          (fun e => hr_not (e ▸ mem_insert_of_mem (mem_singleton_self w))) hv_nw.symm
          (by rw [pair_comm, ← hFi1]; exact hc2.2)
      by_cases hc3 : F i3 ≠ F i1 ∧ F i2 ≠ F i0
      · obtain ⟨r, hr, hr_not⟩ := hex_not_eq i3 h3 (F i1) (hF_card i1 h1) hc3.1
        rw [hFi1] at hr_not
        exact hfinish i0 i1 i3 i2 h0 h1 h3 h2 h01 h03 h02 h13 h12 h23.symm
          w u v w r hw0 hu0 hu_nw.symm hv1 hw1 hv_nw hr hv_nw.symm
          (fun e => hr_not (e ▸ mem_insert_of_mem (mem_singleton_self w)))
          (fun e => hr_not (e ▸ mem_insert_self v {w})) hu_nw (hFi0 ▸ hc3.2)
      by_cases hc4 : F i3 ≠ F i0 ∧ F i2 ≠ F i1
      · obtain ⟨r, hr, hr_not⟩ := hex_not_eq i3 h3 (F i0) (hF_card i0 h0) hc4.1
        rw [hFi0] at hr_not
        exact hfinish i0 i1 i3 i2 h0 h1 h3 h2 h01 h03 h02 h13 h12 h23.symm
          u w w v r hu0 hw0 hu_nw hw1 hv1 hv_nw.symm hr hu_nw
          (fun e => hr_not (e ▸ mem_insert_self u {w}))
          (fun e => hr_not (e ▸ mem_insert_of_mem (mem_singleton_self w))) hv_nw.symm
          (by rw [pair_comm, ← hFi1]; exact hc4.2)
      -- Now either F i2 = F i0 ∧ F i3 = F i0, OR F i2 = F i1 ∧ F i3 = F i1!
      have hsame : (F i2 = F i0 ∧ F i3 = F i0) ∨ (F i2 = F i1 ∧ F i3 = F i1) := by
        by_cases h20 : F i2 = F i0
        · left; refine ⟨h20, ?_⟩; by_contra h30; exact hc1 ⟨h20.symm ▸ hneq, h30⟩
        · by_cases h21 : F i2 = F i1
          · right; refine ⟨h21, ?_⟩; by_contra h31; exact hc2 ⟨h20, h31⟩
          · exfalso
            by_cases h30 : F i3 = F i0
            · exact hc2 ⟨h20, h30.symm ▸ hneq⟩
            · exact hc1 ⟨h21, h30⟩
      -- Explicit 7-pair assignment when 3 lanes share {a, w} and 1 lane has {b, w}:
      have htriple : ∀ j0 j1 j2 j3 : Fin 5, ∀ a_pt b_pt : Fin 12,
          j0 ≠ 0 → j1 ≠ 0 → j2 ≠ 0 → j3 ≠ 0 →
          j0 ≠ j1 → j0 ≠ j2 → j0 ≠ j3 → j1 ≠ j2 → j1 ≠ j3 → j2 ≠ j3 →
          a_pt ≠ w → b_pt ≠ w → a_pt ≠ b_pt →
          F j0 = {a_pt, w} → F j1 = {b_pt, w} → F j2 = {a_pt, w} → F j3 = {a_pt, w} → Goal L := by
        intro j0 j1 j2 j3 a_pt b_pt hj0 hj1 hj2 hj3 hj01 hj02 hj03 hj12 hj13 hj23 haw hbw hab_pt hFj0 hFj1 hFj2 hFj3
        -- Swap x₂ ↔ x₃? No, directly: ca=j0:(x1,a)(x2,w), cb=j1:(x1,b)(x3,w), cc=j2:(x1,w), cd=j3:(x2,a)(x3,a)? No, cd needs s ≠ t!
        -- Wait: put (x1,a)(x2,w) in j0, (x1,b)(x3,w) in j1, (x1,w)(x2,a) in j2, (x3,a) in j3!
        -- That's exact 7 pairs: x1:{a(j0),b(j1),w(j2)}, x2:{w(j0),a(j2)}, x3:{w(j1),a(j3)}!
        have hx₁H : x₁ ∈ highPoints L := hH_eq ▸ by simp
        have hx₂H : x₂ ∈ highPoints L := hH_eq ▸ by simp
        have hx₃H : x₃ ∈ highPoints L := hH_eq ▸ by simp
        have hx₁b : x₁ ∈ b := hb_eq ▸ by simp
        have hx₂b : x₂ ∈ b := hb_eq ▸ by simp
        have hx₃b : x₃ ∈ b := hb_eq ▸ by simp
        have not_b : ∀ {y}, y ∈ low L → y ∉ b := fun hy => by rw [hb_eq, ← hH_eq]; exact (mem_sdiff.mp hy).2
        have hne_hl : ∀ {x y}, x ∈ b → y ∉ b → x ≠ y := fun hxb hyb e => hyb (e ▸ hxb)
        have ha0 : a_pt ∈ F j0 := hFj0 ▸ mem_insert_self _ _
        have hw0' : w ∈ F j0 := hFj0 ▸ mem_insert_of_mem (mem_singleton_self _)
        have hb1 : b_pt ∈ F j1 := hFj1 ▸ mem_insert_self _ _
        have hw1' : w ∈ F j1 := hFj1 ▸ mem_insert_of_mem (mem_singleton_self _)
        have ha2 : a_pt ∈ F j2 := hFj2 ▸ mem_insert_self _ _
        have hw2' : w ∈ F j2 := hFj2 ▸ mem_insert_of_mem (mem_singleton_self _)
        have ha3 : a_pt ∈ F j3 := hFj3 ▸ mem_insert_self _ _
        have hab' := not_b (mem_sdiff.mp ha0).1
        have hbb' := not_b (mem_sdiff.mp hb1).1
        have hwb' := not_b (mem_sdiff.mp hw0').1
        let ps : List ((Fin 12 × Fin 12) × Fin 5) :=
          [((x₁, a_pt), lcol hl.hlen j0), ((x₂, w), lcol hl.hlen j0),
           ((x₁, b_pt), lcol hl.hlen j1), ((x₃, w), lcol hl.hlen j1),
           ((x₁, w), lcol hl.hlen j2), ((x₂, a_pt), lcol hl.hlen j2),
           ((x₃, a_pt), lcol hl.hlen j3)]
        have hps : PairsOK L C ps := by
          refine ⟨?_, ?_⟩
          · intro p hp
            simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨hne_hl hx₁b hab', pair_of_not_mem_high h hx₁H hbL hx₁b hab', high_not_mem_low_supp (hj_low j0 hj0) hx₁H, (mem_sdiff.mp ha0).2⟩
            · exact ⟨hne_hl hx₂b hwb', pair_of_not_mem_high h hx₂H hbL hx₂b hwb', high_not_mem_low_supp (hj_low j0 hj0) hx₂H, (mem_sdiff.mp hw0').2⟩
            · exact ⟨hne_hl hx₁b hbb', pair_of_not_mem_high h hx₁H hbL hx₁b hbb', high_not_mem_low_supp (hj_low j1 hj1) hx₁H, (mem_sdiff.mp hb1).2⟩
            · exact ⟨hne_hl hx₃b hwb', pair_of_not_mem_high h hx₃H hbL hx₃b hwb', high_not_mem_low_supp (hj_low j1 hj1) hx₃H, (mem_sdiff.mp hw1').2⟩
            · exact ⟨hne_hl hx₁b hwb', pair_of_not_mem_high h hx₁H hbL hx₁b hwb', high_not_mem_low_supp (hj_low j2 hj2) hx₁H, (mem_sdiff.mp hw2').2⟩
            · exact ⟨hne_hl hx₂b hab', pair_of_not_mem_high h hx₂H hbL hx₂b hab', high_not_mem_low_supp (hj_low j2 hj2) hx₂H, (mem_sdiff.mp ha2).2⟩
            · exact ⟨hne_hl hx₃b hab', pair_of_not_mem_high h hx₃H hbL hx₃b hab', high_not_mem_low_supp (hj_low j3 hj3) hx₃H, (mem_sdiff.mp ha3).2⟩
          · simp only [ps, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, forall_const, and_true]
            refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
            · exact ⟨pair_ne_of_left_ne hx12 (hne_hl hx₁b hwb'), disjoint_pairs_of_all_ne hx12 (hne_hl hx₁b hwb') (hne_hl hx₂b hab').symm haw⟩
            · exact ⟨pair_ne_of_same_left hab_pt (hne_hl hx₁b hab'), fun h0 => (lcol_inj hl hj01 h0).elim⟩
            · exact ⟨pair_ne_of_left_ne hx13 (hne_hl hx₁b hwb'), fun h0 => (lcol_inj hl hj01 h0).elim⟩
            · exact ⟨pair_ne_of_same_left haw (hne_hl hx₁b hab'), fun h0 => (lcol_inj hl hj02 h0).elim⟩
            · exact ⟨pair_ne_of_left_ne hx12 (hne_hl hx₁b hab'), fun h0 => (lcol_inj hl hj02 h0).elim⟩
            · exact ⟨pair_ne_of_left_ne hx13 (hne_hl hx₁b hab'), fun h0 => (lcol_inj hl hj03 h0).elim⟩
            · exact ⟨pair_ne_of_left_ne hx12.symm (hne_hl hx₂b hbb'), fun h0 => (lcol_inj hl hj01 h0).elim⟩
            · exact ⟨pair_ne_of_left_ne hx23 (hne_hl hx₂b hwb'), fun h0 => (lcol_inj hl hj01 h0).elim⟩
            · exact ⟨pair_ne_of_left_ne hx12.symm (hne_hl hx₂b hwb'), fun h0 => (lcol_inj hl hj02 h0).elim⟩
            · exact ⟨pair_ne_of_same_left haw.symm (hne_hl hx₂b hwb'), fun h0 => (lcol_inj hl hj02 h0).elim⟩
            · exact ⟨pair_ne_of_left_ne hx23 (hne_hl hx₂b hab'), fun h0 => (lcol_inj hl hj03 h0).elim⟩
            · exact ⟨pair_ne_of_left_ne hx13 (hne_hl hx₁b hwb'), disjoint_pairs_of_all_ne hx13 (hne_hl hx₁b hwb') (hne_hl hx₃b hbb').symm hbw⟩
            · exact ⟨pair_ne_of_same_left hbw (hne_hl hx₁b hbb'), fun h0 => (lcol_inj hl hj12 h0).elim⟩
            · exact ⟨pair_ne_of_left_ne hx12 (hne_hl hx₁b hab'), fun h0 => (lcol_inj hl hj12 h0).elim⟩
            · exact ⟨pair_ne_of_left_ne hx13 (hne_hl hx₁b hab'), fun h0 => (lcol_inj hl hj13 h0).elim⟩
            · exact ⟨pair_ne_of_left_ne hx13.symm (hne_hl hx₃b hwb'), fun h0 => (lcol_inj hl hj12 h0).elim⟩
            · exact ⟨pair_ne_of_left_ne hx23.symm (hne_hl hx₃b hab'), fun h0 => (lcol_inj hl hj12 h0).elim⟩
            · exact ⟨pair_ne_of_same_left haw.symm (hne_hl hx₃b hwb'), fun h0 => (lcol_inj hl hj13 h0).elim⟩
            · exact ⟨pair_ne_of_left_ne hx12 (hne_hl hx₁b hab'), disjoint_pairs_of_all_ne hx12 (hne_hl hx₁b hab') (hne_hl hx₂b hwb').symm haw.symm⟩
            · exact ⟨pair_ne_of_left_ne hx13 (hne_hl hx₁b hab'), fun h0 => (lcol_inj hl hj23 h0).elim⟩
            · exact ⟨pair_ne_of_left_ne hx23 (hne_hl hx₂b hab'), fun h0 => (lcol_inj hl hj23 h0).elim⟩
        apply goal_of_pairs hC hps
        · intro z hz
          rw [hH_eq] at hz
          rcases mem_insert.mp hz with hzx | hz
          · rw [hzx]; have hdeg := degree_high_eq h hx₁H hbL hx₁b
            have : 3 ≤ ps.countP (fun p => decide (x₁ = p.1.1 ∨ x₁ = p.1.2)) := by simp [ps, List.countP_cons]; omega
            omega
          · rcases mem_insert.mp hz with hzx | hz
            · rw [hzx]; have hdeg := degree_high_eq h hx₂H hbL hx₂b
              have : 2 ≤ ps.countP (fun p => decide (x₂ = p.1.1 ∨ x₂ = p.1.2)) := by simp [ps, List.countP_cons]; omega
              omega
            · rw [mem_singleton.mp hz]; have hdeg := degree_high_eq h hx₃H hbL hx₃b
              have : 2 ≤ ps.countP (fun p => decide (x₃ = p.1.1 ∨ x₃ = p.1.2)) := by simp [ps, List.countP_cons]; omega
              omega
        · have hsub : ((highPoints L).filter fun x => degree L x = 9 ∧
              ps.countP (fun p => decide (x = p.1.1 ∨ x = p.1.2)) = 2) ⊆ {x₂, x₃} := by
            intro z hz
            obtain ⟨hzH, _, hcnt⟩ := mem_filter.mp hz
            rw [hH_eq] at hzH
            rcases mem_insert.mp hzH with hzx | hzH
            · exfalso; rw [hzx] at hcnt
              have : 3 ≤ ps.countP (fun p => decide (x₁ = p.1.1 ∨ x₁ = p.1.2)) := by simp [ps, List.countP_cons]; omega
              omega
            · exact hzH
          exact (card_le_card hsub).trans card_le_two
      rcases hsame with ⟨h20, h30⟩ | ⟨h21, h31⟩
      · exact htriple i0 i1 i2 i3 u v h0 h1 h2 h3 h01 h02 h03 h12 h13 h23 hu_nw hv_nw huv
          hFi0 hFi1 (h20.trans hFi0) (h30.trans hFi0)
      · exact htriple i1 i0 i2 i3 v u h1 h0 h2 h3 h01.symm h12 h13 h02 h03 h23 hv_nw hu_nw huv.symm
          hFi1 hFi0 (h21.trans hFi1) (h31.trans hFi1)
  by_cases h12 : F 1 ≠ F 2
  · exact hsolve 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h12
  by_cases h13 : F 1 ≠ F 3
  · exact hsolve 1 3 2 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h13
  by_cases h14 : F 1 ≠ F 4
  · exact hsolve 1 4 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h14
  push_neg at h12 h13 h14
  exact False.elim (hnot_all_eq ⟨h12, h13, h14⟩)

/-- Case C6c3: `h = 3`, `own` has 1 high triple `(3,3)`, `d = 60111`, and after moving `b = highPoints L`
from `own` to `d`, three distinct lanes `l1, l2, l3 ≠ d` have low sizes `≤ 4, ≤ 6, ≤ 8`. -/
private lemma case_c6c3 {L C ls ks} (h : Ctx L) (hC : AssignOK L C) (hl : LaneCtx L C ls ks)
    (hh3 : (highPoints L).card = 3) {own d l1 l2 l3 : Fin 5}
    (hnd : own ≠ d) (hl1d : l1 ≠ d) (hl2d : l2 ≠ d) (hl3d : l3 ≠ d)
    (hl12 : l1 ≠ l2) (hl13 : l1 ≠ l3) (hl23 : l2 ≠ l3)
    (hown_hc : keyHighCount (lkey hl.hks_len own) = 1)
    (hown_sz : Shape.size (keyHighShape (lkey hl.hks_len own)) = 3)
    (hown_bh : Shape.high (keyHighShape (lkey hl.hks_len own)) = 3)
    (hd : lkey hl.hks_len d = 60111)
    (hother_zero : ∀ j : Fin 5, j ≠ own → keyHighCount (lkey hl.hks_len j) = 0)
    (hlow1 : (if l1 = own then keyRestLow (lkey hl.hks_len own) else keyTotalSize (lkey hl.hks_len l1)) ≤ 4)
    (hlow2 : (if l2 = own then keyRestLow (lkey hl.hks_len own) else keyTotalSize (lkey hl.hks_len l2)) ≤ 6)
    (hlow3 : (if l3 = own then keyRestLow (lkey hl.hks_len own) else keyTotalSize (lkey hl.hks_len l3)) ≤ 8) :
    Goal L := by
  obtain ⟨b, hbm, hbL, hb3, hbH, hrl, hrc⟩ := lane_one_high hC hl own hown_hc
  rw [hown_sz] at hb3; rw [hown_bh] at hbH
  have hb_eq_H : b = highPoints L := (eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (by omega))
  obtain ⟨x₁, hx₁⟩ := card_pos.mp (by omega : 0 < (highPoints L).card)
  obtain ⟨x₂, x₃, hx23, her⟩ := card_eq_two.mp (by rw [card_erase_of_mem hx₁, hh3] : ((highPoints L).erase x₁).card = 2)
  have hx12 : x₁ ≠ x₂ := (mem_erase.mp (her ▸ mem_insert_self _ _)).1.symm
  have hx13 : x₁ ≠ x₃ := (mem_erase.mp (her ▸ mem_insert_of_mem (mem_singleton_self _))).1.symm
  have hH_eq : highPoints L = {x₁, x₂, x₃} := by rw [← insert_erase hx₁, her]
  have hb_eq : b = {x₁, x₂, x₃} := hb_eq_H.trans hH_eq
  obtain ⟨hd_low, _, _, _⟩ := lane_60111 hC hl d hd
  have hdis : ∀ a ∈ members C (lcol hl.hlen d), Disjoint b a := by
    intro a ha; rw [disjoint_left]; intro z hzb hza
    exact (mem_sdiff.mp (hd_low (mem_supp.mpr ⟨a, ha, hza⟩))).2 (hb_eq_H ▸ hzb)
  obtain ⟨hC', hm_own', _, hmo'⟩ := move_block hC hbm (lcol_inj hl hnd) hdis
  let C' := insert (b, lcol hl.hlen d) (C.erase (b, lcol hl.hlen own))
  have hlow9 : (low L).card = 9 := by
    unfold low; rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hh3]
  have hlane_info : ∀ j : Fin 5, j ≠ d →
      supp C' (lcol hl.hlen j) ⊆ low L ∧
      (supp C' (lcol hl.hlen j)).card = (if j = own then keyRestLow (lkey hl.hks_len own) else keyTotalSize (lkey hl.hks_len j)) := by
    intro j hjd
    by_cases hjo : j = own
    · subst hjo; simp only [↓reduceIte]
      unfold supp; rw [hm_own']; exact ⟨hrl, hrc⟩
    · simp only [hjo, ↓reduceIte]
      have hmj := hmo' (lcol hl.hlen j) (lcol_inj hl hjo) (lcol_inj hl hjd)
      have hsupp : supp C' (lcol hl.hlen j) = supp C (lcol hl.hlen j) := by unfold supp; rw [hmj]
      rw [hsupp]
      exact ⟨supp_sub_low_of_zero hl j (hother_zero j hjo), supp_card_of_ctx hC hl j⟩
  obtain ⟨h1_low, h1_c⟩ := hlane_info l1 hl1d
  obtain ⟨h2_low, h2_c⟩ := hlane_info l2 hl2d
  obtain ⟨h3_low, h3_c⟩ := hlane_info l3 hl3d
  have hf1 : 5 ≤ (freeIn C' (lcol hl.hlen l1) (low L)).card := by
    have := freeIn_ge_of_low (C := C') (c := lcol hl.hlen l1) (S := low L); omega
  have hf2 : 3 ≤ (freeIn C' (lcol hl.hlen l2) (low L)).card := by
    have := freeIn_ge_of_low (C := C') (c := lcol hl.hlen l2) (S := low L); omega
  have hf3 : 1 ≤ (freeIn C' (lcol hl.hlen l3) (low L)).card := by
    have := freeIn_ge_of_low (C := C') (c := lcol hl.hlen l3) (S := low L); omega
  exact absorb_3_531 h hC' hx12 hx13 hx23 hH_eq hbL hb_eq
    (lcol_inj hl hl12) (lcol_inj hl hl13) (lcol_inj hl hl23) h1_low h2_low h3_low hf1 hf2 hf3

/-- Case C6c4: `h = 3`, `own` has 1 high triple `(3,3)`, all other 11 blocks are 1 quad + 10 triples in `low L`. -/
private lemma case_c6c4 {L C ls ks} (h : Ctx L) (hC : AssignOK L C) (hl : LaneCtx L C ls ks)
    (hh3 : (highPoints L).card = 3) {own : Fin 5}
    (hown_hc : keyHighCount (lkey hl.hks_len own) = 1)
    (hown_sz : Shape.size (keyHighShape (lkey hl.hks_len own)) = 3)
    (hown_bh : Shape.high (keyHighShape (lkey hl.hks_len own)) = 3)
    (hother_zero : ∀ j : Fin 5, j ≠ own → keyHighCount (lkey hl.hks_len j) = 0)
    (hquad1 : (ks.map keyQuads).sum = 1)
    (htrip11 : (ks.map keyTriples).sum = 11) : Goal L := by
  exfalso
  obtain ⟨b, hbm, _, hb3, hbH, hrl, _⟩ := lane_one_high hC hl own hown_hc
  rw [hown_sz] at hb3; rw [hown_bh] at hbH
  have hlow9 : (low L).card = 9 := by
    unfold low; rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hh3]
  have hdis_lanes : (↑(univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint (fun i => members C (lcol hl.hlen i)) := by
    intro i _ j _ hij; rw [Function.onFun, disjoint_left]; intro a hai haj
    exact (hC.valid.2 _ (members_iff.mp hai) _ (members_iff.mp haj)
      (fun e => lcol_inj hl hij (congrArg Prod.snd e))).1 rfl
  let All := (univ : Finset (Fin 5)).biUnion (fun i => members C (lcol hl.hlen i))
  have hb_in_All : b ∈ All := mem_biUnion.mpr ⟨own, mem_univ own, hbm⟩
  have hcnt_lane : ∀ (i : Fin 5) (sz : Nat),
      ((members C (lcol hl.hlen i)).filter fun a => a.card = sz).card =
      (laneOfKey (lkey hl.hks_len i)).countP (fun s => decide (Shape.size s = sz)) := by
    intro i sz
    have hnod := lblks_nodup hl i
    rw [← lblks_toFinset hl i]
    have h1 : ((lblks hl.hlen i).toFinset.filter fun a => a.card = sz) =
        ((lblks hl.hlen i).filter fun a => decide (a.card = sz)).toFinset := by
      ext a; simp
    rw [h1, List.toFinset_card_of_nodup (hnod.filter _), ← List.countP_eq_length_filter]
    rw [← hl.hspec i, List.countP_map]; rfl
  have hsum_ks : ∀ f : Nat → Nat, (∑ i : Fin 5, f (lkey hl.hks_len i)) = (ks.map f).sum := by
    intro f
    have hlen := hl.hks_len
    cases ks with
    | nil => simp at hlen
    | cons k0 r1 =>
      cases r1 with
      | nil => simp at hlen
      | cons k1 r2 =>
        cases r2 with
        | nil => simp at hlen
        | cons k2 r3 =>
          cases r3 with
          | nil => simp at hlen
          | cons k3 r4 =>
            cases r4 with
            | nil => simp at hlen
            | cons k4 r5 =>
              cases r5 with
              | cons _ _ => simp at hlen
              | nil => simp [Fin.sum_univ_five, lkey]; omega
  have hfilter_all : ∀ sz : Nat, (All.filter fun a => a.card = sz).card =
      ∑ i : Fin 5, ((members C (lcol hl.hlen i)).filter fun a => a.card = sz).card := by
    intro sz
    have heq : All.filter (fun a => a.card = sz) =
        (univ : Finset (Fin 5)).biUnion (fun i => (members C (lcol hl.hlen i)).filter fun a => a.card = sz) := by
      ext a; simp only [All, mem_filter, mem_biUnion, mem_univ, true_and]; tauto
    rw [heq, card_biUnion]
    intro i hi j hj hij
    exact (hdis_lanes hi hj hij).mono (filter_subset _ _) (filter_subset _ _)
  let Qset := (All.erase b).filter fun a => a.card = 4
  let Tset := (All.erase b).filter fun a => a.card = 3
  have hQcard : Qset.card = 1 := by
    have heq : Qset = All.filter fun a => a.card = 4 := by
      ext a; simp only [Qset, mem_filter, mem_erase]
      exact ⟨fun ⟨⟨_, ha⟩, h4⟩ => ⟨ha, h4⟩, fun ⟨ha, h4⟩ => ⟨⟨fun e => by subst e; omega, ha⟩, h4⟩⟩
    rw [heq, hfilter_all 4]
    have hsum : (∑ i : Fin 5, ((members C (lcol hl.hlen i)).filter fun a => a.card = 4).card) =
        ∑ i : Fin 5, keyQuads (lkey hl.hks_len i) :=
      sum_congr rfl fun i _ => hcnt_lane i 4
    rw [hsum, hsum_ks keyQuads, hquad1]
  have hTcard : Tset.card = 10 := by
    have heq : Tset = (All.filter fun a => a.card = 3).erase b := by
      ext a; simp only [Tset, mem_filter, mem_erase]; tauto
    rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hb_in_All, hb3⟩), hfilter_all 3]
    have hsum : (∑ i : Fin 5, ((members C (lcol hl.hlen i)).filter fun a => a.card = 3).card) =
        ∑ i : Fin 5, keyTriples (lkey hl.hks_len i) :=
      sum_congr rfl fun i _ => hcnt_lane i 3
    rw [hsum, hsum_ks keyTriples, htrip11]
  obtain ⟨Q, hQ_eq⟩ := card_eq_one.mp hQcard
  have hQ_mem : Q ∈ All.erase b ∧ Q.card = 4 := mem_filter.mp (hQ_eq ▸ mem_singleton_self Q)
  have hall_low : ∀ a ∈ All.erase b, a ∈ large L ∧ a ⊆ low L := by
    intro a ha
    obtain ⟨hab, haA⟩ := mem_erase.mp ha
    obtain ⟨i, _, hai⟩ := mem_biUnion.mp haA
    refine ⟨large_of_mem hC hai, ?_⟩
    by_cases hio : i = own
    · subst hio
      exact fun z hz => hrl (mem_biUnion.mpr ⟨a, mem_erase.mpr ⟨hab, hai⟩, hz⟩)
    · exact fun z hz => supp_sub_low_of_zero hl i (hother_zero i hio) (mem_supp.mpr ⟨a, hai, hz⟩)
  exact no_K9_quad_10_triples h (S := low L) hlow9
    (hall_low Q hQ_mem.1).1 (hall_low Q hQ_mem.1).2 hQ_mem.2
    (fun t ht => (hall_low t (mem_filter.mp ht).1).1)
    (fun hQ3 => by have := (mem_filter.mp hQ3).2; omega) hTcard
    (fun t ht => ⟨(hall_low t (mem_filter.mp ht).1).2, (mem_filter.mp ht).2⟩)

/- ### Section 4: Computable CaseTag Classification + Main Theorem -/

private inductive CaseTag where
  | c1 (own d : Fin 5)
  | c2a (own d o : Fin 5)
  | c2b (own d s : Fin 5)
  | c3a (own d s : Fin 5)
  | c3b (i1 i2 d1 d2 : Fin 5)
  | c4 (own d : Fin 5)
  | c5a_le7 (own d s : Fin 5)
  | c5a_3x (own d1 d2 d3 : Fin 5)
  | c5b (own s1 s2 : Fin 5)
  | c5c (own d1 d2 s : Fin 5)
  | c5d
  | c5e
  | c6a (i1 i2 d1 d2 d3 : Fin 5)
  | c6b1 (own d : Fin 5)
  | c6b2
  | c6c1 (own d : Fin 5)
  | c6c2
  | c6c3 (own d l1 l2 l3 : Fin 5)
  | c6c4 (own : Fin 5)
  deriving DecidableEq

private def getK (ks : List Nat) (i : Fin 5) : Nat := ks.getD i.val 0

private def checkTag (h : Nat) (ks : List Nat) (t : CaseTag) : Bool :=
  ks.length == 5 && ks.all (fun k => decide (k ∈ usedKeys)) &&
  match t with
  | .c1 own d => h == 1 && own != d && getK ks own == 50006 && getK ks d == 60111
  | .c2a own d o =>
    h == 1 && own != d && own != o && d != o && getK ks own == 20002 && getK ks d == 60111 &&
    keyHighCount (getK ks o) == 0 && (getK ks o == 60111 || keyTotalSize (getK ks o) ≤ 8)
  | .c2b own d s =>
    h == 1 && own != d && own != s && d != s &&
    keyHighCount (getK ks own) == 1 && Shape.size (keyHighShape (getK ks own)) == 3 &&
    Shape.high (keyHighShape (getK ks own)) == 1 && keyRestLow (getK ks own) ≤ 7 &&
    getK ks d == 60111 && keyHighCount (getK ks s) == 0 && keyTotalSize (getK ks s) ≤ 7
  | .c3a own d s =>
    h == 2 && own != d && own != s && d != s && getK ks own == 40022 && getK ks d == 60111 &&
    keyHighCount (getK ks s) == 0 && keyTotalSize (getK ks s) ≤ 7
  | .c3b i1 i2 d1 d2 =>
    h == 2 && i1 != i2 && i1 != d1 && i1 != d2 && i2 != d1 && i2 != d2 && d1 != d2 &&
    getK ks i1 == 20002 && keyHighCount (getK ks i2) == 1 &&
    Shape.high (keyHighShape (getK ks i2)) == 1 && Shape.size (keyHighShape (getK ks i2)) ≤ 4 &&
    getK ks d1 == 60111 && getK ks d2 == 60111
  | .c4 own d => h == 2 && own != d && getK ks own == 50007 && getK ks d == 60111
  | .c5a_le7 own d s =>
    h == 2 && own != d && own != s && d != s && getK ks own == 20003 && getK ks d == 60111 &&
    keyHighCount (getK ks s) == 0 && keyTotalSize (getK ks s) ≤ 7
  | .c5a_3x own d1 d2 d3 =>
    h == 2 && own != d1 && own != d2 && own != d3 && d1 != d2 && d1 != d3 && d2 != d3 &&
    getK ks own == 20003 && getK ks d1 == 60111 && getK ks d2 == 60111 && getK ks d3 == 60111
  | .c5b own s1 s2 =>
    h == 2 && s1 != s2 && keyHighCount (getK ks own) == 1 &&
    Shape.size (keyHighShape (getK ks own)) == 3 && Shape.high (keyHighShape (getK ks own)) == 2 &&
    keyHighCount (getK ks s1) == 0 && keyTotalSize (getK ks s1) ≤ 7 &&
    keyHighCount (getK ks s2) == 0 && keyTotalSize (getK ks s2) ≤ 7
  | .c5c own d1 d2 s =>
    h == 2 && own != d1 && own != d2 && own != s && d1 != d2 && d1 != s && d2 != s &&
    keyHighCount (getK ks own) == 1 && Shape.size (keyHighShape (getK ks own)) == 3 &&
    Shape.high (keyHighShape (getK ks own)) == 2 && keyRestLow (getK ks own) ≤ 7 &&
    getK ks d1 == 60111 && getK ks d2 == 60111 &&
    keyHighCount (getK ks s) == 0 && keyTotalSize (getK ks s) ≤ 6
  | .c5d => h == 2 && ks == [40013, 60111, 60111, 60111, 70015]
  | .c5e => h == 2 && ks == [20001, 40013, 60111, 90115, 90115]
  | .c6a i1 i2 d1 d2 d3 =>
    h == 3 && i1 != i2 && i1 != d1 && i1 != d2 && i1 != d3 && d1 != d2 && d1 != d3 && d2 != d3 &&
    getK ks i1 == 20003 && keyHighCount (getK ks i2) == 1 &&
    Shape.high (keyHighShape (getK ks i2)) == 1 && Shape.size (keyHighShape (getK ks i2)) ≤ 4 &&
    getK ks d1 == 60111 && keyHighCount (getK ks d2) == 0 && keyHighCount (getK ks d3) == 0
  | .c6b1 own d => h == 3 && own != d && getK ks own == 50008 && getK ks d == 60111
  | .c6b2 => h == 3 && ks == [40011, 60111, 60111, 60111, 70018]
  | .c6c1 own d => h == 3 && own != d && getK ks own == 20004 && getK ks d == 60111
  | .c6c2 => h == 3 && ks == [20004, 70015, 70015, 70015, 70015]
  | .c6c3 own d l1 l2 l3 =>
    h == 3 && own != d && l1 != d && l2 != d && l3 != d && l1 != l2 && l1 != l3 && l2 != l3 &&
    keyHighCount (getK ks own) == 1 && Shape.size (keyHighShape (getK ks own)) == 3 &&
    Shape.high (keyHighShape (getK ks own)) == 3 && getK ks d == 60111 &&
    ([0, 1, 2, 3, 4] : List (Fin 5)).all (fun j => j == own || keyHighCount (getK ks j) == 0) &&
    (if l1 == own then keyRestLow (getK ks own) else keyTotalSize (getK ks l1)) ≤ 4 &&
    (if l2 == own then keyRestLow (getK ks own) else keyTotalSize (getK ks l2)) ≤ 6 &&
    (if l3 == own then keyRestLow (getK ks own) else keyTotalSize (getK ks l3)) ≤ 8
  | .c6c4 own =>
    h == 3 && keyHighCount (getK ks own) == 1 && Shape.size (keyHighShape (getK ks own)) == 3 &&
    Shape.high (keyHighShape (getK ks own)) == 3 &&
    ([0, 1, 2, 3, 4] : List (Fin 5)).all (fun j => j == own || keyHighCount (getK ks j) == 0) &&
    (ks.map keyQuads).sum == 1 && (ks.map keyTriples).sum == 11

private def allFin5 : List (Fin 5) := [0, 1, 2, 3, 4]

private def findTag (h : Nat) (ks : List Nat) : Option CaseTag :=
  let cands : List CaseTag :=
    if h == 1 then
      allFin5.flatMap fun own =>
        allFin5.flatMap fun d =>
          .c1 own d :: allFin5.flatMap fun x => [.c2a own d x, .c2b own d x]
    else if h == 2 then
      [.c5d, .c5e] ++
      allFin5.flatMap fun own =>
        allFin5.flatMap fun d =>
          .c4 own d ::
          allFin5.flatMap fun a =>
            [.c3a own d a, .c5a_le7 own d a, .c5b own d a] ++
            allFin5.flatMap fun b =>
              [.c3b own d a b, .c5a_3x own d a b, .c5c own d a b]
    else
      [.c6b2, .c6c2] ++
      allFin5.flatMap fun own =>
        .c6c4 own ::
        allFin5.flatMap fun d =>
          [.c6b1 own d, .c6c1 own d] ++
          allFin5.flatMap fun a =>
            allFin5.flatMap fun b =>
              allFin5.flatMap fun c =>
                [.c6a own d a b c, .c6c3 own d a b c]
  cands.find? (checkTag h ks)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private lemma narrow_all_ok :
    narrowCases.all (fun p => (findTag p.1 p.2).any (checkTag p.1 p.2)) = true := by
  decide +kernel

private lemma getK_eq_lkey {ks : List Nat} (hlen : ks.length = 5) (i : Fin 5) :
    getK ks i = lkey hlen i := by
  unfold getK lkey
  simp [List.getD, List.getElem?_eq_getElem (by omega : i.val < ks.length)]

private lemma dispatch_tag {L C ls ks} (h : Ctx L) (hC : AssignOK L C) (hl : LaneCtx L C ls ks)
    {t : CaseTag} (ht : checkTag (highPoints L).card ks t = true) : Goal L := by
  unfold checkTag at ht
  simp only [Bool.and_eq_true] at ht
  have hbody := ht.2
  have hgk : ∀ i : Fin 5, getK ks i = lkey hl.hks_len i := getK_eq_lkey hl.hks_len
  have hall5 : ∀ P : Fin 5 → Prop,
      (∀ j ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), P j) → ∀ j : Fin 5, P j := by
    intro P hP j; fin_cases j <;> exact hP _ (by decide)
  cases t with
  | c1 own d =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, hgk] at hbody
    exact case_c1 h hC hl hbody.1.1.1 hbody.1.1.2 hbody.1.2 hbody.2
  | c2a own d o =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, hgk] at hbody
    exact case_c2a h hC hl hbody.1.1.1.1.1.1.1 hbody.1.1.1.1.1.1.2 hbody.1.1.1.1.1.2 hbody.1.1.1.1.2
      hbody.1.1.1.2 hbody.1.1.2 hbody.1.2 hbody.2
  | c2b own d s =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, hgk] at hbody
    exact case_c2b h hC hl hbody.1.1.1.1.1.1.1.1.1.1 hbody.1.1.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.1.1.2
      hbody.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.2 hbody.1.1.1.1.1.2 hbody.1.1.1.1.2 hbody.1.1.1.2
      hbody.1.1.2 hbody.1.2 hbody.2
  | c3a own d s =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, hgk] at hbody
    exact case_c3a h hC hl hbody.1.1.1.1.1.1.1 hbody.1.1.1.1.1.1.2 hbody.1.1.1.1.1.2 hbody.1.1.1.1.2
      hbody.1.1.1.2 hbody.1.1.2 hbody.1.2 hbody.2
  | c3b i1 i2 d1 d2 =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, hgk] at hbody
    exact case_c3b h hC hl hbody.1.1.1.1.1.1.1.1.1.1.1.1
      hbody.1.1.1.1.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.1.1.1.2
      hbody.1.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.2
      hbody.1.1.1.1.1.2 hbody.1.1.1.1.2 hbody.1.1.1.2 hbody.1.1.2 hbody.1.2 hbody.2
  | c4 own d =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, hgk] at hbody
    exact case_c4 h hC hl hbody.1.1.1 hbody.1.1.2 hbody.1.2 hbody.2
  | c5a_le7 own d s =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, hgk] at hbody
    exact case_c5a_le7 h hC hl hbody.1.1.1.1.1.1.1 hbody.1.1.1.1.1.1.2 hbody.1.1.1.1.1.2 hbody.1.1.1.1.2
      hbody.1.1.1.2 hbody.1.1.2 hbody.1.2 hbody.2
  | c5a_3x own d1 d2 d3 =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, hgk] at hbody
    exact case_c5a_3x h hC hl hbody.1.1.1.1.1.1.1.1.1.1
      hbody.1.1.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.1.2
      hbody.1.1.1.1.1.1.2 hbody.1.1.1.1.1.2 hbody.1.1.1.1.2
      hbody.1.1.1.2 hbody.1.1.2 hbody.1.2 hbody.2
  | c5b own s1 s2 =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, hgk] at hbody
    exact case_c5b h hC hl hbody.1.1.1.1.1.1.1.1 hbody.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.2
      hbody.1.1.1.1.1.2 hbody.1.1.1.1.2 hbody.1.1.1.2 hbody.1.1.2 hbody.1.2 hbody.2
  | c5c own d1 d2 s =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, hgk] at hbody
    exact case_c5c h hC hl hbody.1.1.1.1.1.1.1.1.1.1.1.1.1.1
      hbody.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.1.1.1.1.1.2
      hbody.1.1.1.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.1.1.2
      hbody.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.2 hbody.1.1.1.1.1.2 hbody.1.1.1.1.2
      hbody.1.1.1.2 hbody.1.1.2 hbody.1.2 hbody.2
  | c5d =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hbody
    exact case_c5d h hC hl hbody.1 hbody.2
  | c5e =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hbody
    exact case_c5e h hC hl hbody.1 hbody.2
  | c6a i1 i2 d1 d2 d3 =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, hgk] at hbody
    exact case_c6a h hC hl hbody.1.1.1.1.1.1.1.1.1.1.1.1.1.1
      hbody.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.1.1.1.1.1.2
      hbody.1.1.1.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.1.2
      hbody.1.1.1.1.1.1.2 hbody.1.1.1.1.1.2 hbody.1.1.1.1.2 hbody.1.1.1.2 hbody.1.1.2 hbody.1.2 hbody.2
  | c6b1 own d =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, hgk] at hbody
    exact case_c6b1 h hC hl hbody.1.1.1 hbody.1.1.2 hbody.1.2 hbody.2
  | c6b2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hbody
    exact case_c6b2 h hC hl hbody.1 hbody.2
  | c6c1 own d =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, hgk] at hbody
    exact case_c6c1 hC hl hbody.1.1.1 hbody.1.1.2 hbody.1.2 hbody.2
  | c6c2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hbody
    exact case_c6c2 h hC hl hbody.1 hbody.2
  | c6c3 own d l1 l2 l3 =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq,
      List.all_eq_true, hgk] at hbody
    have hzero : ∀ j : Fin 5, j ≠ own → keyHighCount (lkey hl.hks_len j) = 0 :=
      hall5 _ fun j hj hne => (hbody.1.1.1.2 j hj).resolve_left hne
    have hl1' : (if l1 = own then keyRestLow (lkey hl.hks_len own) else keyTotalSize (lkey hl.hks_len l1)) ≤ 4 := by
      simpa using hbody.1.1.2
    have hl2' : (if l2 = own then keyRestLow (lkey hl.hks_len own) else keyTotalSize (lkey hl.hks_len l2)) ≤ 6 := by
      simpa using hbody.1.2
    have hl3' : (if l3 = own then keyRestLow (lkey hl.hks_len own) else keyTotalSize (lkey hl.hks_len l3)) ≤ 8 := by
      simpa using hbody.2
    exact case_c6c3 h hC hl hbody.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
      hbody.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      hbody.1.1.1.1.1.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.1.1.1.1.1.2
      hbody.1.1.1.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.1.1.2
      hbody.1.1.1.1.1.1.1.2 hbody.1.1.1.1.1.1.2 hbody.1.1.1.1.1.2 hbody.1.1.1.1.2
      hzero hl1' hl2' hl3'
  | c6c4 own =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, hgk] at hbody
    have hzero : ∀ j : Fin 5, j ≠ own → keyHighCount (lkey hl.hks_len j) = 0 :=
      hall5 _ fun j hj hne => (hbody.1.1.2 j hj).resolve_left hne
    exact case_c6c4 h hC hl hbody.1.1.1.1.1.1 hbody.1.1.1.1.1.2 hbody.1.1.1.1.2
      hbody.1.1.1.2 hzero hbody.1.2 hbody.2

private theorem main_proof :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro L C ls hsize hlin hcov hfull hV hcover hcl hlen hcolors hblocks hp href
  let p := ls.map fun q => q.2.map (shape L)
  let ks := p.map laneKey
  have hctx : Ctx L := ⟨hsize, hlin, hcov, hfull⟩
  have hC : AssignOK L C := ⟨hV, hcover, hcl⟩
  have href' : ((highPoints L).card, ks) ∈ narrowCases := href
  have hok := List.all_eq_true.mp narrow_all_ok _ href'
  cases hft : findTag (highPoints L).card ks with
  | none => simp [hft] at hok
  | some t =>
    simp only [hft, Option.any_some] at hok
    have hks_len : ks.length = 5 := by simp [ks, p, hlen]
    have hks_used : ∀ k ∈ ks, k ∈ usedKeys := by
      have h0 := hok
      unfold checkTag at h0
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h0
      exact h0.1.2
    have hmem_lanes : ∀ l ∈ p, l ∈ lanes := mem_lanes_of_profiles hp
    have hspec : ∀ i : Fin 5, (ls.get ⟨i.val, by omega⟩).2.map (shape L) = laneOfKey (ks.get ⟨i.val, by omega⟩) := by
      intro i
      let l := (ls.get ⟨i.val, by omega⟩).2.map (shape L)
      have hl_mem : l ∈ p := List.mem_map.mpr ⟨ls.get ⟨i.val, by omega⟩, List.get_mem _ _, rfl⟩
      have hl_lanes : l ∈ lanes := hmem_lanes l hl_mem
      have hki : ks.get ⟨i.val, by omega⟩ = laneKey l := by
        simp [ks, p, l]
      have hused : laneKey l ∈ usedKeys := hks_used (laneKey l) (hki ▸ List.get_mem _ _)
      have hinj := List.all_eq_true.mp laneKey_inj_used l hl_lanes
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hinj
      rw [hki]
      exact hinj.resolve_left (not_not.mpr hused)
    have hlctx : LaneCtx L C ls ks := ⟨hlen, hks_len, hcolors, hblocks, hspec⟩
    exact dispatch_tag hctx hC hlctx hok

end E19NarrowExact

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 :=
  E19NarrowExact.main_proof
