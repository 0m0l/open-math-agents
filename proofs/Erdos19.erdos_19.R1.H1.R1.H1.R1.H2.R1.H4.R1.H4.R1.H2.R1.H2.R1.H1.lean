import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.Hall.Finite
/-! Absorption when a degree-nine point has two blocked colors. -/

open Finset
namespace E19BlockedNine

section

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

private lemma valid_mono {M : Finset Block} {C D : Assignment}
    (h : C ⊆ D) (hv : valid M D) : valid M C :=
  ⟨fun p hp => hv.1 p (h hp), fun p hp q hq => hv.2 p (h hp) q (h hq)⟩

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


private def pairResidual (L : Finset Block) (C : Assignment) :=
  L.filter (fun e => e.card = 2) \ C.image Prod.fst

private lemma residual_degree (L : Finset Block) (C : Assignment) (v : Fin 12) :
    (pairResidual L C).filter (fun e => v ∈ e) =
      (L.filter fun e => e.card = 2 ∧ v ∈ e) \ C.image Prod.fst := by
  ext e
  simp only [pairResidual, mem_filter, mem_sdiff]
  tauto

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

private lemma same_block_color {M : Finset Block} {C : Assignment} (hC : valid M C)
    {p q : Entry} (hp : p ∈ C) (hq : q ∈ C) (he : p.1 = q.1) : p = q := by
  by_contra hn
  exact (hC.2 p hp q hq hn).1 he


private def holes (W : Block) (F : Finset Block) := W \ F.biUnion id
private def pure (W : Block) (F : Finset Block) := F.filter (· ⊆ W)

/-- Every block occupies two or three points of the grid, and the lane is disjoint. -/
private structure Lane (W : Block) (F : Finset Block) : Prop where
  disj : (F : Set Block).PairwiseDisjoint id
  size : ∀ b ∈ F, b.card = 3
  meet : ∀ b ∈ F, 2 ≤ (b ∩ W).card

private lemma lane_card {W : Block} {F : Finset Block} (h : Lane W F) :
    (holes W F).card + ∑ b ∈ F, (b ∩ W).card = W.card := by
  have he : W ∩ F.biUnion id = F.biUnion (fun b => b ∩ W) := by
    ext x
    simp only [mem_inter, mem_biUnion, id_eq]
    tauto
  have hh := card_sdiff_add_card_inter W (F.biUnion id)
  rw [he, card_biUnion] at hh
  · exact hh
  · intro a ha b hb hab
    exact (h.disj ha hb hab).mono inter_subset_left inter_subset_left

private lemma in_grid_eq {W b : Block} (h : (b ∩ W).card = b.card) :
    b ⊆ W := by
  have e := eq_of_subset_of_card_le inter_subset_left h.ge
  exact e ▸ inter_subset_right

private lemma lane_at_least {W : Block} {F : Finset Block} (hW : W.card = 9)
    (h : Lane W F) (hn : (holes W F).card ≤ 1) : 3 ≤ F.card := by
  have hs := lane_card h
  have hle : (∑ b ∈ F, (b ∩ W).card) ≤ F.card * 3 := by
    simpa using sum_le_sum (s := F) (f := fun b => (b ∩ W).card)
      (g := fun _ => 3) (fun b hb => (card_le_card inter_subset_left).trans (h.size b hb).le)
  omega

private lemma full_lane {W : Block} {F : Finset Block} (hW : W.card = 9)
    (h : Lane W F) (hfour : F.card ≤ 3) (hn : (holes W F).card = 0) :
    ∀ b ∈ F, b ⊆ W := by
  intro b hb
  apply in_grid_eq
  have hcard := h.size b hb
  have hs := lane_card h
  have hle : (∑ a ∈ F.erase b, (a ∩ W).card) ≤ (F.erase b).card * 3 := by
    simpa using sum_le_sum (s := F.erase b) (f := fun a => (a ∩ W).card)
      (g := fun _ => 3)
      (fun a ha => (card_le_card inter_subset_left).trans (h.size a (mem_erase.mp ha).2).le)
  have hsub := sum_erase_add (s := F) (f := fun a => (a ∩ W).card) hb
  rw [card_erase_of_mem hb] at hle
  have hp := card_le_card (inter_subset_left : b ∩ W ⊆ b)
  omega

private lemma lane_small {W : Block} {F : Finset Block} (hW : W.card = 9)
    (h : Lane W F) (hF : F.card ≤ 2) : 3 ≤ (holes W F).card := by
  by_contra! hn
  have hs := lane_card h
  have hle : (∑ b ∈ F, (b ∩ W).card) ≤ F.card * 3 := by
    simpa using sum_le_sum (s := F) (f := fun b => (b ∩ W).card)
      (g := fun _ => 3) (fun b hb => (card_le_card inter_subset_left).trans (h.size b hb).le)
  omega

private lemma two_pure {W : Block} {F : Finset Block} (hW : W.card = 9)
    (h : Lane W F) (hF : F.card ≤ 3) (hn : (holes W F).card ≤ 1) :
    2 ≤ (pure W F).card := by
  let G := F.filter (fun b => ¬ b ⊆ W)
  have hu : Disjoint (pure W F) G := by
    rw [disjoint_left]
    exact fun b hb hg => (mem_filter.mp hg).2 (mem_filter.mp hb).2
  have he : pure W F ∪ G = F := by ext b; simp [pure, G, ← and_or_left, em]
  have hs := lane_card h
  have ha : F.card = (pure W F).card + G.card := by
    rw [← card_union_of_disjoint hu, he]
  have hp : (∑ b ∈ pure W F, (b ∩ W).card) ≤ (pure W F).card * 3 := by
    simpa using sum_le_sum (s := pure W F) (f := fun b => (b ∩ W).card)
      (g := fun _ => 3) (fun b hb => (card_le_card inter_subset_left).trans
        (h.size b (mem_filter.mp hb).1).le)
  have hg : (∑ b ∈ G, (b ∩ W).card) ≤ G.card * 2 := by
    simpa using sum_le_sum (s := G) (f := fun b => (b ∩ W).card)
      (g := fun _ => 2) (fun b hb => by
        have hc := h.size b (mem_filter.mp hb).1
        have hl := card_le_card (inter_subset_left : b ∩ W ⊆ b)
        have hn : (b ∩ W).card ≠ b.card := fun he => (mem_filter.mp hb).2 (in_grid_eq he)
        omega)
  have heq : (∑ b ∈ F, (b ∩ W).card) =
      (∑ b ∈ pure W F, (b ∩ W).card) + (∑ b ∈ G, (b ∩ W).card) :=
    calc
      _ = ∑ b ∈ pure W F ∪ G, (b ∩ W).card := congrArg (fun K : Finset Block => ∑ b ∈ K, (b ∩ W).card) he.symm
      _ = _ := sum_union hu
  rw [heq, hW] at hs
  omega

private lemma card_lane_bound {W : Block} {F : Finset Block} {v : Point}
    (h : Lane W F) (hv : ∀ b ∈ F, v ∉ b) : F.card ≤ 3 := by
  have hh : (F.biUnion id).card = F.card * 3 := by
    rw [card_biUnion h.disj]
    change ∑ b ∈ F, b.card = _
    rw [sum_congr rfl h.size]
    simp
  have hm : (F.biUnion id).card ≤ ((univ : Block).erase v).card :=
    card_le_card fun x hx => by
      obtain ⟨b, hb, hx⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨fun e => hv b hb (e ▸ hx), mem_univ _⟩
  simp [hh] at hm
  omega

private lemma lane_of_subset {W : Block} {F G : Finset Block}
    (h : Lane W F) (hG : G ⊆ F) : Lane W G :=
  ⟨fun _ ha _ hb hab => h.disj (hG ha) (hG hb) hab,
    fun b hb => h.size b (hG hb), fun b hb => h.meet b (hG hb)⟩

private lemma saturated {L : Finset Block} {W : Block} {b q : Block}
    (hW : W.card = 9)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb : b ∈ L) (hq : q ∈ L) (hbW : b ⊆ W) (hb3 : b.card = 3)
    (hqb : q ≠ b) (hqW : 2 ≤ (q ∩ W).card)
    (R S T : Finset Block)
    (hR : ∀ y ∈ W, ∃ a ∈ R, y ∈ a)
    (hS : ∀ y ∈ W, ∃ a ∈ S, y ∈ a)
    (hT : ∀ y ∈ W, ∃ a ∈ T, y ∈ a)
    (hmem : ∀ a ∈ R ∪ S ∪ T, a ∈ L ∧ a ⊆ W ∧ a.card = 3)
    (hRS : Disjoint R S) (hRT : Disjoint R T) (hST : Disjoint S T)
    (hbnot : b ∉ R ∪ S ∪ T) (hqnot : q ∉ R ∪ S ∪ T) :
    Disjoint b q := by
  rw [disjoint_left]
  intro x hxb hxq
  obtain ⟨r, hr, hxr⟩ := hR x (hbW hxb)
  obtain ⟨s, hs, hxs⟩ := hS x (hbW hxb)
  obtain ⟨t, ht, hxt⟩ := hT x (hbW hxb)
  have hr' := hmem r (mem_union_left _ (mem_union_left _ hr))
  have hs' := hmem s (mem_union_left _ (mem_union_right _ hs))
  have ht' := hmem t (mem_union_right _ ht)
  let F : Finset Block := {b,r,s,t,q}
  have hF (a) (ha : a ∈ F) : a ∈ L ∧ x ∈ a := by
    simp only [F, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hb,hxb⟩
    · exact ⟨hr'.1,hxr⟩
    · exact ⟨hs'.1,hxs⟩
    · exact ⟨ht'.1,hxt⟩
    · exact ⟨hq,hxq⟩
  let f := fun a : Block => (a ∩ W).erase x
  have hd : (F : Set Block).PairwiseDisjoint f := by
    intro a ha d hd had
    change Disjoint (f a) (f d)
    rw [disjoint_left]
    intro y hy hyd
    have hyx := (mem_erase.mp hy).1
    have hin : ({y,x} : Block) ⊆ a ∩ d := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hy).2).1,
          (mem_inter.mp (mem_erase.mp hyd).2).1⟩
      · exact mem_inter.mpr ⟨(hF a ha).2, (hF d hd).2⟩
    have hle := card_le_card hin
    rw [card_pair hyx] at hle
    exact (by have := hlin a (hF a ha).1 d (hF d hd).1 had; omega)
  have hle : (∑ a ∈ F, (f a).card) ≤ (W.erase x).card := by
    rw [← card_biUnion hd]
    apply card_le_card
    intro y hy
    obtain ⟨a, ha, hy⟩ := mem_biUnion.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp hy).1, (mem_inter.mp (mem_erase.mp hy).2).2⟩
  have hfcard (a : Block) (ha : a ⊆ W) (hx : x ∈ a) (h3 : a.card = 3) :
      (f a).card = 2 := by
    dsimp [f]
    rw [inter_eq_left.mpr ha, card_erase_of_mem hx, h3]
  have hqcard : 1 ≤ (f q).card := by
    dsimp [f]
    rw [card_erase_of_mem (mem_inter.mpr ⟨hxq,hbW hxb⟩)]
    omega
  have hbr : b ≠ r := fun e => hbnot (e ▸ mem_union_left _ (mem_union_left _ hr))
  have hbs : b ≠ s := fun e => hbnot (e ▸ mem_union_left _ (mem_union_right _ hs))
  have hbt : b ≠ t := fun e => hbnot (e ▸ mem_union_right _ ht)
  have hrs : r ≠ s := fun e => disjoint_left.mp hRS hr (e.symm ▸ hs)
  have hrt : r ≠ t := fun e => disjoint_left.mp hRT hr (e.symm ▸ ht)
  have hst : s ≠ t := fun e => disjoint_left.mp hST hs (e.symm ▸ ht)
  have hqr : r ≠ q := fun e => hqnot (e ▸ mem_union_left _ (mem_union_left _ hr))
  have hqs : s ≠ q := fun e => hqnot (e ▸ mem_union_left _ (mem_union_right _ hs))
  have hqt : t ≠ q := fun e => hqnot (e ▸ mem_union_right _ ht)
  simp [F, sum_insert, hbr, hbs, hbt, hrs, hrt, hst, hqb.symm, hqr, hqs, hqt,
    hfcard b hbW hxb hb3, hfcard r hr'.2.1 hxr hr'.2.2,
    hfcard s hs'.2.1 hxs hs'.2.2, hfcard t ht'.2.1 hxt ht'.2.2,
    card_erase_of_mem (hbW hxb), hW] at hle
  omega

private lemma cover_of_no_holes {W : Block} {F : Finset Block}
    (h : (holes W F).card = 0) : ∀ x ∈ W, ∃ b ∈ F, x ∈ b := by
  intro x hx
  have he := card_eq_zero.mp h
  by_contra! hn
  have hm : x ∈ holes W F :=
    mem_sdiff.mpr ⟨hx, fun h => by obtain ⟨b, hb, hm⟩ := mem_biUnion.mp h; exact hn b hb hm⟩
  simp [he] at hm

private lemma sum_three (f : Fin 3 → ℕ) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ a, f a = f i + f j + f k := by
  have he : (univ : Finset (Fin 3)) = {i,j,k} := by
    symm
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [hij,hik,hjk]
  rw [he]
  simp [sum_insert, hij,hik,hjk, Nat.add_assoc]

private structure Grid (L : Finset Block) (A W : Block) (R S X : Finset Block) : Prop where
  wcard : W.card = 9
  rLane : Lane W R
  sLane : Lane W S
  rPure : ∀ b ∈ R, b ⊆ W
  sPure : ∀ b ∈ S, b ⊆ W
  rCover : ∀ y ∈ W, ∃ b ∈ R, y ∈ b
  sCover : ∀ y ∈ W, ∃ b ∈ S, y ∈ b
  rDis : Disjoint R S
  xDis : Disjoint X (R ∪ S)
  rMem : R ⊆ L
  sMem : S ⊆ L
  xMem : X ⊆ L
  xSize : X.card ≤ 8
  xGrid : ∀ b ∈ X, b.card = 3 ∧ 2 ≤ (b ∩ W).card
  noV : ∃ v, ∀ b ∈ X, v ∉ b

private structure Lanes (W : Block) (X : Finset Block)
    (D : Fin 3 → Finset Block) : Prop where
  lane : ∀ i, Lane W (D i)
  cover : (univ : Finset (Fin 3)).biUnion D = X
  unique : ∀ i j, i ≠ j → Disjoint (D i) (D j)

private lemma Lanes.sub {W : Block} {X : Finset Block} {D : Fin 3 → Finset Block}
    (h : Lanes W X D) (i : Fin 3) : D i ⊆ X := by
  intro b hb
  rw [← h.cover]
  exact mem_biUnion.mpr ⟨i,mem_univ _,hb⟩

private lemma move {W : Block} {X : Finset Block} {D : Fin 3 → Finset Block}
    (h : Lanes W X D) {i j : Fin 3} (hij : i ≠ j) {b : Block}
    (hb : b ∈ D i) (hdis : ∀ q ∈ D j, Disjoint b q) :
    ∃ E : Fin 3 → Finset Block, Lanes W X E ∧
      E i = (D i).erase b ∧ E j = insert b (D j) ∧
      ∀ k, k ≠ i → k ≠ j → E k = D k := by
  let E := fun k => if k = i then (D i).erase b else if k = j then insert b (D j) else D k
  have hi : E i = (D i).erase b := by simp [E]
  have hj : E j = insert b (D j) := by simp [E, hij.symm]
  have hk (k) (hki : k ≠ i) (hkj : k ≠ j) : E k = D k := by simp [E,hki,hkj]
  have hsub (k) : E k ⊆ X := by
    by_cases hki : k = i
    · subst k; exact hi.symm ▸ (erase_subset _ _).trans (h.sub i)
    by_cases hkj : k = j
    · subst k; rw [hj]; exact insert_subset (h.sub i hb) (h.sub j)
    rw [hk k hki hkj]
    exact h.sub k
  refine ⟨E, ⟨?_, ?_, ?_⟩, hi, hj, hk⟩
  · intro k
    by_cases hki : k = i
    · subst k; rw [hi]; exact lane_of_subset (h.lane i) (erase_subset _ _)
    by_cases hkj : k = j
    · subst k
      rw [hj]
      refine ⟨?_, fun q hq => ?_, fun q hq => ?_⟩
      · intro a ha q hq hne
        change a ∈ insert b (D j) at ha
        change q ∈ insert b (D j) at hq
        change Disjoint a q
        rcases mem_insert.mp ha with ha | ha
        · subst a
          exact hdis q ((mem_insert.mp hq).resolve_left hne.symm)
        rcases mem_insert.mp hq with hq | hq
        · subst q
          exact (hdis a ha).symm
        exact (h.lane j).disj ha hq hne
      · rcases mem_insert.mp hq with rfl | hq
        · exact (h.lane i).size _ hb
        · exact (h.lane j).size _ hq
      · rcases mem_insert.mp hq with rfl | hq
        · exact (h.lane i).meet _ hb
        · exact (h.lane j).meet _ hq
    rw [hk k hki hkj]
    exact h.lane k
  · ext q
    constructor
    · intro hq
      obtain ⟨k, _, hq⟩ := mem_biUnion.mp hq
      exact hsub k hq
    · intro hq
      obtain ⟨k, _, hq⟩ := mem_biUnion.mp (h.cover.symm ▸ hq)
      by_cases hkb : q = b
      · subst q
        exact mem_biUnion.mpr ⟨j,mem_univ _,hj.symm ▸ mem_insert_self _ _⟩
      refine mem_biUnion.mpr ⟨k,mem_univ _,?_⟩
      by_cases hki : k = i
      · subst k; rw [hi]; exact mem_erase.mpr ⟨hkb,hq⟩
      by_cases hkj : k = j
      · subst k; rw [hj]; exact mem_insert_of_mem hq
      exact (hk k hki hkj).symm ▸ hq
  · intro a d had
    rw [disjoint_left]
    intro q hqa hqd
    have recover (k) (hn : q ≠ b) (hq : q ∈ E k) : q ∈ D k := by
      by_cases he : k = i
      · subst k; rw [hi] at hq; exact (mem_erase.mp hq).2
      by_cases he' : k = j
      · subst k; rw [hj] at hq; exact (mem_insert.mp hq).resolve_left hn
      rwa [hk k he he'] at hq
    by_cases hq : q = b
    · subst q
      have only (k) (hm : b ∈ E k) : k = j := by
        by_contra hne
        by_cases hki : k = i
        · subst k; rw [hi] at hm; exact (mem_erase.mp hm).1 rfl
        rw [hk k hki hne] at hm
        exact disjoint_left.mp (h.unique k i hki) hm hb
      exact had ((only a hqa).trans (only d hqd).symm)
    exact disjoint_left.mp (h.unique a d had) (recover a hq hqa) (recover d hq hqd)

private lemma saturation {L : Finset Block} {A W : Block} {R S X : Finset Block}
    (g : Grid L A W R S X)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {D : Fin 3 → Finset Block} (d : Lanes W X D)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : (holes W (D i)).card = 0) {b : Block} (hb : b ∈ pure W (D j)) :
    ∀ q ∈ D k, Disjoint b q := by
  obtain ⟨v, hv⟩ := g.noV
  have hbi := mem_filter.mp hb
  have hD : (D i).card ≤ 3 := card_lane_bound (d.lane i) (fun b hb => hv b (d.sub i hb))
  have hX {b} (hb : b ∈ X) : b ∉ R ∪ S :=
    fun h => disjoint_left.mp g.xDis hb h
  intro q hq
  refine saturated g.wcard hlin (g.xMem (d.sub j hbi.1)) (g.xMem (d.sub k hq))
    hbi.2 ((d.lane j).size _ hbi.1)
    (fun e => disjoint_left.mp (d.unique k j hjk.symm) hq (e.symm ▸ hbi.1))
    ((d.lane k).meet _ hq) R S (D i) g.rCover g.sCover (cover_of_no_holes hi) ?_
    g.rDis ?_ ?_ ?_ ?_
  · intro a ha
    rcases mem_union.mp ha with ha | ha
    · rcases mem_union.mp ha with ha | ha
      · exact ⟨g.rMem ha,g.rPure a ha,g.rLane.size a ha⟩
      · exact ⟨g.sMem ha,g.sPure a ha,g.sLane.size a ha⟩
    exact ⟨g.xMem (d.sub i ha), full_lane g.wcard (d.lane i) hD hi a ha,
      (d.lane i).size a ha⟩
  · rw [disjoint_left]
    exact fun a ha hai => hX (d.sub i hai) (mem_union_left _ ha)
  · rw [disjoint_left]
    exact fun a ha hai => hX (d.sub i hai) (mem_union_right _ ha)
  · intro ha
    exact (mem_union.mp ha).elim (hX (d.sub j hbi.1))
      (disjoint_left.mp (d.unique i j hij) · hbi.1)
  · intro ha
    exact (mem_union.mp ha).elim (hX (d.sub k hq))
      (disjoint_left.mp (d.unique i k hik) · hq)

private lemma order_three (H : Fin 3 → ℕ) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ H i ≤ H j ∧ H j ≤ H k := by
  obtain ⟨i, -, hi⟩ := exists_min_image univ H (univ_nonempty : (univ : Finset (Fin 3)).Nonempty)
  have hex (i : Fin 3) : ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide +revert
  obtain ⟨j,k,hij,hik,hjk⟩ := hex i
  rcases le_total (H j) (H k) with h | h
  · exact ⟨i,j,k,hij,hik,hjk,hi j (mem_univ _),h⟩
  · exact ⟨i,k,j,hik,hij,hjk.symm,hi k (mem_univ _),h⟩

private def supply (m : ℕ) (H : Fin 3 → Block) : Prop :=
  (∃ j k, j ≠ k ∧ m ≤ (H j).card ∧ max 2 m ≤ (H k).card) ∨
  (m = 2 ∧ ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    (H i).Nonempty ∧ (H j).Nonempty ∧ 3 ≤ (H k).card)

set_option maxHeartbeats 1000000 in
private lemma make_supply {L : Finset Block} {A W : Block} {R S X : Finset Block}
    (g : Grid L A W R S X)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {D : Fin 3 → Finset Block} (d : Lanes W X D)
    {m : ℕ} (hm : 1 ≤ m ∧ m ≤ 3)
    (hpure : m = 3 → ∀ b ∈ X, b ⊆ W) :
    ∃ E : Fin 3 → Finset Block, Lanes W X E ∧ supply m (fun k => holes W (E k)) := by
  let H := fun k => (holes W (D k)).card
  obtain ⟨i,j,k,hij,hik,hjk,hijH,hjkH⟩ := order_three H
  obtain ⟨v,hv⟩ := g.noV
  have hD (a) : (D a).card ≤ 3 := card_lane_bound (d.lane a) (fun b hb => hv b (d.sub a hb))
  have hsum : (D i).card + (D j).card + (D k).card ≤ 8 := by
    have hu : (∑ a, (D a).card) = X.card := by rw [← card_biUnion, d.cover]; exact fun a _ b _ h => d.unique a b h
    rw [sum_three _ i j k hij hik hjk] at hu
    exact hu ▸ g.xSize
  have hlarge (a) : H a ≤ 1 → 3 ≤ (D a).card := lane_at_least g.wcard (d.lane a)
  have hsmall (a) : (D a).card ≤ 2 → 3 ≤ H a := lane_small g.wcard (d.lane a)
  have hthree (a) (h : m = 3) : H a = 0 ∨ 3 ≤ H a := by
    have ht := lane_card (d.lane a)
    rw [sum_congr rfl (fun b hb => by
      rw [inter_eq_left.mpr (hpure h b (d.sub a hb)), (d.lane a).size b hb])] at ht
    simp at ht
    change H a + _ = _ at ht
    rw [g.wcard] at ht
    omega
  have hk : max 2 m ≤ H k := by
    by_contra! hn
    by_cases h : m = 3
    · have hi' := hthree i h
      have hj' := hthree j h
      have hk' := hthree k h
      have h0 := hlarge i (show H i ≤ 1 by omega)
      have h1 := hlarge j (show H j ≤ 1 by omega)
      have h2 := hlarge k (show H k ≤ 1 by omega)
      omega
    · have h0 := hlarge i (show H i ≤ 1 by omega)
      have h1 := hlarge j (show H j ≤ 1 by omega)
      have h2 := hlarge k (show H k ≤ 1 by omega)
      omega
  by_cases hjm : m ≤ H j
  · exact ⟨D,d,Or.inl ⟨j,k,hjk,hjm,hk⟩⟩
  by_cases hi0 : H i = 0
  · have hj1 : H j ≤ 1 := by
      by_cases h : m = 3
      · have := hthree j h
        omega
      omega
    have ht := two_pure g.wcard (d.lane j) (hD j) hj1
    obtain ⟨b,hb,c,hc,hbc⟩ := one_lt_card.mp ht
    have hb' := mem_filter.mp hb
    have hc' := mem_filter.mp hc
    have hbS := saturation g hlin d hij hik hjk hi0 hb
    have hcS := saturation g hlin d hij hik hjk hi0 hc
    obtain ⟨E,e,hej,hek,_⟩ := move d hjk hb'.1 hbS
    have hbcdis : Disjoint b c := (d.lane j).disj hb'.1 hc'.1 hbc
    have hbcu : b ∪ c ⊆ W := union_subset hb'.2 hc'.2
    have hbcsize : (b ∪ c).card = 6 := by
      rw [card_union_of_disjoint hbcdis, (d.lane j).size b hb'.1, (d.lane j).size c hc'.1]
    have hleft : (W \ (b ∪ c)).card = 3 := by
      rw [card_sdiff_of_subset hbcu, g.wcard, hbcsize]
    have hkd : (D k).card ≤ 1 := by
      have hsub : (D k).biUnion (fun q => q ∩ W) ⊆ W \ (b ∪ c) := by
        intro x hx
        obtain ⟨q,hq,hx⟩ := mem_biUnion.mp hx
        obtain ⟨hxq,hxW⟩ := mem_inter.mp hx
        exact mem_sdiff.mpr ⟨hxW, fun h => (mem_union.mp h).elim
          (fun hx => disjoint_left.mp (hbS q hq) hx hxq)
          (fun hx => disjoint_left.mp (hcS q hq) hx hxq)⟩
      have hle := card_le_card hsub
      have hdis : ((D k) : Set Block).PairwiseDisjoint (fun q => q ∩ W) := by
        intro a ha b hb hne
        exact (show Disjoint a b from (d.lane k).disj ha hb hne).mono inter_subset_left inter_subset_left
      rw [hleft, card_biUnion hdis] at hle
      have hlo : (D k).card * 2 ≤ ∑ q ∈ D k, (q ∩ W).card := by
        simpa using sum_le_sum (s := D k) (f := fun _ => 2)
          (g := fun q => (q ∩ W).card) ((d.lane k).meet)
      omega
    have hEj : (E j).card ≤ 2 := by rw [hej, card_erase_of_mem hb'.1]; have := hD j; omega
    have hEk : (E k).card ≤ 2 := by
      rw [hek, card_insert_of_notMem (fun h => disjoint_left.mp (d.unique j k hjk) hb'.1 h)]
      omega
    exact ⟨E,e,Or.inl ⟨j,k,hjk,
      hm.2.trans (lane_small g.wcard (e.lane j) hEj),
      (max_le (by decide) hm.2).trans (lane_small g.wcard (e.lane k) hEk)⟩⟩
  have hm2 : m = 2 := by
    by_cases h : m = 3
    · have := hthree j h
      omega
    omega
  have hk3 : 3 ≤ H k := by
    have h0 := hlarge i (show H i ≤ 1 by omega)
    have h1 := hlarge j (show H j ≤ 1 by omega)
    exact hsmall k (by omega)
  exact ⟨D,d,Or.inr ⟨hm2,i,j,k,hij,hik,hjk,card_pos.mp (by omega : 0 < H i),
    card_pos.mp (by omega : 0 < H j),hk3⟩⟩

private lemma pick_first (U B : Block) (h : U.card ≤ B.card) :
    ∃ f : ↑U → Point, Function.Injective f ∧ ∀ x, f x ∈ B := by
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun _ : ↑U => B)).mp
  intro s
  by_cases hs : s.Nonempty
  · obtain ⟨x,hx⟩ := hs
    have hu : s.card ≤ U.card := by simpa using card_le_univ s
    exact (hu.trans h).trans (card_le_card (fun y hy => mem_biUnion.mpr ⟨x,hx,hy⟩))
  · simp [not_nonempty_iff_eq_empty.mp hs]

private lemma pick_second (U B : Block) (f : ↑U → Point)
    (h : U.card ≤ B.card) (h2 : 2 ≤ B.card)
    (hf : Function.Injective f ∨ U.card < B.card) :
    ∃ g : ↑U → Point, Function.Injective g ∧ ∀ x, g x ∈ B ∧ g x ≠ f x := by
  obtain ⟨g,hg,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun x : ↑U => B.erase (f x))).mp (by
      intro s
      have hu : s.card ≤ U.card := by simpa using card_le_univ s
      have hel (x : ↑U) : B.card - 1 ≤ (B.erase (f x)).card := by
        by_cases hx : f x ∈ B <;> simp [card_erase_of_mem, erase_eq_of_notMem, hx]
      by_cases hs : s.card ≤ 1
      · by_cases hn : s.Nonempty
        · obtain ⟨x,hx⟩ := hn
          exact (show s.card ≤ B.card - 1 by omega).trans
            ((hel x).trans (card_le_card (fun y hy => mem_biUnion.mpr ⟨x,hx,hy⟩)))
        · simp [not_nonempty_iff_eq_empty.mp hn]
      rcases hf with hf | hf
      · obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < s.card by omega)
        apply (hu.trans h).trans (card_le_card ?_)
        intro z hz
        by_cases he : z = f x
        · exact mem_biUnion.mpr ⟨y,hy,mem_erase.mpr ⟨fun e => hxy (hf (he.symm.trans e)),hz⟩⟩
        · exact mem_biUnion.mpr ⟨x,hx,mem_erase.mpr ⟨he,hz⟩⟩
      · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
        exact (show s.card ≤ B.card - 1 by omega).trans
            ((hel x).trans (card_le_card (fun y hy => mem_biUnion.mpr ⟨x,hx,hy⟩))))
  exact ⟨g,hg,fun x => ⟨(mem_erase.mp (hm x)).2,(mem_erase.mp (hm x)).1⟩⟩

private structure Routes (U : Block) (H : Fin 3 → Block) where
  first : ↑U → Point × Fin 3
  second : ↑U → Point × Fin 3
  first_mem : ∀ x, (first x).1 ∈ H (first x).2
  second_mem : ∀ x, (second x).1 ∈ H (second x).2
  first_inj : Function.Injective first
  second_inj : Function.Injective second
  sep : ∀ x y, (first x).2 ≠ (second y).2
  diff : ∀ x, (first x).1 ≠ (second x).1

private lemma find_routes (U : Block) (H : Fin 3 → Block) (h : supply U.card H) :
    Nonempty (Routes U H) := by
  rcases h with ⟨i,j,hij,hi,hj⟩ | ⟨hu,i,j,k,hij,hik,hjk,⟨a,ha⟩,⟨b,hb⟩,hk⟩
  · obtain ⟨f,hf,hm⟩ := pick_first U (H i) hi
    obtain ⟨g,hg,hn⟩ := pick_second U (H j) f ((le_max_right _ _).trans hj)
      ((le_max_left _ _).trans hj) (Or.inl hf)
    exact ⟨⟨fun x => (f x,i),fun x => (g x,j),hm,fun x => (hn x).1,
      fun _ _ h => hf (congrArg Prod.fst h),fun _ _ h => hg (congrArg Prod.fst h),
      fun _ _ => hij,fun x => (hn x).2.symm⟩⟩
  · obtain ⟨u,v,huv,he⟩ := card_eq_two.mp hu
    let f : ↑U → Point × Fin 3 := fun x => if x.val = u then (a,i) else (b,j)
    have hf : Function.Injective f := by
      intro x y hh
      apply Subtype.ext
      have hx : x.val = u ∨ x.val = v := by have h : (x : Point) ∈ ({u,v} : Block) := he ▸ x.property; simpa using h
      have hy : y.val = u ∨ y.val = v := by have h : (y : Point) ∈ ({u,v} : Block) := he ▸ y.property; simpa using h
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hx.trans hy.symm
      · simp [f, hx,hy,huv.symm,hij] at hh
      · simp [f,hx,hy,huv.symm,hij.symm] at hh
      · exact hx.trans hy.symm
    obtain ⟨g,hg,hm⟩ := pick_second U (H k) (fun x => (f x).1)
      (by omega) (by omega) (Or.inr (by omega))
    refine ⟨⟨f,fun x => (g x,k),?_,fun x => (hm x).1,hf,
      fun _ _ h => hg (congrArg Prod.fst h),?_,fun x => (hm x).2.symm⟩⟩
    · intro x
      by_cases h : x.val = u <;> simp [f,h,ha,hb]
    · intro x y
      by_cases h : x.val = u <;> simp [f,h,hik,hjk]

private lemma degree_eq (L : Finset Block) (x : Point) :
    degree L x = ((L.filter fun b => b.card = 2).filter (x ∈ ·)).card := by
  simp [degree, filter_filter]

private def centers (L : Finset Block) : Block := univ.filter fun x => degree L x = 9

private lemma triple_count {L : Finset Block} (hs : ∀ a ∈ L, 2 ≤ a.card ∧ a.card ≤ 3)
    (hl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hc : ∀ x y : Point, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (x : Point) : degree L x + 2 * ((large L).filter (x ∈ ·)).card = 11 :=
  E19H4R1Analytic.deg2_add_two_deg3_eq_11 L (fun a ha => (hs a ha).1) hl hc
    (fun a ha => (hs a ha).2) x

private lemma unique_triple {L : Finset Block} {x : Point}
    (hd : degree L x + 2 * ((large L).filter (x ∈ ·)).card = 11)
    (hx : degree L x = 9) :
    ∃ A ∈ large L, x ∈ A ∧ ∀ b ∈ large L, x ∈ b → b = A := by
  obtain ⟨A,hA⟩ := card_eq_one.mp (show ((large L).filter (x ∈ ·)).card = 1 by omega)
  have hA' : A ∈ (large L).filter (x ∈ ·) := by rw [hA]; exact mem_singleton_self _
  exact ⟨A,(mem_filter.mp hA').1,(mem_filter.mp hA').2,fun b hb hx =>
    mem_singleton.mp (hA ▸ mem_filter.mpr ⟨hb,hx⟩)⟩

private def colorClass {L : Finset Block} (c : ↑(large L) → Fin 5) (i : Fin 5) :
    Finset Block := ((large L).attach.filter (c · = i)).image Subtype.val

private lemma in_class {L : Finset Block} {c : ↑(large L) → Fin 5}
    {b : Block} {i : Fin 5} :
    b ∈ colorClass c i ↔ ∃ hb : b ∈ large L, c ⟨b,hb⟩ = i := by
  constructor
  · intro h
    change b ∈ (((large L).attach.filter (c · = i)).image Subtype.val) at h
    obtain ⟨a,ha,he⟩ := mem_image.mp h
    subst b
    exact ⟨a.property,(mem_filter.mp ha).2⟩
  · rintro ⟨hb,h⟩
    exact mem_image.mpr ⟨⟨b,hb⟩,mem_filter.mpr ⟨mem_attach _ _,h⟩,rfl⟩

private lemma color_disjoint {L : Finset Block} {c : ↑(large L) → Fin 5}
    (hc : ∀ A D, A ≠ D → (A.val ∩ D.val).Nonempty → c A ≠ c D)
    (i : Fin 5) : (colorClass c i : Set Block).PairwiseDisjoint id := by
  intro a ha b hb hab
  obtain ⟨ha,ha'⟩ := in_class.mp ha
  obtain ⟨hb,hb'⟩ := in_class.mp hb
  change Disjoint a b
  rw [disjoint_left]
  exact fun x hx hy => hc ⟨a,ha⟩ ⟨b,hb⟩ (fun e => hab (congrArg Subtype.val e))
    ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩ (ha'.trans hb'.symm)

private lemma classes_disjoint {L : Finset Block} (c : ↑(large L) → Fin 5)
    {i j : Fin 5} (hij : i ≠ j) : Disjoint (colorClass c i) (colorClass c j) := by
  rw [disjoint_left]
  intro b hi hj
  obtain ⟨hi,hi'⟩ := in_class.mp hi
  obtain ⟨hj,hj'⟩ := in_class.mp hj
  exact hij (hi'.symm.trans hj')

private lemma partitions {W : Block} {F : Finset Block} {v : Point}
    (hw : W.card = 9) (hcov : W ⊆ F.biUnion id)
    (hv : ∀ b ∈ F, v ∉ b) (hs : ∀ b ∈ F, b.card = 3)
    (hd : (F : Set Block).PairwiseDisjoint id) :
    F.card = 3 ∧ F.biUnion id = W ∧ Lane W F := by
  have hsize : (F.biUnion id).card = F.card * 3 := by
    rw [card_biUnion hd]
    change ∑ b ∈ F, b.card = _
    rw [sum_congr rfl hs]
    simp
  have hv' : F.biUnion id ⊆ (univ : Block).erase v := by
    intro x hx
    obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
    exact mem_erase.mpr ⟨fun e => hv b hb (e ▸ hx),mem_univ _⟩
  have h11 := card_le_card hv'
  have h9 := card_le_card hcov
  rw [hsize, hw] at h9
  simp [hsize] at h11
  have hf : F.card = 3 := by omega
  have he : F.biUnion id = W := (eq_of_subset_of_card_le hcov (by rw [hw,hsize,hf])).symm
  exact ⟨hf,he,⟨hd,hs,fun b hb => by
    have hsub : b ⊆ W := fun x hx => he ▸ mem_biUnion.mpr ⟨b,hb,hx⟩
    rw [inter_eq_left.mpr hsub,hs b hb]
    decide⟩⟩

private lemma uncovered_grid {A W b : Block} (hW : W = univ \ A) (hb : b.card = 3)
    (ha : (b ∩ A).card ≤ 1) : 2 ≤ (b ∩ W).card := by
  have he : b ∩ W = b \ A := by rw [hW]; ext x; simp [mem_sdiff]
  rw [he]
  have h := card_sdiff_add_card_inter b A
  omega

private lemma degrees_grid {L : Finset Block} {W : Block} {R S : Finset Block}
    (hR : ∀ x ∈ W, ∃ b ∈ R, x ∈ b) (hS : ∀ x ∈ W, ∃ b ∈ S, x ∈ b)
    (hR' : R ⊆ large L) (hS' : S ⊆ large L) (hD : Disjoint R S)
    (x : Point) (hx : x ∈ W) : 2 ≤ ((large L).filter (x ∈ ·)).card := by
  obtain ⟨a,ha,hxa⟩ := hR x hx
  obtain ⟨b,hb,hxb⟩ := hS x hx
  exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨hR' ha,hxa⟩,
    b,mem_filter.mpr ⟨hS' hb,hxb⟩,fun e => disjoint_left.mp hD ha (e.symm ▸ hb)⟩

private def blocked {L : Finset Block} (c : ↑(large L) → Fin 5) (v : Point) : Finset (Fin 5) :=
  univ.filter fun i => ∀ b : ↑(large L), v ∈ b.val →
    c b ≠ i ∧ univ \ b.val ⊆ (colorClass c i).biUnion id

set_option maxHeartbeats 1200000 in
private lemma build_grid (L : Finset Block)
    (hs : ∀ a ∈ L, 2 ≤ a.card ∧ a.card ≤ 3)
    (hl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hc : ∀ x y : Point, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (h15 : (large L).card ≤ 15)
    (c : ↑(large L) → Fin 5)
    (hcol : ∀ A D, A ≠ D → (A.val ∩ D.val).Nonempty → c A ≠ c D)
    (v : Point) (hv : degree L v = 9) (hb : 2 ≤ (blocked c v).card) :
    ∃ A R S X D, A ∈ large L ∧
      Grid L A (univ \ A) R S X ∧ Lanes (univ \ A) X D ∧
      large L = insert A (R ∪ S) ∪ X ∧ v ∈ A := by
  obtain ⟨A,hA,hvA,huniq⟩ := unique_triple (triple_count hs hl hc v) hv
  obtain ⟨r,hr,s,hs',hrs⟩ := one_lt_card.mp hb
  let W : Block := univ \ A
  let R := colorClass c r
  let S := colorClass c s
  let X := large L \ insert A (R ∪ S)
  have hsz (b : Block) (hb : b ∈ large L) : b.card = 3 := by
    obtain ⟨hm,hn⟩ := mem_filter.mp hb
    have h := (hs b hm).2
    omega
  have hw : W.card = 9 := by rw [show W = univ \ A from rfl,
    card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,hsz A hA]
  have hrB := (mem_filter.mp hr).2
  have hsB := (mem_filter.mp hs').2
  have hcover (i : Fin 5) (hi : i ∈ blocked c v) :
      (colorClass c i).card = 3 ∧ (colorClass c i).biUnion id = W ∧ Lane W (colorClass c i) := by
    refine partitions (v := v) hw ((mem_filter.mp hi).2 ⟨A,hA⟩ hvA).2 ?_ ?_ (color_disjoint hcol i)
    · intro b hb hvb
      obtain ⟨hb,hbi⟩ := in_class.mp hb
      exact (((mem_filter.mp hi).2 ⟨b,hb⟩ hvb).1 hbi)
    · intro b hb
      exact hsz b (in_class.mp hb).choose
  obtain ⟨hR,hRW,hRl⟩ := hcover r hr
  obtain ⟨hS,hSW,hSl⟩ := hcover s hs'
  have hRS := classes_disjoint c hrs
  have hrl : R ⊆ large L := fun b hb => (in_class.mp hb).choose
  have hsl : S ⊆ large L := fun b hb => (in_class.mp hb).choose
  have hAd : A ∉ R ∪ S := by
    intro h
    rcases mem_union.mp h with h | h
    · exact (hrB ⟨A,hA⟩ hvA).1 (in_class.mp h).choose_spec
    · exact (hsB ⟨A,hA⟩ hvA).1 (in_class.mp h).choose_spec
  have hXR : Disjoint X (R ∪ S) := by
    rw [disjoint_left]
    exact fun b hb hh => (mem_sdiff.mp hb).2 (mem_insert_of_mem hh)
  have hXc : X.card ≤ 8 := by
    have hsub : insert A (R ∪ S) ⊆ large L := insert_subset hA (union_subset hrl hsl)
    rw [show X = large L \ insert A (R ∪ S) from rfl, card_sdiff_of_subset hsub,
      card_insert_of_notMem hAd, card_union_of_disjoint hRS,hR,hS]
    omega
  have hXg (b) (hb : b ∈ X) : b.card = 3 ∧ 2 ≤ (b ∩ W).card := by
    obtain ⟨hbL,hbA⟩ := mem_sdiff.mp hb
    have hb3 := hsz b hbL
    exact ⟨hb3,uncovered_grid rfl hb3 (hl b (mem_filter.mp hbL).1 A (mem_filter.mp hA).1
      (fun e => hbA (e.symm ▸ mem_insert_self _ _)))⟩
  have hXv : ∀ b ∈ X, v ∉ b := by
    intro b hb hvb
    obtain ⟨hbL,hbA⟩ := mem_sdiff.mp hb
    exact hbA (huniq b hbL hvb ▸ mem_insert_self _ _)
  let I := ((univ : Finset (Fin 5)).erase r).erase s
  have hI : I.card = 3 := by
    rw [show I = ((univ : Finset (Fin 5)).erase r).erase s from rfl,
      card_erase_of_mem (mem_erase.mpr ⟨hrs.symm,mem_univ _⟩),card_erase_of_mem (mem_univ r)]
    decide
  let e : Fin 3 ≃ ↑I := Fintype.equivOfCardEq (by simp [hI])
  let D : Fin 3 → Finset Block := fun i => X ∩ colorClass c (e i).val
  have hDsub (i) : D i ⊆ X := inter_subset_left
  have hDunion : (univ : Finset (Fin 3)).biUnion D = X := by
    ext b
    constructor
    · intro hb
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
      exact hDsub i hi
    · intro hb
      let b' : ↑(large L) := ⟨b,(mem_sdiff.mp hb).1⟩
      have hin (i) (hi : i = c b') : b ∈ colorClass c i := in_class.mpr ⟨b'.property,hi.symm⟩
      have hI' : c b' ∈ I := by
        refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_univ _⟩⟩
        · intro h
          exact (mem_sdiff.mp hb).2 (mem_insert_of_mem (mem_union_right _ (hin s h.symm)))
        · intro h
          exact (mem_sdiff.mp hb).2 (mem_insert_of_mem (mem_union_left _ (hin r h.symm)))
      let j : ↑I := ⟨c b',hI'⟩
      let i := e.symm j
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_inter.mpr ⟨hb,hin _ (congrArg Subtype.val (e.apply_symm_apply j))⟩⟩
  refine ⟨A,R,S,X,D,hA,⟨hw,hRl,hSl,?_,?_,?_,?_,hRS,hXR,?_,?_,?_,hXc,hXg,⟨v,hXv⟩⟩,
    ⟨?_,hDunion,?_⟩,?_,hvA⟩
  · exact fun b hb x hx => show x ∈ W from hRW ▸ mem_biUnion.mpr ⟨b,hb,hx⟩
  · exact fun b hb x hx => show x ∈ W from hSW ▸ mem_biUnion.mpr ⟨b,hb,hx⟩
  · exact fun x hx => mem_biUnion.mp (hRW.symm ▸ hx)
  · exact fun x hx => mem_biUnion.mp (hSW.symm ▸ hx)
  · exact fun _ h => (mem_filter.mp (hrl h)).1
  · exact fun _ h => (mem_filter.mp (hsl h)).1
  · exact fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).1
  · intro i
    exact ⟨fun a ha b hb hab => color_disjoint hcol _ (mem_inter.mp ha).2 (mem_inter.mp hb).2 hab,
      fun b hb => (hXg _ (hDsub i hb)).1,fun b hb => (hXg _ (hDsub i hb)).2⟩
  · intro i j hij
    exact (classes_disjoint c (fun e' => hij (e.injective (Subtype.ext e')))).mono
      inter_subset_right inter_subset_right
  · exact (union_sdiff_of_subset (insert_subset hA (union_subset hrl hsl))).symm

private lemma valid_union {L : Finset Block} {C D : Assignment} (hC : valid L C)
    (hD : valid L D)
    (hc : ∀ p ∈ C, ∀ q ∈ D, p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)) :
    valid L (C ∪ D) := by
  refine ⟨fun p hp => (mem_union.mp hp).elim (hC.1 p) (hD.1 p),?_⟩
  intro p hp q hq hne
  rcases mem_union.mp hp with hp | hp <;> rcases mem_union.mp hq with hq | hq
  · exact hC.2 p hp q hq hne
  · exact hc p hp q hq
  · exact ⟨(hc q hq p hp).1.symm,fun h => ((hc q hq p hp).2 h.symm).symm⟩
  · exact hD.2 p hp q hq hne

private def tint (F : Finset Block) (i : Fin 5) : Assignment := F.image (·, i)

private lemma mem_tint {F : Finset Block} {i : Fin 5} {p : Entry} :
    p ∈ tint F i ↔ p.1 ∈ F ∧ p.2 = i := by
  rcases p with ⟨p,j⟩
  simp [tint,eq_comm]

private lemma valid_tint {L F : Finset Block} (i : Fin 5) (hF : F ⊆ L)
    (hd : (F : Set Block).PairwiseDisjoint id) : valid L (tint F i) := by
  refine ⟨fun p hp => hF (mem_tint.mp hp).1,?_⟩
  intro p hp q hq hne
  obtain ⟨hp,hpi⟩ := mem_tint.mp hp
  obtain ⟨hq,hqi⟩ := mem_tint.mp hq
  have hpq : p.1 ≠ q.1 := fun h => hne (Prod.ext h (hpi.trans hqi.symm))
  exact ⟨hpq,fun _ => hd hp hq hpq⟩

private def color (i : Fin 3) : Fin 5 := i.succ.succ

private lemma color_inj : Function.Injective color := fun _ _ h => Fin.ext (by
  have e := congrArg Fin.val h
  change _ + 1 + 1 = _ + 1 + 1 at e
  omega)

private lemma color_ne_zero (i : Fin 3) : color i ≠ 0 := by
  intro h
  have h := congrArg Fin.val h
  change _ + 1 + 1 = 0 at h
  omega

private lemma color_ne_one (i : Fin 3) : color i ≠ 1 := by
  intro h
  have h := congrArg Fin.val h
  change _ + 1 + 1 = 1 at h
  omega

private lemma trim_match {W U : Block} (hUW : Disjoint U W)
    {x x' : ↑U} {y y' : Point} (hy : y ∈ W) (hy' : y' ∈ W) :
    (({x.val,y} : Block) = {x'.val,y'} → x = x' ∧ y = y') ∧
    (x ≠ x' → y ≠ y' → Disjoint ({x.val,y} : Block) {x'.val,y'}) := by
  have hne (a : ↑U) {b : Point} (hb : b ∈ W) : a.val ≠ b :=
    fun h => disjoint_left.mp hUW a.property (h.symm ▸ hb)
  constructor
  · intro h
    have hx : x.val ∈ ({x'.val,y'} : Block) := h ▸ mem_insert_self _ _
    have hy0 : y ∈ ({x'.val,y'} : Block) := h ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert,mem_singleton] at hx hy0
    exact ⟨Subtype.ext (hx.resolve_right (hne x hy')),hy0.resolve_left (hne x' hy).symm⟩
  · intro hx hy0
    rw [disjoint_left]
    intro z hz hz'
    simp only [mem_insert,mem_singleton] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with h | h
    · exact hx (Subtype.ext h)
    · exact hne x hy' h
    · exact hne x' hy h.symm
    · exact hy0 h

private lemma route_valid {L : Finset Block} {W U : Block}
    (hUW : Disjoint U W)
    (hpair : ∀ x ∈ U, ∀ y ∈ W, ({x,y} : Block) ∈ L)
    (H : Fin 3 → Block) (hH : ∀ i, H i ⊆ W)
    (f : ↑U → Point × Fin 3) (hf : Function.Injective f)
    (hm : ∀ x, (f x).1 ∈ H (f x).2) :
    valid L (U.attach.image fun x => (({x.val,(f x).1} : Block),color (f x).2)) := by
  constructor
  · intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    exact hpair _ x.property _ (hH _ (hm x))
  · intro p hp q hq hne
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    obtain ⟨y,_,rfl⟩ := mem_image.mp hq
    have hxy : x ≠ y := fun h => hne (congrArg (fun x : ↑U => (({x.val,(f x).1} : Block),color (f x).2)) h)
    have ht := trim_match (U := U) hUW (x := x) (x' := y) (hH _ (hm x)) (hH _ (hm y))
    exact ⟨fun he => hxy (ht.1 he).1,fun h => ht.2 hxy
      (fun he => hxy (hf (Prod.ext he (color_inj h))))⟩

private lemma grid_notin {A W : Block} (hW : W = univ \ A) {x : Point} (hx : x ∈ A) :
    x ∉ W := by rw [hW]; exact fun h => (mem_sdiff.mp h).2 hx

set_option maxHeartbeats 1600000 in
private lemma route_seed {L : Finset Block} {A W U : Block} {R S X : Finset Block}
    (hW : W = univ \ A) (hU : U ⊆ A) (g : Grid L A W R S X)
    (hA : A ∈ L) (hAT : A.card = 3) (hAX : A ∉ X)
    (hcover : large L = insert A (R ∪ S) ∪ X)
    {D : Fin 3 → Finset Block} (d : Lanes W X D)
    (hpair : ∀ x ∈ U, ∀ y ∈ W, ({x,y} : Block) ∈ L)
    (honly : ∀ x ∈ U, ∀ b ∈ X, x ∉ b)
    (rt : Routes U (fun k => holes W (D k))) :
    ∃ C : Assignment, valid L C ∧ large L ⊆ C.image Prod.fst ∧
      (∀ x, ∃ b, (b,0) ∈ C ∧ 3 ≤ b.card ∧ x ∈ b) ∧
      ∀ x ∈ U, 2 ≤ ((C.image Prod.fst).filter fun e => e.card = 2 ∧ x ∈ e).card := by
  let CR := tint (insert A R) 0
  let CS := tint S 1
  let CX := (univ : Finset (Fin 3)).biUnion fun i => tint (D i) (color i)
  let Q (f : ↑U → Point × Fin 3) := U.attach.image fun x =>
    (({x.val,(f x).1} : Block),color (f x).2)
  let F := Q rt.first
  let G := Q rt.second
  let C := ((CR ∪ CS) ∪ CX) ∪ (F ∪ G)
  have hUW : Disjoint U W := by
    rw [disjoint_left]
    exact fun x hx => grid_notin hW (hU hx)
  have hRA (b) (hb : b ∈ R ∨ b ∈ S) : Disjoint A b := by
    rw [disjoint_left]
    exact fun x hx hxb => grid_notin hW hx
      (hb.elim (fun hb => g.rPure b hb hxb) (fun hb => g.sPure b hb hxb))
  have hRAne (b) (hb : b ∈ R ∨ b ∈ S) : A ≠ b := by
    intro he
    have h := hRA b hb
    rw [← he, disjoint_self] at h
    simp [h] at hAT
  have hCR : valid L CR := valid_tint _ (insert_subset hA g.rMem) (by
    intro a ha b hb hne
    change a ∈ insert A R at ha
    change b ∈ insert A R at hb
    rcases mem_insert.mp ha with ha | ha
    · subst a
      exact hRA b (Or.inl ((mem_insert.mp hb).resolve_left hne.symm))
    rcases mem_insert.mp hb with hb | hb
    · subst b
      exact (hRA a (Or.inl ha)).symm
    exact g.rLane.disj ha hb hne)
  have hCS : valid L CS := valid_tint _ g.sMem g.sLane.disj
  have hCXmem (p : Entry) : p ∈ CX ↔ ∃ i, p.1 ∈ D i ∧ p.2 = color i := by
    simp [CX,mem_tint]
  have hCX : valid L CX := by
    refine ⟨fun p hp => by obtain ⟨i,hi,_⟩ := (hCXmem p).mp hp; exact g.xMem (d.sub i hi),?_⟩
    intro p hp q hq hne
    obtain ⟨i,hpi,hi⟩ := (hCXmem p).mp hp
    obtain ⟨j,hqj,hj⟩ := (hCXmem q).mp hq
    refine ⟨fun h => ?_,fun h => ?_⟩
    · have he : i = j := by
        by_contra hn
        exact disjoint_left.mp (d.unique i j hn) hpi (h.symm ▸ hqj)
      exact hne (Prod.ext h (hi.trans (congrArg color he) |>.trans hj.symm))
    · have he : i = j := color_inj (hi.symm.trans (h.trans hj))
      subst j
      exact (d.lane i).disj hpi hqj (fun he => hne (Prod.ext he h))
  have hCRS : valid L (CR ∪ CS) := valid_union hCR hCS (by
    intro p hp q hq
    obtain ⟨hp,hi⟩ := mem_tint.mp hp
    obtain ⟨hq,hj⟩ := mem_tint.mp hq
    refine ⟨fun he => ?_,fun h => by rw [hi,hj] at h; exact (by decide : (0 : Fin 5) ≠ 1) h |>.elim⟩
    rcases mem_insert.mp hp with hr | hr
    · exact hRAne _ (Or.inr hq) (hr.symm.trans he)
    · exact disjoint_left.mp g.rDis hr (he.symm ▸ hq))
  have hCbig : valid L ((CR ∪ CS) ∪ CX) := valid_union hCRS hCX (by
    intro p hp q hq
    obtain ⟨i,hqi,hi⟩ := (hCXmem q).mp hq
    have hqX := d.sub i hqi
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨hp,h0⟩ := mem_tint.mp hp
      refine ⟨fun he => ?_,fun h => (color_ne_zero i (hi.symm.trans (h.symm.trans h0))).elim⟩
      rcases mem_insert.mp hp with hA' | hR
      · exact hAX (hA'.symm.trans he ▸ hqX)
      · exact disjoint_left.mp g.xDis hqX (mem_union_left _ (he ▸ hR))
    · obtain ⟨hp,h1⟩ := mem_tint.mp hp
      exact ⟨fun he => disjoint_left.mp g.xDis hqX (mem_union_right _ (he ▸ hp)),
        fun h => (color_ne_one i (hi.symm.trans (h.symm.trans h1))).elim⟩)
  have hH (i) : holes W (D i) ⊆ W := sdiff_subset
  have hvF := route_valid hUW hpair _ hH rt.first rt.first_inj rt.first_mem
  have hvG := route_valid hUW hpair _ hH rt.second rt.second_inj rt.second_mem
  have hFG : valid L (F ∪ G) := valid_union hvF hvG (by
    intro p hp q hq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    obtain ⟨y,_,rfl⟩ := mem_image.mp hq
    refine ⟨fun he => ?_,fun h => (rt.sep x y (color_inj h)).elim⟩
    obtain ⟨hxy,he⟩ := (trim_match (U := U) hUW (hH _ (rt.first_mem x))
      (hH _ (rt.second_mem y))).1 he
    subst y
    exact rt.diff x he)
  have hm (f : ↑U → Point × Fin 3) (hf : ∀ x, (f x).1 ∈ holes W (D (f x).2))
      (p : Entry) (hp : p ∈ (CR ∪ CS) ∪ CX) (q : Entry) (hq : q ∈ Q f) :
      p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1) := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hq
    have hy := (mem_sdiff.mp (hf x)).1
    have hne : x.val ≠ (f x).1 := fun h => disjoint_left.mp hUW x.property (h.symm ▸ hy)
    have h2 := card_pair hne
    rcases mem_union.mp hp with hp | hp
    · rcases mem_union.mp hp with hp | hp
      · obtain ⟨hp,h0⟩ := mem_tint.mp hp
        have h3 : p.1.card = 3 := (mem_insert.mp hp).elim (fun h => h.symm ▸ hAT) (g.rLane.size _)
        exact ⟨fun h => by rw [h,h2] at h3; omega,
          fun h => (color_ne_zero _ (h.symm.trans h0)).elim⟩
      · obtain ⟨hp,h1⟩ := mem_tint.mp hp
        have h3 := g.sLane.size _ hp
        exact ⟨fun h => by rw [h,h2] at h3; omega,
          fun h => (color_ne_one _ (h.symm.trans h1)).elim⟩
    obtain ⟨i,hi,hp⟩ := (hCXmem p).mp hp
    have h3 := (d.lane i).size _ hi
    refine ⟨fun h => by rw [h,h2] at h3; omega,fun h => ?_⟩
    have hi' : i = (f x).2 := color_inj (hp.symm.trans h)
    subst i
    rw [disjoint_left]
    intro z hz hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact honly _ x.property _ (d.sub _ hi) hz
    · exact (mem_sdiff.mp (hf x)).2 (mem_biUnion.mpr ⟨_,hi,hz⟩)
  refine ⟨C,valid_union hCbig hFG (fun p hp q hq => (mem_union.mp hq).elim
    (hm rt.first rt.first_mem p hp q) (hm rt.second rt.second_mem p hp q)),?_,?_,?_⟩
  · intro b hb
    rw [hcover] at hb
    rcases mem_union.mp hb with hb | hb
    · rcases mem_insert.mp hb with ha | hb
      · subst b
        exact mem_image.mpr ⟨(A,0),mem_union_left _ (mem_union_left _
          (mem_union_left _ (mem_tint.mpr ⟨mem_insert_self _ _,rfl⟩))),rfl⟩
      rcases mem_union.mp hb with hb | hb
      · exact mem_image.mpr ⟨(b,0),mem_union_left _ (mem_union_left _
          (mem_union_left _ (mem_tint.mpr ⟨mem_insert_of_mem hb,rfl⟩))),rfl⟩
      · exact mem_image.mpr ⟨(b,1),mem_union_left _ (mem_union_left _
          (mem_union_right _ (mem_tint.mpr ⟨hb,rfl⟩))),rfl⟩
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp (d.cover.symm ▸ hb)
      exact mem_image.mpr ⟨(b,color i),mem_union_left _ (mem_union_right _
        ((hCXmem _).mpr ⟨i,hi,rfl⟩)),rfl⟩
  · intro x
    by_cases hx : x ∈ A
    · exact ⟨A,mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_tint.mpr ⟨mem_insert_self _ _,rfl⟩))),hAT.ge,hx⟩
    obtain ⟨b,hb,hxb⟩ := g.rCover x (by rw [hW]; exact mem_sdiff.mpr ⟨mem_univ _,hx⟩)
    exact ⟨b,mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_tint.mpr ⟨mem_insert_of_mem hb,rfl⟩))),((g.rLane.size _ hb).ge),hxb⟩
  · intro x hx
    let u : ↑U := ⟨x,hx⟩
    let a : Block := {x,(rt.first u).1}
    let b : Block := {x,(rt.second u).1}
    have ha : (a,color (rt.first u).2) ∈ F := mem_image_of_mem _ (mem_attach _ u)
    have hb : (b,color (rt.second u).2) ∈ G := mem_image_of_mem _ (mem_attach _ u)
    have hne (y) (hy : y ∈ W) : x ≠ y := fun h => disjoint_left.mp hUW hx (h.symm ▸ hy)
    have hay := hH _ (rt.first_mem u)
    have hby := hH _ (rt.second_mem u)
    apply one_lt_card.mpr
    exact ⟨a,mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_union_right _ (mem_union_left _ ha),rfl⟩,
      card_pair (hne _ hay),mem_insert_self _ _⟩,
      b,mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_union_right _ (mem_union_right _ hb),rfl⟩,
      card_pair (hne _ hby),mem_insert_self _ _⟩,
      fun h => rt.diff u ((trim_match (U := U) hUW (x := u) (x' := u) hay hby).1 h).2⟩

private lemma seed_restrict {L M : Finset Block} (hML : M ⊆ L) (hLM : large L ⊆ M)
    {C : Assignment} (hC : valid L C) (hcov : large L ⊆ C.image Prod.fst)
    (h0 : ∀ x, ∃ b, (b,0) ∈ C ∧ 3 ≤ b.card ∧ x ∈ b)
    (hd : ∀ x, degree L x ≤ 9)
    (h9 : ∀ x ∈ centers L, 2 ≤ ((C.image Prod.fst).filter fun e => e.card = 2 ∧ x ∈ e).card)
    (hodd : ∀ x, degree L x ≠ 8) :
    ∃ D : Assignment, valid M D ∧ large M ⊆ D.image Prod.fst ∧
      (∀ x, ∃ b, (b,0) ∈ D ∧ x ∈ b) ∧
      ∀ x, ((pairResidual M D).filter (x ∈ ·)).card ≤ 7 := by
  let D := C.filter (fun p => p.1 ∈ M)
  have hsub : D ⊆ C := filter_subset _ _
  have hD (p : Entry) (hp : p ∈ C) (hM : p.1 ∈ M) : p ∈ D := mem_filter.mpr ⟨hp,hM⟩
  refine ⟨D,⟨fun p hp => (mem_filter.mp hp).2,(valid_mono hsub hC).2⟩,?_,?_,?_⟩
  · rw [large_eq hML hLM]
    intro b hb
    obtain ⟨p,hp,he⟩ := mem_image.mp (hcov hb)
    exact mem_image.mpr ⟨p,hD p hp (he.symm ▸ hLM hb),he⟩
  · intro x
    obtain ⟨b,hb,h3,hx⟩ := h0 x
    exact ⟨b,hD _ hb (hLM (mem_filter.mpr ⟨hC.1 _ hb,h3⟩)),hx⟩
  · intro x
    rw [residual_degree]
    let K := L.filter (fun e => e.card = 2 ∧ x ∈ e)
    have hsub' : (M.filter fun e => e.card = 2 ∧ x ∈ e) \ D.image Prod.fst ⊆
        K \ C.image Prod.fst := by
      intro b hb
      obtain ⟨hb,hn⟩ := mem_sdiff.mp hb
      obtain ⟨hb,h2,hx⟩ := mem_filter.mp hb
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hML hb,h2,hx⟩,?_⟩
      intro he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      exact hn (mem_image.mpr ⟨p,hD p hp hb,rfl⟩)
    apply (card_le_card hsub').trans
    have hK : K.card = degree L x := rfl
    have h := card_sdiff_add_card_inter K (C.image Prod.fst)
    by_cases hx : degree L x = 9
    · have hlo := h9 x (mem_filter.mpr ⟨mem_univ _,hx⟩)
      have he : (C.image Prod.fst).filter (fun e => e.card = 2 ∧ x ∈ e) =
          K ∩ C.image Prod.fst := by
        ext e
        simp only [K,mem_inter,mem_filter]
        constructor
        · rintro ⟨he,hh⟩
          obtain ⟨p,hp,rfl⟩ := mem_image.mp he
          exact ⟨⟨hC.1 _ hp,hh⟩,mem_image.mpr ⟨p,hp,rfl⟩⟩
        · exact fun ⟨hh,he⟩ => ⟨he,hh.2⟩
      rw [he] at hlo
      omega
    have := hd x
    have := hodd x
    omega

private def palette (C : Assignment) (x : Point) := (C.filter (x ∈ ·.1)).image Prod.snd

private lemma palette_bound {L M : Finset Block} {C : Assignment}
    (hC : valid M C) (hML : M ⊆ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card ∧ a.card ≤ 3)
    (x : Point) (ht : degree L x + 2 * ((large L).filter (x ∈ ·)).card = 11)
    (hv : ((pairResidual M C).filter (x ∈ ·)).card = 7) :
    (palette C x).card + ((large L).filter (x ∈ ·)).card ≤ 4 := by
  let E := M.filter fun e => e.card = 2 ∧ x ∈ e
  let A := C.filter fun p => p.1.card = 2 ∧ x ∈ p.1
  let T := C.filter fun p => 3 ≤ p.1.card ∧ x ∈ p.1
  have hinj : Set.InjOn Prod.fst (C : Set Entry) :=
    fun _ hp _ hq h => same_block_color hC hp hq h
  have ha : A.image Prod.fst = E ∩ C.image Prod.fst := by
    ext e
    constructor
    · intro he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      obtain ⟨hp,h2,hx⟩ := mem_filter.mp hp
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨hC.1 _ hp,h2,hx⟩,mem_image_of_mem _ hp⟩
    · intro he
      obtain ⟨he,hm⟩ := mem_inter.mp he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,(mem_filter.mp he).2⟩,rfl⟩
  have hp := card_sdiff_add_card_inter E (C.image Prod.fst)
  rw [← ha,card_image_of_injOn (hinj.mono (filter_subset _ C))] at hp
  rw [residual_degree] at hv
  change (E \ C.image Prod.fst).card = 7 at hv
  rw [hv] at hp
  change 7 + A.card = E.card at hp
  have hE : E.card ≤ degree L x :=
    card_le_card (filter_subset_filter _ hML)
  have hT : T.card ≤ ((large L).filter (x ∈ ·)).card := by
    rw [← card_image_of_injOn (f := Prod.fst) (s := T) (hinj.mono (filter_subset _ C))]
    apply card_le_card
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    obtain ⟨hp,hp3,hx⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hML (hC.1 _ hp),hp3⟩,hx⟩
  have hu : C.filter (x ∈ ·.1) = A ∪ T := by
    ext p
    simp only [A,T,mem_filter,mem_union]
    constructor
    · rintro ⟨hp,hx⟩
      have h := (hsize _ (hML (hC.1 _ hp))).1
      by_cases h2 : p.1.card = 2
      · exact Or.inl ⟨hp,h2,hx⟩
      · exact Or.inr ⟨hp,by omega,hx⟩
    · rintro (⟨hp,_,hx⟩ | ⟨hp,_,hx⟩) <;> exact ⟨hp,hx⟩
  have hq : (palette C x).card ≤ A.card + T.card := by
    unfold palette
    rw [hu]
    exact card_image_le.trans (card_union_le _ _)
  omega

set_option maxHeartbeats 1200000 in
private lemma finish {L M : Finset Block} {A W : Block} (hW : W = univ \ A)
    (hML : M ⊆ L) (hs : ∀ a ∈ L, 2 ≤ a.card ∧ a.card ≤ 3)
    (hl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hc : ∀ x y : Point, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (hA : A ∈ large L)
    (h1 : ∀ x, 1 ≤ ((large L).filter (x ∈ ·)).card)
    (h2 : ∀ x ∈ W, 2 ≤ ((large L).filter (x ∈ ·)).card)
    {D : Assignment} (hD : valid M D)
    (h0 : ∀ x, ∃ b, (b,0) ∈ D ∧ x ∈ b)
    (hdeg : ∀ x, ((pairResidual M D).filter (x ∈ ·)).card ≤ 7) :
    ∃ C : Assignment, valid M C ∧ D ⊆ C ∧
      (∀ x, ((pairResidual M C).filter (x ∈ ·)).card ≤ 7) ∧
      ∀ e ∈ pairResidual M C, ∃ x ∈ e, ((pairResidual M C).filter (x ∈ ·)).card ≠ 7 := by
  let candidates := (M.product (univ : Finset (Fin 5))).powerset.filter
    (fun C => valid M C ∧ D ⊆ C)
  have hmem (C : Assignment) : C ∈ candidates ↔ valid M C ∧ D ⊆ C := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => ?_⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr
      (fun p hp => mem_product.mpr ⟨h.1.1 p hp,mem_univ _⟩),h⟩
  obtain ⟨C,hCc,hmax⟩ := exists_max_image candidates Finset.card
    ⟨D,(hmem _).mpr ⟨hD,Subset.rfl⟩⟩
  obtain ⟨hC,hsub⟩ := (hmem _).mp hCc
  have hres : pairResidual M C ⊆ pairResidual M D := fun b hb =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp hb).1,fun h => (mem_sdiff.mp hb).2 (image_subset_image hsub h)⟩
  refine ⟨C,hC,hsub,fun x => (card_le_card (filter_subset_filter _ hres)).trans (hdeg x),?_⟩
  intro e he
  by_contra! ht
  obtain ⟨⟨heM,he2⟩,hno⟩ := (mem_filter.mp (mem_sdiff.mp he).1),(mem_sdiff.mp he).2
  obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp he2
  have hu := palette_bound hC hML hs u (triple_count hs hl hc u) (ht u (by simp))
  have hv := palette_bound hC hML hs v (triple_count hs hl hc v) (ht v (by simp))
  have hwu : u ∈ W ∨ v ∈ W := by
    by_contra! hh
    have hmem (x) (hx : x ∉ W) : x ∈ A := by rw [hW] at hx; simpa using hx
    have hsub : ({u,v} : Block) ⊆ A := by
      intro y hy
      simp only [mem_insert,mem_singleton] at hy
      exact hy.elim (fun e => e.symm ▸ hmem u hh.1) (fun e => e.symm ▸ hmem v hh.2)
    have heq : ({u,v} : Block) ≠ A := fun h => by
      have h3 := (mem_filter.mp hA).2
      rw [← h,card_pair huv] at h3
      omega
    have hle := hl _ (hML heM) _ (mem_filter.mp hA).1 heq
    rw [inter_eq_left.mpr hsub,card_pair huv] at hle
    omega
  have hsum : (palette C u).card + (palette C v).card ≤ 5 := by
    have hu' := h1 u
    have hv' := h1 v
    rcases hwu with h | h
    · have := h2 u h; omega
    · have := h2 v h; omega
  have hz (x) : (0 : Fin 5) ∈ palette C x := by
    obtain ⟨b,hb,hx⟩ := h0 x
    exact mem_image.mpr ⟨(b,0),mem_filter.mpr ⟨hsub hb,hx⟩,rfl⟩
  have hcommon : 1 ≤ (palette C u ∩ palette C v).card :=
    card_pos.mpr ⟨0,mem_inter.mpr ⟨hz u,hz v⟩⟩
  have hsmall : (palette C u ∪ palette C v).card < (univ : Finset (Fin 5)).card := by
    have h := card_union_add_card_inter (palette C u) (palette C v)
    simp only [card_univ,Fintype.card_fin]
    omega
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hsmall
  let p : Entry := ({u,v},i)
  have hcompat (q : Entry) (hq : q ∈ C) :
      p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1) := by
    refine ⟨fun h => hno (mem_image.mpr ⟨q,hq,h.symm⟩),fun h => ?_⟩
    rw [disjoint_left]
    intro x hx hxq
    have hm : i ∈ palette C x := mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,hxq⟩,h.symm⟩
    simp only [p,mem_insert,mem_singleton] at hx
    exact hi (hx.elim (fun h => mem_union_left _ (h ▸ hm)) (fun h => mem_union_right _ (h ▸ hm)))
  have hp : p ∉ C := fun h => (hcompat p h).1 rfl
  have hbest := hmax _ ((hmem _).mpr
    ⟨insert_valid hC p heM hcompat,hsub.trans (subset_insert _ _)⟩)
  rw [card_insert_of_notMem hp] at hbest
  omega

end
end E19BlockedNine

open Finset E19BlockedNine in
set_option maxHeartbeats 2000000 in
theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  classical
  intro L M T P deg c coverClass blockClass hs hl hc hcards _ hML hLM hcol _ hb
  obtain ⟨v,hv,hblock⟩ := hb
  have hv' : degree L v = 9 := (degree_eq L v).trans hv
  obtain ⟨A,R,S,X,D,hA,g,d,hcover,hvA⟩ :=
    build_grid L hs hl hc hcards.2.2.1 c hcol v hv' hblock
  let W : Block := univ \ A
  let U := centers L
  have hsupport : (large L).biUnion id = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    have hf : ((large L).biUnion id).card = 12 := hcards.2.2.2
    rw [hf,card_univ,Fintype.card_fin]
  have h1 (x) : 1 ≤ ((large L).filter (x ∈ ·)).card := by
    obtain ⟨b,hb,hx⟩ := mem_biUnion.mp (show x ∈ (large L).biUnion id by rw [hsupport]; exact mem_univ _)
    exact card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hx⟩⟩
  have hR' : R ⊆ large L := fun b hb => hcover.symm ▸ mem_union_left _
    (mem_insert_of_mem (mem_union_left _ hb))
  have hS' : S ⊆ large L := fun b hb => hcover.symm ▸ mem_union_left _
    (mem_insert_of_mem (mem_union_right _ hb))
  have h2 (x) (hx : x ∈ W) := degrees_grid g.rCover g.sCover hR' hS' g.rDis x hx
  have hd9 (x) : degree L x ≤ 9 := by
    have hh := triple_count hs hl hc x
    have := h1 x
    omega
  have hodd (x) : degree L x ≠ 8 := by have := triple_count hs hl hc x; omega
  have hU : U ⊆ A := by
    intro x hx
    have hd := (mem_filter.mp hx).2
    change degree L x = 9 at hd
    by_contra hn
    have ht := h2 x (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
    have := triple_count hs hl hc x
    omega
  have hA3 : A.card = 3 := by
    have h := (hs A (mem_filter.mp hA).1).2
    have h' := (mem_filter.mp hA).2
    omega
  have hm : 1 ≤ U.card ∧ U.card ≤ 3 :=
    ⟨card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv'⟩⟩,hA3 ▸ card_le_card hU⟩
  have hAX : A ∉ X := by
    intro hn
    have ht := (g.xGrid _ hn).2
    have he : A ∩ W = ∅ := disjoint_iff_inter_eq_empty.mp
      (disjoint_left.mpr (fun _ hx => grid_notin rfl hx))
    simp [he] at ht
  have hX (x) (hx : x ∈ U) (b) (hb : b ∈ X) : x ∉ b := by
    obtain ⟨B,hB,hxB,hu⟩ := unique_triple (triple_count hs hl hc x) (mem_filter.mp hx).2
    have hAB := hu A hA (hU hx)
    intro hxb
    have hbl : b ∈ large L := hcover.symm ▸ mem_union_right _ hb
    exact hAX (hAB.trans (hu b hbl hxb).symm ▸ hb)
  have hpure (hm : U.card = 3) (b : Block) (hb : b ∈ X) : b ⊆ W := by
    intro x hx
    have he : U = A := eq_of_subset_of_card_le hU (by rw [hA3,hm])
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => hX x (he.symm ▸ h) b hb hx⟩
  obtain ⟨E,e,he⟩ := make_supply g hl d hm hpure
  obtain ⟨rt⟩ := find_routes U _ he
  have hpair (x) (hx : x ∈ U) (y) (hy : y ∈ W) : ({x,y} : Block) ∈ L := by
    have hn := outside_neighbors (L := L) (M := L) Subset.rfl hl hA (hU hx)
    have hsub : neighbors L x ⊆ W := fun y hy =>
      mem_sdiff.mpr ⟨mem_univ _,fun ha => disjoint_left.mp hn ha hy⟩
    have he : neighbors L x = W := eq_of_subset_of_card_le hsub (by
      rw [card_neighbors,g.wcard,(mem_filter.mp hx).2])
    have hy' : y ∈ neighbors L x := he.symm ▸ hy
    exact (mem_filter.mp hy').2.2
  obtain ⟨C,hC,hcov,h0,habs⟩ := route_seed rfl hU g (mem_filter.mp hA).1 hA3 hAX
    hcover e hpair hX rt
  obtain ⟨F,hF,hFcov,hF0,hFd⟩ := seed_restrict hML hLM hC hcov h0 hd9 habs hodd
  obtain ⟨G,hG,hFG,hGd,hforest⟩ := finish rfl hML hs hl hc hA h1 h2 hF hF0 hFd
  have hex (a : ↑(large M)) : ∃ i : Fin 5, (a.val,i) ∈ G := by
    obtain ⟨⟨e,i⟩,he,hei⟩ := mem_image.mp (hFcov a.property)
    change e = a.val at hei
    subst e
    exact ⟨i,hFG he⟩
  choose f hf using hex
  let N (i : Fin 5) : Finset Block :=
    (G.filter fun q => q.1.card = 2 ∧ q.2 = i).image Prod.fst
  have hn (i : Fin 5) (e : Block) : e ∈ N i ↔ (e,i) ∈ G ∧ e.card = 2 := by
    simp only [N,mem_image,mem_filter]
    constructor
    · rintro ⟨⟨a,j⟩,⟨h,h2,rfl⟩,rfl⟩
      exact ⟨h,h2⟩
    · rintro ⟨h,h2⟩
      exact ⟨(e,i),⟨h,h2,rfl⟩,rfl⟩
  have hres : (M.filter (fun e => e.card = 2)) \ univ.biUnion N = pairResidual M G := by
    ext e
    simp only [pairResidual,mem_sdiff,mem_filter,mem_biUnion,mem_univ,true_and,hn,mem_image]
    constructor
    · rintro ⟨⟨he,h2⟩,hno⟩
      refine ⟨⟨he,h2⟩,?_⟩
      rintro ⟨⟨a,i⟩,ha,rfl⟩
      exact hno ⟨i,ha,h2⟩
    · rintro ⟨⟨he,h2⟩,hno⟩
      exact ⟨⟨he,h2⟩,fun ⟨i,hi,_⟩ => hno ⟨(e,i),hi,rfl⟩⟩
  have hprop : ∀ V ⊆ univ.filter (fun x => ((pairResidual M G).filter (x ∈ ·)).card = 7),
      V.Nonempty → ∃ x ∈ V,
        ((pairResidual M G).filter (fun e => (∃ v ∈ e, 7 < degree M v) ∧ x ∈ e ∧ e ⊆ V)).card ≤ 1 := by
    intro V hV hne
    obtain ⟨x,hx⟩ := hne
    refine ⟨x,hx,?_⟩
    have hzero : ((pairResidual M G).filter
        (fun e => (∃ v ∈ e, 7 < degree M v) ∧ x ∈ e ∧ e ⊆ V)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he,_,_,heV⟩ := mem_filter.mp he
      obtain ⟨y,hy,hyn⟩ := hforest e he
      exact hyn (mem_filter.mp (hV (heV hy))).2
    rw [hzero]
    decide
  refine ⟨f,N,?_,?_,?_,?_,?_,?_⟩
  · intro a b hne ⟨x,hx⟩ hcol
    have hab : (a.val,f a) ≠ (b.val,f b) :=
      fun he => hne (Subtype.ext (congrArg Prod.fst he))
    exact disjoint_left.mp ((hG.2 _ (hf a) _ (hf b) hab).2 hcol)
      (mem_inter.mp hx).1 (mem_inter.mp hx).2
  · intro i e he
    obtain ⟨h,h2⟩ := (hn i e).mp he
    exact mem_filter.mpr ⟨hG.1 _ h,h2⟩
  · intro i a ha b hb hab
    exact (hG.2 _ ((hn i a).mp ha).1 _ ((hn i b).mp hb).1
      (fun he => hab (congrArg Prod.fst he))).2 rfl
  · intro a e he
    obtain ⟨he,h2⟩ := (hn (f a) e).mp he
    have ha3 := (mem_filter.mp a.property).2
    have hne : (a.val,f a) ≠ (e,f a) := by
      intro h
      have hh := congrArg (fun p : Entry => p.1.card) h
      change a.val.card = e.card at hh
      omega
    exact (hG.2 _ (hf a) _ he hne).2 rfl
  · intro x
    change (((M.filter (fun e => e.card = 2)) \ univ.biUnion N).filter (x ∈ ·)).card ≤ 7
    rw [hres]
    exact hGd x
  · intro V hV hne
    change V ⊆ univ.filter (fun x =>
      ((((M.filter (fun e => e.card = 2)) \ univ.biUnion N).filter (x ∈ ·))).card = 7) at hV
    rw [hres] at hV
    change ∃ x ∈ V, (((M.filter (fun e => e.card = 2)) \ univ.biUnion N).filter
      (fun e => (∃ v ∈ e, 7 < ((M.filter fun a => a.card = 2).filter (v ∈ ·)).card) ∧
        x ∈ e ∧ e ⊆ V)).card ≤ 1
    simp only [hres, ← degree_eq]
    exact hprop V hV hne
