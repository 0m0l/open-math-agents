import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1

/-! Pair absorption and a four-color extension for the degree-five core. -/

namespace E19FiveCore

open Finset
open scoped Classical

private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Space := Finset Block
private abbrev Entry := Block × Fin 8
private abbrev Assignment := Finset Entry

private def pairs (M : Space) : Space := M.filter fun b => b.card = 2
private def big (M : Space) : Space := M.filter fun b => 3 ≤ b.card
private def atPoint (M : Space) (x : Point) : Space := M.filter fun b => x ∈ b
private abbrev d (M : Space) (x : Point) := (atPoint (pairs M) x).card
private abbrev t (M : Space) (x : Point) := (atPoint (big M) x).card
private def on (A : Assignment) (x : Point) : Assignment := A.filter fun p => x ∈ p.1
private def hits (A : Assignment) (x : Point) : Assignment :=
  (on A x).filter fun p => p.1.card = 2
private def used (A : Assignment) (x : Point) : Finset (Fin 8) := (on A x).image Prod.snd
private def rem (M : Space) (A : Assignment) : Space := pairs M \ A.image Prod.fst
private abbrev r (M : Space) (A : Assignment) (x : Point) := (atPoint (rem M A) x).card
private def nbr (E : Space) (x : Point) : Block :=
  univ.filter fun y => y ≠ x ∧ ({x, y} : Block) ∈ E
private def tight (M : Space) (A : Assignment) : Space :=
  (rem M A).filter fun e => ∀ x ∈ e, r M A x = 4
private def excess (M : Space) (A : Assignment) : Block :=
  univ.filter fun x => r M A x = 5

private def valid (M : Space) (C : Assignment) : Prop :=
  (∀ p ∈ C, p.1 ∈ M) ∧
  (∀ p ∈ C, ∀ q ∈ C, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1))

private abbrev candidate (M : Space) (A : Assignment) : Prop :=
  valid M A ∧ big M ⊆ A.image Prod.fst

private def opt (M : Space) (A : Assignment) : Prop :=
  ∀ D : Assignment, candidate M D →
    D.card ≤ A.card ∧
    (D.card = A.card → (excess M A).card ≤ (excess M D).card)

private theorem optimum (M : Space) (h : ∃ A, candidate M A) :
    ∃ A, candidate M A ∧ opt M A := by
  let S := (M.product (univ : Finset (Fin 8))).powerset.filter (candidate M)
  have hS (D : Assignment) : D ∈ S ↔ candidate M D := by
    constructor
    · exact fun hd => (mem_filter.mp hd).2
    · intro hd
      exact mem_filter.mpr ⟨mem_powerset.mpr (fun p hp =>
        mem_product.mpr ⟨hd.1.1 p hp, mem_univ _⟩), hd⟩
  obtain ⟨D, hD⟩ := h
  obtain ⟨B, hB, hBmax⟩ := exists_max_image S Finset.card ⟨D, (hS D).mpr hD⟩
  let S₁ := S.filter fun A => A.card = B.card
  obtain ⟨C, hC, hCmin⟩ := exists_min_image S₁ (fun A => (excess M A).card)
    ⟨B, mem_filter.mpr ⟨hB, rfl⟩⟩
  obtain ⟨hCS,hCc⟩ := mem_filter.mp hC
  refine ⟨C, (hS C).mp hCS, fun X hX => ?_⟩
  have hx := (hS X).mpr hX
  refine ⟨hCc ▸ hBmax X hx, fun heq => hCmin X (mem_filter.mpr ⟨hx,heq.trans hCc⟩)⟩

private lemma pair_mem {x y z : Point} : z ∈ ({x,y} : Block) ↔ z = x ∨ z = y := by simp

private lemma pair_repr {e : Block} (he : e.card = 2) {x : Point} (hx : x ∈ e) :
    ∃ y, y ≠ x ∧ e = {x,y} := by
  obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp he
  rcases pair_mem.mp hx with rfl | rfl
  · exact ⟨v, huv.symm, rfl⟩
  · exact ⟨u, huv, pair_comm u x⟩

private lemma nbr_card {E : Space} (hE : ∀ e ∈ E, e.card = 2) (x : Point) :
    (nbr E x).card = (atPoint E x).card := by
  apply card_bij (fun y _ => ({x,y} : Block))
  · intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).2.2, by simp⟩
  · intro a ha b hb h
    have hmem : a ∈ ({x,b} : Block) := h ▸ (by simp : a ∈ ({x,a} : Block))
    exact (pair_mem.mp hmem).resolve_left (mem_filter.mp ha).2.1
  · intro e he
    obtain ⟨heE,hxe⟩ := mem_filter.mp he
    obtain ⟨y,hy,rfl⟩ := pair_repr (hE e heE) hxe
    exact ⟨y, mem_filter.mpr ⟨mem_univ _, hy, heE⟩, rfl⟩

private lemma mem_nbr {E : Space} {x y : Point} :
    y ∈ nbr E x ↔ y ≠ x ∧ ({x,y} : Block) ∈ E := by simp [nbr]

private lemma nbr_symm {E : Space} {x y : Point} (h : y ∈ nbr E x) : x ∈ nbr E y := by
  exact mem_nbr.mpr ⟨(mem_nbr.mp h).1.symm, pair_comm x y ▸ (mem_nbr.mp h).2⟩

private lemma rem_two {M : Space} {A : Assignment} {e : Block} (he : e ∈ rem M A) :
    e.card = 2 := (mem_filter.mp (mem_sdiff.mp he).1).2

private lemma r_nbr (M : Space) (A : Assignment) (x : Point) :
    (nbr (rem M A) x).card = r M A x := nbr_card (fun _ => rem_two) x

private lemma d_nbr (M : Space) (x : Point) :
    (nbr (pairs M) x).card = d M x := nbr_card (fun _ h => (mem_filter.mp h).2) x

private lemma fst_inj {M : Space} {A : Assignment} (hA : valid M A) :
    (A : Set Entry).InjOn Prod.fst := by
  intro a ha b hb h
  by_contra hn
  exact (hA.2 a ha b hb hn).1 h

private lemma snd_inj {M : Space} {A : Assignment} (hA : valid M A) (x : Point) :
    (on A x : Set Entry).InjOn Prod.snd := by
  intro a ha b hb h
  by_contra hn
  exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 h)
    (mem_filter.mp ha).2 (mem_filter.mp hb).2

private lemma hit_sum {M : Space} {A : Assignment} (hA : valid M A) (x : Point) :
    r M A x + (hits A x).card = d M x := by
  have himage : (hits A x).image Prod.fst = atPoint (pairs M) x ∩ A.image Prod.fst := by
    ext e
    simp only [mem_image, hits, on, atPoint, pairs, mem_filter, mem_inter]
    constructor
    · rintro ⟨p, ⟨⟨hp, hx⟩, hc⟩, rfl⟩
      exact ⟨⟨⟨hA.1 p hp,hc⟩,hx⟩, p,hp,rfl⟩
    · rintro ⟨⟨⟨_,hc⟩,hx⟩, p,hp,rfl⟩
      exact ⟨p,⟨⟨hp,hx⟩,hc⟩,rfl⟩
  have hcard := card_image_of_injOn (s := hits A x) (f := Prod.fst)
    (fun _ hp _ hq h => fst_inj hA (mem_filter.mp (mem_filter.mp hp).1).1
      (mem_filter.mp (mem_filter.mp hq).1).1 h)
  rw [himage] at hcard
  have hrem : atPoint (rem M A) x = atPoint (pairs M) x \ A.image Prod.fst := by
    ext e
    simp only [atPoint, rem, mem_filter, mem_sdiff]
    tauto
  change (atPoint (rem M A) x).card + _ = _
  rw [hrem, ← hcard]
  exact card_sdiff_add_card_inter _ _

private lemma used_card {M : Space} {A : Assignment}
    (hsize : ∀ e ∈ M, 2 ≤ e.card) (hA : candidate M A) (x : Point) :
    (used A x).card = t M x + (hits A x).card := by
  rw [used, card_image_of_injOn (snd_inj hA.1 x)]
  let F := (on A x).filter fun p => 3 ≤ p.1.card
  have himage : F.image Prod.fst = atPoint (big M) x := by
    ext e
    constructor
    · intro he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      obtain ⟨hp',hc⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hA.1.1 p (mem_filter.mp hp').1,hc⟩,
        (mem_filter.mp hp').2⟩
    · intro he
      obtain ⟨hb,hx⟩ := mem_filter.mp he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp (hA.2 hb)
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hx⟩,(mem_filter.mp hb).2⟩,rfl⟩
  have hF : F.card = t M x := by
    change F.card = (atPoint (big M) x).card
    rw [← himage]
    exact (card_image_of_injOn (fun _ hp _ hq h => fst_inj hA.1
      (mem_filter.mp (mem_filter.mp hp).1).1 (mem_filter.mp (mem_filter.mp hq).1).1 h)).symm
  have hd : Disjoint F (hits A x) := by
    rw [disjoint_left]
    intro p hp hq
    have := (mem_filter.mp hp).2
    have := (mem_filter.mp hq).2
    omega
  have hu : F ∪ hits A x = on A x := by
    ext p
    simp only [mem_union, F, hits, mem_filter]
    constructor
    · tauto
    · intro hp
      have := hsize p.1 (hA.1.1 p (mem_filter.mp hp).1)
      by_cases h : 3 ≤ p.1.card
      · exact Or.inl ⟨hp,h⟩
      · exact Or.inr ⟨hp,by omega⟩
  rw [← hF, ← card_union_of_disjoint hd, hu]

private lemma used_iff {A : Assignment} {x : Point} {c : Fin 8} :
    c ∈ used A x ↔ ∃ p ∈ A, x ∈ p.1 ∧ p.2 = c := by
  simp only [used, on, mem_image, mem_filter]
  tauto

private lemma edge_fresh {M : Space} {A : Assignment} {x y : Point} (hA : candidate M A)
    (he : ({x,y} : Block) ∈ rem M A) {c : Fin 8}
    (hx : c ∉ used A x) (hy : c ∉ used A y) :
    candidate M (insert (({x,y} : Block),c) A) ∧
    (insert (({x,y} : Block),c) A).card = A.card + 1 := by
  have heM := (mem_filter.mp (mem_sdiff.mp he).1).1
  have hn (p : Entry) (hp : p ∈ A) : p.1 ≠ ({x,y} : Block) := fun h =>
    (mem_sdiff.mp he).2 (mem_image.mpr ⟨p,hp,h⟩)
  have hc (p : Entry) (hp : p ∈ A) (h : p.2 = c) : Disjoint p.1 ({x,y} : Block) := by
    rw [disjoint_left]
    intro z hz hz'
    rcases pair_mem.mp hz' with rfl | rfl
    · exact hx (used_iff.mpr ⟨p,hp,hz,h⟩)
    · exact hy (used_iff.mpr ⟨p,hp,hz,h⟩)
  have hnew : (({x,y} : Block),c) ∉ A := fun h => hn _ h rfl
  rw [card_insert_of_notMem hnew]
  refine ⟨⟨⟨?_, ?_⟩, hA.2.trans (image_subset_image (subset_insert _ _))⟩, rfl⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact heM
    · exact hA.1.1 p hp
  · intro p hp q hq hpq
    rcases mem_insert.mp hp with rfl | hp <;> rcases mem_insert.mp hq with rfl | hq
    · exact (hpq rfl).elim
    · exact ⟨(hn q hq).symm, fun h => (hc q hq h.symm).symm⟩
    · exact ⟨hn p hp, hc p hp⟩
    · exact hA.1.2 p hp q hq hpq

private lemma cover_colors {M : Space} {A : Assignment} (hA : candidate M A)
    (hm : ∀ D, candidate M D → D.card ≤ A.card) {x y : Point}
    (he : ({x,y} : Block) ∈ rem M A) :
    used A x ∪ used A y = univ := by
  rw [eq_univ_iff_forall]
  intro c
  by_contra hn
  obtain ⟨h,hc⟩ := edge_fresh hA he (fun hx => hn (mem_union_left _ hx))
    (fun hy => hn (mem_union_right _ hy))
  have := hm _ h
  omega

private lemma cover_sum {M : Space} {A : Assignment} (hA : candidate M A)
    (hm : ∀ D, candidate M D → D.card ≤ A.card) {x y : Point}
    (he : ({x,y} : Block) ∈ rem M A) :
    8 ≤ (used A x).card + (used A y).card := by
  have h := card_union_le (used A x) (used A y)
  rw [cover_colors hA hm he, card_univ, Fintype.card_fin] at h
  exact h

private lemma r_le {M : Space} {A : Assignment} (hA : valid M A) (x : Point) :
    r M A x ≤ d M x := by have := hit_sum hA x; omega

private lemma used_r {M : Space} {A : Assignment} (hs : ∀ e ∈ M, 2 ≤ e.card)
    (hA : candidate M A) (x : Point) :
    (used A x).card + r M A x = t M x + d M x := by
  rw [used_card hs hA]
  have := hit_sum hA.1 x
  omega

private structure Geometry (L M : Space) (P : Block) : Prop where
  size : ∀ e ∈ L, 2 ≤ e.card
  linear : ∀ e ∈ L, ∀ f ∈ L, e ≠ f → (e ∩ f).card ≤ 1
  cover : ∀ x y : Point, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e
  subset : M ⊆ L
  large : big L ⊆ M
  peeled : ∀ e ∈ M, 12 ≤ ((M.erase e).filter fun f => (e ∩ f).Nonempty).card
  maxdeg : ∀ x, d M x ≤ 5
  pentad : P ∈ L
  five : P.card = 5

private lemma big_eq {L M : Space} {P : Block} (g : Geometry L M P) : big M = big L := by
  ext e
  simp only [big, mem_filter]
  exact ⟨fun h => ⟨g.subset h.1,h.2⟩, fun h => ⟨g.large (mem_filter.mpr h),h.2⟩⟩

private lemma pentad_big {L M : Space} {P : Block} (g : Geometry L M P) : P ∈ big M := by
  rw [big_eq g]
  exact mem_filter.mpr ⟨g.pentad,by rw [g.five]; decide⟩

private lemma degree_budget {L M : Space} {P : Block} (g : Geometry L M P) (x : Point) :
    d M x + 2 * t M x + (if x ∈ P then 2 else 0) ≤ 11 := by
  have hfull := E19H4Analytic.deg_L2_add_sum_L3_12 L g.size g.linear g.cover x
  let F := atPoint (big M) x
  have hf : F = L.filter (fun b => 3 ≤ b.card ∧ x ∈ b) := by
    change atPoint (big M) x = _
    rw [big_eq g]
    ext e
    simp only [big, atPoint, mem_filter]
    tauto
  rw [← hf] at hfull
  have hd : d M x ≤ (L.filter fun e => e.card = 2 ∧ x ∈ e).card :=
    card_le_card (fun e he => by
      obtain ⟨hp,hx⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨g.subset (mem_filter.mp hp).1,(mem_filter.mp hp).2,hx⟩)
  have hs : ∀ a ∈ F, 2 + (if a = P then 2 else 0) ≤ a.card - 1 := by
    intro a ha
    have h₃ := (mem_filter.mp (mem_filter.mp ha).1).2
    split_ifs with heq
    · subst a
      rw [g.five]
    · omega
  have hsum := sum_le_sum hs
  have hP : P ∈ F ↔ x ∈ P := by simp [F,atPoint,pentad_big g]
  have hi : (∑ a ∈ F, if a = P then 2 else 0 : ℕ) = if x ∈ P then 2 else 0 := by
    simp [hP]
  simp only [sum_add_distrib, sum_const, smul_eq_mul, hi] at hsum
  change d M x + 2 * F.card + (if x ∈ P then 2 else 0) ≤ 11
  rw [Nat.mul_comm 2 F.card, Nat.add_assoc]
  exact (Nat.add_le_add hd hsum).trans (le_of_eq hfull)

private lemma load_le {L M : Space} {P : Block} (g : Geometry L M P) (x : Point) :
    d M x + t M x ≤ 8 := by
  have h := degree_budget g x
  have := g.maxdeg x
  omega

private lemma load_pentad {L M : Space} {P : Block} (g : Geometry L M P) {x : Point}
    (hx : x ∈ P) : d M x + t M x ≤ 7 := by
  have h := degree_budget g x
  simp only [if_pos hx] at h
  have := g.maxdeg x
  omega

private lemma load_eight {L M : Space} {P : Block} (g : Geometry L M P) {x : Point}
    (h : d M x + t M x = 8) : d M x = 5 ∧ t M x = 3 ∧ x ∉ P := by
  have hd := g.maxdeg x
  have hB := degree_budget g x
  refine ⟨by omega, by omega, fun hx => ?_⟩
  have := load_pentad g hx
  omega

private lemma pt_card {M : Space} (hs : ∀ e ∈ M, 2 ≤ e.card) (x : Point) :
    (atPoint M x).card = d M x + t M x := by
  have hd : Disjoint (atPoint (pairs M) x) (atPoint (big M) x) := by
    rw [disjoint_left]
    intro b h₂ h₃
    have := (mem_filter.mp (mem_filter.mp h₂).1).2
    have := (mem_filter.mp (mem_filter.mp h₃).1).2
    omega
  have hu : atPoint (pairs M) x ∪ atPoint (big M) x = atPoint M x := by
    ext e
    simp only [atPoint, pairs, big, mem_filter, mem_union]
    constructor
    · tauto
    · rintro ⟨he,hx⟩
      have h := hs e he
      by_cases h₂ : e.card = 2
      · exact Or.inl ⟨⟨he,h₂⟩,hx⟩
      · exact Or.inr ⟨⟨he,by omega⟩,hx⟩
  rw [← hu,card_union_of_disjoint hd]

private lemma load_edge {L M : Space} {P : Block} (g : Geometry L M P) {x y : Point}
    (he : ({x,y} : Block) ∈ pairs M) :
    14 ≤ (d M x + t M x) + (d M y + t M y) := by
  let e : Block := {x,y}
  have heM := (mem_filter.mp he).1
  have hx : e ∈ atPoint M x := mem_filter.mpr ⟨heM,by simp [e]⟩
  have hy : e ∈ atPoint M y := mem_filter.mpr ⟨heM,by simp [e]⟩
  have hsub : (M.erase e).filter (fun f => (e ∩ f).Nonempty) ⊆
      (atPoint M x).erase e ∪ (atPoint M y).erase e := by
    intro f hf
    obtain ⟨hf',z,hz⟩ := mem_filter.mp hf
    obtain ⟨hne,hfM⟩ := mem_erase.mp hf'
    obtain ⟨hze,hzf⟩ := mem_inter.mp hz
    rcases pair_mem.mp hze with rfl | rfl
    · exact mem_union_left _ (mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hfM,hzf⟩⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hfM,hzf⟩⟩)
  have hh := (g.peeled e heM).trans ((card_le_card hsub).trans (card_union_le _ _))
  have h₁ := card_erase_add_one hx
  have h₂ := card_erase_add_one hy
  rw [pt_card (fun b hb => g.size b (g.subset hb))] at h₁ h₂
  omega

private lemma pentad_neighbor_load {L M : Space} {P : Block} (g : Geometry L M P)
    {x w : Point} (hw : w ∈ P) (he : ({x,w} : Block) ∈ pairs M) : t M w ≤ 3 := by
  have hB := degree_budget g w
  simp only [if_pos hw] at hB
  have h := load_edge g he
  have := load_le g x
  omega

private lemma sat_pairs {L M : Space} {P : Block} (g : Geometry L M P)
    {x : Point} (hd : d M x = 5) (ht : t M x = 3) :
    atPoint (pairs M) x = L.filter (fun e => e.card = 2 ∧ x ∈ e) := by
  apply eq_of_subset_of_card_le
  · intro e he
    obtain ⟨he,hx⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨g.subset (mem_filter.mp he).1,(mem_filter.mp he).2,hx⟩
  · have hh := E19H4Analytic.deg2_add_two_L3_le_11 L L (Subset.refl _) g.size g.linear g.cover x
    have hEq : atPoint (big M) x = L.filter (fun e => 3 ≤ e.card ∧ x ∈ e) := by
      rw [big_eq g]
      ext e
      simp only [atPoint, big, mem_filter]
      tauto
    change _ ≤ d M x
    rw [hd]
    rw [← hEq] at hh
    have ht' : (atPoint (big M) x).card = 3 := ht
    rw [ht'] at hh
    apply Nat.le_of_add_le_add_right (b := 6)
    exact hh

private lemma cross_bound {L M : Space} {P : Block} (g : Geometry L M P)
    {x : Point} (_hd : d M x = 5) (_ht : t M x = 3) (hx : x ∉ P)
    (F : Space) (hF : ∀ b ∈ F, b ∈ big M ∧ x ∈ b)
    (hcov : ∀ y ∈ P \ nbr (pairs M) x, ∃ b ∈ F, y ∈ b) :
    5 ≤ (P ∩ nbr (pairs M) x).card + F.card := by
  have hsub : P \ nbr (pairs M) x ⊆ F.biUnion (fun b => b ∩ P) := by
    intro y hy
    obtain ⟨b,hb,hyb⟩ := hcov y hy
    exact mem_biUnion.mpr ⟨b,hb,mem_inter.mpr ⟨hyb,(mem_sdiff.mp hy).1⟩⟩
  have hb : ∀ b ∈ F, (b ∩ P).card ≤ 1 := by
    intro b hb
    obtain ⟨hb,hxb⟩ := hF b hb
    exact g.linear b (g.subset (mem_filter.mp hb).1) P g.pentad (fun he => hx (he ▸ hxb))
  have hc := (card_le_card hsub).trans (card_biUnion_le)
  have hsum := sum_le_sum hb
  simp only [sum_const,smul_eq_mul,mul_one] at hsum
  have h := card_sdiff_add_card_inter P (nbr (pairs M) x)
  rw [g.five] at h
  omega

private lemma missing_cross {L M : Space} {P : Block} (g : Geometry L M P)
    {x y : Point} (hd : d M x = 5) (ht : t M x = 3) (hx : x ∉ P)
    (hy : y ∈ P \ nbr (pairs M) x) :
    ∃ b ∈ atPoint (big M) x, y ∈ b := by
  have hn : x ≠ y := fun h => hx (h ▸ (mem_sdiff.mp hy).1)
  obtain ⟨b,hb,hxb,hyb⟩ := g.cover x y hn
  have hs := g.size b hb
  by_cases h2 : b.card = 2
  · have he : b = {x,y} := by
      apply (eq_of_subset_of_card_le (s := ({x,y} : Block)) ?_ ?_).symm
      · intro z hz
        rcases pair_mem.mp hz with rfl | rfl <;> assumption
      · rw [card_pair hn,h2]
    have hmem : b ∈ atPoint (pairs M) x := by
      rw [sat_pairs g hd ht]
      exact mem_filter.mpr ⟨hb,h2,hxb⟩
    apply ((mem_sdiff.mp hy).2 (mem_nbr.mpr ⟨hn.symm,he ▸ (mem_filter.mp hmem).1⟩)).elim
  · refine ⟨b,mem_filter.mpr ⟨?_,hxb⟩,hyb⟩
    rw [big_eq g]
    exact mem_filter.mpr ⟨hb,by omega⟩

private lemma cross_two {L M : Space} {P : Block} (g : Geometry L M P)
    {x : Point} (hd : d M x = 5) (ht : t M x = 3) (hx : x ∉ P) :
    2 ≤ (P ∩ nbr (pairs M) x).card := by
  have h := cross_bound g hd ht hx (atPoint (big M) x)
    (fun _ => mem_filter.mp) (fun _ => missing_cross g hd ht hx)
  change 5 ≤ _ + t M x at h
  omega

private lemma cross_three {L M : Space} {P : Block} (g : Geometry L M P)
    {x : Point} (hd : d M x = 5) (ht : t M x = 3) (hx : x ∉ P)
    {b : Block} (hb : b ∈ atPoint (big M) x) (hdis : Disjoint b P) :
    3 ≤ (P ∩ nbr (pairs M) x).card := by
  have h := cross_bound g hd ht hx ((atPoint (big M) x).erase b)
    (fun _ he => mem_filter.mp (mem_erase.mp he).2) (by
      intro y hy
      obtain ⟨a,ha,hya⟩ := missing_cross g hd ht hx hy
      exact ⟨a,mem_erase.mpr ⟨fun he => disjoint_left.mp hdis (he ▸ hya) (mem_sdiff.mp hy).1,ha⟩,hya⟩)
  have hc := card_erase_add_one hb
  change _ + 1 = t M x at hc
  omega

private lemma cross_outside_card {L M : Space} {P : Block} (g : Geometry L M P)
    {x : Point} (hd : d M x = 5) (hx : x ∉ P) :
    (((univ \ P).erase x) \ nbr (pairs M) x).card =
      (P ∩ nbr (pairs M) x).card + 1 := by
  let N := nbr (pairs M) x
  let O := (univ \ P).erase x
  have hO : O.card = 6 := by
    have hx' : x ∈ univ \ P := mem_sdiff.mpr ⟨mem_univ _,hx⟩
    have h := card_erase_add_one hx'
    rw [card_sdiff_of_subset (subset_univ P),card_univ,Fintype.card_fin,g.five] at h
    change O.card + 1 = 12 - 5 at h
    omega
  have hn : N.card = 5 := by rw [d_nbr,hd]
  have heq : N \ P = O ∩ N := by
    ext z
    simp only [O,mem_inter,mem_erase,mem_sdiff,mem_univ,true_and]
    exact ⟨fun h => ⟨⟨(mem_nbr.mp h.1).1,h.2⟩,h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩
  have h₁ := card_sdiff_add_card_inter N P
  have h₂ := card_sdiff_add_card_inter O N
  rw [heq,inter_comm N P,hn] at h₁
  change (O \ N).card = (P ∩ N).card + 1
  omega

private lemma nbr_res_subset (M : Space) (A : Assignment) (x : Point) :
    nbr (rem M A) x ⊆ nbr (pairs M) x := fun _ h =>
  mem_nbr.mpr ⟨(mem_nbr.mp h).1,(mem_sdiff.mp (mem_nbr.mp h).2).1⟩

private lemma tight_data {L M : Space} {P : Block} (g : Geometry L M P)
    {A : Assignment} (hA : candidate M A)
    (hm : ∀ D, candidate M D → D.card ≤ A.card)
    {x y : Point} (he : ({x,y} : Block) ∈ tight M A) :
    d M x = 5 ∧ t M x = 3 ∧ x ∉ P ∧
    d M y = 5 ∧ t M y = 3 ∧ y ∉ P ∧
    used A y = univ \ used A x := by
  obtain ⟨he,ht⟩ := mem_filter.mp he
  have hx := ht x (by simp)
  have hy := ht y (by simp)
  have h₁ := used_r (fun b hb => g.size b (g.subset hb)) hA x
  have h₂ := used_r (fun b hb => g.size b (g.subset hb)) hA y
  have h₃ := load_le g x
  have h₄ := load_le g y
  have hh := cover_sum hA hm he
  have hUx : (used A x).card = 4 := by omega
  have hUy : (used A y).card = 4 := by omega
  obtain ⟨hdx,htx,hpx⟩ := load_eight g (x := x) (by omega)
  obtain ⟨hdy,hty,hpy⟩ := load_eight g (x := y) (by omega)
  refine ⟨hdx,htx,hpx,hdy,hty,hpy,?_⟩
  have hcov := cover_colors hA hm he
  have hsub : univ \ used A x ⊆ used A y := by
    intro i hi
    have hm : i ∈ used A x ∪ used A y := by rw [hcov]; exact mem_univ _
    exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hi).2
  exact (eq_of_subset_of_card_le hsub (by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hUx,hUy])).symm

private def blockers (A : Assignment) (x w : Point) : Assignment :=
  (hits A w).filter fun p => p.2 ∉ used A x

private lemma mem_blocker {A : Assignment} {x w : Point} {p : Entry} :
    p ∈ blockers A x w ↔ p ∈ A ∧ w ∈ p.1 ∧ p.1.card = 2 ∧ p.2 ∉ used A x := by
  simp only [blockers,hits,on,mem_filter]
  tauto

private lemma blockers_bound {M : Space} {A : Assignment}
    (hsize : ∀ e ∈ M, 2 ≤ e.card) (hA : candidate M A) (hm : ∀ D, candidate M D → D.card ≤ A.card)
    {x w : Point} (he : ({x,w} : Block) ∈ rem M A)
    {δ : ℕ} (hδ : δ ≤ ((on A w).filter fun p => 3 ≤ p.1.card ∧ p.2 ∈ used A x).card) :
    8 + δ ≤ (used A x).card + t M w + (blockers A x w).card := by
  let F := (on A w).filter fun p => p.2 ∉ used A x
  have hF : F.image Prod.snd = univ \ used A x := by
    ext i
    constructor
    · intro hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      exact mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
    · intro hi
      have hcov := cover_colors hA hm he
      have hi' : i ∈ used A x ∪ used A w := hcov ▸ mem_univ _
      obtain ⟨p,hp,hw,heq⟩ := used_iff.mp ((mem_union.mp hi').resolve_left (mem_sdiff.mp hi).2)
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hw⟩,heq ▸ (mem_sdiff.mp hi).2⟩,heq⟩
  have hcard := card_image_of_injOn (s := F) (f := Prod.snd)
    (fun _ hp _ hq h => snd_inj hA.1 w (mem_filter.mp hp).1 (mem_filter.mp hq).1 h)
  rw [hF,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at hcard
  let T := F.filter fun p => 3 ≤ p.1.card
  let G := (on A w).filter fun p => 3 ≤ p.1.card ∧ p.2 ∈ used A x
  have hU : T ∪ G ⊆ (on A w).filter (fun p => 3 ≤ p.1.card) := by
    intro p hp
    simp only [T,G,F,mem_union,mem_filter] at hp
    rcases hp with h | h
    · exact mem_filter.mpr ⟨h.1.1,h.2⟩
    · exact mem_filter.mpr ⟨h.1,h.2.1⟩
  have hTG : Disjoint T G := by
    rw [disjoint_left]
    intro p hp hq
    exact (mem_filter.mp (mem_filter.mp hp).1).2 (mem_filter.mp hq).2.2
  have hbig : ((on A w).filter fun p => 3 ≤ p.1.card).card ≤ t M w := by
    let H := (on A w).filter fun p => 3 ≤ p.1.card
    have hIm : H.image Prod.fst ⊆ atPoint (big M) w := by
      intro e he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hA.1.1 p (mem_filter.mp h₁).1,h₂⟩,(mem_filter.mp h₁).2⟩
    have hi := card_image_of_injOn (s := H) (f := Prod.fst)
      (fun _ hp _ hq h => fst_inj hA.1 (mem_filter.mp (mem_filter.mp hp).1).1
        (mem_filter.mp (mem_filter.mp hq).1).1 h)
    exact hi ▸ card_le_card hIm
  have hTGcard := (card_le_card hU).trans hbig
  rw [card_union_of_disjoint hTG] at hTGcard
  have hsub : F ⊆ T ∪ blockers A x w := by
    intro p hp
    have hh := mem_filter.mp hp
    by_cases h3 : 3 ≤ p.1.card
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h3⟩)
    · have hM := hA.1.1 p (mem_filter.mp hh.1).1
      by_cases h₂ : p.1.card = 2
      · exact mem_union_right _ (mem_blocker.mpr ⟨(mem_filter.mp hh.1).1,
          (mem_filter.mp hh.1).2,h₂,hh.2⟩)
      · exact False.elim (by
          have := hsize p.1 hM
          omega)
  have hFcard := (card_le_card hsub).trans (card_union_le _ _)
  have hused : (used A x).card ≤ 8 := by
    simpa only [card_univ,Fintype.card_fin] using card_le_card (subset_univ (used A x))
  change δ ≤ G.card at hδ
  omega

private lemma filter_card_insert {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → Prop) [DecidablePred f] {p : α} (hp : p ∉ s) :
    ((insert p s).filter f).card = (s.filter f).card + if f p then 1 else 0 := by
  by_cases h : f p
  · simp [filter_insert,h,card_insert_of_notMem (fun hh => hp (mem_filter.mp hh).1)]
  · simp [filter_insert,h]

private lemma filter_card_erase {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → Prop) [DecidablePred f] {p : α} (hp : p ∈ s) :
    ((s.erase p).filter f).card + (if f p then 1 else 0) = (s.filter f).card := by
  have h := filter_card_insert (s.erase p) f (notMem_erase p s)
  rw [insert_erase hp] at h
  exact h.symm

private structure Move (M : Space) (A D : Assignment) (x w z : Point) (i : Fin 8) : Prop where
  candidate' : candidate M D
  card' : D.card = A.card
  xw : x ≠ w
  zw : z ≠ w
  zx : z ≠ x
  rem' : rem M D = insert ({w,z} : Block) ((rem M A).erase {x,w})
  degree' : ∀ v, r M D v + (if v = x then 1 else 0) = r M A v + (if v = z then 1 else 0)
  free' : i ∉ used D z
  unchanged : ∀ v, v ≠ x → v ≠ w → v ≠ z → used D v = used A v

private lemma exchange {M : Space} {A : Assignment} (hA : candidate M A)
    {x w : Point} (he : w ∈ nbr (rem M A) x) {p : Entry} (hp : p ∈ blockers A x w) :
    ∃ z D, p.1 = {w,z} ∧ Move M A D x w z p.2 := by
  obtain ⟨hwx,he⟩ := mem_nbr.mp he
  obtain ⟨hpA,hw,h₂,hix⟩ := mem_blocker.mp hp
  obtain ⟨z,hzw,hpEq⟩ := pair_repr h₂ hw
  have hzx : z ≠ x := by
    intro h
    subst z
    exact (mem_sdiff.mp he).2 (mem_image.mpr ⟨p,hpA,hpEq.trans (pair_comm _ _)⟩)
  let C := A.erase p
  let D := insert (({x,w} : Block),p.2) C
  have hCA : C ⊆ A := erase_subset _ _
  have hC : candidate M C := by
    refine ⟨⟨fun p hp => hA.1.1 p (hCA hp),
      fun p hp q hq hne => hA.1.2 p (hCA hp) q (hCA hq) hne⟩,?_⟩
    intro b hb
    obtain ⟨q,hq,rfl⟩ := mem_image.mp (hA.2 hb)
    have hn : q ≠ p := fun heq => by
      have hh := (mem_filter.mp hb).2
      rw [heq,h₂] at hh
      omega
    exact mem_image.mpr ⟨q,mem_erase.mpr ⟨hn,hq⟩,rfl⟩
  have heC : ({x,w} : Block) ∈ rem M C :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,fun h => (mem_sdiff.mp he).2 (image_subset_image hCA h)⟩
  have hiC_x : p.2 ∉ used C x := fun h => by
    obtain ⟨q,hq,hx,hi⟩ := used_iff.mp h
    exact hix (used_iff.mpr ⟨q,hCA hq,hx,hi⟩)
  have hiC (v : Point) (hv : v ∈ p.1) : p.2 ∉ used C v := by
    intro h
    obtain ⟨q,hq,hvq,hi⟩ := used_iff.mp h
    have := snd_inj hA.1 v (mem_filter.mpr ⟨hCA hq,hvq⟩)
      (mem_filter.mpr ⟨hpA,hv⟩) hi
    exact (mem_erase.mp hq).1 this
  obtain ⟨hD,hDcard⟩ := edge_fresh hC heC hiC_x (hiC w hw)
  change candidate M D at hD
  change D.card = C.card + 1 at hDcard
  have hc : C.card + 1 = A.card := card_erase_add_one hpA
  have hremC : rem M C = insert ({w,z} : Block) (rem M A) := by
    ext e
    constructor
    · intro he'
      by_cases hE : e ∈ A.image Prod.fst
      · obtain ⟨q,hq,hqe⟩ := mem_image.mp hE
        have hqp : q = p := by
          by_contra hn
          exact (mem_sdiff.mp he').2 (mem_image.mpr ⟨q,mem_erase.mpr ⟨hn,hq⟩,hqe⟩)
        exact mem_insert.mpr (Or.inl (hqe.symm.trans (hqp ▸ hpEq)))
      · exact mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨(mem_sdiff.mp he').1,hE⟩))
    · intro he'
      rcases mem_insert.mp he' with rfl | he'
      · refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hpEq ▸ hA.1.1 p hpA,hpEq ▸ h₂⟩,?_⟩
        intro h
        obtain ⟨q,hq,hqe⟩ := mem_image.mp h
        exact (mem_erase.mp hq).1 (fst_inj hA.1 (hCA hq) hpA (hqe.trans hpEq.symm))
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp he').1,fun h => (mem_sdiff.mp he').2 (image_subset_image hCA h)⟩
  have hne : ({w,z} : Block) ≠ {x,w} := by
    intro h
    have hz : z ∈ ({x,w} : Block) := h ▸ (by simp : z ∈ ({w,z} : Block))
    exact (pair_mem.mp hz).elim hzx hzw
  have hremD : rem M D = insert ({w,z} : Block) ((rem M A).erase {x,w}) := by
    have h₁ : rem M D = (rem M C).erase {x,w} := by
      ext f
      simp only [D,rem,mem_sdiff,mem_image,mem_insert,mem_erase]
      constructor
      · rintro ⟨hf,hn⟩
        exact ⟨fun he => hn ⟨_,Or.inl rfl,he.symm⟩,hf,fun ⟨q,hq,h⟩ => hn ⟨q,Or.inr hq,h⟩⟩
      · rintro ⟨hne,hf,hn⟩
        refine ⟨hf,?_⟩
        rintro ⟨q,hq,h⟩
        rcases hq with rfl | hq
        · exact hne h.symm
        · exact hn ⟨q,hq,h⟩
    rw [h₁,hremC]
    ext f
    simp only [mem_erase,mem_insert]
    aesop
  have hold : ({w,z} : Block) ∉ rem M A := fun hh =>
    (mem_sdiff.mp hh).2 (mem_image.mpr ⟨p,hpA,hpEq⟩)
  refine ⟨z,D,hpEq,⟨hD,by omega,hwx.symm,hzw,hzx,hremD,?_,?_,?_⟩⟩
  · intro v
    change ((rem M D).filter fun b => v ∈ b).card + _ = ((rem M A).filter fun b => v ∈ b).card + _
    rw [hremD,filter_card_insert _ _ (fun hh => hold (mem_erase.mp hh).2)]
    have hh := filter_card_erase (rem M A) (fun b => v ∈ b) he
    by_cases hvx : v = x
    · subst v
      simp [hwx.symm,hzx.symm] at hh ⊢
      omega
    by_cases hvw : v = w
    · subst v
      simp [hwx,hzw.symm] at hh ⊢
      omega
    by_cases hvz : v = z
    · subst v
      simp [hzx,hzw] at hh ⊢
      omega
    simp [hvx,hvw,hvz] at hh ⊢
    omega
  · intro hi
    obtain ⟨q,hq,hzq,heq⟩ := used_iff.mp hi
    rcases mem_insert.mp hq with rfl | hq
    · exact (pair_mem.mp hzq).elim hzx hzw
    · exact hiC z (hpEq ▸ (by simp : z ∈ ({w,z} : Block))) (used_iff.mpr ⟨q,hq,hzq,heq⟩)
  · intro v hvx hvw hvz
    ext j
    simp only [used_iff]
    constructor
    · rintro ⟨q,hq,hv,hi⟩
      rcases mem_insert.mp hq with rfl | hq
      · exact ((pair_mem.mp hv).elim hvx hvw).elim
      · exact ⟨q,hCA hq,hv,hi⟩
    · rintro ⟨q,hq,hv,hi⟩
      have hne : q ≠ p := fun h => (pair_mem.mp (hpEq ▸ (h ▸ hv))).elim hvw hvz
      exact ⟨q,mem_insert_of_mem (mem_erase.mpr ⟨hne,hq⟩),hv,hi⟩

private lemma le_five {L M : Space} {P : Block} (g : Geometry L M P)
    {A : Assignment} (h : candidate M A) (x : Point) : r M A x ≤ 5 :=
  (r_le h.1 x).trans (g.maxdeg x)

private lemma max_card {M : Space} {A : Assignment} (h : opt M A) :
    ∀ D, candidate M D → D.card ≤ A.card := fun D hD => (h D hD).1

private lemma move_opt {L M : Space} {P : Block} (g : Geometry L M P)
    {A D : Assignment} {x w z : Point} {i : Fin 8}
    (_hA : candidate M A) (hm : opt M A) (h : Move M A D x w z i)
    (hr : r M A x = 5) : r M A z = 4 ∧ opt M D := by
  have hx := h.degree' x
  have hz := h.degree' z
  simp [h.zx,Ne.symm h.zx] at hx hz
  have hdx : r M D x = 4 := by omega
  have hdz := le_five g h.candidate' z
  have hother (v : Point) (hvx : v ≠ x) (hvz : v ≠ z) : r M D v = r M A v := by
    simpa [hvx,hvz] using h.degree' v
  have hre : r M A z = 4 := by
    by_contra hf
    have hxs : x ∈ excess M A := mem_filter.mpr ⟨mem_univ _,hr⟩
    have hss : excess M D ⊆ (excess M A).erase x := by
      intro v hv
      have hrv := (mem_filter.mp hv).2
      have hvx : v ≠ x := fun he => by subst v; omega
      have hvz : v ≠ z := fun he => by subst v; omega
      exact mem_erase.mpr ⟨hvx,mem_filter.mpr ⟨mem_univ _, (hother v hvx hvz).symm.trans hrv⟩⟩
    have hcard := card_le_card hss
    have hcount := card_erase_add_one hxs
    have hopt := (hm D h.candidate').2 h.card'
    omega
  refine ⟨hre,fun B hB => ⟨h.card' ▸ (hm B hB).1,fun he => ?_⟩⟩
  have heq : (excess M D).card = (excess M A).card := by
    have hDZ : excess M D = insert z ((excess M A).erase x) := by
      ext v
      simp only [excess,mem_filter,mem_univ,true_and,mem_insert,mem_erase]
      by_cases hvx : v = x
      · subst v
        simp [hdx,h.zx.symm]
      by_cases hvz : v = z
      · subst v
        have hdZ : r M D z = 5 := by omega
        simp [hdZ]
      simp [hvx,hvz,hother v hvx hvz]
    have hzA : z ∉ excess M A := fun hh => by have := (mem_filter.mp hh).2; omega
    have hxA : x ∈ excess M A := mem_filter.mpr ⟨mem_univ _,hr⟩
    rw [hDZ,card_insert_of_notMem (fun hh => hzA (mem_erase.mp hh).2),card_erase_add_one hxA]
  rw [heq]
  exact (hm B hB).2 (he.trans h.card')

private lemma count_blockers {A : Assignment} (W Z : Block) (hWZ : Disjoint W Z)
    (F : Point → Assignment) (a b : ℕ)
    (hlo : ∀ w ∈ W, a ≤ (F w).card)
    (hhi : ∀ z ∈ Z, (hits A z).card ≤ b)
    (hends : ∀ w ∈ W, ∀ p ∈ F w, ∃ z ∈ Z, p ∈ hits A z ∧ p.1 = {w,z}) :
    a * W.card ≤ b * Z.card := by
  have hdis : (W : Set Point).PairwiseDisjoint F := by
    intro w hw v hv hn
    change Disjoint (F w) (F v)
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨z,hz,_,he⟩ := hends w hw p hp
    obtain ⟨z',hz',_,he'⟩ := hends v hv p hq
    have hvm : v ∈ p.1 := by rw [he']; simp
    rw [he,pair_mem] at hvm
    exact hvm.elim hn.symm (fun hh => disjoint_left.mp hWZ hv (hh.symm ▸ hz))
  have hsub : W.biUnion F ⊆ Z.biUnion (hits A) := by
    intro p hp
    obtain ⟨w,hw,hp⟩ := mem_biUnion.mp hp
    obtain ⟨z,hz,hz',_⟩ := hends w hw p hp
    exact mem_biUnion.mpr ⟨z,hz,hz'⟩
  have hcard := (card_le_card hsub).trans card_biUnion_le
  rw [card_biUnion hdis] at hcard
  have h₁ := sum_le_sum hlo
  have h₂ := sum_le_sum hhi
  simp only [sum_const,smul_eq_mul,mul_comm W.card a,mul_comm Z.card b] at h₁ h₂
  exact h₁.trans (hcard.trans h₂)

private lemma max_pair_sum {L M : Space} {P : Block} (g : Geometry L M P)
    {A : Assignment} (hA : candidate M A) (hm : opt M A) {x y : Point}
    (he : ({x,y} : Block) ∈ rem M A) : r M A x + r M A y ≤ 8 := by
  have hx := used_r (fun b hb => g.size b (g.subset hb)) hA x
  have hy := used_r (fun b hb => g.size b (g.subset hb)) hA y
  have h₁ := load_le g x
  have h₂ := load_le g y
  have hh := cover_sum hA (max_card hm) he
  omega

private lemma full_neighbors {L M : Space} {P : Block} (g : Geometry L M P)
    {A : Assignment} (_hA : candidate M A) {x : Point} (hx : r M A x = 5) :
    nbr (rem M A) x = nbr (pairs M) x := by
  apply eq_of_subset_of_card_le (nbr_res_subset _ _ _)
  rw [r_nbr,d_nbr,hx]
  exact g.maxdeg x

private lemma bad_partner {L M : Space} {P : Block} (g : Geometry L M P)
    {A : Assignment} (hA : candidate M A) (hm : opt M A) {x w : Point}
    (hx : r M A x = 5) (hw : w ∈ nbr (pairs M) x) {p : Entry}
    (hp : p ∈ blockers A x w) :
    ∃ z D, p.1 = {w,z} ∧ Move M A D x w z p.2 ∧
      r M A z = 4 ∧ opt M D ∧ z ∉ nbr (pairs M) x := by
  have hwA := full_neighbors g hA hx ▸ hw
  obtain ⟨z,D,he,hD⟩ := exchange hA hwA hp
  obtain ⟨hz,hopt⟩ := move_opt g hA hm hD hx
  refine ⟨z,D,he,hD,hz,hopt,fun hb => ?_⟩
  have hb' := full_neighbors g hA hx ▸ hb
  have h := max_pair_sum g hA hm (mem_nbr.mp hb').2
  omega

private lemma no_low_load_excess {L M : Space} {P : Block} (g : Geometry L M P)
    {A : Assignment} (hA : candidate M A) (hm : opt M A) {x : Point}
    (hr : r M A x = 5) : t M x = 3 := by
  have hd : d M x = 5 := by
    have := r_le hA.1 x
    have := g.maxdeg x
    omega
  have hB := degree_budget g x
  by_contra hn
  have ht : t M x ≤ 2 := by omega
  let W := nbr (pairs M) x
  let Z₀ := (univ.erase x) \ W
  let Z := Z₀.filter fun z => r M A z = 4
  have hW : W.card = 5 := by rw [d_nbr,hd]
  have hZW : Disjoint W Z := by
    rw [disjoint_left]
    intro z hz hZ
    exact (mem_sdiff.mp (mem_filter.mp hZ).1).2 hz
  have hWsub : W ⊆ univ.erase x := fun w hw => mem_erase.mpr ⟨(mem_nbr.mp hw).1,mem_univ _⟩
  have hZ₀ : Z₀.card = 6 := by
    dsimp only [Z₀]
    rw [card_sdiff_of_subset hWsub,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin,hW]
  have hZ : Z.card ≤ 6 := (card_filter_le _ _).trans (le_of_eq hZ₀)
  have hu : (used A x).card ≤ 2 := by
    have hh := used_r (fun b hb => g.size b (g.subset hb)) hA x
    omega
  have hcnt := count_blockers (A := A) W Z hZW (blockers A x) 2 1 (by
    intro w hw
    have he := (mem_nbr.mp hw).2
    have hpres := load_edge g he
    have hbw := degree_budget g w
    have htw : t M w ≤ 4 := by omega
    have hw' : w ∈ nbr (rem M A) x := by rw [full_neighbors g hA hr]; exact hw
    have h := blockers_bound (fun b hb => g.size b (g.subset hb)) hA (max_card hm)
      (mem_nbr.mp hw').2 (Nat.zero_le _)
    omega) (by
    intro z hz
    have hrz := (mem_filter.mp hz).2
    have hzM := hit_sum hA.1 z
    have := g.maxdeg z
    omega) (by
    intro w hw p hp
    obtain ⟨z,D,hp',hD,hz,_,hzn⟩ := bad_partner g hA hm hr hw hp
    refine ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hD.zx,mem_univ _⟩,hzn⟩,hz⟩,?_,hp'⟩
    have h := mem_blocker.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h.1,hp' ▸ (by simp : z ∈ ({w,z} : Block))⟩,h.2.2.1⟩)
  omega

private lemma no_excess {L M : Space} {P : Block} (g : Geometry L M P)
    {A : Assignment} (hA : candidate M A) (hm : opt M A) (x : Point) :
    r M A x ≤ 4 := by
  by_contra hn
  have hr : r M A x = 5 := by have := le_five g hA x; omega
  have hd : d M x = 5 := by
    have := r_le hA.1 x
    have := g.maxdeg x
    omega
  have ht := no_low_load_excess g hA hm hr
  have hxP : x ∉ P := (load_eight g (x := x) (by omega)).2.2
  let W := P ∩ nbr (pairs M) x
  let Z₀ := ((univ \ P).erase x) \ nbr (pairs M) x
  let Z := Z₀.filter fun z => r M A z = 4
  have hW : 2 ≤ W.card := cross_two g hd ht hxP
  have hZ : Z.card ≤ W.card + 1 :=
    (card_filter_le _ _).trans (le_of_eq (cross_outside_card g hd hxP))
  have hdis : Disjoint W Z := by
    rw [disjoint_left]
    intro z hz hZ₀
    exact (mem_sdiff.mp ((mem_erase.mp (mem_sdiff.mp (mem_filter.mp hZ₀).1).1).2)).2
      (mem_inter.mp hz).1
  have hu : (used A x).card = 3 := by
    have hh := used_r (fun b hb => g.size b (g.subset hb)) hA x
    omega
  have hcnt := count_blockers (A := A) W Z hdis (blockers A x) 2 1 (by
    intro w hw
    obtain ⟨hwP,hwN⟩ := mem_inter.mp hw
    have hwt := pentad_neighbor_load g hwP (mem_nbr.mp hwN).2
    have hw' := full_neighbors g hA hr ▸ hwN
    have h := blockers_bound (fun b hb => g.size b (g.subset hb)) hA (max_card hm)
      (mem_nbr.mp hw').2 (Nat.zero_le _)
    omega) (by
    intro z hz
    have hrz := (mem_filter.mp hz).2
    have hzM := hit_sum hA.1 z
    have := g.maxdeg z
    omega) (by
    intro w hw p hp
    obtain ⟨z,D,hp',hD,hz,hopt,hzn⟩ := bad_partner g hA hm hr (mem_inter.mp hw).2 hp
    have hzD : r M D z = 5 := by
      have hh := hD.degree' z
      simp [hD.zx] at hh
      omega
    have hz₃ := no_low_load_excess g hD.candidate' hopt hzD
    have hzd : d M z = 5 := by
      have := r_le hD.candidate'.1 z
      have := g.maxdeg z
      omega
    have hzp := (load_eight g (x := z) (by omega)).2.2
    have hzZ : z ∈ Z := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr
      ⟨hD.zx,mem_sdiff.mpr ⟨mem_univ _,hzp⟩⟩,hzn⟩,hz⟩
    refine ⟨z,hzZ,?_,hp'⟩
    have h := mem_blocker.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h.1,hp' ▸ (by simp : z ∈ ({w,z} : Block))⟩,h.2.2.1⟩)
  omega

private lemma residual_cross {L M : Space} {P : Block} (g : Geometry L M P)
    {A : Assignment} (hA : candidate M A) {x : Point}
    (hd : d M x = 5) (ht : t M x = 3) (hx : x ∉ P) (hr : r M A x = 4)
    {i : Fin 8} (hiP : (P,i) ∈ A) (hi : i ∈ used A x) :
    2 ≤ (P ∩ nbr (rem M A) x).card := by
  let N := nbr (pairs M) x
  let R := nbr (rem M A) x
  have hsub : R ⊆ N := nbr_res_subset _ _ _
  have hN : N.card = 5 := by rw [d_nbr,hd]
  have hR : R.card = 4 := by rw [r_nbr,hr]
  have hdif : (N \ R).card = 1 := by rw [card_sdiff_of_subset hsub,hN,hR]
  obtain ⟨p,hp,hxp,hpi⟩ := used_iff.mp hi
  have hpP : p ≠ (P,i) := fun h => hx (by simpa [h] using hxp)
  have hdis := (hA.1.2 p hp (P,i) hiP hpP).2 hpi
  have hs := g.size p.1 (g.subset (hA.1.1 p hp))
  by_cases h3 : 3 ≤ p.1.card
  · have hC := cross_three g hd ht hx
      (mem_filter.mpr ⟨mem_filter.mpr ⟨hA.1.1 p hp,h3⟩,hxp⟩) hdis
    have hsub' : P ∩ N ⊆ (P ∩ R) ∪ (N \ R) := by
      intro w hw
      obtain ⟨hp,hn⟩ := mem_inter.mp hw
      by_cases h : w ∈ R
      · exact mem_union_left _ (mem_inter.mpr ⟨hp,h⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hn,h⟩)
    have hh := (card_le_card hsub').trans (card_union_le _ _)
    change 3 ≤ (P ∩ N).card at hC
    change 2 ≤ (P ∩ R).card
    omega
  · have hp2 : p.1.card = 2 := by omega
    have hS : P ∩ N ⊆ P ∩ R := by
      intro w hw
      obtain ⟨hwP,hwN⟩ := mem_inter.mp hw
      refine mem_inter.mpr ⟨hwP,mem_nbr.mpr ⟨(mem_nbr.mp hwN).1,mem_sdiff.mpr ⟨(mem_nbr.mp hwN).2,?_⟩⟩⟩
      intro hh
      obtain ⟨q,hq,hqe⟩ := mem_image.mp hh
      have hq2 : q.1.card = 2 := hqe ▸ (mem_filter.mp (mem_nbr.mp hwN).2).2
      have hqx : x ∈ q.1 := hqe.symm ▸ (by simp : x ∈ ({x,w} : Block))
      have hqw : w ∈ q.1 := hqe.symm ▸ (by simp : w ∈ ({x,w} : Block))
      have hhit : (hits A x).card = 1 := by have := hit_sum hA.1 x; omega
      have hpH : p ∈ hits A x := mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hxp⟩,hp2⟩
      have hqH : q ∈ hits A x := mem_filter.mpr ⟨mem_filter.mpr ⟨hq,hqx⟩,hq2⟩
      obtain ⟨j,hj⟩ := card_eq_one.mp hhit
      have he : p = q := by rw [hj] at hpH hqH; simpa using (mem_singleton.mp hpH).trans (mem_singleton.mp hqH).symm
      exact disjoint_left.mp hdis (he ▸ hqw) hwP
    exact (cross_two g hd ht hx).trans (card_le_card hS)

-- The fan-shift and alternating-path lemmas below use the same finite-graph
-- formulation as the private helpers in the staged Fournier proof.
private lemma exists_walk_of_rtg {γ : Type*} {r : γ → γ → Prop} {u v : γ}
    (h : Relation.ReflTransGen r u v) :
    ∃ (k : ℕ) (p : ℕ → γ), p 0 = u ∧ p k = v ∧ ∀ i < k, r (p i) (p (i + 1)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => v, rfl, rfl, fun _ hi => by omega⟩
  | @head a' c' hab _ ih =>
    obtain ⟨k, p, hp0, hpk, hp⟩ := ih
    refine ⟨k + 1, fun i => if i = 0 then a' else p (i - 1), by simp, by simp [hpk], ?_⟩
    intro i hi
    rcases i with _ | i
    · simpa [hp0] using hab
    · simpa using hp i (by omega)

/-- Shifting a Vizing fan `f : Fin (k + 1) → Fin n` centered at `u` when `β` is free at both `u`
and `f (Fin.last k)` extends a proper coloring of `E'` to `insert {u, v₀} E'`. -/
private lemma vizing_shift_fan {n C : ℕ} (E' : Finset (Finset (Fin n)))
    (col : Fin n → Fin n → Option (Fin C))
    (hsymm : ∀ x y, col x y = col y x)
    (hsupp : ∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E')
    (hprop : ∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂)
    (h2 : ∀ e ∈ E', e.card = 2)
    (u v₀ : Fin n) (huv₀ : u ≠ v₀) (hnot : ({u, v₀} : Finset (Fin n)) ∉ E')
    (k : ℕ) (f : Fin (k + 1) → Fin n)
    (hf0 : f 0 = v₀)
    (hfinj : Function.Injective f)
    (hfne : ∀ i : Fin (k + 1), f i ≠ u)
    (hfan : ∀ i : Fin k, ∃ γ : Fin C, col u (f i.succ) = some γ ∧ ∀ z, col (f i.castSucc) z ≠ some γ)
    (β : Fin C)
    (hβu : ∀ z, col u z ≠ some β)
    (hβk : ∀ z, col (f (Fin.last k)) z ≠ some β) :
    ∃ col' : Fin n → Fin n → Option (Fin C),
      (∀ x y, col' x y = col' y x) ∧
      (∀ x y, (col' x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ insert ({u, v₀} : Finset (Fin n)) E') ∧
      (∀ x y₁ y₂ γ, col' x y₁ = some γ → col' x y₂ = some γ → y₁ = y₂) := by
  have hcol_self : ∀ x, col x x = none := by
    intro x
    by_contra hne
    have hs : (col x x).isSome := Option.isSome_iff_ne_none.mpr hne
    have hmem : ({x, x} : Finset (Fin n)) ∈ E' := (hsupp x x).mp hs
    have hc := h2 _ hmem
    simp at hc
  let col' : Fin n → Fin n → Option (Fin C) := fun x y =>
    if h1 : x = u ∧ ∃ i : Fin (k + 1), y = f i then
      let i := h1.2.choose
      if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β
    else if h2 : y = u ∧ ∃ i : Fin (k + 1), x = f i then
      let i := h2.2.choose
      if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β
    else col x y
  have hcol'_uf : ∀ i : Fin (k + 1),
      col' u (f i) = if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β := by
    intro i
    dsimp only [col']
    have h1 : u = u ∧ ∃ j : Fin (k + 1), f i = f j := ⟨rfl, i, rfl⟩
    rw [dif_pos h1]
    have hch : h1.2.choose = i := hfinj h1.2.choose_spec.symm
    simp only [hch]
  have hcol'_fu : ∀ i : Fin (k + 1),
      col' (f i) u = if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β := by
    intro i
    dsimp only [col']
    have h1 : ¬ (f i = u ∧ ∃ j : Fin (k + 1), u = f j) := fun h => hfne i h.1
    have h2 : u = u ∧ ∃ j : Fin (k + 1), f i = f j := ⟨rfl, i, rfl⟩
    rw [dif_neg h1, dif_pos h2]
    have hch : h2.2.choose = i := hfinj h2.2.choose_spec.symm
    simp only [hch]
  have hcol'_other : ∀ x y, ¬ (x = u ∧ ∃ i : Fin (k + 1), y = f i) →
      ¬ (y = u ∧ ∃ i : Fin (k + 1), x = f i) → col' x y = col x y := by
    intro x y h1 h2
    dsimp only [col']
    rw [dif_neg h1, dif_neg h2]
  have hsymm' : ∀ x y, col' x y = col' y x := by
    intro x y
    by_cases h1 : x = u ∧ ∃ i : Fin (k + 1), y = f i
    · rcases h1 with ⟨rfl, i, rfl⟩
      rw [hcol'_uf i, hcol'_fu i]
    · by_cases h2 : y = u ∧ ∃ i : Fin (k + 1), x = f i
      · rcases h2 with ⟨rfl, i, rfl⟩
        rw [hcol'_fu i, hcol'_uf i]
      · rw [hcol'_other x y h1 h2, hcol'_other y x h2 h1, hsymm]
  have hfan_some : ∀ i : Fin k, (col u (f i.succ)).isSome := by
    intro i; obtain ⟨γ, hγ, _⟩ := hfan i; rw [hγ]; rfl
  have hfan_mem : ∀ i : Fin (k + 1), 0 < i.val → ({u, f i} : Finset (Fin n)) ∈ E' := by
    intro i hi
    let j : Fin k := ⟨i.val - 1, by omega⟩
    have hj : j.succ = i := Fin.ext (by dsimp [j]; omega)
    rw [← hsupp u (f i), ← hj]
    exact hfan_some j
  have hsupp' : ∀ x y, (col' x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ insert ({u, v₀} : Finset (Fin n)) E' := by
    intro x y
    by_cases h1 : x = u ∧ ∃ i : Fin (k + 1), y = f i
    · rcases h1 with ⟨rfl, i, rfl⟩
      rw [hcol'_uf i]
      constructor
      · intro _
        rw [Finset.mem_insert]
        by_cases hi0 : i.val = 0
        · left; have : i = 0 := Fin.ext hi0; rw [this, hf0]
        · right; exact hfan_mem i (by omega)
      · intro _
        split_ifs with hik
        · exact hfan_some ⟨i.val, hik⟩
        · rfl
    · by_cases h2 : y = u ∧ ∃ i : Fin (k + 1), x = f i
      · rcases h2 with ⟨rfl, i, rfl⟩
        rw [hcol'_fu i]
        constructor
        · intro _
          rw [Finset.mem_insert]
          by_cases hi0 : i.val = 0
          · left; rw [Finset.pair_comm]; have : i = 0 := Fin.ext hi0; rw [this, hf0]
          · right; rw [Finset.pair_comm]; exact hfan_mem i (by omega)
        · intro _
          split_ifs with hik
          · exact hfan_some ⟨i.val, hik⟩
          · rfl
      · rw [hcol'_other x y h1 h2, hsupp x y, Finset.mem_insert]
        constructor
        · intro h; exact Or.inr h
        · rintro (heq | hmem)
          · exfalso
            have hx : x ∈ ({u, v₀} : Finset (Fin n)) := heq ▸ by simp
            have hy : y ∈ ({u, v₀} : Finset (Fin n)) := heq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with hx | hx <;> rcases hy with hy | hy
            · subst hx; subst hy
              have hc := congrArg Finset.card heq
              rw [Finset.card_pair huv₀] at hc; simp at hc
            · exact h1 ⟨hx, 0, hy.trans hf0.symm⟩
            · exact h2 ⟨hy, 0, hx.trans hf0.symm⟩
            · subst hx; subst hy
              have hc := congrArg Finset.card heq
              rw [Finset.card_pair huv₀] at hc; simp at hc
          · exact hmem
  have hprop' : ∀ x y₁ y₂ γ, col' x y₁ = some γ → col' x y₂ = some γ → y₁ = y₂ := by
    intro x y₁ y₂ γ hγ1 hγ2
    by_cases hxu : x = u
    · subst hxu
      by_cases hy1 : ∃ i : Fin (k + 1), y₁ = f i <;> by_cases hy2 : ∃ j : Fin (k + 1), y₂ = f j
      · rcases hy1 with ⟨i, rfl⟩; rcases hy2 with ⟨j, rfl⟩
        rw [hcol'_uf i] at hγ1; rw [hcol'_uf j] at hγ2
        by_cases hi : i.val < k <;> by_cases hj : j.val < k
        · rw [dif_pos hi] at hγ1; rw [dif_pos hj] at hγ2
          have hfeq := hprop x _ _ γ hγ1 hγ2
          have hidx := congrArg Fin.val (hfinj hfeq)
          exact congrArg f (Fin.ext (by dsimp only at hidx; omega))
        · rw [dif_pos hi] at hγ1; rw [dif_neg hj] at hγ2
          have hβeq : γ = β := (Option.some.inj hγ2).symm
          exact (hβu _ (hβeq ▸ hγ1)).elim
        · rw [dif_neg hi] at hγ1; rw [dif_pos hj] at hγ2
          have hβeq : γ = β := (Option.some.inj hγ1).symm
          exact (hβu _ (hβeq ▸ hγ2)).elim
        · exact congrArg f (Fin.ext (by omega))
      · rcases hy1 with ⟨i, rfl⟩
        rw [hcol'_uf i] at hγ1
        have hny2 : ¬ (y₂ = x ∧ ∃ j : Fin (k + 1), x = f j) := fun h => hfne h.2.choose h.2.choose_spec.symm
        rw [hcol'_other x y₂ (fun h => hy2 h.2) hny2] at hγ2
        split_ifs at hγ1 with hi
        · have hfeq := hprop x _ _ γ hγ1 hγ2
          exact (hy2 ⟨⟨i.val + 1, by omega⟩, hfeq.symm⟩).elim
        · have hβeq : γ = β := (Option.some.inj hγ1).symm
          exact (hβu y₂ (hβeq ▸ hγ2)).elim
      · rcases hy2 with ⟨j, rfl⟩
        rw [hcol'_uf j] at hγ2
        have hny1 : ¬ (y₁ = x ∧ ∃ i : Fin (k + 1), x = f i) := fun h => hfne h.2.choose h.2.choose_spec.symm
        rw [hcol'_other x y₁ (fun h => hy1 h.2) hny1] at hγ1
        split_ifs at hγ2 with hj
        · have hfeq := hprop x _ _ γ hγ1 hγ2
          exact (hy1 ⟨⟨j.val + 1, by omega⟩, hfeq⟩).elim
        · have hβeq : γ = β := (Option.some.inj hγ2).symm
          exact (hβu y₁ (hβeq ▸ hγ1)).elim
      · have hny1 : ¬ (y₁ = x ∧ ∃ i : Fin (k + 1), x = f i) := fun h => hfne h.2.choose h.2.choose_spec.symm
        have hny2 : ¬ (y₂ = x ∧ ∃ j : Fin (k + 1), x = f j) := fun h => hfne h.2.choose h.2.choose_spec.symm
        rw [hcol'_other x y₁ (fun h => hy1 h.2) hny1] at hγ1
        rw [hcol'_other x y₂ (fun h => hy2 h.2) hny2] at hγ2
        exact hprop x y₁ y₂ γ hγ1 hγ2
    · by_cases hxf : ∃ i : Fin (k + 1), x = f i
      · rcases hxf with ⟨i, rfl⟩
        by_cases hy1 : y₁ = u <;> by_cases hy2 : y₂ = u
        · exact hy1.trans hy2.symm
        · subst hy1
          rw [hcol'_fu i] at hγ1
          rw [hcol'_other (f i) y₂ (fun h => hxu h.1) (fun h => hy2 h.1)] at hγ2
          split_ifs at hγ1 with hi
          · obtain ⟨γ₀, hγ₀, hfree⟩ := hfan ⟨i.val, hi⟩
            have hsucc : (⟨i.val, hi⟩ : Fin k).succ = ⟨i.val + 1, by omega⟩ := rfl
            rw [hsucc] at hγ₀
            have hγeq : γ = γ₀ := Option.some.inj (hγ1.symm.trans hγ₀)
            exact (hfree y₂ (hγeq ▸ hγ2)).elim
          · have hik : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
            have hβeq : γ = β := (Option.some.inj hγ1).symm
            exact (hβk y₂ (hik ▸ hβeq ▸ hγ2)).elim
        · subst hy2
          rw [hcol'_fu i] at hγ2
          rw [hcol'_other (f i) y₁ (fun h => hxu h.1) (fun h => hy1 h.1)] at hγ1
          split_ifs at hγ2 with hi
          · obtain ⟨γ₀, hγ₀, hfree⟩ := hfan ⟨i.val, hi⟩
            have hsucc : (⟨i.val, hi⟩ : Fin k).succ = ⟨i.val + 1, by omega⟩ := rfl
            rw [hsucc] at hγ₀
            have hγeq : γ = γ₀ := Option.some.inj (hγ2.symm.trans hγ₀)
            exact (hfree y₁ (hγeq ▸ hγ1)).elim
          · have hik : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
            have hβeq : γ = β := (Option.some.inj hγ2).symm
            exact (hβk y₁ (hik ▸ hβeq ▸ hγ1)).elim
        · rw [hcol'_other (f i) y₁ (fun h => hxu h.1) (fun h => hy1 h.1)] at hγ1
          rw [hcol'_other (f i) y₂ (fun h => hxu h.1) (fun h => hy2 h.1)] at hγ2
          exact hprop (f i) y₁ y₂ γ hγ1 hγ2
      · rw [hcol'_other x y₁ (fun h => hxu h.1) (fun h => hxf h.2)] at hγ1
        rw [hcol'_other x y₂ (fun h => hxu h.1) (fun h => hxf h.2)] at hγ2
        exact hprop x y₁ y₂ γ hγ1 hγ2
  exact ⟨col', hsymm', hsupp', hprop'⟩

/-- In the `(α, β)`-Kempe component of `u` (where `α` is free at `u`), there is at most one
vertex `z ≠ u` where `β` is free. -/
private lemma kempe_unique_free_endpoint {n C : ℕ}
    (col : Fin n → Fin n → Option (Fin C))
    (hsymm : ∀ x y, col x y = col y x)
    (hprop : ∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂)
    (u : Fin n) (α β : Fin C) (_hαβ : α ≠ β)
    (hαu : ∀ w, col u w ≠ some α)
    (z₁ z₂ : Fin n) (hz₁ne : z₁ ≠ u) (hz₂ne : z₂ ≠ u)
    (hz₁r : Relation.ReflTransGen (fun x y => col x y = some α ∨ col x y = some β) u z₁)
    (hz₂r : Relation.ReflTransGen (fun x y => col x y = some α ∨ col x y = some β) u z₂)
    (hβ1 : ∀ w, col z₁ w ≠ some β)
    (hβ2 : ∀ w, col z₂ w ≠ some β) :
    z₁ = z₂ := by
  let Hstep : Fin n → Fin n → Prop := fun x y => col x y = some α ∨ col x y = some β
  have hmin_walk : ∀ z, z ≠ u → Relation.ReflTransGen Hstep u z → (∀ w, col z w ≠ some β) →
      ∃ L : ℕ, ∃ p : ℕ → Fin n, p 0 = u ∧ p L = z ∧ L % 2 = 0 ∧ 0 < L ∧
        ∀ i < L, (i % 2 = 0 → col (p i) (p (i + 1)) = some β) ∧
                 (i % 2 = 1 → col (p i) (p (i + 1)) = some α) := by
    intro z hzne hzr hβz
    have hex := exists_walk_of_rtg hzr
    set L := Nat.find hex
    obtain ⟨p, hp0, hpL, hp⟩ := Nat.find_spec hex
    have hnoback : ∀ i, i + 2 ≤ L → p (i + 2) ≠ p i := by
      intro i hi heq
      apply Nat.find_min hex (show L - 2 < L by omega)
      refine ⟨fun j => if j ≤ i then p j else p (j + 2), by simp [hp0], ?_, ?_⟩
      · dsimp only
        split_ifs with hji
        · have h1 : L - 2 = i := by omega
          have h2 : i + 2 = L := by omega
          rw [h1, ← heq, h2, hpL]
        · have : L - 2 + 2 = L := by omega
          rw [this, hpL]
      · intro j hj
        by_cases h1 : j < i
        · simp [show j ≤ i by omega, show j + 1 ≤ i by omega, hp j (by omega)]
        · by_cases h2 : j = i
          · subst h2
            have hle1 : ¬ j + 1 ≤ j := by omega
            simp only [le_refl, ↓reduceIte, hle1]
            rw [← heq]
            exact hp (j + 2) (by omega)
          · have hle0 : ¬ j ≤ i := by omega
            have hle1 : ¬ j + 1 ≤ i := by omega
            simp only [hle0, hle1, ↓reduceIte]
            have : j + 1 + 2 = (j + 2) + 1 := by omega
            rw [this]
            exact hp (j + 2) (by omega)
    have hstep_col : ∀ i < L,
        (i % 2 = 0 → col (p i) (p (i + 1)) = some β) ∧
        (i % 2 = 1 → col (p i) (p (i + 1)) = some α) := by
      intro i
      induction i with
      | zero =>
        intro h0
        refine ⟨fun _ => ?_, fun h => by omega⟩
        rcases hp 0 h0 with hα | hβ
        · rw [hp0] at hα; exact (hαu _ hα).elim
        · exact hβ
      | succ i ih =>
        intro hi
        obtain ⟨heven, hodd⟩ := ih (by omega)
        constructor
        · intro hmod
          have hprev := hodd (by omega)
          rcases hp (i + 1) hi with hα | hβ
          · exfalso
            have hsym : col (p (i + 1)) (p i) = some α := (hsymm _ _).trans hprev
            have heq := hprop (p (i + 1)) (p (i + 2)) (p i) α hα hsym
            exact hnoback i (by omega) heq
          · exact hβ
        · intro hmod
          have hprev := heven (by omega)
          rcases hp (i + 1) hi with hα | hβ
          · exact hα
          · exfalso
            have hsym : col (p (i + 1)) (p i) = some β := (hsymm _ _).trans hprev
            have heq := hprop (p (i + 1)) (p (i + 2)) (p i) β hβ hsym
            exact hnoback i (by omega) heq
    have hLpos : 0 < L := by
      by_contra h0
      have hL0 : Nat.find hex = 0 := by change L = 0; omega
      rw [hL0] at hpL; exact hzne (hpL.symm.trans hp0)
    have hLeven : L % 2 = 0 := by
      by_contra hodd
      have hlast := (hstep_col (L - 1) (by omega)).1 (by omega)
      have hL1 : L - 1 + 1 = L := by omega
      rw [hL1, hpL, hsymm] at hlast
      exact hβz _ hlast
    exact ⟨L, p, hp0, hpL, hLeven, hLpos, hstep_col⟩
  obtain ⟨L₁, p₁, hp₁0, hp₁L, hL₁ev, _, hp₁⟩ := hmin_walk z₁ hz₁ne hz₁r hβ1
  obtain ⟨L₂, p₂, hp₂0, hp₂L, hL₂ev, _, hp₂⟩ := hmin_walk z₂ hz₂ne hz₂r hβ2
  have hagree : ∀ t, t ≤ L₁ → t ≤ L₂ → p₁ t = p₂ t := by
    intro t
    induction t with
    | zero => intro _ _; exact hp₁0.trans hp₂0.symm
    | succ t ih =>
      intro ht1 ht2
      have heq := ih (by omega) (by omega)
      rcases Nat.mod_two_eq_zero_or_one t with hm | hm
      · have h1 := (hp₁ t (by omega)).1 hm
        have h2 := (hp₂ t (by omega)).1 hm
        rw [heq] at h1
        exact hprop (p₂ t) (p₁ (t + 1)) (p₂ (t + 1)) β h1 h2
      · have h1 := (hp₁ t (by omega)).2 hm
        have h2 := (hp₂ t (by omega)).2 hm
        rw [heq] at h1
        exact hprop (p₂ t) (p₁ (t + 1)) (p₂ (t + 1)) α h1 h2
  by_cases hlt1 : L₁ < L₂
  · exfalso
    have h1 := hagree L₁ le_rfl (by omega)
    have hstep := (hp₂ L₁ hlt1).1 hL₁ev
    rw [← h1, hp₁L] at hstep
    exact hβ1 _ hstep
  · by_cases hlt2 : L₂ < L₁
    · exfalso
      have h2 := hagree L₂ (by omega) le_rfl
      have hstep := (hp₁ L₂ hlt2).1 hL₂ev
      rw [h2, hp₂L] at hstep
      exact hβ2 _ hstep
    · have hLeq : L₁ = L₂ := by omega
      have h3 := hagree L₁ le_rfl (by omega)
      rw [hp₁L, hLeq, hp₂L] at h3
      exact h3


private lemma free_color_of_deg_lt {n C : ℕ} (E'' : Finset (Finset (Fin n)))
    (col : Fin n → Fin n → Option (Fin C))
    (hsupp : ∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E'')
    (h2'' : ∀ e ∈ E'', e.card = 2)
    (x : Fin n) (hdeg : (E''.filter (fun e => x ∈ e)).card < C) :
    ∃ γ : Fin C, ∀ z, col x z ≠ some γ := by
  classical
  let used : Finset (Fin C) :=
    (Finset.univ : Finset (Fin n)).biUnion (fun z => match col x z with | none => ∅ | some γ => {γ})
  have hcard_le : used.card ≤ (E''.filter (fun e => x ∈ e)).card := by
    let nbrs : Finset (Fin n) := Finset.univ.filter (fun z => (col x z).isSome)
    have hsub : used ⊆ nbrs.biUnion (fun z => match col x z with | none => ∅ | some γ => {γ}) := by
      intro γ hγ
      rw [Finset.mem_biUnion] at hγ ⊢
      obtain ⟨z, _, hz⟩ := hγ
      refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hz⟩
      cases hcz : col x z with
      | none => rw [hcz] at hz; exact (Finset.notMem_empty _ hz).elim
      | some _ => rfl
    have h1 : used.card ≤ nbrs.card := by
      refine (Finset.card_le_card hsub).trans ?_
      calc (nbrs.biUnion (fun z => match col x z with | none => ∅ | some γ => {γ})).card
          ≤ ∑ z ∈ nbrs, (match col x z with | none => (∅ : Finset (Fin C)) | some γ => {γ}).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ nbrs, (1 : ℕ) := by
          refine Finset.sum_le_sum fun z _ => ?_
          cases col x z <;> simp
        _ = nbrs.card := by simp
    have h2n : nbrs.card ≤ (E''.filter (fun e => x ∈ e)).card := by
      refine Finset.card_le_card_of_injOn (fun z => ({x, z} : Finset (Fin n))) ?_ ?_
      · intro z hz
        have hs := (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨(hsupp x z).mp hs, by simp⟩
      · intro z₁ hz₁ z₂ hz₂ heq
        dsimp only at heq
        have hne1 : x ≠ z₁ := by
          intro h; subst h
          have := h2'' _ ((hsupp x x).mp (Finset.mem_filter.mp hz₁).2); simp at this
        have hz1m : z₁ ∈ ({x, z₂} : Finset (Fin n)) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1m
        exact hz1m.resolve_left hne1.symm
    exact h1.trans h2n
  have hlt : used.card < (Finset.univ : Finset (Fin C)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨γ, fun z hz => hγ ?_⟩
  rw [Finset.mem_biUnion]
  exact ⟨z, Finset.mem_univ _, by rw [hz]; simp⟩

private abbrev PC (E : Space) (k : ℕ) :=
  ∃ c : E → Fin k, ∀ a b : E, a ≠ b → (a.1 ∩ b.1).Nonempty → c a ≠ c b

private abbrev PairCol := Point → Point → Option (Fin 4)

private def matrixColor (E : Space) (c : PairCol) : Prop :=
  (∀ x y, c x y = c y x) ∧
  (∀ x y, (c x y).isSome ↔ ({x,y} : Block) ∈ E) ∧
  ∀ x y z j, c x y = some j → c x z = some j → y = z

private lemma pair_eq_other {x y z : Point} (hy : y ≠ x)
    (h : ({x,y} : Block) = {x,z}) : y = z := by
  exact (pair_mem.mp (h ▸ (by simp : y ∈ ({x,y} : Block)))).resolve_left hy

private lemma matrix_of_pc {E : Space} (h₂ : ∀ e ∈ E, e.card = 2) (h : PC E 4) :
    ∃ c : PairCol, matrixColor E c := by
  obtain ⟨c,hc⟩ := h
  let col : PairCol := fun x y => if h : ({x,y} : Block) ∈ E then some (c ⟨{x,y},h⟩) else none
  refine ⟨col,?_,?_,?_⟩
  · intro x y
    change (if h : ({x,y} : Block) ∈ E then some (c ⟨{x,y},h⟩) else none) =
      (if h : ({y,x} : Block) ∈ E then some (c ⟨{y,x},h⟩) else none)
    rw [pair_comm x y]
  · intro x y
    by_cases h : ({x,y} : Block) ∈ E <;> simp [col,h]
  · intro x y z j hy hz
    have hy' : ({x,y} : Block) ∈ E := by
      by_contra h
      simp [col,h] at hy
    have hz' : ({x,z} : Block) ∈ E := by
      by_contra h
      simp [col,h] at hz
    by_contra hn
    have hyx : y ≠ x := fun h => by
      subst y
      have hh := h₂ _ hy'
      simp at hh
    have hneq : (⟨{x,y},hy'⟩ : E) ≠ ⟨{x,z},hz'⟩ := fun h =>
      hn (pair_eq_other hyx (congrArg Subtype.val h))
    have hmeet : (({x,y} : Block) ∩ ({x,z} : Block)).Nonempty := ⟨x,by simp⟩
    have hc' := hc _ _ hneq hmeet
    dsimp only [col] at hy hz
    rw [dif_pos hy'] at hy
    rw [dif_pos hz'] at hz
    exact hc' ((Option.some.inj hy).trans (Option.some.inj hz).symm)

private lemma pc_of_matrix {E : Space} (h₂ : ∀ e ∈ E, e.card = 2)
    {c : PairCol} (hc : matrixColor E c) : PC E 4 := by
  let endpoints (e : E) := card_eq_two.mp (h₂ e.1 e.2)
  let f (e : E) :=
    let p := endpoints e
    (c p.choose p.choose_spec.choose).get
      ((hc.2.1 _ _).mpr (p.choose_spec.choose_spec.2 ▸ e.2))
  have hcol (e : E) {x y : Point} (he : e.1 = {x,y}) : c x y = some (f e) := by
    let p := endpoints e
    let a := p.choose
    let b := p.choose_spec.choose
    have hp : e.1 = {a,b} := p.choose_spec.choose_spec.2
    have ha : a ∈ ({x,y} : Block) := he ▸ (hp.symm ▸ (by simp : a ∈ ({a,b} : Block)))
    have hab : a ≠ b := p.choose_spec.choose_spec.1
    have hxy : x ≠ y := fun h => by
      subst y
      have hhc := h₂ e.1 e.2
      rw [he] at hhc
      simp at hhc
    have hf : c a b = some (f e) := (Option.some_get _).symm
    have hpair : ({a,b} : Block) = {x,y} := hp.symm.trans he
    rcases pair_mem.mp ha with ha | ha
    · rw [ha] at hpair
      have hb : b = y := pair_eq_other (fun h => hab (ha.trans h.symm)) hpair
      rw [ha,hb] at hf
      exact hf
    · rw [ha] at hpair
      have hb : b = x := pair_eq_other (fun h => hab (ha.trans h.symm)) (hpair.trans (pair_comm x y))
      rw [ha,hb] at hf
      exact (hc.1 x y).trans hf
  refine ⟨f,fun e₁ e₂ hn hmeet heq => ?_⟩
  obtain ⟨x,hx⟩ := hmeet
  obtain ⟨y,_,hy⟩ := pair_repr (h₂ _ e₁.2) (mem_inter.mp hx).1
  obtain ⟨z,_,hz⟩ := pair_repr (h₂ _ e₂.2) (mem_inter.mp hx).2
  have H := hc.2.2 x y z (f e₁) (hcol e₁ hy) (heq.symm ▸ hcol e₂ hz)
  exact hn (Subtype.ext (hy.trans (H ▸ hz.symm)))

private def present (E : Space) (col : PairCol) (x : Point) : Finset (Fin 4) :=
  (nbr E x).image fun y => (col x y).getD 0

private lemma present_iff {E : Space} {col : PairCol} (hc : matrixColor E col)
    (h₂ : ∀ e ∈ E, e.card = 2) {x : Point} {i : Fin 4} :
    i ∈ present E col x ↔ ∃ y, col x y = some i := by
  constructor
  · intro hi
    obtain ⟨y,hy,he⟩ := mem_image.mp hi
    have hy' := (hc.2.1 x y).mpr (mem_nbr.mp hy).2
    cases h : col x y with
    | none => simp [h] at hy'
    | some j =>
      rw [h] at he
      exact ⟨y,h.trans (congrArg some (show j = i from he))⟩
  · rintro ⟨y,hy⟩
    have hmem := (hc.2.1 x y).mp (by rw [hy]; rfl)
    have hyn : y ≠ x := fun h => by subst y; have := h₂ _ hmem; simp at this
    exact mem_image.mpr ⟨y,mem_nbr.mpr ⟨hyn,hmem⟩,by simp [hy]⟩

private lemma present_le {E : Space} (h₂ : ∀ e ∈ E, e.card = 2) (c : PairCol) (x : Point) :
    (present E c x).card ≤ (atPoint E x).card :=
  card_image_le.trans (le_of_eq (nbr_card h₂ x))

private lemma some_free {E : Space} {col : PairCol} (hc : matrixColor E col)
    (h₂ : ∀ e ∈ E, e.card = 2) {x : Point} (S : Finset (Fin 4))
    (hs : (present E col x).card + S.card < 4) :
    ∃ i : Fin 4, i ∉ S ∧ ∀ y, col x y ≠ some i := by
  have hh := (card_union_le (present E col x) S).trans_lt hs
  have hlt : (present E col x ∪ S).card < (univ : Finset (Fin 4)).card := by
    simpa only [card_univ,Fintype.card_fin] using hh
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨i,fun h => hi (mem_union_right _ h),
    fun y hy => hi (mem_union_left _ ((present_iff hc h₂).mpr ⟨y,hy⟩))⟩

private lemma add_with_color {E : Space} {col : PairCol} (hc : matrixColor E col)
    (h₂ : ∀ e ∈ E, e.card = 2) {u w : Point} (huw : u ≠ w)
    (he : ({u,w} : Block) ∉ E) {i : Fin 4}
    (hu : ∀ v, col u v ≠ some i) (hw : ∀ v, col w v ≠ some i) :
    ∃ c : PairCol, matrixColor (insert {u,w} E) c :=
  vizing_shift_fan E col hc.1 hc.2.1 hc.2.2 h₂ u w huw he 0
    (fun _ => w) rfl (fun a b _ => Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega)) (fun _ => huw.symm)
    (fun j => Fin.elim0 j) i hu hw

private lemma add_shifted {E : Space} {col : PairCol} (hc : matrixColor E col)
    (h₂ : ∀ e ∈ E, e.card = 2) {u w v : Point}
    (huw : u ≠ w) (huv : u ≠ v) (hwv : w ≠ v)
    (he : ({u,w} : Block) ∉ E) {i j : Fin 4}
    (hu : ∀ y, col u y ≠ some i) (hv : ∀ y, col v y ≠ some i)
    (huwj : ∀ y, col w y ≠ some j) (huvj : col u v = some j) :
    ∃ c : PairCol, matrixColor (insert {u,w} E) c := by
  let f : Fin 2 → Point := ![w,v]
  have hinj : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [f]
  apply vizing_shift_fan E col hc.1 hc.2.1 hc.2.2 h₂ u w huw he 1 f rfl hinj _ _ i hu hv
  · intro a
    fin_cases a
    · exact huw.symm
    · exact huv.symm
  · intro a
    fin_cases a
    exact ⟨j,huvj,huwj⟩

private lemma kempe_exchange {E : Space} {col : PairCol} (hc : matrixColor E col)
    (u : Point) (i j : Fin 4) (_hij : i ≠ j) (hu : ∀ v, col u v ≠ some i) :
    let Reach := Relation.ReflTransGen (fun x y => col x y = some i ∨ col x y = some j) u
    ∃ c : PairCol, matrixColor E c ∧
      (∀ v, c u v ≠ some j) ∧
      (∀ x, ¬ Reach x → ∀ y, c x y = col x y) ∧
      (∀ x y k, k ≠ i → k ≠ j → (c x y = some k ↔ col x y = some k)) := by
  let Reach := Relation.ReflTransGen (fun x y => col x y = some i ∨ col x y = some j) u
  let c : PairCol := fun x y => if Reach x then (col x y).map (Equiv.swap i j) else col x y
  have hother (x y : Point) (k : Fin 4) (hki : k ≠ i) (hkj : k ≠ j) :
      c x y = some k ↔ col x y = some k := by
    by_cases h : Reach x
    · cases hxy : col x y with
      | none => simp [c,h,hxy]
      | some l =>
        simp only [c,if_pos h,hxy,Option.map_some,Option.some.injEq]
        have hs : Equiv.swap i j k = k := Equiv.swap_apply_of_ne_of_ne hki hkj
        constructor
        · intro hh
          apply (Equiv.swap i j).injective
          exact hh.trans hs.symm
        · intro hh
          exact hh.symm ▸ hs
    · simp [c,h]
  refine ⟨c,⟨?_,?_,?_⟩,?_,fun x h y => by
    change ¬ Reach x at h
    exact if_neg h,hother⟩
  · intro x y
    by_cases hxy : col x y = some i ∨ col x y = some j
    · have hR : Reach x ↔ Reach y :=
        ⟨fun h => h.tail hxy,fun h => h.tail (by rwa [hc.1 y x])⟩
      simp only [c,hR,hc.1 x y]
    · cases hx : col x y with
      | none => simp [c,hx,← hc.1 x y]
      | some k =>
        have hki : k ≠ i := fun h => hxy (Or.inl (h ▸ hx))
        have hkj : k ≠ j := fun h => hxy (Or.inr (h ▸ hx))
        exact ((hother x y k hki hkj).mpr hx).trans
          ((hother y x k hki hkj).mpr ((hc.1 y x).trans hx)).symm
  · intro x y
    rw [← hc.2.1 x y]
    by_cases h : Reach x <;> cases hx : col x y <;> simp [c,h,hx]
  · intro x y z k hy hz
    by_cases h : Reach x
    · have ht : ∀ a, c x a = some k → col x a = some ((Equiv.swap i j).symm k) := by
        intro a ha
        cases h₀ : col x a with
        | none => simp [c,h,h₀] at ha
        | some l =>
          have he : Equiv.swap i j l = k := by simpa [c,h,h₀] using ha
          rw [← he]
          simp
      exact hc.2.2 _ _ _ _ (ht y hy) (ht z hz)
    · exact hc.2.2 _ _ _ _ (by simpa [c,h] using hy) (by simpa [c,h] using hz)
  · intro v hv
    have huR : Reach u := Relation.ReflTransGen.refl
    cases h : col u v with
    | none => simp [c,huR,h] at hv
    | some k =>
      have hh : Equiv.swap i j k = Equiv.swap i j i := by
        rw [Equiv.swap_apply_left]
        simpa [c,huR,h] using hv
      exact hu v ((Equiv.swap i j).injective hh ▸ h)

private lemma degree_two_extension {F : Space} (h₂ : ∀ e ∈ F, e.card = 2)
    {u w v : Point} (hwv : w ≠ v)
    (hew : ({u,w} : Block) ∈ F) (hev : ({u,v} : Block) ∈ F)
    (hu : (atPoint F u).card ≤ 4) (hw : (atPoint F w).card ≤ 2) (hv : (atPoint F v).card ≤ 2)
    (hpc : PC (F.erase {u,w}) 4) : PC F 4 := by
  let E := F.erase ({u,w} : Block)
  have hE₂ : ∀ e ∈ E, e.card = 2 := fun e he => h₂ e (mem_erase.mp he).2
  have huw : u ≠ w := fun h => by subst w; have := h₂ _ hew; simp at this
  have huv : u ≠ v := fun h => by subst v; have := h₂ _ hev; simp at this
  have he₀ : ({u,w} : Block) ∉ E := notMem_erase _ _
  have he₁ : ({u,v} : Block) ∈ E :=
    mem_erase.mpr ⟨fun h => hwv ((pair_eq_other huv.symm h).symm),hev⟩
  have hEu : (atPoint E u).card ≤ 3 := by
    have h := filter_card_erase F (fun e : Block => u ∈ e) hew
    simp only [pair_mem, true_or, if_true] at h
    change (atPoint E u).card + 1 = (atPoint F u).card at h
    omega
  have hEw : (atPoint E w).card ≤ 1 := by
    have h := filter_card_erase F (fun e : Block => w ∈ e) hew
    simp only [pair_mem, or_true, if_true] at h
    change (atPoint E w).card + 1 = (atPoint F w).card at h
    omega
  have hEv : (atPoint E v).card ≤ 2 :=
    (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans hv
  obtain ⟨col,hc⟩ := matrix_of_pc hE₂ hpc
  have finish : (∃ c : PairCol, matrixColor (insert {u,w} E) c) → PC F 4 := by
    intro hh
    rw [show insert ({u,w} : Block) E = F from insert_erase hew] at hh
    obtain ⟨c,hc⟩ := hh
    exact pc_of_matrix h₂ hc
  obtain ⟨a,ha⟩ := free_color_of_deg_lt E col hc.2.1 hE₂ u (by omega : (atPoint E u).card < 4)
  by_cases haw : ∀ y, col w y ≠ some a
  · exact finish (add_with_color hc hE₂ huw he₀ ha haw)
  push Not at haw
  obtain ⟨y,hy⟩ := haw
  have hsingle : present E col w = {a} := by
    apply (eq_of_subset_of_card_le _ _).symm
    · exact singleton_subset_iff.mpr ((present_iff hc hE₂).mpr ⟨y,hy⟩)
    · rw [card_singleton]
      exact (present_le hE₂ col w).trans hEw
  have hwfree (b : Fin 4) (hn : b ≠ a) : ∀ y, col w y ≠ some b := by
    intro z hz
    have h := (present_iff hc hE₂).mpr ⟨z,hz⟩
    rw [hsingle] at h
    exact hn (mem_singleton.mp h)
  obtain ⟨b,hban,hbv⟩ := some_free hc hE₂ ({a} : Finset (Fin 4)) (x := v) (by
    rw [card_singleton]
    have := (present_le hE₂ col v).trans hEv
    omega)
  have hba : b ≠ a := fun h => hban (mem_singleton.mpr h)
  have hbw := hwfree b hba
  obtain ⟨c,hc',hbu,hUn,hOther⟩ := kempe_exchange hc u a b hba.symm ha
  let Reach := Relation.ReflTransGen (fun x y => col x y = some a ∨ col x y = some b) u
  by_cases hwr : Reach w
  · have hvn : ¬ Reach v := fun hvr =>
      hwv (kempe_unique_free_endpoint col hc.1 hc.2.2 u a b hba.symm ha w v huw.symm huv.symm hwr hvr hbw hbv)
    have hcolv := (hc.2.1 u v).mpr he₁
    cases hγ : col u v with
    | none => simp [hγ] at hcolv
    | some j =>
      have hja : j ≠ a := fun he => ha v (he ▸ hγ)
      have hjb : j ≠ b := fun he => hbv u ((hc.1 v u).trans (he ▸ hγ))
      exact finish (add_shifted hc' hE₂ huw huv hwv he₀ hbu
        (fun y h => hbv y ((hUn v hvn y).symm ▸ h))
        (fun y h => hwfree j hja y ((hOther w y j hja hjb).mp h))
        ((hOther u v j hja hjb).mpr hγ))
  · exact finish (add_with_color hc' hE₂ huw he₀ hbu (fun y h => hbw y ((hUn w hwr y).symm ▸ h)))

private lemma pentad_low {L M : Space} {P : Block} (g : Geometry L M P)
    {A : Assignment} (hA : candidate M A) (hm : opt M A)
    {x w : Point} (hx : (used A x).card = 4) (he : w ∈ nbr (rem M A) x)
    {i : Fin 8} (hiP : (P,i) ∈ A) (hi : i ∈ used A x) (hw : w ∈ P) :
    r M A w ≤ 2 := by
  have hwi : i ∈ used A w := used_iff.mpr ⟨(P,i),hiP,hw,rfl⟩
  have hi' : 1 ≤ (used A x ∩ used A w).card :=
    card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,hwi⟩⟩
  have hU := card_union_add_card_inter (used A x) (used A w)
  rw [cover_colors hA (max_card hm) (mem_nbr.mp he).2,card_univ,Fintype.card_fin,hx] at hU
  have hload := load_pentad g hw
  have hu := used_r (fun e he => g.size e (g.subset he)) hA w
  omega

private theorem residual_coloring {L M : Space} {P : Block} (g : Geometry L M P)
    {A : Assignment} (hA : candidate M A) (hm : opt M A) : PC (rem M A) 4 := by
  let R := rem M A
  have hR₂ : ∀ b ∈ R, b.card = 2 := fun _ => rem_two
  obtain ⟨p,hp,hpEq⟩ := mem_image.mp (hA.2 (pentad_big g))
  have hiP : (P,p.2) ∈ A := by
    have he : (P,p.2) = p := Prod.ext hpEq.symm rfl
    exact he.symm ▸ hp
  by_contra hnot
  let S := R.powerset.filter fun F => ¬ PC F 4
  obtain ⟨F,hF,hmin⟩ := exists_min_image S Finset.card
    ⟨R,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hnot⟩⟩
  obtain ⟨hFR,hFnot⟩ := mem_filter.mp hF
  have hsub : F ⊆ R := mem_powerset.mp hFR
  have h₂ : ∀ e ∈ F, e.card = 2 := fun e he => hR₂ e (hsub he)
  have hdeg (x : Point) : (atPoint F x).card ≤ r M A x :=
    card_le_card (filter_subset_filter _ hsub)
  have h4 (x : Point) : (atPoint F x).card ≤ 4 := (hdeg x).trans (no_excess g hA hm x)
  have hsmall (e : Block) (he : e ∈ F) : PC (F.erase e) 4 := by
    by_contra hn
    have hmem : F.erase e ∈ S :=
      mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub),hn⟩
    exact (not_lt_of_ge (hmin _ hmem)) (card_erase_lt_of_mem he)
  have hnotedge : ∃ e ∈ F, ∀ x ∈ e, (atPoint F x).card = 4 := by
    by_contra hn
    apply hFnot
    refine E19Fournier.fournier_edge_coloring F 4 h₂ h4 ?_
    intro B hB hBne
    obtain ⟨x,hx⟩ := hBne
    have hemp : F.filter (fun b => x ∈ b ∧ b ⊆ B) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      exact hn ⟨e,(mem_filter.mp he).1,fun y hy => (mem_filter.mp (hB ((mem_filter.mp he).2.2 hy))).2⟩
    exact ⟨x,hx,by rw [hemp,card_empty]; decide⟩
  obtain ⟨e,he,hte⟩ := hnotedge
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (h₂ e he)
  have hrx : r M A x = 4 := by
    have := hdeg x
    have := hte x (by simp)
    have := no_excess g hA hm x
    omega
  have hry : r M A y = 4 := by
    have := hdeg y
    have := hte y (by simp)
    have := no_excess g hA hm y
    omega
  have hte' : ({x,y} : Block) ∈ tight M A :=
    mem_filter.mpr ⟨hsub he,fun z hz => (pair_mem.mp hz).elim (fun h => h.symm ▸ hrx) (fun h => h.symm ▸ hry)⟩
  obtain ⟨hdx,htx,hxP,hdy,hty,hyP,hcom⟩ := tight_data g hA (max_card hm) hte'
  have worker (u : Point) (hd : d M u = 5) (ht : t M u = 3) (huP : u ∉ P)
      (huR : r M A u = 4) (huF : (atPoint F u).card = 4)
      (hcolor : p.2 ∈ used A u) : False := by
    have hpt : atPoint F u = atPoint R u := eq_of_subset_of_card_le
      (filter_subset_filter _ hsub) (by rw [huF]; exact le_of_eq huR)
    have huused : (used A u).card = 4 := by
      have := used_r (fun e he => g.size e (g.subset he)) hA u
      omega
    have hcross := residual_cross g hA hd ht huP huR hiP hcolor
    obtain ⟨w,hw,v,hv,hwv⟩ := one_lt_card.mp hcross
    obtain ⟨hwP,hwR⟩ := mem_inter.mp hw
    obtain ⟨hvP,hvR⟩ := mem_inter.mp hv
    have hwF : ({u,w} : Block) ∈ F := by
      have h : ({u,w} : Block) ∈ atPoint R u := mem_filter.mpr ⟨(mem_nbr.mp hwR).2,by simp⟩
      rw [← hpt] at h
      exact (mem_filter.mp h).1
    have hvF : ({u,v} : Block) ∈ F := by
      have h : ({u,v} : Block) ∈ atPoint R u := mem_filter.mpr ⟨(mem_nbr.mp hvR).2,by simp⟩
      rw [← hpt] at h
      exact (mem_filter.mp h).1
    have hwd := (hdeg w).trans (pentad_low g hA hm huused hwR hiP hcolor hwP)
    have hvd := (hdeg v).trans (pentad_low g hA hm huused hvR hiP hcolor hvP)
    exact hFnot (degree_two_extension h₂ hwv hwF hvF (h4 u) hwd hvd (hsmall _ hwF))
  by_cases hi : p.2 ∈ used A x
  · exact worker x hdx htx hxP hrx (hte x (by simp)) hi
  · exact worker y hdy hty hyP hry (hte y (by simp)) (hcom.symm ▸ mem_sdiff.mpr ⟨mem_univ _,hi⟩)

private lemma start_assignment {M : Space} (hc : PC (big M) 8) :
    ∃ A, candidate M A := by
  obtain ⟨c,hc⟩ := hc
  let A := (big M).attach.image fun b => (b.1,c b)
  refine ⟨A,⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨b,_,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp b.2).1
  · intro p hp q hq hne
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    obtain ⟨b,_,rfl⟩ := mem_image.mp hq
    have hab : a ≠ b := fun h => hne (h ▸ rfl)
    refine ⟨fun h => hab (Subtype.ext h),fun hi => ?_⟩
    rw [disjoint_left]
    intro x hxa hxb
    exact hc a b hab ⟨x,mem_inter.mpr ⟨hxa,hxb⟩⟩ hi
  · intro b hb
    exact mem_image.mpr ⟨(b,c ⟨b,hb⟩),mem_image.mpr ⟨⟨b,hb⟩,mem_attach _ _,rfl⟩,rfl⟩

private lemma combine {M : Space} (hs : ∀ e ∈ M, 2 ≤ e.card) {A : Assignment}
    (hA : candidate M A) (hc : PC (rem M A) 4) : PC M 12 := by
  obtain ⟨c,hc⟩ := hc
  let inA (e : Block) := ∃ p ∈ A, p.1 = e
  have hR (e : M) (he : ¬ inA e.1) : e.1 ∈ rem M A := by
    have hnot : e.1 ∉ A.image Prod.fst := fun h => he (mem_image.mp h)
    have hsize : e.1.card = 2 := by
      have := hs e.1 e.2
      by_contra hn
      apply hnot (hA.2 (mem_filter.mpr ⟨e.2,by omega⟩))
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨e.2,hsize⟩,hnot⟩
  let col (e : M) : Fin 12 :=
    if he : inA e.1 then Fin.castLE (by decide : 8 ≤ 12) he.choose.2
    else ⟨8 + (c ⟨e.1,hR e he⟩).val,by have := (c ⟨e.1,hR e he⟩).isLt; omega⟩
  refine ⟨col,fun e f hne hmeet hi => ?_⟩
  have hval := congrArg Fin.val hi
  dsimp only [col] at hval
  by_cases he : inA e.1 <;> by_cases hf : inA f.1
  · simp only [dif_pos he,dif_pos hf,Fin.val_castLE] at hval
    obtain ⟨x,hx⟩ := hmeet
    have hne' : he.choose ≠ hf.choose := fun hn =>
      hne (Subtype.ext (he.choose_spec.2.symm.trans ((congrArg Prod.fst hn).trans hf.choose_spec.2)))
    have hh := (hA.1.2 _ he.choose_spec.1 _ hf.choose_spec.1 hne').2 (Fin.ext hval)
    exact disjoint_left.mp hh (he.choose_spec.2.symm ▸ (mem_inter.mp hx).1)
      (hf.choose_spec.2.symm ▸ (mem_inter.mp hx).2)
  · simp only [dif_pos he,dif_neg hf,Fin.val_castLE] at hval
    have := he.choose.2.isLt
    omega
  · simp only [dif_neg he,dif_pos hf,Fin.val_castLE] at hval
    have := hf.choose.2.isLt
    omega
  · have hce : (col e).val = 8 + (c ⟨e.1,hR e he⟩).val := by simp [col,he]
    have hcf : (col f).val = 8 + (c ⟨f.1,hR f hf⟩).val := by simp [col,hf]
    have hz := congrArg Fin.val hi
    change (col e).val = (col f).val at hz
    rw [hce,hcf] at hz
    exact hc ⟨e.1,hR e he⟩ ⟨f.1,hR f hf⟩
      (fun h => hne (Subtype.ext (congrArg (fun a : ↑(rem M A) => a.val) h)))
      hmeet (Fin.ext (Nat.add_left_cancel hz))

private theorem finish {L M : Space} {P : Block} (g : Geometry L M P) (hc : PC (big L) 8) :
    PC M 12 := by
  have hc' : PC (big M) 8 := big_eq g ▸ hc
  obtain ⟨A,hA,hm⟩ := optimum M (start_assignment hc')
  exact combine (fun b hb => g.size b (g.subset hb)) hA (residual_coloring g hA hm)

end E19FiveCore

open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro L M h hM hdeg _ _ hc
  obtain ⟨hs,hl,hcov,_,hf,_,_,_,_,_,_,_⟩ := h
  obtain ⟨hsub,hlarge,hpeel,_,_⟩ := hM
  have hP := Finset.card_pos.mp (show 0 < (L.filter fun b => b.card = 5).card from hf)
  obtain ⟨P,hP⟩ := hP
  obtain ⟨hPL,hP5⟩ := Finset.mem_filter.mp hP
  have g : E19FiveCore.Geometry L M P := ⟨hs,hl,hcov,hsub,
    fun e he => hlarge e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2,
    hpeel,fun x => by
      have heq : E19FiveCore.atPoint (E19FiveCore.pairs M) x = M.filter (fun b => b.card = 2 ∧ x ∈ b) := by
        ext b
        simp only [E19FiveCore.atPoint,E19FiveCore.pairs,Finset.mem_filter]
        tauto
      change (E19FiveCore.atPoint (E19FiveCore.pairs M) x).card ≤ 5
      rw [heq]
      exact hdeg x,
    hPL,hP5⟩
  exact E19FiveCore.finish g hc
