import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
import Mathlib

/-!
# Sixteen triples on twelve points

Prepared with Codex for @sturdy4days. This proves H4 of PR #267134 and
uses its Kempe lemma and two-center lower bound. The later PR #278827
settles ten of the 21 degree profiles and proposes three further cases.
Here we close the whole statement directly.

The support estimates and exchanges for a deleted pair adapt the five-high
proof in PR #299288 and its palette definitions in PR #287175. The original
argument there concerns linear spaces with a quadruple. Here all blocks
have size two or three, and deleting a pair leaves volume at most 82.
We adapt our star extension from the earlier three-center proof,
changing both the initial coloring and the final obstructions. PR #299292
uses the three-star idea for at most twelve large blocks.

* https://github.com/lefttosolve2/open-math-agents/pull/267134
* https://github.com/lefttosolve2/open-math-agents/pull/278827
* https://github.com/lefttosolve2/open-math-agents/pull/287175
* https://github.com/lefttosolve2/open-math-agents/pull/299288
* https://github.com/lefttosolve2/open-math-agents/pull/299292
* https://github.com/lefttosolve2/open-math-agents/commit/67b7d604a5a85f4766e6da645d5852daecec22ff
* Earlier three-center argument prepared in this session for
  proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2.R1.H1.lean

The pair edges in a minimal obstruction must all touch two or three high
points. Put the sixteen triples in twelve colors by choosing four disjoint
pairs of triples. With three high points, we specify three double colors in
advance and arrange that every double contains a triple meeting a high point.
The other two high points are processed before the designated last point.
Linearity bounds the number of colors already required throughout a failing
Hall set. In the final row a failure would demand three triples each covering
three points of the same five-point set.
-/

namespace SixteenThree
open Finset
open scoped Classical

private abbrev V := Fin 12
private abbrev Edge := Finset V
private abbrev Fam := Finset Edge

private def degree (S : Fam) (x : V) := (S.filter fun b => x ∈ b).card
private def lawful (S : Fam) (c : Edge → V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b
private def linear (S : Fam) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1
private def singles (F : Fam) := F.filter (fun b => b.card = 2)
private def large (F : Fam) := F.filter (fun b => 3 ≤ b.card)
private def highs (S : Fam) := univ.filter (fun x => 8 ≤ degree S x)
private def tags (K : Fam) (H : Edge) := K.filter fun b => (b ∩ H).Nonempty

private structure Full (L K : Fam) : Prop where
  size : ∀ b ∈ L, 2 ≤ b.card ∧ b.card ≤ 3
  joint : linear L
  cover : ∀ x y : V, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e
  total : L.card = 34
  big : K = large L
  count : K.card = 16
  full : (K.biUnion id).card = 12

private structure Critical (S : Fam) : Prop where
  size : ∀ b ∈ S, 2 ≤ b.card ∧ b.card ≤ 3
  joint : linear S
  volume : (∑ b ∈ S, b.card) ≤ 84
  bad : ¬ ∃ c, lawful S c
  erase : ∀ b ∈ S, ∃ c, lawful (S.erase b) c

private structure Shape (K : Fam) (H : Edge) : Prop where
  count : K.card = 16
  joint : linear K
  tri : ∀ e ∈ K, e.card = 3
  bound : ∀ v, degree K v ≤ 5
  few : H.card ≤ 3
  busy : ∀ x ∈ H, degree K x ≤ 2
  one : H.card = 3 → ∀ e ∈ K, (e ∩ H).card ≤ 1
  two : H.card = 3 → ∀ x ∈ H, degree K x = 2
  touch : H.card = 3 → ∀ v ∉ H, degree (tags K H) v ≤ 2

private def doubles (K : Fam) (c : Edge → V) :=
  univ.filter fun i => 2 ≤ (K.filter fun e => c e = i).card

private structure Paint (K : Fam) (H : Edge) (c : Edge → V) : Prop where
  proper : lawful K c
  limit : ∀ i, (K.filter fun e => c e = i).card ≤ 2
  excess : (doubles K c).card ≤ 4
  last : H.card = 3 →
    ∃ z ∈ H, (∀ e ∈ K, z ∈ e → c e ∈ doubles K c) ∧
    ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ c a = c b ∧
      z ∉ a ∧ z ∉ b ∧ (a ∩ H).Nonempty ∧ (b ∩ H).Nonempty

  marked : H.card = 3 → Set.InjOn c (↑(K \ tags K H) : Set Edge)

/- The deleted-pair method below follows the five-high-point branch.
See reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2.R1.lean
lines 25–50 and 73–75 for the palette operations, and
proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2.R1.H3.lean
lines 24–195 and 506–808 for support counting and opposite-arm exchanges.
Here sharpness follows for every color from the volume bound of 84.
One incidence injection deals with support, uniqueness and crossings
in a partial linear family. No pair-cover hypothesis is required. -/
open private kempe_color_hits_partner_12 from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

private def volume (S : Fam) := ∑ b ∈ S, b.card
private def inc (S : Fam) (x : V) := S.filter fun b => x ∈ b
private def neighbors (S : Fam) (x : V) :=
  univ.filter fun y => y ≠ x ∧ ({x,y} : Edge) ∈ S
private def used (M : Fam) (c : Edge → V) (x : V) := (inc M x).image c
private def free (M : Fam) (c : Edge → V) (x : V) := univ \ used M c x
private def support (M : Fam) (c : Edge → V) (i : V) :=
  (M.filter fun b => c b = i).biUnion id
private def Hits (M : Fam) (c : Edge → V) (x : V) (b : Edge) (i : V) :=
  ∃ z ∈ b.erase x, i ∈ used M c z

private lemma used_inj {M : Fam} {c : Edge → V} (hp : lawful M c)
    (x : V) : Set.InjOn c (inc M x : Set Edge) := by
  intro a ha b hb hc
  obtain ⟨ha,xa⟩ := mem_filter.mp (mem_coe.mp ha)
  obtain ⟨hb,xb⟩ := mem_filter.mp (mem_coe.mp hb)
  exact of_not_not fun ne => hp a ha b hb ne ⟨x,mem_inter.mpr ⟨xa,xb⟩⟩ hc

private lemma card_used {M : Fam} {c : Edge → V} (hp : lawful M c) (x : V) :
    (used M c x).card = degree M x := card_image_of_injOn (used_inj hp x)

private lemma mem_used {M : Fam} {c : Edge → V} {x : V} {b : Edge}
    (hb : b ∈ M) (hxb : x ∈ b) : c b ∈ used M c x :=
  mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hxb⟩,rfl⟩

private lemma free_spec {M : Fam} {c : Edge → V} {x i : V} (hi : i ∈ free M c x)
    {b : Edge} (hb : b ∈ M) (hxb : x ∈ b) : c b ≠ i :=
  fun e => (mem_sdiff.mp hi).2 (e ▸ mem_used hb hxb)

private lemma pair_mem_of_neighbor {S : Fam} {v w : V} (hw : w ∈ neighbors S v) :
    w ≠ v ∧ ({v,w} : Edge) ∈ S := (mem_filter.mp hw).2

private lemma neighbor_rev {S : Fam} {x y : V} (h : y ∈ neighbors S x) :
    x ∈ neighbors S y := by
  obtain ⟨ne,p⟩ := pair_mem_of_neighbor h
  exact mem_filter.mpr ⟨mem_univ _,ne.symm,by rwa [pair_comm y x]⟩

private lemma free_size {M : Fam} {c : Edge → V} (hp : lawful M c) (x : V) :
    (free M c x).card + degree M x = 12 := by
  unfold free
  rw [← card_used hp,card_sdiff_add_card_eq_card (subset_univ _)]
  exact card_fin 12

private lemma erase_degree {S : Fam} {e : Edge} (he : e ∈ S) {x : V} (hx : x ∈ e) :
    degree (S.erase e) x + 1 = degree S x := by
  unfold degree
  rw [filter_erase]
  exact card_erase_add_one (mem_filter.mpr ⟨he,hx⟩)

private lemma pair_obstruction {S : Fam} (h : Critical S) {x y : V}
    (hy : y ∈ neighbors S x) {c : Edge → V} (hp : lawful (S.erase {x,y}) c)
    {i j : V} (hi : i ∈ free (S.erase {x,y}) c x) (hj : j ∈ free (S.erase {x,y}) c y) :
    i ≠ j ∧ ∃ b ∈ S.erase {x,y}, c b = j ∧ x ∈ b ∧ Hits (S.erase {x,y}) c x b i := by
  obtain ⟨ne,e⟩ := pair_mem_of_neighbor hy
  have bad : ¬ ∃ f, lawful (insert {x,y} (S.erase {x,y})) f := by
    rw [insert_erase e]
    exact h.bad
  obtain ⟨nij,b,hb,cj,xb,_,_,_,_,z,hz,d,hd,ci,zd⟩ :=
    kempe_color_hits_partner_12 ne.symm (notMem_erase _ _) bad hp
      (fun _ => free_spec hi) (fun _ => free_spec hj)
  exact ⟨nij,b,hb,cj,xb,z,hz,ci ▸ mem_used hd zd⟩

private lemma used_cover {S : Fam} (h : Critical S) {x y : V}
    (hy : y ∈ neighbors S x) {c : Edge → V} (hp : lawful (S.erase {x,y}) c) :
    used (S.erase {x,y}) c x ∪ used (S.erase {x,y}) c y = univ := by
  apply eq_univ_of_forall
  intro i
  rw [mem_union]
  by_contra! hh
  exact (pair_obstruction h hy hp (mem_sdiff.mpr ⟨mem_univ i,hh.1⟩)
    (mem_sdiff.mpr ⟨mem_univ i,hh.2⟩)).1 rfl

private lemma palette_size {S : Fam} (h : Critical S) {x y : V}
    (hy : y ∈ neighbors S x) {c : Edge → V} (hp : lawful (S.erase {x,y}) c) :
    14 + (used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y).card =
      degree S x + degree S y := by
  have he := (pair_mem_of_neighbor hy).2
  have hu := card_union_add_card_inter (used (S.erase {x,y}) c x) (used (S.erase {x,y}) c y)
  rw [used_cover h hy hp,card_univ,Fintype.card_fin,card_used hp,card_used hp] at hu
  have dx := erase_degree he (mem_insert_self x {y})
  have dy := erase_degree he (mem_insert_of_mem (mem_singleton_self y))
  omega

private lemma one_shared {S : Fam} (h : Critical S) {x y : V}
    (hy : y ∈ neighbors S x) (hd : degree S x + degree S y = 15)
    {c : Edge → V} (hp : lawful (S.erase {x,y}) c) :
    ∃ k : V, used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k} := by
  apply card_eq_one.mp
  have := palette_size h hy hp
  omega

private lemma support_iff {M : Fam} {c : Edge → V} {z i : V} :
    z ∈ support M c i ↔ i ∈ used M c z := by
  simp only [support,used,inc,mem_biUnion,id_eq,mem_image,mem_filter]
  tauto

private lemma support_card {M : Fam} {c : Edge → V} (hp : lawful M c) (i : V) :
    (support M c i).card = ∑ b ∈ M.filter (fun b => c b = i), b.card := by
  apply card_biUnion
  intro a ha b hb ne
  obtain ⟨ha,ca⟩ := mem_filter.mp (mem_coe.mp ha)
  obtain ⟨hb,cb⟩ := mem_filter.mp (mem_coe.mp hb)
  exact disjoint_left.mpr fun {w} wa wb => hp a ha b hb ne
    ⟨w,mem_inter.mpr ⟨wa,wb⟩⟩ (ca.trans cb.symm)

private lemma sum_support_card {M : Fam} {c : Edge → V} (hp : lawful M c) :
    ∑ i : V, (support M c i).card = ∑ b ∈ M, b.card := by
  simp_rw [support_card hp]
  exact sum_fiberwise_of_maps_to (t := univ) (fun _ _ => mem_univ _) _

private lemma frame_unique {S : Fam} (h : Critical S) {a b : Edge} (ha : a ∈ S) (hb : b ∈ S)
    {x z : V} (hxz : x ≠ z) (hxa : x ∈ a) (hza : z ∈ a) (hxb : x ∈ b) (hzb : z ∈ b) : a = b := by
  by_contra hne
  exact hxz (card_le_one.mp (h.joint a ha b hb hne) x (mem_inter.mpr ⟨hxa,hxb⟩)
    z (mem_inter.mpr ⟨hza,hzb⟩))

/-- A set containing the opposite endpoint and meeting each selected arm
away from its center must contain a different point for every arm. -/
private lemma star_lower {S : Fam} (h : Critical S) {x y : V} (hy : y ∈ neighbors S x)
    {U : Edge} (hyU : y ∈ U) (P : Fam) (hP : P ⊆ inc (S.erase {x,y}) x)
    (hits : ∀ b ∈ P, ∃ z ∈ b.erase x, z ∈ U) :
    P.card + 1 ≤ U.card := by
  obtain ⟨ne,he⟩ := pair_mem_of_neighbor hy
  choose! f hs hu using hits
  have valid (b : Edge) (hb : b ∈ P) :
      b ∈ S ∧ x ∈ b ∧ f b ≠ x ∧ f b ∈ b ∧ f b ≠ y := by
    obtain ⟨hb',xb⟩ := mem_filter.mp (hP hb)
    obtain ⟨nb,sb⟩ := mem_erase.mp hb'
    obtain ⟨nx,fb⟩ := mem_erase.mp (hs b hb)
    refine ⟨sb,xb,nx,fb,fun e => nb ?_⟩
    exact frame_unique h sb he ne.symm xb (e ▸ fb)
      (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
  have le : P.card ≤ (U.erase y).card := by
    apply card_le_card_of_injOn f
    · intro b hb
      exact mem_erase.mpr ⟨(valid b hb).2.2.2.2,hu b hb⟩
    · intro a ha b hb eq
      obtain ⟨sa,xa,na,fa,_⟩ := valid a ha
      obtain ⟨sb,xb,_,fb,_⟩ := valid b hb
      exact frame_unique h sa sb na fa xa (eq.symm ▸ fb) xb
  exact (Nat.add_le_add_right le 1).trans_eq (card_erase_add_one hyU)

private lemma support_load {S : Fam} (h : Critical S) {x y : V}
    (hy : y ∈ neighbors S x) {c : Edge → V} {i : V} (hi : i ∈ used (S.erase {x,y}) c y)
    (P : Fam) (hP : P ⊆ inc (S.erase {x,y}) x)
    (hHit : ∀ b ∈ P, ∃ z ∈ b.erase x, i ∈ used (S.erase {x,y}) c z) :
    P.card + 1 ≤ (support (S.erase {x,y}) c i).card := by
  refine star_lower h hy (support_iff.mpr hi) P hP ?_
  simpa only [support_iff] using hHit

private lemma hit {S : Fam} (h : Critical S) {x y : V} (hy : y ∈ neighbors S x)
    {c : Edge → V} (hp : lawful (S.erase {x,y}) c) {b : Edge} (hb : b ∈ S.erase {x,y})
    (hx : x ∈ b) {i : V} (hi : i ∈ free (S.erase {x,y}) c x)
    (hj : c b ∈ free (S.erase {x,y}) c y) :
    ∃ z ∈ b.erase x, i ∈ used (S.erase {x,y}) c z := by
  obtain ⟨_,a,ha,ca,xa,hh⟩ := pair_obstruction h hy hp hi hj
  have : a = b := used_inj hp x (mem_filter.mpr ⟨ha,xa⟩) (mem_filter.mpr ⟨hb,hx⟩) ca
  exact this ▸ hh

private lemma unique_shared {M : Fam} {c : Edge → V} {x y k : V}
    (hC : used M c x ∩ used M c y = {k}) {b : Edge} (hb : b ∈ M)
    (hx : x ∈ b) (hn : c b ≠ k) : c b ∈ free M c y := by
  refine mem_sdiff.mpr ⟨mem_univ _,fun hy => hn ?_⟩
  exact mem_singleton.mp (hC ▸ mem_inter.mpr ⟨mem_used hb hx,hy⟩)

private lemma mem_pair_other {x z w : V} (h : w ∈ ({x,z} : Edge)) (hne : w ≠ x) :
    w = z := mem_singleton.mp ((mem_insert.mp h).resolve_left hne)

private lemma split_colors {S : Fam} (h : Critical S) {x y : V} (hy : y ∈ neighbors S x)
    (hd : degree S x + degree S y = 14) {c : Edge → V}
    (hp : lawful (S.erase {x,y}) c) :
    Disjoint (used (S.erase {x,y}) c x) (used (S.erase {x,y}) c y) := by
  rw [disjoint_iff_inter_eq_empty,← card_eq_zero]
  have := palette_size h hy hp
  omega

private lemma meet_arms {S : Fam} (h : Critical S) {x y : V} (hy : y ∈ neighbors S x)
    (hd : degree S x + degree S y = 14) {c : Edge → V} (hp : lawful (S.erase {x,y}) c)
    {i : V} (hi : i ∈ used (S.erase {x,y}) c y) :
    ∀ b ∈ inc (S.erase {x,y}) x, Hits (S.erase {x,y}) c x b i := by
  have sep := disjoint_left.mp (split_colors h hy hd hp)
  intro b hb
  obtain ⟨mb,xb⟩ := mem_filter.mp hb
  exact hit h hy hp mb xb (mem_sdiff.mpr ⟨mem_univ _,fun hx => sep hx hi⟩)
    (mem_sdiff.mpr ⟨mem_univ _,sep (mem_used mb xb)⟩)

private lemma split_load {S : Fam} (h : Critical S) {x y : V} (hy : y ∈ neighbors S x)
    (hd : degree S x + degree S y = 14) {c : Edge → V} (hp : lawful (S.erase {x,y}) c)
    (i : V) (hi : i ∈ used (S.erase {x,y}) c y) :
    degree S x ≤ (support (S.erase {x,y}) c i).card := by
  rw [← erase_degree (pair_mem_of_neighbor hy).2 (mem_insert_self x {y})]
  exact support_load h hy hi _ (Subset.refl _) (meet_arms h hy hd hp hi)

/-- In the absence of common colors the two lower estimates add without
overlap. When they exhaust the volume, each color has its minimum size. -/
private lemma split_total {S : Fam} (h : Critical S) {x y : V} (hy : y ∈ neighbors S x)
    (hd : degree S x + degree S y = 14) {c : Edge → V} (hp : lawful (S.erase {x,y}) c) :
    let cost := (degree S x - 1) * degree S y + (degree S y - 1) * degree S x
    cost ≤ 82 ∧ (cost = 82 → ∀ i ∈ used (S.erase {x,y}) c y,
      (support (S.erase {x,y}) c i).card = degree S x) := by
  let M := S.erase ({x,y} : Edge)
  let A := used M c x
  let B := used M c y
  let f (i : V) := (support M c i).card
  obtain ⟨ne,e⟩ := pair_mem_of_neighbor hy
  have hA : A.card = degree S x - 1 := by
    unfold A M
    rw [card_used hp,← erase_degree e (mem_insert_self x {y}),Nat.add_sub_cancel]
  have hB : B.card = degree S y - 1 := by
    unfold B M
    rw [card_used hp,← erase_degree e (mem_insert_of_mem (mem_singleton_self y)),Nat.add_sub_cancel]
  have bound : (∑ i ∈ A, f i) + ∑ i ∈ B, f i ≤ 82 := by
    unfold f A B M
    rw [← sum_union (split_colors h hy hd hp),used_cover h hy hp,sum_support_card hp]
    have heq := add_sum_erase S (fun b => b.card) e
    rw [card_pair ne.symm] at heq
    have cap := h.volume
    omega
  have ca : ∑ _i ∈ A, degree S y = (degree S x - 1) * degree S y := by
    rw [sum_const,smul_eq_mul,hA]
  have cb : ∑ _i ∈ B, degree S x = (degree S y - 1) * degree S x := by
    rw [sum_const,smul_eq_mul,hB]
  have ax : (∑ _i ∈ A, degree S y) ≤ ∑ i ∈ A, f i := by
    have hr := split_load h (neighbor_rev hy) ((Nat.add_comm _ _).trans hd) (c := c)
    rw [pair_comm y x] at hr
    exact sum_le_sum (hr hp)
  have by' := split_load h hy hd hp
  have ay : (∑ _i ∈ B, degree S x) ≤ ∑ i ∈ B, f i := sum_le_sum by'
  dsimp only
  refine ⟨by omega,?_⟩
  intro eq i hi
  have lim : (∑ _i ∈ B, degree S x) = ∑ i ∈ B, f i := by omega
  exact ((sum_eq_sum_iff_of_le by').mp lim i hi).symm

/-- Deleting one of two purported contacts would leave every arm hit,
contradicting the sharp bound. -/
private lemma no_second_contact {S : Fam} (h : Critical S) {x y : V} (hy : y ∈ neighbors S x)
    (hd : degree S x + degree S y = 14) {c : Edge → V} (hp : lawful (S.erase {x,y}) c)
    {i : V} (hi : i ∈ used (S.erase {x,y}) c y)
    (sharp : (support (S.erase {x,y}) c i).card = degree S x)
    {X : Edge} (mX : X ∈ inc (S.erase {x,y}) x) {z w : V}
    (hz : z ∈ X) (hw : w ∈ X)
    (hzs : z ∈ support (S.erase {x,y}) c i)
    (hws : w ∈ support (S.erase {x,y}) c i) : z = w := by
  let M := S.erase ({x,y} : Edge)
  let U := support M c i
  have missing : x ∉ U := fun hx =>
    disjoint_left.mp (split_colors h hy hd hp) (support_iff.mp hx) hi
  have zx : z ≠ x := fun e => missing (e ▸ hzs)
  have wx : w ≠ x := fun e => missing (e ▸ hws)
  obtain ⟨ne,p⟩ := pair_mem_of_neighbor hy
  obtain ⟨Xm,xX⟩ := mem_filter.mp mX
  have yz : y ≠ z := fun e => (mem_erase.mp Xm).1
    (frame_unique h (mem_of_mem_erase Xm) p ne.symm xX (e.symm ▸ hz)
      (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self y)))
  by_contra zw
  have pick (b : Edge) (hb : b ∈ inc M x) : ∃ a ∈ b.erase x, a ∈ U.erase z := by
    obtain ⟨u,ub,ui⟩ := meet_arms h hy hd hp hi b hb
    by_cases e : u = z
    · obtain ⟨bm,xb⟩ := mem_filter.mp hb
      have eq := frame_unique h (mem_of_mem_erase bm) (mem_of_mem_erase Xm)
        zx (e ▸ mem_of_mem_erase ub) xb hz xX
      exact ⟨w,mem_erase.mpr ⟨wx,eq.symm ▸ hw⟩,mem_erase.mpr ⟨Ne.symm zw,hws⟩⟩
    · exact ⟨u,ub,mem_erase.mpr ⟨e,support_iff.mpr ui⟩⟩
  have sy : y ∈ U.erase z := mem_erase.mpr ⟨yz,support_iff.mpr hi⟩
  have low : degree M x + 1 ≤ (U.erase z).card :=
    star_lower h hy sy _ (Subset.refl _) pick
  have count : degree M x + 1 = degree S x := erase_degree p (mem_insert_self x {y})
  have shrink : (U.erase z).card + 1 = degree S x := (card_erase_add_one hzs).trans sharp
  omega

private lemma star_cross {S : Fam} (h : Critical S) {x y : V} (hy : y ∈ neighbors S x)
    (hd : degree S x + degree S y = 14) (hx : 1 < degree S x) :
    ∃ X ∈ inc (S.erase {x,y}) x, ∃ Y ∈ inc (S.erase {x,y}) y, (X ∩ Y).Nonempty := by
  let M := S.erase ({x,y} : Edge)
  let U := (inc M x).biUnion id
  have p := (pair_mem_of_neighbor hy).2
  have dx : degree M x + 1 = degree S x := erase_degree p (mem_insert_self x {y})
  have dy : degree M y + 1 = degree S y := erase_degree p (mem_insert_of_mem (mem_singleton_self y))
  have xu : x ∈ U := by
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (inc M x).card from show 0 < degree M x by omega)
    exact mem_biUnion.mpr ⟨b,hb,(mem_filter.mp hb).2⟩
  have pick (v : V) (b : Edge) (hb : b ∈ inc M v) : (b.erase v).Nonempty := by
    obtain ⟨bm,vb⟩ := mem_filter.mp hb
    have := (h.size _ (mem_of_mem_erase bm)).1
    have := card_erase_add_one vb
    exact card_pos.mp (by omega)
  have lo : degree M x + 1 ≤ (insert y (U.erase x)).card := by
    apply star_lower h hy (mem_insert_self _ _) (inc M x) (Subset.refl _)
    intro b hb
    obtain ⟨w,hw⟩ := pick x b hb
    exact ⟨w,hw,mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hw).1,
      mem_biUnion.mpr ⟨b,hb,mem_of_mem_erase hw⟩⟩)⟩
  by_contra absent
  have hi : degree M y + 1 ≤ (insert x (univ \ U)).card := by
    have hr := star_lower h (neighbor_rev hy) (mem_insert_self x (univ \ U))
    rw [pair_comm y x] at hr
    apply hr (inc M y) (Subset.refl _)
    intro b hb
    obtain ⟨w,hw⟩ := pick y b hb
    refine ⟨w,hw,mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _,fun e => ?_⟩)⟩
    obtain ⟨a,ha,wa⟩ := mem_biUnion.mp e
    exact absent ⟨a,ha,b,hb,w,mem_inter.mpr ⟨wa,mem_of_mem_erase hw⟩⟩
  have l := lo.trans (card_insert_le _ _)
  have r := hi.trans (card_insert_le _ _)
  have := card_erase_add_one xu
  have u := card_sdiff_add_card_eq_card (subset_univ U)
  rw [card_univ,Fintype.card_fin] at u
  omega

/-- At equality any crossing between opposite arms is the only contact
with the opposite color. The two incident blocks can exchange colors. -/
private lemma lone_meeting {S : Fam} (h : Critical S) {x y : V} (hy : y ∈ neighbors S x)
    (hd : degree S x + degree S y = 14) {c : Edge → V} (hp : lawful (S.erase {x,y}) c)
    {X Y : Edge} (mX : X ∈ inc (S.erase {x,y}) x) (mY : Y ∈ inc (S.erase {x,y}) y)
    (meet : (X ∩ Y).Nonempty) (sharp : (support (S.erase {x,y}) c (c Y)).card = degree S x) :
    ∀ b ∈ S.erase {x,y}, c b = c Y → (X ∩ b).Nonempty → b = Y := by
  obtain ⟨Y',yY⟩ := mem_filter.mp mY
  obtain ⟨z,hz⟩ := meet
  obtain ⟨zX,zY⟩ := mem_inter.mp hz
  intro b hb eq hbX
  obtain ⟨w,hw⟩ := hbX
  obtain ⟨wX,wb⟩ := mem_inter.mp hw
  have zw := no_second_contact h hy hd hp (mem_used Y' yY) sharp mX zX wX
    (support_iff.mpr (mem_used Y' zY)) (support_iff.mpr (eq ▸ mem_used hb wb))
  by_contra ne
  exact hp b hb Y Y' ne ⟨w,mem_inter.mpr ⟨wb,zw ▸ zY⟩⟩ eq

private def exchange (c : Edge → V) (X Y b : Edge) :=
  if b = X then c Y else if b = Y then c X else c b

private lemma exchange_ok {M : Fam} {c : Edge → V} (hp : lawful M c)
    {X Y : Edge} (ne : X ≠ Y) (dif : c X ≠ c Y)
    (atX : ∀ b ∈ M, c b = c Y → (X ∩ b).Nonempty → b = Y)
    (atY : ∀ b ∈ M, c b = c X → (Y ∩ b).Nonempty → b = X) :
    lawful M (exchange c X Y) := by
  let f := exchange c X Y
  have ex : f X = c Y := if_pos rfl
  have ey : f Y = c X := by simp [f,exchange,ne.symm]
  have other (b : Edge) (bx : b ≠ X) (by' : b ≠ Y) : f b = c b := by
    simp [f,exchange,bx,by']
  have safe (a b : Edge) (hb : b ∈ M) (ab : a ≠ b) (meet : (a ∩ b).Nonempty)
      (ha : a = X ∨ a = Y) : f a ≠ f b := by
    rcases ha with rfl | rfl
    · rw [ex]
      by_cases by' : b = Y
      · rw [by',ey]
        exact dif.symm
      · rw [other _ ab.symm by']
        exact fun eq => by' (atX b hb eq.symm meet)
    · rw [ey]
      by_cases bx : b = X
      · rw [bx,ex]
        exact dif
      · rw [other _ bx ab.symm]
        exact fun eq => bx (atY b hb eq.symm meet)
  intro a ha b hb ab meet
  by_cases first : a = X ∨ a = Y
  · exact safe a b hb ab meet first
  by_cases last : b = X ∨ b = Y
  · exact (safe b a ha ab.symm (by rwa [inter_comm b a]) last).symm
  push Not at first last
  change f a ≠ f b
  rw [other a first.1 first.2,other b last.1 last.2]
  exact hp a ha b hb ab meet

private lemma exchange_size {M : Fam} {c : Edge → V} {X Y : Edge}
    (hp : lawful M c) (hx : X ∈ M) (hy : Y ∈ M) (dif : c X ≠ c Y)
    (hf : lawful M (exchange c X Y)) :
    (support M (exchange c X Y) (c X)).card + X.card =
    (support M c (c X)).card + Y.card := by
  let f := exchange c X Y
  have point (b : Edge) (_hb : b ∈ M) :
      (if f b = c X then b.card else 0) + (if b = X then X.card else 0) =
      (if c b = c X then b.card else 0) + (if b = Y then Y.card else 0) := by
    have ne : X ≠ Y := fun e => dif (congrArg c e)
    by_cases bx : b = X
    · simp [bx,f,exchange,ne,dif.symm]
    by_cases by' : b = Y
    · simp [by',f,exchange,ne.symm,dif.symm]
    simp [f,exchange,bx,by']
  have eq := sum_congr rfl point
  simp only [sum_add_distrib,sum_ite_eq',if_pos hx,if_pos hy] at eq
  rw [support_card hf,support_card hp,sum_filter,sum_filter]
  exact eq

private lemma no_eight_six {S : Fam} (h : Critical S) {x y : V} (hy : y ∈ neighbors S x)
    (hx : degree S x = 8) (hy6 : degree S y = 6) : False := by
  let M := S.erase ({x,y} : Edge)
  have hd : degree S x + degree S y = 14 := by omega
  obtain ⟨c,hp⟩ := h.erase _ (pair_mem_of_neighbor hy).2
  obtain ⟨X,mX,Y,mY,hXY⟩ := star_cross h hy hd (by omega)
  obtain ⟨X',xX⟩ := mem_filter.mp mX
  obtain ⟨Y',yY⟩ := mem_filter.mp mY
  have dif : c X ≠ c Y := fun eq =>
    disjoint_left.mp (split_colors h hy hd hp) (mem_used X' xX) (eq.symm ▸ mem_used Y' yY)
  have ne : X ≠ Y := fun e => dif (congrArg c e)
  have sharpY := (split_total h hy hd hp).2 (by rw [hx,hy6]) _ (mem_used Y' yY)
  have sharpX : (support M c (c X)).card = degree S y := by
    have rev := split_total h (neighbor_rev hy) (by omega) (c := c)
    rw [pair_comm y x] at rev
    exact (rev hp).2 (by rw [hx,hy6]) _ (mem_used X' xX)
  have atX := lone_meeting h hy hd hp mX mY hXY sharpY
  have atY : ∀ b ∈ M, c b = c X → (Y ∩ b).Nonempty → b = X := by
    have rev := lone_meeting h (neighbor_rev hy) (by omega) (c := c)
    rw [pair_comm y x] at rev
    exact rev hp mY mX (by rwa [inter_comm Y X]) sharpX
  have hf := exchange_ok hp ne dif atX atY
  have eq := exchange_size hp X' Y' dif hf
  have ef : exchange c X Y Y = c X := by simp [exchange,ne.symm]
  have load := split_load h hy hd hf _ (ef ▸ mem_used (c := exchange c X Y) Y' yY)
  have xlow := (h.size X (mem_of_mem_erase X')).1
  have yhigh := (h.size Y (mem_of_mem_erase Y')).2
  dsimp [M] at sharpX
  omega

/- The shared-color strategy follows the five-high-point proof,
proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2.R1.H3.lean,
lines 196–502. Here an insufficient support singles out a recolorable block.
Applying the same support estimate to the new coloring bounds the original
common color. Counting all supports after erasing a pair leaves at most 82. -/
private def priced (M : Fam) (c : Edge → V) (x : V) (d : ℕ) : Prop :=
  ∀ i ∈ free M c x, d ≤ (support M c i).card

private lemma common_cost {S : Fam} (h : Critical S) {x y : V} (hy : y ∈ neighbors S x)
    {c : Edge → V} (hp : lawful (S.erase {x,y}) c) {k : V}
    (hk : used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k})
    {i : V} (hi : i ∈ free (S.erase {x,y}) c x) :
    let M := S.erase ({x,y} : Edge)
    degree M x ≤ (support M c i).card ∧
    ((support M c i).card ≤ degree M x →
      ∃ X ∈ M, x ∈ X ∧ c X = k ∧ ¬ Hits M c x X i) := by
  intro M
  have hiy : i ∈ used M c y := by
    have hu : i ∈ used M c x ∪ used M c y := by rw [used_cover h hy hp]; exact mem_univ _
    exact (mem_union.mp hu).resolve_left (mem_sdiff.mp hi).2
  have hmk : k ∈ used M c x ∩ used M c y := hk.symm ▸ mem_singleton_self _
  obtain ⟨X,hX,hcol⟩ := mem_image.mp (mem_inter.mp hmk).1
  obtain ⟨hXM,hxX⟩ := mem_filter.mp hX
  have forced (b : Edge) (hb : b ∈ inc M x) (hne : b ≠ X) : Hits M c x b i := by
    obtain ⟨hbM,hxb⟩ := mem_filter.mp hb
    have hc : c b ≠ k := fun hh =>
      hne (used_inj hp x (mem_coe.mpr hb) (mem_coe.mpr hX) (hh.trans hcol.symm))
    exact hit h hy hp hbM hxb hi (unique_shared hk hbM hxb hc)
  constructor
  · have low := support_load h hy hiy ((inc M x).erase X) (erase_subset _ _)
      (fun b hb => forced b (mem_of_mem_erase hb) (mem_erase.mp hb).1)
    rwa [card_erase_add_one hX] at low
  · intro hsmall
    refine ⟨X,hXM,hxX,hcol,fun hXhit => ?_⟩
    have high := support_load h hy hiy (inc M x) (Subset.rfl) (fun b hb => by
      by_cases eq : b = X
      · exact eq ▸ hXhit
      · exact forced b hb eq)
    exact (Nat.not_succ_le_self _) (high.trans hsmall)

/- A single recoloring preserves every other color support by inclusion.
For the displaced color the removed points are disjoint from its new support. -/
private lemma switch_one {M : Fam} {c : Edge → V} (hp : lawful M c)
    {X : Edge} {i : V} (hX : X ∈ M) (hi : ∀ z ∈ X, i ∈ free M c z) (hne : c X ≠ i) :
    ∃ f : Edge → V, lawful M f ∧
      (∀ b, b ≠ X → f b = c b) ∧
      (∀ j, j ≠ i → support M f j ⊆ support M c j) ∧
      Disjoint X (support M f (c X)) := by
  let f := Function.update c X i
  have fx : f X = i := Function.update_self _ _ _
  have keep (b : Edge) (hb : b ≠ X) : f b = c b := Function.update_of_ne hb _ _
  have avoid (b : Edge) (hb : b ∈ M) (h : (X ∩ b).Nonempty) : c b ≠ i := by
    obtain ⟨z,hz⟩ := h
    exact free_spec (hi z (mem_inter.mp hz).1) hb (mem_inter.mp hz).2
  refine ⟨f,?_,keep,?_,?_⟩
  · intro a ha b hb hab hab'
    by_cases ea : a = X
    · subst a
      rw [fx,keep b hab.symm]
      exact (avoid b hb hab').symm
    rw [keep a ea]
    by_cases eb : b = X
    · subst b
      rw [fx]
      rw [inter_comm] at hab'
      exact avoid a ha hab'
    rw [keep b eb]
    exact hp a ha b hb hab hab'
  · intro j hj z hz
    obtain ⟨b,hb,hc⟩ := mem_image.mp (support_iff.mp hz)
    have hbX : b ≠ X := by rintro rfl; exact hj (hc.symm.trans fx)
    exact support_iff.mpr (mem_image.mpr ⟨b,hb,(keep b hbX).symm.trans hc⟩)
  · apply disjoint_left.mpr
    intro z hz hu
    obtain ⟨b,hb,hc⟩ := mem_image.mp (support_iff.mp hu)
    have hbX : b ≠ X := by rintro rfl; exact hne (hc.symm.trans fx)
    obtain ⟨hbM,hzb⟩ := mem_filter.mp hb
    exact hp b hbM X hX hbX ⟨z,mem_inter.mpr ⟨hzb,hz⟩⟩ ((keep b hbX).symm.trans hc)

private lemma back_hit {S : Fam} (h : Critical S) {x y : V}
    (hy : y ∈ neighbors S x) {c : Edge → V} (hp : lawful (S.erase {x,y}) c)
    {b : Edge} (hb : b ∈ S.erase {x,y}) (hyb : y ∈ b)
    {j : V} (hj : j ∈ free (S.erase {x,y}) c y)
    (hc : c b ∈ free (S.erase {x,y}) c x) : Hits (S.erase {x,y}) c y b j := by
  rw [pair_comm x y] at hp hb hj hc ⊢
  exact hit h (neighbor_rev hy) hp hb hyb hj hc

private lemma common_alternative {S : Fam} (h : Critical S) {x y : V}
    (hy : y ∈ neighbors S x) (hdeg : degree S x + degree S y = 15)
    {c : Edge → V} (hp : lawful (S.erase {x,y}) c) {k : V}
    (hk : used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k}) :
    let M := S.erase ({x,y} : Edge)
    priced M c x (degree M x) ∧
    (priced M c x (degree M x + 1) ∨
     (priced M c y (degree M y + 1) ∧ degree M x + 2 ≤ (support M c k).card)) := by
  intro M
  refine ⟨fun _ hi => (common_cost h hy hp hk hi).1, ?_⟩
  by_cases paid : priced M c x (degree M x + 1)
  · exact Or.inl paid
  right
  unfold priced at paid
  push Not at paid
  obtain ⟨i,hi,low⟩ := paid
  obtain ⟨X,hX,hxX,hcol,miss⟩ := (common_cost h hy hp hk hi).2 (Nat.le_of_lt_succ low)
  have vacant (z : V) (hz : z ∈ X) : i ∈ free M c z := by
    by_cases eq : z = x
    · exact eq ▸ hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun hu => miss ⟨z,mem_erase.mpr ⟨eq,hz⟩,hu⟩⟩
  have hne : c X ≠ i := free_spec hi hX hxX
  obtain ⟨f,hf,keep,sub,dis⟩ := switch_one hp hX vacant hne
  rw [hcol] at dis
  have newfree : k ∈ free M f x :=
    mem_sdiff.mpr ⟨mem_univ _,fun hu => disjoint_left.mp dis hxX (support_iff.mpr hu)⟩
  have sep : y ∉ X := by
    intro hyX
    obtain ⟨hyx,he⟩ := pair_mem_of_neighbor hy
    exact (mem_erase.mp hX).1 (frame_unique h (mem_of_mem_erase hX) he hyx.symm
      hxX hyX (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)))
  constructor
  · intro j hj
    have hcov := used_cover h hy hp
    have hjx : j ∈ used M c x :=
      (mem_union.mp (hcov.symm ▸ mem_univ j)).resolve_right (mem_sdiff.mp hj).2
    have hji : j ≠ i := fun eq => (mem_sdiff.mp hi).2 (eq ▸ hjx)
    have hjf : j ∈ free M f y := mem_sdiff.mpr ⟨mem_univ _,fun hu =>
      (mem_sdiff.mp hj).2 (support_iff.mp (sub j hji (support_iff.mpr hu)))⟩
    have all (b : Edge) (hb : b ∈ inc M y) : Hits M c y b j := by
      obtain ⟨hbM,hyb⟩ := mem_filter.mp hb
      have hbX : b ≠ X := fun eq => sep (eq ▸ hyb)
      by_cases eq : c b = k
      · have hbf : f b ∈ free M f x := by rw [keep b hbX,eq]; exact newfree
        obtain ⟨z,hz,hzj⟩ := back_hit h hy hf hbM hyb hjf hbf
        exact ⟨z,hz,support_iff.mp (sub j hji (support_iff.mpr hzj))⟩
      · have hbfree := unique_shared (show used M c y ∩ used M c x = {k} by
          rw [inter_comm]; exact hk) hbM hyb eq
        exact back_hit h hy hp hbM hyb hj hbfree
    have aux := support_load h (neighbor_rev hy) (c := c) (i := j)
      (by rw [pair_comm y x]; exact hjx) (inc M y) (by rw [pair_comm y x])
      (by rw [pair_comm y x]; exact all)
    rw [pair_comm y x] at aux
    exact aux
  · obtain ⟨k',hk'⟩ := one_shared h hy hdeg hf
    have price : degree M x ≤ (support M f k).card := (common_cost h hy hf hk' newfree).1
    have hold : X ⊆ support M c k := fun z hz => support_iff.mpr (hcol ▸ mem_used hX hz)
    have sum := card_le_card (union_subset hold (sub k (hcol ▸ hne)))
    rw [card_union_of_disjoint dis] at sum
    change X.card + (support M f k).card ≤ (support M c k).card at sum
    have hxsize := (h.size X (mem_of_mem_erase hX)).1
    omega

private lemma common_budget {S : Fam} (h : Critical S) {x y : V}
    (hy : y ∈ neighbors S x) {c : Edge → V} (hp : lawful (S.erase {x,y}) c)
    {k : V} (hk : used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k})
    {a b : ℕ} (ha : priced (S.erase {x,y}) c x a) (hb : priced (S.erase {x,y}) c y b) :
    let M := S.erase ({x,y} : Edge)
    (free M c x).card * a + (free M c y).card * b + (support M c k).card ≤ 82 := by
  intro M
  let A := free M c x
  let B := free M c y
  have cov := used_cover h hy hp
  have dis : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro j hj hj'
    exact (mem_union.mp (cov.symm ▸ mem_univ j)).elim
      (mem_sdiff.mp hj).2 (mem_sdiff.mp hj').2
  have mk : k ∈ used M c x ∩ used M c y := hk.symm ▸ mem_singleton_self _
  have out : k ∉ A ∪ B := by
    intro hin
    rcases mem_union.mp hin with u | u
    · exact (mem_sdiff.mp u).2 (mem_inter.mp mk).1
    · exact (mem_sdiff.mp u).2 (mem_inter.mp mk).2
  have cap : (∑ j ∈ insert k (A ∪ B), (support M c j).card) ≤
      ∑ j : V, (support M c j).card := sum_le_sum_of_subset (subset_univ _)
  rw [sum_insert out, sum_union dis, sum_support_card hp] at cap
  have Apaid := sum_le_sum (s := A) (fun j hj => ha j hj)
  have Bpaid := sum_le_sum (s := B) (fun j hj => hb j hj)
  rw [sum_const,smul_eq_mul] at Apaid Bpaid
  obtain ⟨hyx,he⟩ := pair_mem_of_neighbor hy
  have size := add_sum_erase S (fun e => e.card) he
  rw [card_pair hyx.symm] at size
  have tot : 2 + ∑ e ∈ M, e.card ≤ 84 := size.trans_le h.volume
  change A.card * a + B.card * b + (support M c k).card ≤ 82
  rw [add_comm]
  exact (Nat.add_le_add_left (Nat.add_le_add Apaid Bpaid) _).trans
    (cap.trans (show (∑ e ∈ M, e.card) ≤ 82 by omega))

private theorem no_eight_seven {S : Fam} (h : Critical S) {x y : V}
    (hy : y ∈ neighbors S x) (hx : degree S x = 8) (hy7 : degree S y = 7) : False := by
  let M := S.erase ({x,y} : Edge)
  have he := (pair_mem_of_neighbor hy).2
  obtain ⟨c,hp⟩ := h.erase _ he
  have sum : degree S x + degree S y = 15 := by omega
  obtain ⟨k,hk⟩ := one_shared h hy sum hp
  have mk : k ∈ used M c x ∩ used M c y := hk.symm ▸ mem_singleton_self _
  have pos : 0 < (support M c k).card :=
    card_pos.mpr ⟨x,support_iff.mpr (mem_inter.mp mk).1⟩
  have dx : degree M x = 7 := Nat.succ.inj
    ((erase_degree he (mem_insert_self _ _)).trans hx)
  have dy : degree M y = 6 := Nat.succ.inj
    ((erase_degree he (mem_insert_of_mem (mem_singleton_self y))).trans hy7)
  have fx : (free M c x).card = 5 := by
    have : (free M c x).card + degree M x = 12 := free_size hp x
    omega
  have fy : (free M c y).card = 6 := by
    have : (free M c y).card + degree M y = 12 := free_size hp y
    omega
  have pay {a b : ℕ} (ha : priced M c x a) (hb : priced M c y b) :
      5*a + 6*b + (support M c k).card ≤ 82 := by
    rw [← fx,← fy]
    exact common_budget h hy hp hk ha hb
  obtain ⟨weakX,strongX⟩ := common_alternative h hy sum hp hk
  have rev := common_alternative h (neighbor_rev hy) (by omega) (c := c)
    (by rwa [pair_comm y x]) (k := k) (by rw [pair_comm y x,inter_comm]; exact hk)
  rw [pair_comm y x] at rev
  obtain ⟨weakY,strongY⟩ := rev
  change priced M c x (degree M x) at weakX
  change priced M c y (degree M y) at weakY
  change priced M c x (degree M x + 1) ∨
    priced M c y (degree M y + 1) ∧ degree M x + 2 ≤ (support M c k).card at strongX
  change priced M c y (degree M y + 1) ∨
    priced M c x (degree M x + 1) ∧ degree M y + 2 ≤ (support M c k).card at strongY
  rcases strongX with highX | ⟨highY,largeK⟩
  · rcases strongY with highY | ⟨_,largeK⟩
    · have := pay highX highY
      omega
    · have := pay highX weakY
      omega
  · have := pay weakX highY
    omega

private theorem spokes {S : Fam} (h : Critical S) (x y : V) (hne : x ≠ y)
    (he : ({x,y} : Edge) ∈ S) :
    14 ≤ degree S x + degree S y ∧
    (degree S x ≤ 8 → degree S y ≤ 8 → degree S x = 8 ∧ degree S y = 8) := by
  have hy : y ∈ neighbors S x := mem_filter.mpr ⟨mem_univ _,hne.symm,he⟩
  obtain ⟨c,hc⟩ := h.erase _ he
  have bound := palette_size h hy hc
  refine ⟨by omega,?_⟩
  intro dx dy
  have no77 (ax : degree S x = 7) (ay : degree S y = 7) : False := by
    have vol := (split_total h hy (by omega) hc).1
    rw [ax,ay] at vol
    exact (by decide : ¬ (7 - 1) * 7 + (7 - 1) * 7 ≤ 82) vol
  rcases (show degree S x = 8 ∨ degree S x = 7 ∨ degree S x = 6 by omega) with ax | ax | ax
  · rcases (show degree S y = 8 ∨ degree S y = 7 ∨ degree S y = 6 by omega) with ay | ay | ay
    · exact ⟨ax,ay⟩
    · exact (no_eight_seven h hy ax ay).elim
    · exact (no_eight_six h hy ax ay).elim
  · by_cases ay : degree S y = 7
    · exact (no77 ax ay).elim
    · exact (no_eight_seven h (neighbor_rev hy) (by omega) ax).elim
  · exact (no_eight_six h (neighbor_rev hy) (by omega) ax).elim

/- Double count the incidences of the pairs with the high vertices. A pair contributes
   once for meeting the high set and once more for being contained in it. Local point
   counts use the partition into blocks through a point as in the parent reduction. -/
namespace Census

private theorem incidence (F : Fam) (H : Edge) :
    ∑ x ∈ H, degree F x = ∑ b ∈ F, (b ∩ H).card := by
  simp only [degree, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← card_filter]
  congr 1
  ext x
  simp [and_comm]

private theorem upper {H : Edge} {f : V → ℕ} {k : ℕ}
    (h : ∀ x ∈ H, f x ≤ k) :
    (∑ x ∈ H, f x) ≤ H.card * k ∧
    (H.card * k ≤ (∑ x ∈ H, f x) → ∀ x ∈ H, f x = k) := by
  have hh := sum_le_sum (g := fun _ => k) h
  rw [sum_const, smul_eq_mul] at hh
  refine ⟨hh, fun hs => (sum_eq_sum_iff_of_le (g := fun _ => k) h).mp ?_⟩
  rw [sum_const, smul_eq_mul]
  exact le_antisymm hh hs

private theorem degu {F G : Fam} (h : Disjoint F G) (x : V) :
    degree (F ∪ G) x = degree F x + degree G x := by
  rw [degree, filter_union, card_union_of_disjoint
    (h.mono (filter_subset _ _) (filter_subset _ _))]
  rfl

private theorem degm {F G : Fam} (h : F ⊆ G) (x : V) : degree F x ≤ degree G x :=
  card_le_card (filter_subset_filter _ h)

private theorem join_count {L K : Fam} (h : Full L K) (H : Edge) (x : V) :
    ∑ b ∈ L.filter (fun b => x ∈ b), ((b ∩ H).erase x).card = (H.erase x).card := by
  have eq : (L.filter (fun b => x ∈ b)).biUnion (fun b => (b ∩ H).erase x) = H.erase x := by
    ext y
    simp only [mem_biUnion, mem_filter, mem_erase, mem_inter]
    constructor
    · rintro ⟨_, _, hne, _, hy⟩
      exact ⟨hne, hy⟩
    · rintro ⟨hne, hy⟩
      obtain ⟨b,hb,hx,hby⟩ := h.cover x y hne.symm
      exact ⟨b, ⟨hb,hx⟩, hne, hby, hy⟩
  rw [← eq]
  symm
  apply card_biUnion
  intro a ha b hb hne
  rw [Function.onFun, Finset.disjoint_left]
  intro y hya hyb
  obtain ⟨ha,hxa⟩ := mem_filter.mp (mem_coe.mp ha)
  obtain ⟨hb,hxb⟩ := mem_filter.mp (mem_coe.mp hb)
  obtain ⟨hyx,hay⟩ := mem_erase.mp hya
  have hby := (mem_erase.mp hyb).2
  exact hyx (card_le_one_iff.mp (h.joint a ha b hb hne)
    (mem_inter.mpr ⟨(mem_inter.mp hay).1, (mem_inter.mp hby).1⟩)
    (mem_inter.mpr ⟨hxa,hxb⟩))

private theorem ray_bound {L K Y : Fam} (h : Full L K) (H : Edge) (x : V) (sub : Y ⊆ L)
    (hit : ∀ b ∈ Y, x ∈ b → ((b ∩ H).erase x).Nonempty) :
    degree Y x ≤ (H.erase x).card := by
  calc
    degree Y x = ∑ _b ∈ Y.filter (fun b => x ∈ b), 1 := by simp [degree]
    _ ≤ ∑ b ∈ Y.filter (fun b => x ∈ b), ((b ∩ H).erase x).card := by
      refine sum_le_sum fun b hb => ?_
      obtain ⟨hb,hx⟩ := mem_filter.mp hb
      exact card_pos.mpr (hit b hb hx)
    _ ≤ ∑ b ∈ L.filter (fun b => x ∈ b), ((b ∩ H).erase x).card := by
      exact sum_le_sum_of_subset (filter_subset_filter _ sub)
    _ = _ := join_count h H x

private theorem split_all {L K : Fam} (h : Full L K) :
    K ⊆ L ∧ (∀ b ∈ K, b.card = 3) ∧ Disjoint (singles L) K ∧ singles L ∪ K = L ∧
    (singles L).card = 18 := by
  have hk : K ⊆ L := by rw [h.big]; exact filter_subset _ _
  have tri : ∀ b ∈ K, b.card = 3 := by
    intro b hb
    have hhi := (h.size b (hk hb)).2
    rw [h.big] at hb
    exact le_antisymm hhi (mem_filter.mp hb).2
  have hd : Disjoint (singles L) K := by
    rw [Finset.disjoint_left]
    intro b hb hb'
    have := (mem_filter.mp hb).2
    have := tri b hb'
    omega
  have eq : singles L ∪ K = L := by
    rw [h.big]
    ext b
    simp only [mem_union, singles, large, mem_filter]
    have := h.size b
    grind
  refine ⟨hk,tri,hd,eq,?_⟩
  have cnt := card_union_of_disjoint hd
  rw [eq, h.total, h.count] at cnt
  omega

private theorem local_count {L K : Fam} (h : Full L K) (x : V) :
    degree (singles L) x + 2 * degree K x = 11 ∧
    degree L x + degree K x = 11 ∧ degree L x ≤ 10 ∧ degree K x ≤ 5 := by
  obtain ⟨_,tri,hd,eq,_⟩ := split_all h
  have u := degu hd x
  rw [eq] at u
  have ht := join_count h univ x
  rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at ht
  have tot : degree (singles L) x + 2 * degree K x = 11 := by
    have eq1 : L.filter (fun b => x ∈ b) =
        (singles L).filter (fun b => x ∈ b) ∪ K.filter (fun b => x ∈ b) := by
      rw [← filter_union, eq]
    rw [eq1, sum_union (hd.mono (filter_subset _ _) (filter_subset _ _))] at ht
    have pt : ∀ b ∈ (singles L).filter (fun b => x ∈ b), ((b ∩ univ).erase x).card = 1 := by
      intro b hb
      obtain ⟨hb,hx⟩ := mem_filter.mp hb
      rw [inter_univ, card_erase_of_mem hx, (mem_filter.mp hb).2]
    have kt : ∀ b ∈ K.filter (fun b => x ∈ b), ((b ∩ univ).erase x).card = 2 := by
      intro b hb
      obtain ⟨hb,hx⟩ := mem_filter.mp hb
      rw [inter_univ, card_erase_of_mem hx, tri b hb]
    rw [sum_congr rfl pt, sum_congr rfl kt, sum_const, sum_const, smul_eq_mul,
      smul_eq_mul, mul_one, mul_comm _ 2] at ht
    exact ht
  have full : K.biUnion id = univ :=
    (card_eq_iff_eq_univ _).mp (by rw [h.full, Fintype.card_fin])
  obtain ⟨b,hb,hx⟩ := mem_biUnion.mp (show x ∈ K.biUnion id by rw [full]; exact mem_univ _)
  have hk : 0 < degree K x := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb,hx⟩⟩
  omega

private theorem mass_bound {L K : Fam} (h : Full L K) (H : Edge) :
    48 ≤ (∑ x ∈ H, degree K x) + (12 - H.card) * 5 := by
  obtain ⟨_,tri,_,_,_⟩ := split_all h
  have s : ∑ x : V, degree K x = 48 := by
    rw [incidence]
    simp only [inter_univ]
    rw [sum_congr rfl tri, sum_const, smul_eq_mul, h.count]
  have b := (upper (H := univ \ H) (fun x _ => (local_count h x).2.2.2)).1
  rw [card_sdiff_of_subset (subset_univ H), card_univ, Fintype.card_fin] at b
  have u := sum_sdiff (f := degree K) (subset_univ H)
  rw [s] at u
  omega

private def inner (L : Fam) (H : Edge) := (singles L).filter fun b => b ⊆ H

private theorem innersub (L : Fam) (H : Edge) : inner L H ⊆ H.powersetCard 2 := by
  intro b hb
  obtain ⟨hb,hsub⟩ := mem_filter.mp hb
  exact mem_powersetCard.mpr ⟨hsub,(mem_filter.mp hb).2⟩

private theorem pair_mass (L : Fam) (H : Edge) :
    ∑ x ∈ H, degree (singles L) x = (tags (singles L) H).card + (inner L H).card := by
  rw [incidence, tags, inner, card_filter, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  have hb2 : b.card = 2 := (mem_filter.mp hb).2
  by_cases hsub : b ⊆ H
  · have hpos : (b ∩ H).Nonempty := by rw [inter_eq_left.mpr hsub]; exact card_pos.mp (by omega)
    rw [if_pos hpos, if_pos hsub, inter_eq_left.mpr hsub, hb2]
  · have hlt : (b ∩ H).card < b.card := by
      by_contra! hn
      exact hsub (inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left hn))
    rw [if_neg hsub]
    split
    · next h => have := card_pos.mpr h; omega
    · next h => have := mt card_pos.mp h; omega

private theorem inner_mass (L : Fam) (H : Edge) :
    ∑ x ∈ H, degree (inner L H) x = (inner L H).card * 2 := by
  rw [incidence]
  have t : ∀ b ∈ inner L H, (b ∩ H).card = 2 := by
    intro b hb
    obtain ⟨hb,hs⟩ := mem_filter.mp hb
    rw [inter_eq_left.mpr hs, (mem_filter.mp hb).2]
  rw [sum_congr rfl t, sum_const, smul_eq_mul]

private theorem triangle_limit {L K : Fam} (h : Full L K) (H : Edge)
    (hs : H.card.choose 2 ≤ (inner L H).card) :
    ∀ b ∈ K, (b ∩ H).card ≤ 1 := by
  have eq : inner L H = H.powersetCard 2 :=
    eq_of_subset_of_card_le (innersub L H) (by rw [card_powersetCard]; exact hs)
  obtain ⟨hk, tri, hd, _, _⟩ := split_all h
  intro b hb
  apply card_le_one_iff.mpr
  intro x y hx hy
  by_contra hne
  have hm : ({x,y} : Edge) ∈ inner L H := by
    rw [eq, mem_powersetCard]
    refine ⟨?_, card_pair hne⟩
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact (mem_inter.mp hx).2
    · exact (mem_inter.mp hy).2
  have hp := (mem_filter.mp hm).1
  have hn : ({x,y} : Edge) ≠ b := by
    intro he
    exact Finset.disjoint_left.mp hd (he ▸ hp) hb
  have hi := h.joint {x,y} (mem_filter.mp hp).1 b (hk hb) hn
  exact hne (card_le_one_iff.mp hi
    (mem_inter.mpr ⟨by simp, (mem_inter.mp hx).1⟩)
    (mem_inter.mpr ⟨by simp, (mem_inter.mp hy).1⟩))

private theorem inner_limit {L K : Fam} (h : Full L K) (H : Edge) {x : V} (hx : x ∈ H) :
    degree (inner L H) x ≤ H.card - 1 := by
  rw [← card_erase_of_mem hx]
  refine ray_bound h H x ((filter_subset _ _).trans (filter_subset _ _)) ?_
  intro b hb hxb
  obtain ⟨hb,hs⟩ := mem_filter.mp hb
  rw [inter_eq_left.mpr hs]
  apply card_pos.mp
  rw [card_erase_of_mem hxb, (mem_filter.mp hb).2]
  decide

private theorem low_touch {L K : Fam} (h : Full L K) (H : Edge)
    (hc : H.card = 3) (ht : (tags (singles L) H).card = 18) :
    ∀ v ∉ H, degree (tags K H) v ≤ 2 := by
  obtain ⟨hk,_,hd,_,hp⟩ := split_all h
  have hits : tags (singles L) H = singles L :=
    eq_of_subset_of_card_le (filter_subset _ _) (le_of_eq (hp.trans ht.symm))
  intro v hv
  have sub : singles L ∪ tags K H ⊆ L :=
    union_subset (filter_subset _ _) ((filter_subset _ _).trans hk)
  have n := ray_bound h H v sub (by
    intro b hb _
    have hb' : (b ∩ H).Nonempty := by
      rcases mem_union.mp hb with hb|hb
      · rw [← hits] at hb; exact (mem_filter.mp hb).2
      · exact (mem_filter.mp hb).2
    rw [erase_eq_of_notMem (fun hvm => hv (mem_inter.mp hvm).2)]
    exact hb')
  rw [degu (G := tags K H) (hd.mono_right (filter_subset _ _)), erase_eq_of_notMem hv, hc] at n
  have := (local_count h v).1
  omega

private theorem eight_inner {L K S : Fam} (h : Full L K) (sub : S ⊆ L)
    (rule : ∀ a b : V, a ≠ b → ({a,b} : Edge) ∈ S →
      (degree S a ≤ 8 → degree S b ≤ 8 → degree S a = 8 ∧ degree S b = 8))
    {x : V} (hx : degree S x = 8) : 5 ≤ degree (inner L (highs S)) x := by
  obtain ⟨_,_,hd,_,_⟩ := split_all h
  have ud : Disjoint (inner L (highs S)) K := hd.mono_left (filter_subset _ _)
  have s : degree S x ≤ degree (inner L (highs S) ∪ K) x := by
    apply card_le_card
    intro e he
    obtain ⟨he,hx'⟩ := mem_filter.mp he
    have hL := sub he
    refine mem_filter.mpr ⟨mem_union.mpr ?_, hx'⟩
    by_cases h3 : 3 ≤ e.card
    · right; rw [h.big]; exact mem_filter.mpr ⟨hL,h3⟩
    left
    have h2 : e.card = 2 := by have := h.size e hL; omega
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hL,h2⟩, ?_⟩
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp h2
    have hp := rule a b hab he
    simp only [mem_insert, mem_singleton] at hx'
    have hhi : 8 ≤ degree S a ∧ 8 ≤ degree S b := by
      rcases hx' with rfl|rfl <;> omega
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact mem_filter.mpr ⟨mem_univ _,hhi.1⟩
    · exact mem_filter.mpr ⟨mem_univ _,hhi.2⟩
  rw [degu ud] at s
  have := degm sub x
  have := (local_count h x).2.1
  omega

private theorem no_eight {L K S : Fam} (h : Full L K) (sub : S ⊆ L)
    (rule : ∀ a b : V, a ≠ b → ({a,b} : Edge) ∈ S →
      (degree S a ≤ 8 → degree S b ≤ 8 → degree S a = 8 ∧ degree S b = 8)) :
    ∀ x ∈ highs S, 9 ≤ degree S x := by
  let H := highs S
  have hmax : ∀ x ∈ H, degree K x ≤ 3 := by
    intro x hx
    have hh : 8 ≤ degree S x := (mem_filter.mp hx).2
    have := degm sub x
    have := (local_count h x).2.1
    omega
  obtain ⟨le,eq⟩ := upper hmax
  have mass := mass_bound h H
  intro x hx
  by_contra! hs
  have hlo : 8 ≤ degree S x := (mem_filter.mp hx).2
  have hmin : 5 ≤ degree (inner L H) x := eight_inner h sub rule (by omega)
  have hlim := inner_limit h H hx
  have hu : H.card ≤ 12 := by simpa [V] using card_le_univ H
  have hn : H.card = 6 := by omega
  have hsat := eq (by omega)
  have ll : ∀ y ∈ H, 5 ≤ degree (inner L H) y := by
    intro y hy
    have hhi : 8 ≤ degree S y := (mem_filter.mp hy).2
    have := hsat y hy
    have := degm sub y
    have := (local_count h y).2.1
    exact eight_inner h sub rule (by omega)
  have lbs := sum_le_sum (f := fun _ => 5) ll
  rw [sum_const, smul_eq_mul, hn, inner_mass] at lbs
  have l3 := triangle_limit h H (by rw [hn]; norm_num [Nat.choose]; omega)
  have s := sum_le_sum (g := fun _ => 1) l3
  rw [← incidence, sum_const, smul_eq_mul, h.count] at s
  omega

private theorem saturated {L K : Fam} (h : Full L K) (H : Edge)
    (low : ∀ x ∈ H, degree K x ≤ 2) :
    H.card ≤ 3 ∧
    (H.card = 3 → ∀ b ∈ K, (b ∩ H).card ≤ 1) ∧
    (H.card = 3 → ∀ x ∈ H, degree K x = 2) ∧
    (H.card = 3 → ∀ v ∉ H, degree (tags K H) v ≤ 2) := by
  have sum : (tags (singles L) H).card + (inner L H).card +
      2 * (∑ x ∈ H, degree K x) = H.card * 11 := by
    rw [← pair_mass, mul_sum, ← sum_add_distrib]
    refine (sum_congr rfl (g := fun _ => 11) (fun x _ => (local_count h x).1)).trans ?_
    rw [sum_const, smul_eq_mul]
  have ti : (inner L H).card ≤ H.card.choose 2 := by
    simpa only [card_powersetCard] using card_le_card (innersub L H)
  have tp : (tags (singles L) H).card ≤ 18 :=
    (card_le_card (show tags (singles L) H ⊆ singles L from filter_subset _ _)).trans_eq
      (split_all h).2.2.2.2
  obtain ⟨le,eq⟩ := upper low
  have mass := mass_bound h H
  have hu : H.card ≤ 12 := by simpa [V] using card_le_univ H
  have few : H.card ≤ 3 := by
    by_contra! hn
    have he : H.card = 4 := by omega
    rw [he, show (4 : ℕ).choose 2 = 6 by decide] at ti
    omega
  refine ⟨few, ?_, ?_, ?_⟩
  · intro hc
    apply triangle_limit h H
    rw [hc, show (3 : ℕ).choose 2 = 3 by decide]
    omega
  · intro hc
    rw [hc, show (3 : ℕ).choose 2 = 3 by decide] at ti
    exact eq (by omega)
  · intro hc
    rw [hc, show (3 : ℕ).choose 2 = 3 by decide] at ti
    exact low_touch h H hc (by omega)

end Census
private theorem structure_points {L K S : Fam} (h : Full L K) (sub : S ⊆ L)
    (spokes : ∀ x y : V, x ≠ y → ({x,y} : Edge) ∈ S →
      14 ≤ degree S x + degree S y ∧
      (degree S x ≤ 8 → degree S y ≤ 8 → degree S x = 8 ∧ degree S y = 8)) :
    Shape K (highs S) ∧
    (∀ e ∈ S, e.card = 2 → (e ∩ highs S).Nonempty) ∧
    (∀ x, degree L x ≤ 10 ∧ degree L x + degree K x ≤ 11) ∧
    ((highs S).card = 3 → ∀ x ∈ highs S, degree L x = 9) := by
  have rule := fun a b hab he => (spokes a b hab he).2
  obtain ⟨subK,tri,_,_,_⟩ := Census.split_all h
  have busy : ∀ x ∈ highs S, degree K x ≤ 2 := by
    intro x hx
    have := Census.no_eight h sub rule x hx
    have := Census.degm sub x
    have := (Census.local_count h x).2.1
    omega
  obtain ⟨few,one,two,touch⟩ := Census.saturated h (highs S) busy
  refine ⟨⟨h.count,fun a ha b hb hn => h.joint a (subK ha) b (subK hb) hn,tri,
    fun v => (Census.local_count h v).2.2.2, few,busy,one,two,touch⟩,?_,?_,?_⟩
  · intro e he h2
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h2
    by_cases hx : 8 ≤ degree S x
    · exact ⟨x,mem_inter.mpr ⟨by simp,mem_filter.mpr ⟨mem_univ _,hx⟩⟩⟩
    have hy : 8 ≤ degree S y := by
      have := rule x y hxy he
      omega
    exact ⟨y,mem_inter.mpr ⟨by simp,mem_filter.mpr ⟨mem_univ _,hy⟩⟩⟩
  · intro x
    exact ⟨(Census.local_count h x).2.2.1,(Census.local_count h x).2.1.le⟩
  · intro n x hx
    have := two n x hx
    have := (Census.local_count h x).2.1
    omega

/- PR 278827 gives a stronger bound of seven on an intersecting subfamily.
Here it suffices to find a disjoint pair in ten triples. Each point has
degree at most five, so a triple avoiding it exists. The triples through
that point must meet the avoiding triple in different points. -/
private theorem pal_pair {K T : Fam} {H : Edge} (s : Shape K H) (sub : T ⊆ K)
    (many : 10 ≤ T.card) : ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ Disjoint a b := by
  by_contra bad
  have cross (a : Edge) (ha : a ∈ T) (b : Edge) (hb : b ∈ T) : (a ∩ b).Nonempty := by
    by_cases eq : a = b
    · subst b
      rw [inter_self]
      exact card_pos.mp (by rw [s.tri a (sub ha)]; decide)
    by_contra no
    exact bad ⟨a,ha,b,hb,eq,disjoint_left.mpr fun x hx hy => no ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩⟩
  have bound (x : V) : degree T x ≤ 3 := by
    have n := s.bound x
    unfold degree at n
    obtain ⟨b,hb,hm⟩ := exists_mem_notMem_of_card_lt_card (show
      (K.filter fun c => x ∈ c).card < T.card from lt_of_le_of_lt n (by omega))
    have hx : x ∉ b := fun hx => hm (mem_filter.mpr ⟨sub hb,hx⟩)
    let A := T.filter fun a => x ∈ a
    have within : A ⊆ b.biUnion (fun y => A.filter fun a => y ∈ a) := by
      intro a ha
      obtain ⟨y,hy⟩ := cross b hb a (mem_filter.mp ha).1
      exact mem_biUnion.mpr ⟨y,(mem_inter.mp hy).1,mem_filter.mpr ⟨ha,(mem_inter.mp hy).2⟩⟩
    have small (y : V) (hy : y ∈ b) : (A.filter fun a => y ∈ a).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha c hc
      obtain ⟨ha,ya⟩ := mem_filter.mp ha
      obtain ⟨hc,yc⟩ := mem_filter.mp hc
      obtain ⟨ha,xa⟩ := mem_filter.mp ha
      obtain ⟨hc,xc⟩ := mem_filter.mp hc
      by_contra ne
      have := card_le_one.mp (s.joint a (sub ha) c (sub hc) ne)
        x (mem_inter.mpr ⟨xa,xc⟩) y (mem_inter.mpr ⟨ya,yc⟩)
      exact hx (this.symm ▸ hy)
    calc
      degree T x = A.card := rfl
      _ ≤ _ := card_le_card within
      _ ≤ b.card * 1 := card_biUnion_le_card_mul _ _ _ small
      _ = 3 := by rw [s.tri _ (sub hb)]
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
  have cover : T ⊆ a.biUnion (fun x => T.filter fun b => x ∈ b) := by
    intro b hb
    obtain ⟨x,hx⟩ := cross a ha b hb
    exact mem_biUnion.mpr ⟨x,(mem_inter.mp hx).1,mem_filter.mpr ⟨hb,(mem_inter.mp hx).2⟩⟩
  have h : T.card ≤ a.card * 3 :=
    (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ (fun x _ => bound x))
  rw [s.tri _ (sub ha)] at h
  omega

private def pal_rest (T : Fam) (a b : Edge) := (T.erase a).erase b

private theorem pal_mem {T : Fam} {a b e : Edge} :
    e ∈ pal_rest T a b ↔ e ≠ b ∧ e ≠ a ∧ e ∈ T := by
  simp only [pal_rest,mem_erase]

private theorem pal_sub (T : Fam) (a b : Edge) : pal_rest T a b ⊆ T :=
  fun _ h => (pal_mem.mp h).2.2

private theorem pal_count {T : Fam} {a b : Edge} (ha : a ∈ T) (hb : b ∈ T) (ne : a ≠ b) :
    (pal_rest T a b).card + 2 = T.card := by
  have h := card_erase_add_one (mem_erase.mpr ⟨ne.symm,hb⟩ : b ∈ T.erase a)
  have k := card_erase_add_one ha
  unfold pal_rest
  omega

private theorem pal_six {K : Fam} {H : Edge} (s : Shape K H) (three : H.card = 3) :
    (tags K H).card = 6 := by
  let T := tags K H
  let R (x : V) := K.filter fun b => x ∈ b
  have card : T.card = 6 := by
    have eq : T = H.biUnion R := by
      ext a
      constructor
      · intro ha
        obtain ⟨ha,x,hx⟩ := mem_filter.mp ha
        exact mem_biUnion.mpr ⟨x,(mem_inter.mp hx).2,mem_filter.mpr ⟨ha,(mem_inter.mp hx).1⟩⟩
      · intro ha
        obtain ⟨x,hx,hy⟩ := mem_biUnion.mp ha
        exact mem_filter.mpr ⟨(mem_filter.mp hy).1,x,mem_inter.mpr ⟨(mem_filter.mp hy).2,hx⟩⟩
    have dj : (↑H : Set V).PairwiseDisjoint R := by
      intro x hx y hy hne
      apply disjoint_left.mpr
      intro a ha hb
      obtain ⟨ha,xa⟩ := mem_filter.mp ha
      exact hne (card_le_one.mp (s.one three a ha) x (mem_inter.mpr ⟨xa,hx⟩)
        y (mem_inter.mpr ⟨(mem_filter.mp hb).2,hy⟩))
    rw [eq,card_biUnion dj,sum_congr rfl (show ∀ x ∈ H, (R x).card = 2 from s.two three),
      sum_const,smul_eq_mul,three]
  exact card

private theorem pal_tags {K : Fam} {H : Edge} (s : Shape K H) (three : H.card = 3) :
    ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ Disjoint a b ∧ (a ∩ H).Nonempty ∧
      (b ∩ H).Nonempty ∧ ∃ z ∈ H, z ∉ a ∧ z ∉ b := by
  let T := tags K H
  let R (x : V) := K.filter fun b => x ∈ b
  have card : T.card = 6 := pal_six s three
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨ak,atg⟩ := mem_filter.mp ha
  have low (x : V) (hx : x ∈ a) : degree (T.erase a) x ≤ 1 := by
    have h : degree T x ≤ 2 := by
      by_cases ht : x ∈ H
      · exact (card_le_card (show (T.filter (fun b => x ∈ b)) ⊆ R x from
          filter_subset_filter _ (filter_subset _ _))).trans (s.busy x ht)
      exact s.touch three x ht
    have t := card_erase_add_one (mem_filter.mpr ⟨ha,hx⟩ : a ∈ T.filter fun e => x ∈ e)
    unfold degree at h ⊢
    rw [filter_erase]
    omega
  have bound := card_biUnion_le_card_mul a (fun x => (T.erase a).filter fun e => x ∈ e) 1 low
  rw [s.tri _ ak] at bound
  obtain ⟨b,hb,miss⟩ := exists_mem_notMem_of_card_lt_card
    (bound.trans_lt (show 3*1 < (T.erase a).card by rw [card_erase_of_mem ha,card]; decide))
  obtain ⟨ba,bt⟩ := mem_erase.mp hb
  obtain ⟨bk,btg⟩ := mem_filter.mp bt
  have dis : Disjoint a b := disjoint_left.mpr fun x hx hy =>
    miss (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hb,hy⟩⟩)
  have bound' := card_union_le (a ∩ H) (b ∩ H)
  have := s.one three a ak
  have := s.one three b bk
  obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ((a ∩ H) ∪ (b ∩ H)).card < H.card by omega)
  exact ⟨a,ak,b,bk,ba.symm,dis,atg,btg,z,hz,
    fun ha => hn (mem_union.mpr (.inl (mem_inter.mpr ⟨ha,hz⟩))),
    fun hb => hn (mem_union.mpr (.inr (mem_inter.mpr ⟨hb,hz⟩)))⟩

private theorem pal_partner {K A : Fam} {H : Edge} (s : Shape K H) (sub : A ⊆ K)
    (many : 9 ≤ A.card) {z : V} (avoid : ∀ b ∈ A, z ∉ b) {p : Edge} (hp : p ∈ K)
    (zp : z ∈ p) : ∃ b ∈ A, p ≠ b ∧ Disjoint p b := by
  have low (x : V) (hx : x ∈ p.erase z) : degree A x ≤ 4 := by
    have m : (A.filter fun b => x ∈ b) ⊆ (K.filter fun b => x ∈ b).erase p := by
      intro e he
      obtain ⟨he,hx⟩ := mem_filter.mp he
      have hn := avoid e he
      exact mem_erase.mpr ⟨fun eq => hn (eq.symm ▸ zp),mem_filter.mpr ⟨sub he,hx⟩⟩
    have := card_le_card m
    have n := card_erase_add_one
      (mem_filter.mpr ⟨hp,(mem_erase.mp hx).2⟩ : p ∈ K.filter fun b => x ∈ b)
    have h := s.bound x
    unfold degree at h ⊢
    omega
  have size := card_biUnion_le_card_mul (p.erase z) (fun x => A.filter fun b => x ∈ b) 4 low
  rw [card_erase_of_mem zp,s.tri _ (hp)] at size
  obtain ⟨b,hb,miss⟩ := exists_mem_notMem_of_card_lt_card
    (size.trans_lt (show (3-1)*4 < A.card by omega))
  have nz := avoid b hb
  refine ⟨b,hb,fun e => nz (e ▸ zp),disjoint_left.mpr ?_⟩
  intro x hx hy
  exact miss (mem_biUnion.mpr ⟨x,mem_erase.mpr ⟨fun e => nz (e ▸ hy),hx⟩,mem_filter.mpr ⟨hb,hy⟩⟩)

private structure PalPartial (T : Fam) (H : Edge) (k : ℕ) (c : Edge → V) : Prop where
  same : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → c a = c b →
    Disjoint a b ∧ (H.card = 3 → (a ∩ H).Nonempty ∨ (b ∩ H).Nonempty)
  two : ∀ i, (T.filter fun e => c e = i).card ≤ 2
  excess : (doubles T c).card ≤ k
  used : (T.image c).card ≤ 8 + k

private theorem pal_base (T : Fam) (H : Edge) (ht : T.card = 8) :
    ∃ c, PalPartial T H 0 c := by
  let f := Fintype.equivFin T
  have n : Fintype.card T = 8 := by simpa using ht
  let c (a : Edge) : V := if h : a ∈ T then
      ⟨(f ⟨a,h⟩).val,lt_of_lt_of_le (f ⟨a,h⟩).isLt (by omega)⟩ else 0
  have inj (a : Edge) (ha : a ∈ T) (b : Edge) (hb : b ∈ T) (eq : c a = c b) : a = b := by
    have he := congrArg Fin.val eq
    simp only [c,dif_pos ha,dif_pos hb] at he
    exact congrArg Subtype.val (f.injective (Fin.ext he))
  have card (i : V) : (T.filter fun b => c b = i).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    obtain ⟨hb,k⟩ := mem_filter.mp hb
    exact inj a ha b hb (h.trans k.symm)
  refine ⟨c,?_,fun i => (card i).trans (by decide),?_,card_image_le.trans (by omega)⟩
  · intro a ha b hb ne eq
    exact (ne (inj a ha b hb eq)).elim
  · have empty : doubles T c = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact (show ¬ (2 : ℕ) ≤ 1 by decide) ((mem_filter.mp hi).2.trans (card i))
    rw [empty,card_empty]

private theorem pal_step {T : Fam} {H a b : Edge} {k : ℕ} {c : Edge → V}
    (ha : a ∈ T) (hb : b ∈ T) (dis : Disjoint a b)
    (tag : H.card = 3 → (a ∩ H).Nonempty)
    (small : k < 4) (old : PalPartial (pal_rest T a b) H k c) :
    ∃ f, PalPartial T H (k+1) f ∧ f a = f b ∧ ∀ e ∈ pal_rest T a b, f e = c e := by
  let R := pal_rest T a b
  obtain ⟨u,_,fresh⟩ := exists_mem_notMem_of_card_lt_card
    (old.used.trans_lt (show 8+k < (univ : Edge).card by simp; omega))
  let f (e : Edge) := if e ∈ R then c e else u
  have away (e : Edge) (he : e ∈ R) : f e ≠ u := by
    exact fun eq => fresh (mem_image.mpr ⟨e,he,(if_pos he : f e = c e).symm.trans eq⟩)
  have keep (e : Edge) (he : e ∈ R) : f e = c e := if_pos he
  have newpair (e : Edge) (he : e ∈ T) (fu : f e = u) : e = a ∨ e = b := by
    by_contra! h
    exact away e (pal_mem.mpr ⟨h.2,h.1,he⟩) fu
  have transfer (e : Edge) (_he : e ∈ T) (ne : f e ≠ u) : e ∈ R := by
    by_contra h
    exact ne (if_neg h)
  have rows (i : V) (hi : i ≠ u) :
      (T.filter fun e => f e = i) ⊆ (R.filter fun e => c e = i) := by
    intro e he
    obtain ⟨he,ei⟩ := mem_filter.mp he
    have er := transfer e he (fun ee => hi (ei.symm.trans ee))
    exact mem_filter.mpr ⟨er,(keep e er).symm.trans ei⟩
  have fa : f a = u := if_neg (fun hm => (pal_mem.mp hm).2.1 rfl)
  have fb : f b = u := if_neg (fun hm => (pal_mem.mp hm).1 rfl)
  refine ⟨f,?_,fa.trans fb.symm,keep⟩
  constructor
  · intro x hx y hy ne eq
    by_cases h : f x = u
    · have h' := eq.symm.trans h
      rcases newpair x hx h with rfl | rfl <;>
        rcases newpair y hy h' with rfl | rfl
      · exact (ne rfl).elim
      · exact ⟨dis,fun three => .inl (tag three)⟩
      · exact ⟨dis.symm,fun three => .inr (tag three)⟩
      · exact (ne rfl).elim
    have xr := transfer x hx h
    have yr := transfer y hy (fun e => h (eq.trans e))
    rw [keep x xr,keep y yr] at eq
    exact old.same x xr y yr ne eq
  · intro i
    by_cases hi : i = u
    · subst i
      have sub : (T.filter fun e => f e = u) ⊆ ({a,b} : Fam) := by
        intro e he
        obtain ⟨he,h⟩ := mem_filter.mp he
        simpa only [mem_insert,mem_singleton] using newpair e he h
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
    exact (card_le_card (rows i hi)).trans (old.two i)
  · have sub : doubles T f ⊆ insert u (doubles R c) := by
      intro i hi
      by_cases eq : i = u
      · exact mem_insert.mpr (.inl eq)
      exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ i,
        (mem_filter.mp hi).2.trans (card_le_card (rows i eq))⟩))
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right old.excess _))
  · have sub : T.image f ⊆ insert u (R.image c) := by
      intro i hi
      obtain ⟨e,he,rfl⟩ := mem_image.mp hi
      by_cases eq : f e = u
      · exact mem_insert.mpr (.inl eq)
      have er := transfer e he eq
      exact mem_insert.mpr (.inr (mem_image.mpr ⟨e,er,(keep e er).symm⟩))
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right old.used _))

private theorem pal_arbitrary {K : Fam} {H : Edge} (s : Shape K H) (few : H.card ≠ 3)
    (k : ℕ) (small : k ≤ 4) (T : Fam) (sub : T ⊆ K) (n : T.card = 8+2*k) :
    ∃ c, PalPartial T H k c := by
  induction k generalizing T with
  | zero => exact pal_base T H (by omega)
  | succ k ih =>
    obtain ⟨a,ha,b,hb,ne,dis⟩ := pal_pair s sub (by omega)
    have nt := pal_count ha hb ne
    obtain ⟨c,hc⟩ := ih (by omega) _ ((pal_sub T a b).trans sub) (by omega)
    obtain ⟨f,hf,_⟩ := pal_step ha hb dis (fun e => (few e).elim) (by omega) hc
    exact ⟨f,hf⟩

private theorem pal_member {K : Fam} {a b : Edge} {c : Edge → V}
    (ha : a ∈ K) (hb : b ∈ K) (ne : a ≠ b) (eq : c a = c b) :
    c a ∈ doubles K c := by
  have sub : ({a,b} : Fam) ⊆ K.filter fun e => c e = c a := by
    intro e he
    rcases mem_insert.mp he with rfl | h
    · exact mem_filter.mpr ⟨ha,rfl⟩
    obtain rfl := mem_singleton.mp h
    exact mem_filter.mpr ⟨hb,eq.symm⟩
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simpa [ne] using card_le_card sub

private theorem pal_finish {K : Fam} {H : Edge} {c : Edge → V} (p : PalPartial K H 4 c)
    (last : H.card = 3 →
      ∃ z ∈ H, (∀ e ∈ K, z ∈ e → c e ∈ doubles K c) ∧
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ c a = c b ∧
        z ∉ a ∧ z ∉ b ∧ (a ∩ H).Nonempty ∧ (b ∩ H).Nonempty) :
    Paint K H c := by
  refine ⟨?_,p.two,p.excess,last,?_⟩
  · rintro a ha b hb ne ⟨x,hx⟩ eq
    exact disjoint_left.mp (p.same a ha b hb ne eq).1 (mem_inter.mp hx).1 (mem_inter.mp hx).2
  intro three a ha b hb eq
  obtain ⟨ha,na⟩ := mem_sdiff.mp ha
  obtain ⟨hb,nb⟩ := mem_sdiff.mp hb
  by_contra ne
  rcases (p.same a ha b hb ne eq).2 three with h|h
  · exact na (mem_filter.mpr ⟨ha,h⟩)
  · exact nb (mem_filter.mpr ⟨hb,h⟩)

/- With three high points, put a and b in one color. At the last high
point z, use two different untagged partners for its triples p and q.
One more pair is needed. At the high point x of a, the only remaining
triple through x can meet at most eight of the other nine triples. -/
private theorem palette {K : Fam} {H : Edge} (s : Shape K H) : ∃ c, Paint K H c := by
  by_cases three : H.card = 3
  case neg =>
    obtain ⟨c,hc⟩ := pal_arbitrary s three 4 (by decide) K (fun _ h => h) (by rw [s.count])
    exact ⟨c,pal_finish hc (fun h => (three h).elim)⟩
  obtain ⟨a,ak,b,bk,ab,dis,atg,btg,z,hz,za,zb⟩ := pal_tags s three
  let T₁ := pal_rest K a b
  have sub₁ : T₁ ⊆ K := pal_sub _ _ _
  have n₁ : T₁.card = 14 := by
    have h : T₁.card + 2 = K.card := pal_count ak bk ab
    rw [s.count] at h
    omega
  obtain ⟨p,q,pq,zrow⟩ := card_eq_two.mp (show (K.filter fun e => z ∈ e).card = 2 from s.two three z hz)
  have memz (e : Edge) : e ∈ K ∧ z ∈ e ↔ e = p ∨ e = q := by
    have eq := mem_filter (s := K) (p := fun e => z ∈ e) (a := e)
    rw [zrow,mem_insert,mem_singleton] at eq
    exact eq.symm
  obtain ⟨pk,zp⟩ := (memz p).mpr (.inl rfl)
  obtain ⟨qk,zq⟩ := (memz q).mpr (.inr rfl)
  have p₁ : p ∈ T₁ := pal_mem.mpr ⟨fun h => zb (h ▸ zp),fun h => za (h ▸ zp),pk⟩
  have q₁ : q ∈ T₁ := pal_mem.mpr ⟨fun h => zb (h ▸ zq),fun h => za (h ▸ zq),qk⟩
  let U := K \ tags K H
  have uK : U ⊆ K := sdiff_subset
  have su : U.card = 10 := by
    unfold U
    rw [card_sdiff_of_subset (show tags K H ⊆ K from filter_subset _ _),s.count,pal_six s three]
  have av (e : Edge) (he : e ∈ U) (v : V) (hv : v ∈ H) : v ∉ e :=
    fun ve => (mem_sdiff.mp he).2 (mem_filter.mpr ⟨uK he,v,mem_inter.mpr ⟨ve,hv⟩⟩)
  have u₁ : U ⊆ T₁ := by
    intro e he
    have ne (f : Edge) (hf : (f ∩ H).Nonempty) : e ≠ f := by
      intro eq
      subst f
      exact (mem_sdiff.mp he).2 (mem_filter.mpr ⟨uK he,hf⟩)
    exact pal_mem.mpr ⟨ne b btg,ne a atg,uK he⟩
  obtain ⟨r,ru,pr,dispr⟩ := pal_partner s uK (by omega) (fun e he => av e he z hz) pk zp
  have r₁ := u₁ ru
  let T₂ := pal_rest T₁ p r
  have sub₂ : T₂ ⊆ K := (pal_sub _ _ _).trans sub₁
  have n₂ : T₂.card = 12 := by
    have h : T₂.card + 2 = T₁.card := pal_count p₁ r₁ pr
    omega
  have q₂ : q ∈ T₂ := pal_mem.mpr ⟨fun h => av r ru z hz (h ▸ zq),pq.symm,q₁⟩
  obtain ⟨t,tu,qt,disqt⟩ := pal_partner s ((erase_subset r U).trans uK)
    (by rw [card_erase_of_mem ru,su]) (fun e he => av e (mem_erase.mp he).2 z hz) qk zq
  obtain ⟨tr,tU⟩ := mem_erase.mp tu
  have t₁ := u₁ tU
  have t₂ : t ∈ T₂ := pal_mem.mpr ⟨tr,fun h => av t tU z hz (h.symm ▸ zp),t₁⟩
  let T₃ := pal_rest T₂ q t
  have sub₃ : T₃ ⊆ K := (pal_sub _ _ _).trans sub₂
  have n₃ : T₃.card = 10 := by
    have h : T₃.card + 2 = T₂.card := pal_count q₂ t₂ qt
    omega
  obtain ⟨x,hx⟩ := atg
  obtain ⟨xa,xh⟩ := mem_inter.mp hx
  have xz : x ≠ z := fun eq => za (eq ▸ xa)
  have xo : ((K.filter fun e => x ∈ e).erase a).card = 1 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨ak,xa⟩ : a ∈ K.filter fun e => x ∈ e)]
    change degree K x - 1 = 1
    rw [s.two three x xh]
  obtain ⟨m,mx⟩ := card_eq_one.mp xo
  have mm : m ∈ (K.filter fun e => x ∈ e).erase a := mx.symm ▸ mem_singleton_self _
  obtain ⟨ma,mf⟩ := mem_erase.mp mm
  obtain ⟨mk,xm⟩ := mem_filter.mp mf
  have zm : z ∉ m := fun h => xz (card_le_one.mp (s.one three m mk)
    x (mem_inter.mpr ⟨xm,xh⟩) z (mem_inter.mpr ⟨h,hz⟩))
  have m₁ : m ∈ T₁ :=
    pal_mem.mpr ⟨fun h => disjoint_left.mp dis xa (h ▸ xm),ma,mk⟩
  have m₂ : m ∈ T₂ := pal_mem.mpr
    ⟨fun h => av r ru x xh (h ▸ xm),fun h => zm (h.symm ▸ zp),m₁⟩
  have m₃ : m ∈ T₃ := pal_mem.mpr
    ⟨fun h => av t tU x xh (h ▸ xm),fun h => zm (h.symm ▸ zq),m₂⟩
  have miss (e : Edge) (he : e ∈ T₃.erase m) : x ∉ e := by
    obtain ⟨em,e₃⟩ := mem_erase.mp he
    intro xe
    have e₂ := (pal_sub T₂ q t) e₃
    have e₁ := (pal_sub T₁ p r) e₂
    have mem : e ∈ (K.filter fun d => x ∈ d).erase a :=
      mem_erase.mpr ⟨(pal_mem.mp e₁).2.1,mem_filter.mpr ⟨sub₃ e₃,xe⟩⟩
    rw [mx] at mem
    exact em (mem_singleton.mp mem)
  obtain ⟨w,hw,mw,dmw⟩ := pal_partner s ((erase_subset m T₃).trans sub₃)
    (by rw [card_erase_of_mem m₃,n₃]) miss mk xm
  have w₃ := (mem_erase.mp hw).2
  have n₄ := pal_count m₃ w₃ mw
  obtain ⟨c₀,h₀⟩ := pal_base (pal_rest T₃ m w) H (by omega)
  obtain ⟨c₁,h₁,_,_⟩ := pal_step m₃ w₃ dmw (fun _ => ⟨x,mem_inter.mpr ⟨xm,xh⟩⟩) (by decide) h₀
  obtain ⟨c₂,h₂,cqt,_⟩ := pal_step q₂ t₂ disqt (fun _ => ⟨z,mem_inter.mpr ⟨zq,hz⟩⟩) (by decide) h₁
  obtain ⟨c₃,h₃,cpr,old₃⟩ := pal_step p₁ r₁ dispr (fun _ => ⟨z,mem_inter.mpr ⟨zp,hz⟩⟩) (by decide) h₂
  obtain ⟨c,h,cab,old⟩ := pal_step ak bk dis (fun _ => ⟨x,hx⟩) (by decide) h₃
  refine ⟨c,pal_finish h (fun _ => ⟨z,hz,?_,a,ak,b,bk,ab,cab,za,zb,⟨x,hx⟩,btg⟩)⟩
  intro e he ze
  rcases (memz e).mp ⟨he,ze⟩ with rfl | rfl
  · exact pal_member pk (uK ru) pr (by rw [old _ p₁,old _ r₁,cpr])
  · exact pal_member qk (uK tU) qt (by rw [old _ q₁,old _ t₁,old₃ _ q₂,old₃ _ t₂,cqt])

private def inner (S : Fam) (H : Edge) : Fam := S.filter fun e => e.card = 2 ∧ e ⊆ H

-- Color all sixteen triples, even if some were absent from the critical family.
private structure Basis (S K : Fam) (H : Edge) : Prop where
  shape : Shape K H
  high : 2 ≤ H.card
  size : ∀ b ∈ S, 2 ≤ b.card ∧ b.card ≤ 3
  linear : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1
  cover : ∀ b ∈ S, b.card = 2 → (b ∩ H).Nonempty
  big : K = S.filter (fun b => 3 ≤ b.card)
  low : ∀ x ∉ H, degree S x ≤ H.card + 4
  top : ∀ x ∈ H, degree S x ≤ 10 ∧ degree S x + degree K x ≤ 11 ∧
    (H.card = 3 → degree S x ≤ 9)
  cost : ∀ F ⊆ S, ∀ W : Edge,
    ∑ b ∈ F, (b ∩ W).card * ((b ∩ W).card - 1) ≤ W.card * (W.card - 1)

private def Final (K : Fam) (H : Edge) (c : Edge → V) (z : V) : Prop :=
  H.card = 3 →
    z ∈ H ∧ (∀ e ∈ K, z ∈ e → c e ∈ doubles K c) ∧
    ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ c a = c b ∧
      z ∉ a ∧ z ∉ b ∧ (a ∩ H).Nonempty ∧ (b ∩ H).Nonempty

private theorem palette_rep {α β : Type} [DecidableEq α] [DecidableEq β] [Nonempty β]
    (s : Finset α) (pool : α → Finset β)
    (hall : ∀ t ⊆ s, t.card ≤ (t.biUnion pool).card) :
    ∃ f : α → β, Set.InjOn f (s : Set α) ∧ ∀ x ∈ s, f x ∈ pool x := by
  have h : ∀ t : Finset s, t.card ≤ (t.biUnion (fun x => pool x.1)).card := by
    intro t
    have hsub : t.image Subtype.val ⊆ s := by
      intro a ha
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      exact x.2
    have hh := hall _ hsub
    rw [card_image_of_injective _ Subtype.val_injective, image_biUnion] at hh
    exact hh
  obtain ⟨r,hr,hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun x : s => pool x.1)).mp h
  let f (x : α) := if hx : x ∈ s then r ⟨x,hx⟩ else Classical.arbitrary β
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy eq
    change x ∈ s at hx
    change y ∈ s at hy
    simp only [f, dif_pos hx, dif_pos hy] at eq
    exact congrArg Subtype.val (hr eq)
  · intro x hx
    simpa only [f, dif_pos hx] using hmem ⟨x,hx⟩

/- For pairs within H use a
system of distinct representatives from colors unused on its old neighbors. -/
private def around (A : Fam) (b : Edge) :=
  b.biUnion fun x => A.filter fun e => x ∈ e

private theorem mem_around {A : Fam} {b e : Edge} :
    e ∈ around A b ↔ e ∈ A ∧ (b ∩ e).Nonempty := by
  constructor
  · intro he
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp he
    exact ⟨(mem_filter.mp hy).1, x, mem_inter.mpr ⟨hx,(mem_filter.mp hy).2⟩⟩
  · rintro ⟨he,x,hx⟩
    exact mem_biUnion.mpr ⟨x,(mem_inter.mp hx).1,mem_filter.mpr ⟨he,(mem_inter.mp hx).2⟩⟩

private theorem around_le {A : Fam} {b : Edge} (n : ℕ) (h : ∀ x ∈ b, degree A x ≤ n) :
    (around A b).card ≤ b.card * n :=
  card_biUnion_le_card_mul b (fun x => A.filter fun e => x ∈ e) n h

private theorem grow_colors {A B : Fam} {c : Edge → V} (h : lawful A c)
    (hd : Disjoint A B)
    (hs : ∀ W ⊆ B, W.Nonempty → ∃ b ∈ W, W.card + (around A b).card ≤ 12) :
    ∃ f : Edge → V, lawful (A ∪ B) f ∧ Set.InjOn f (↑B : Set Edge) ∧ ∀ b ∈ A, f b = c b := by
  let allow (b : Edge) : Edge := univ \ (around A b).image c
  have hall : ∀ W ⊆ B, W.card ≤ (W.biUnion allow).card := by
    intro W hw
    rcases W.eq_empty_or_nonempty with rfl | ne
    · simp
    obtain ⟨b,hb,hn⟩ := hs W hw ne
    have sub : allow b ⊆ W.biUnion allow := fun _ hx => mem_biUnion.mpr ⟨b,hb,hx⟩
    have hsize : (allow b).card + ((around A b).image c).card = 12 :=
      card_sdiff_add_card_eq_card (subset_univ _)
    have hi : ((around A b).image c).card ≤ (around A b).card := card_image_le
    exact (show W.card ≤ (allow b).card by omega).trans (card_le_card sub)
  obtain ⟨g,hg,ha⟩ := palette_rep B allow hall
  let f (b : Edge) := if b ∈ B then g b else c b
  have old : ∀ b ∈ A, f b = c b :=
    fun b hb => if_neg (disjoint_left.mp hd hb)
  have new : ∀ b ∈ B, f b = g b := fun b hb => if_pos hb
  have inj : Set.InjOn f (↑B : Set Edge) := by
    intro x hx y hy eq
    rw [new x hx, new y hy] at eq
    exact hg hx hy eq
  have mixed : ∀ b ∈ B, ∀ e ∈ A, (b ∩ e).Nonempty → f b ≠ f e := by
    intro b hb e he hbe eq
    rw [new b hb, old e he] at eq
    exact (mem_sdiff.mp (ha b hb)).2 (mem_image.mpr ⟨e,mem_around.mpr ⟨he,hbe⟩,eq.symm⟩)
  refine ⟨f,?_,inj,old⟩
  intro a ha b hb hne hmeet
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · rw [old a ha, old b hb]
    exact h a ha b hb hne hmeet
  · rw [inter_comm] at hmeet
    exact (mixed b hb a ha hmeet).symm
  · exact mixed a ha b hb hmeet
  · exact fun eq => hne (inj ha hb eq)

-- Count the available incidences in a collection of blocks by counting
-- the ordered pairs of distinct points inside W. The three slopes are
-- supporting lines to n ↦ n(n−1) at the consecutive integer breakpoints.
private theorem capCount {S K : Fam} {H W : Edge} (h : Basis S K H)
    {F : Fam} (sub : F ⊆ S) {b r : ℕ}
    (hit : ∀ w ∈ W, b ≤ degree F w + r)
    (u v : ℕ) (line : ∀ n ≤ 3, u*n ≤ n*(n-1) + v) :
    u * (W.card * b) ≤ W.card * (W.card-1) + v * F.card + u * (W.card * r) := by
  have count : ∑ w ∈ W, degree F w = ∑ e ∈ F, (e ∩ W).card := by
    calc
      _ = ∑ w ∈ W, ∑ e ∈ F, if w ∈ e then 1 else 0 :=
        sum_congr rfl fun _ _ => card_filter _ _
      _ = ∑ e ∈ F, ∑ w ∈ W, if w ∈ e then 1 else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro e _
        rw [← card_filter]
        congr 1
        ext w
        simp [and_comm]
  have lo := sum_le_sum hit
  rw [sum_add_distrib, count, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at lo
  have up : u * ∑ e ∈ F, (e ∩ W).card ≤ W.card * (W.card-1) + v * F.card := by
    have hu : ∑ e ∈ F, u*(e ∩ W).card ≤
        ∑ e ∈ F, ((e ∩ W).card*((e ∩ W).card-1) + v) :=
      sum_le_sum fun e he => line _ ((card_le_card inter_subset_left).trans (h.size e (sub he)).2)
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,mul_comm F.card] at hu
    exact hu.trans (Nat.add_le_add_right (h.cost F sub W) _)
  exact (Nat.mul_le_mul_left u lo).trans (by rw [mul_add]; exact Nat.add_le_add_right up _)

private def chosen (F : Fam) (c : Edge → V) (B : Edge) := F.filter (fun b => c b ∈ B)

private theorem chosenBound {F : Fam} {c : Edge → V} (B : Edge)
    (hin : Set.InjOn c (↑F : Set Edge)) : (chosen F c B).card ≤ B.card := by
  rw [← card_image_of_injOn (f := c) (s := chosen F c B) (by
    intro a ha b hb
    exact hin (mem_filter.mp (mem_coe.mp ha)).1 (mem_filter.mp (mem_coe.mp hb)).1)]
  refine card_le_card ?_
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  exact (mem_filter.mp ha).2

private def stage (S K : Fam) (H J : Edge) : Fam :=
  K ∪ inner S H ∪ S.filter (fun e => (e ∩ J).Nonempty)

private def labels (F : Fam) (c : Edge → V) (x : V) :=
  (F.filter fun b => x ∈ b).image c

private theorem basePart {S K : Fam} {H : Edge} (h : Basis S K H) : K ⊆ S := by
  rw [h.big]
  exact filter_subset _ _

private theorem stagePart {S K : Fam} {H J : Edge} (h : Basis S K H) :
    stage S K H J ⊆ S :=
  union_subset (union_subset (basePart h) (filter_subset _ _)) (filter_subset _ _)

private theorem firstPart {S K : Fam} {H J : Edge} :
    K ⊆ stage S K H J :=
  fun _ hb => mem_union_left _ (mem_union_left _ hb)

private theorem simpleCross {S K : Fam} {H J e : Edge} (h : Basis S K H)
    (he : e ∈ stage S K H J) (hne : e ∉ K) :
    e.card = 2 ∧ (e ⊆ H ∨ (e ∩ J).Nonempty) := by
  have sub : e ∈ S := stagePart h he
  have two : e.card = 2 := by
    rw [h.big] at hne
    have hl : ¬ 3 ≤ e.card := fun ha => hne (mem_filter.mpr ⟨sub,ha⟩)
    have := (h.size e sub).1
    omega
  refine ⟨two,?_⟩
  rcases mem_union.mp he with hi|hj
  · exact Or.inl (mem_filter.mp ((mem_union.mp hi).resolve_left hne)).2.2
  · exact Or.inr (mem_filter.mp hj).2

-- Each block through w that also hits U uses a different point of U.
private theorem startsAt {S F : Fam} {U : Edge} {w : V} (hl : linear S)
    (hw : w ∉ U) (sub : F ⊆ S)
    (meet : ∀ e ∈ F, w ∈ e → (e ∩ U).Nonempty) :
    degree F w ≤ U.card := by
  let A := F.filter fun b => w ∈ b
  have step : ∀ b : A, ∃ x : V, x ∈ b.val ∩ U := fun b =>
    meet _ (mem_filter.mp b.property).1 (mem_filter.mp b.property).2
  choose f hf using step
  have ina (b : A) := (mem_inter.mp (hf b)).1
  have inu (b : A) := (mem_inter.mp (hf b)).2
  have inj : Function.Injective f := by
    intro a b eq
    by_contra ne
    have one := hl _ (sub (mem_filter.mp a.property).1)
      _ (sub (mem_filter.mp b.property).1) (fun he => ne (Subtype.ext he))
    have both : ({w,f a} : Edge) ⊆ a.val ∩ b.val := by
      refine insert_subset_iff.mpr ⟨mem_inter.mpr
        ⟨(mem_filter.mp a.property).2,(mem_filter.mp b.property).2⟩,?_⟩
      exact singleton_subset_iff.mpr (mem_inter.mpr ⟨ina a,eq.symm ▸ ina b⟩)
    have two := card_le_card both
    rw [card_pair (show w ≠ f a from fun hwf => hw (hwf.symm ▸ inu a))] at two
    omega
  have hd := card_le_card (show univ.image f ⊆ U from by
    intro i hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hi
    exact inu b)
  rw [card_image_of_injective _ inj, card_univ, Fintype.card_coe] at hd
  exact hd

private theorem boundTitle {S K : Fam} {H J : Edge} {x : V} (h : Basis S K H)
    (hx : x ∈ H) (jh : J ⊆ H) (jx : x ∉ J) :
    degree (stage S K H J) x ≤ degree K x + (H.card - 1) := by
  let A := stage S K H J
  have val : degree (A \ K) x ≤ (H.erase x).card := by
    refine startsAt h.linear (notMem_erase _ _) (sdiff_subset.trans (stagePart h)) ?_
    intro e he xe
    obtain ⟨hs,notK⟩ := mem_sdiff.mp he
    obtain ⟨two,side⟩ := simpleCross h hs notK
    have pick : (e.erase x).Nonempty := by
      rw [← card_pos,card_erase_of_mem xe,two]
      decide
    obtain ⟨w,hw⟩ := pick
    obtain ⟨wx,we⟩ := mem_erase.mp hw
    rcases side with eh|⟨v,hv⟩
    · exact ⟨w,mem_inter.mpr ⟨we,mem_erase.mpr ⟨wx,eh we⟩⟩⟩
    · obtain ⟨ve,vj⟩ := mem_inter.mp hv
      have vh : v ∈ H := by
        exact jh vj
      exact ⟨v,mem_inter.mpr ⟨ve,mem_erase.mpr ⟨fun eq => jx (eq ▸ vj),vh⟩⟩⟩
  rw [card_erase_of_mem hx] at val
  have sub : A.filter (x ∈ ·) ⊆ K.filter (x ∈ ·) ∪ (A \ K).filter (x ∈ ·) := by
    intro b hb
    obtain ⟨hb,hx⟩ := mem_filter.mp hb
    by_cases hk : b ∈ K
    · exact mem_union_left _ (mem_filter.mpr ⟨hk,hx⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,hk⟩,hx⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left val _))

-- If the pair xw is still missing, every previously colored block through
-- w other than the unmarked large ones uses one of the OTHER two centers.
private theorem tagLoad {S K : Fam} {H J B : Edge} {x w : V} {c : Edge → V}
    (h : Basis S K H) (hh : H.card = 3) (hx : x ∈ H) (hw : w ∉ H)
    (pair : ({x,w} : Edge) ∈ S) (fresh : ({x,w} : Edge) ∉ stage S K H J)
    (hit : B ⊆ labels (stage S K H J) c w) :
    B.card ≤ degree (chosen (K \ tags K H) c B) w + 2 := by
  let F := stage S K H J
  let R := F \ (K \ tags K H)
  have load : degree R w ≤ (H.erase x).card := by
    refine startsAt h.linear (fun hw' => hw (mem_of_mem_erase hw')) (sdiff_subset.trans (stagePart h)) ?_
    intro e he we
    obtain ⟨ef,et⟩ := mem_sdiff.mp he
    have es := stagePart h ef
    have mark : (e ∩ H).Nonempty := by
      by_cases ek : e ∈ K
      · by_contra no
        exact et (mem_sdiff.mpr ⟨ek,fun he => no (mem_filter.mp he).2⟩)
      · exact h.cover e es (simpleCross h ef ek).1
    obtain ⟨y,hy⟩ := mark
    obtain ⟨ye,yh⟩ := mem_inter.mp hy
    have ny : y ≠ x := by
      intro eqyx; subst x
      have nn : ({y,w} : Edge) ≠ e := fun eq => fresh (eq.symm ▸ ef)
      have one := h.linear _ pair _ es nn
      have sub : ({y,w} : Edge) ⊆ e :=
        insert_subset_iff.mpr ⟨ye,singleton_subset_iff.mpr we⟩
      rw [inter_eq_left.mpr sub,card_pair (show y ≠ w from fun q => hw (q ▸ yh))] at one
      omega
    exact ⟨y,mem_inter.mpr ⟨ye,mem_erase.mpr ⟨ny,yh⟩⟩⟩
  rw [card_erase_of_mem hx,hh] at load
  have sub : B ⊆ ((chosen (K \ tags K H) c B).filter (w ∈ ·) ∪ R.filter (w ∈ ·)).image c := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp (hit hi)
    obtain ⟨ef,we⟩ := mem_filter.mp he
    refine mem_image.mpr ⟨e,?_,rfl⟩
    by_cases et : e ∈ K \ tags K H
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨et,hi⟩,we⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ef,et⟩,we⟩)
  exact (card_le_card sub).trans (card_image_le.trans ((card_union_le _ _).trans
    (Nat.add_le_add_left load _)))

-- A color previously used on crossing pairs reaches at most one low point
-- per earlier center. This still holds in the presence of inner pairs.
private theorem outerUsed {S K : Fam} {H J W : Edge} {c : Edge → V}
    (h : Basis S K H) (good : lawful (stage S K H J) c)
    (hw : ∀ w ∈ W, w ∉ H) (i : V) :
    ∃ U : Edge, U.card ≤ J.card ∧
      ∀ w ∈ W, w ∉ U → ∀ b ∈ stage S K H J, w ∈ b → c b = i → b ∈ K := by
  let T := (stage S K H J \ K).filter fun b => c b = i
  let U := T.biUnion fun b => b ∩ W
  have disj : (↑T : Set Edge).PairwiseDisjoint (fun b => b ∩ J) := by
    intro a ha b hb ne
    obtain ⟨ha,ai⟩ := mem_filter.mp (mem_coe.mp ha)
    obtain ⟨hb,bi⟩ := mem_filter.mp (mem_coe.mp hb)
    have ab : Disjoint a b := by
      by_contra hit
      exact good _ (mem_sdiff.mp ha).1 _ (mem_sdiff.mp hb).1 ne
        (not_disjoint_iff_nonempty_inter.mp hit) (ai.trans bi.symm)
    exact ab.mono inter_subset_left inter_subset_left
  have charge (e : Edge) (he : e ∈ T) : (e ∩ W).card ≤ (e ∩ J).card := by
    obtain ⟨he,hn⟩ := mem_sdiff.mp (mem_filter.mp he).1
    obtain ⟨two,side⟩ := simpleCross h he hn
    by_cases x : (e ∩ W).Nonempty
    · have one : (e ∩ W).card ≤ 1 := by
        obtain ⟨v,hv⟩ := h.cover e (stagePart h he) two
        have sub : e ∩ W ⊆ e.erase v := by
          intro w hww
          obtain ⟨we,ww⟩ := mem_inter.mp hww
          exact mem_erase.mpr ⟨fun eq => hw w ww (eq.symm ▸ (mem_inter.mp hv).2),we⟩
        exact (card_le_card sub).trans (by rw [card_erase_of_mem (mem_inter.mp hv).1,two])
      obtain ⟨w,hww⟩ := x
      have hit := side.resolve_left (fun eh => hw w (mem_inter.mp hww).2 (eh (mem_inter.mp hww).1))
      exact one.trans (card_pos.mpr hit)
    · rw [not_nonempty_iff_eq_empty.mp x,card_empty]
      exact Nat.zero_le _
  refine ⟨U,?_,?_⟩
  · calc
      _ ≤ ∑ e ∈ T, (e ∩ W).card := card_biUnion_le
      _ ≤ ∑ e ∈ T, (e ∩ J).card := sum_le_sum charge
      _ = (T.biUnion fun e => e ∩ J).card := (card_biUnion disj).symm
      _ ≤ J.card := by
        refine card_le_card ?_
        intro v hv
        obtain ⟨e,_,hv⟩ := mem_biUnion.mp hv
        exact (mem_inter.mp hv).2
  · intro w ww wn b hb wb ci
    by_contra bk
    exact wn (mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,bk⟩,ci⟩,
      mem_inter.mpr ⟨wb,ww⟩⟩)

-- Two subsets of W from distinct linear blocks meet in at most one point.
-- Three such subsets can lose at most three points to all overlaps.
private theorem sparseTwo {S K : Fam} {H W e f : Edge}
    (h : Basis S K H) (he : e ∈ K) (hf : f ∈ K) (ne : e ≠ f) :
    (e ∩ W).card + (f ∩ W).card ≤ W.card + 1 := by
  rw [← card_union_add_card_inter]
  have clip : e ∩ W ∪ f ∩ W ⊆ W := union_subset inter_subset_right inter_subset_right
  exact Nat.add_le_add (card_le_card clip) ((card_le_card
    (inter_subset_inter inter_subset_left inter_subset_left)).trans
    (h.linear _ (basePart h he) _ (basePart h hf) ne))

private theorem sparseThree {S K : Fam} {H W e f g : Edge}
    (h : Basis S K H) (he : e ∈ K) (hf : f ∈ K) (hg : g ∈ K)
    (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g) :
    (e ∩ W).card + (f ∩ W).card + (g ∩ W).card ≤ W.card + 3 := by
  let A := e ∩ W
  let B := f ∩ W
  let C := g ∩ W
  have clip : A ∪ B ∪ C ⊆ W :=
    union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right
  have first : (A ∩ B).card ≤ 1 := (card_le_card
    (inter_subset_inter inter_subset_left inter_subset_left)).trans
    (h.linear _ (basePart h he) _ (basePart h hf) ef)
  have hnext : ((A ∪ B) ∩ C).card ≤ 2 := by
    rw [union_inter_distrib_right]
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans
        (h.linear _ (basePart h he) _ (basePart h hg) eg))
      ((card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans
        (h.linear _ (basePart h hf) _ (basePart h hg) fg)))
  change A.card + B.card + C.card ≤ _
  have := card_le_card clip
  have h1 := card_union_add_card_inter A B
  have h2 := card_union_add_card_inter (A ∪ B) C
  omega

private theorem noWitnessSet {S K : Fam} {H W Z : Edge} {c : Edge → V} {t : ℕ}
    (h : Basis S K H) (hl : 5 ≤ W.card) (ht : t ≤ 2)
    (more : 0 < Z.card)
    (count : W.card ≤ 6 → t + 1 ≤ Z.card)
    (witness : ∀ i ∈ Z, ∃ b ∈ K, c b = i ∧ W.card ≤ (b ∩ W).card + t) : False := by
  obtain ⟨i,hi⟩ := card_pos.mp more
  obtain ⟨e,he,ce,re⟩ := witness i hi
  have small := (card_le_card (show e ∩ W ⊆ e from inter_subset_left)).trans
    (h.size e (basePart h he)).2
  have cnt := count (by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (Z.erase i).card by
    rw [card_erase_of_mem hi]
    omega)
  obtain ⟨ji,jz⟩ := mem_erase.mp hj
  obtain ⟨f,hf,cf,rf⟩ := witness j jz
  have ef : e ≠ f := fun eq => ji (cf.symm.trans ((congrArg c eq.symm).trans ce))
  have two := sparseTwo (W := W) h he hf ef
  have t2 : t = 2 := by omega
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((Z.erase i).erase j).card by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ji,jz⟩),card_erase_of_mem hi]
    omega)
  obtain ⟨kj,hk⟩ := mem_erase.mp hk
  obtain ⟨ki,kz⟩ := mem_erase.mp hk
  obtain ⟨g,hg,cg,rg⟩ := witness k kz
  have eg : e ≠ g := fun eq => ki (cg.symm.trans ((congrArg c eq.symm).trans ce))
  have fg : f ≠ g := fun eq => kj (cg.symm.trans ((congrArg c eq.symm).trans cf))
  have three := sparseThree (W := W) h he hf hg ef eg fg
  omega

private def crossRow (S : Fam) (H : Edge) (x : V) :=
  Hᶜ.filter fun w => ({x,w} : Edge) ∈ S

private theorem rowInv {S : Fam} {H : Edge} {x : V} (hx : x ∈ H) :
    Set.InjOn (fun w => ({x,w} : Edge)) (↑(crossRow S H x) : Set V) := by
  intro a ha b _ eq
  have na : a ∉ H := mem_compl.mp (mem_filter.mp (mem_coe.mp ha)).1
  change ({x,a} : Edge) = {x,b} at eq
  have hm : a ∈ ({x,b} : Edge) := by rw [← eq]; simp
  exact mem_singleton.mp ((mem_insert.mp hm).resolve_left (fun ax => na (ax.symm ▸ hx)))

private theorem rowFresh {S K : Fam} {H J : Edge} {x : V} (h : Basis S K H)
    (hx : x ∈ H) (jh : J ⊆ H) (jx : x ∉ J) (w : V) (hw : w ∈ crossRow S H x) :
    ({x,w} : Edge) ∉ stage S K H J := by
  have low : w ∉ H := mem_compl.mp (mem_filter.mp hw).1
  have ne : x ≠ w := fun eq => low (eq ▸ hx)
  intro inF
  rcases mem_union.mp inF with hi | hj
  · rcases mem_union.mp hi with hk | hp
    · rw [h.big] at hk
      have big := (mem_filter.mp hk).2
      rw [card_pair ne] at big
      omega
    exact low ((mem_filter.mp hp).2.2 (mem_insert_of_mem (mem_singleton_self _)))
  · obtain ⟨v,hv⟩ := (mem_filter.mp hj).2
    obtain ⟨vw,vj⟩ := mem_inter.mp hv
    rcases mem_insert.mp vw with rfl|vw
    · exact jx vj
    · exact low (mem_singleton.mp vw ▸ jh vj)

private theorem rowGrows {S K : Fam} {H J : Edge} {x : V} (h : Basis S K H)
    (hx : x ∈ H) :
    stage S K H (insert x J) =
      stage S K H J ∪ (crossRow S H x).image (fun w => ({x,w} : Edge)) := by
  ext e
  constructor
  · intro he
    rcases mem_union.mp he with hi | hj
    · exact mem_union_left _ (mem_union_left _ hi)
    obtain ⟨es,v,hv⟩ := mem_filter.mp hj
    obtain ⟨ve,vj⟩ := mem_inter.mp hv
    rcases mem_insert.mp vj with vx | vj
    · subst v
      by_cases eh : e ⊆ H
      · apply mem_union_left
        apply mem_union_left
        by_cases two : e.card = 2
        · exact mem_union_right _ (mem_filter.mpr ⟨es,two,eh⟩)
        · apply mem_union_left
          rw [h.big]
          have := (h.size e es).1
          exact mem_filter.mpr ⟨es,by omega⟩
      by_cases ek : e ∈ K
      · exact mem_union_left _ (firstPart ek)
      obtain ⟨w,we,wn⟩ := not_subset.mp eh
      have size := (h.size e es).1
      have ub : e.card ≤ 2 := by
        rw [h.big] at ek
        by_contra! he
        exact ek (mem_filter.mpr ⟨es,he⟩)
      have sub : ({x,w} : Edge) ⊆ e := insert_subset_iff.mpr ⟨ve,singleton_subset_iff.mpr we⟩
      have eq : ({x,w} : Edge) = e := eq_of_subset_of_card_le sub (by
        rw [card_pair (show x ≠ w from fun hw => wn (hw ▸ hx))]
        exact ub)
      exact mem_union_right _ (mem_image.mpr ⟨w,mem_filter.mpr
        ⟨mem_compl.mpr wn,eq.symm ▸ es⟩,eq⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨es,v,mem_inter.mpr ⟨ve,vj⟩⟩))
  · intro he
    rcases mem_union.mp he with ho | hn
    · rcases mem_union.mp ho with hi | hj
      · exact mem_union_left _ hi
      obtain ⟨es,v,hv⟩ := mem_filter.mp hj
      obtain ⟨ve,vj⟩ := mem_inter.mp hv
      exact mem_union_right _ (mem_filter.mpr ⟨es,v,mem_inter.mpr ⟨ve,mem_insert_of_mem vj⟩⟩)
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp hn
      exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hw).2,x,
        mem_inter.mpr ⟨mem_insert_self ..,mem_insert_self ..⟩⟩)

private theorem rowRoom {S F : Fam} {W H : Edge} {x : V} (hx : x ∈ H)
    (sub : F ⊆ S) (hw : W ⊆ crossRow S H x)
    (fresh : ∀ w ∈ W, ({x,w} : Edge) ∉ F) :
    W.card + degree F x ≤ degree S x := by
  let T := W.image fun w => ({x,w} : Edge)
  have eq : T.card = W.card := card_image_of_injOn (fun _ ha _ hb =>
    rowInv hx (hw ha) (hw hb))
  have apart : Disjoint T (F.filter (x ∈ ·)) := by
    rw [disjoint_left]
    intro e he hf
    obtain ⟨w,ww,rfl⟩ := mem_image.mp he
    exact fresh w ww (mem_filter.mp hf).1
  have cov : T ∪ F.filter (x ∈ ·) ⊆ S.filter (x ∈ ·) := by
    intro e he
    rcases mem_union.mp he with hn | ho
    · obtain ⟨w,ww,rfl⟩ := mem_image.mp hn
      exact mem_filter.mpr ⟨(mem_filter.mp (hw ww)).2,mem_insert_self ..⟩
    · exact filter_subset_filter _ sub ho
  have bound := card_le_card cov
  rw [card_union_of_disjoint apart,eq] at bound
  exact bound

private theorem beforeSmaller {S F : Fam} {x w : V} (sub : F ⊆ S)
    (ine : ({x,w} : Edge) ∈ S) (out : ({x,w} : Edge) ∉ F) :
    degree F w < degree S w := by
  refine card_lt_card ⟨filter_subset_filter _ sub,?_⟩
  intro reverse
  exact out (mem_filter.mp (reverse (mem_filter.mpr ⟨ine,mem_insert_of_mem (mem_singleton_self _)⟩))).1

private def choicesAt (F : Fam) (c : Edge → V) (x w : V) :=
  (labels F c x ∪ labels F c w)ᶜ

-- At most one pair at each earlier center can receive this color. Every
-- other point in W seeing it must be in the corresponding triple class.
private theorem tripleLoad {S K : Fam} {H J W B : Edge} {c : Edge → V}
    (h : Basis S K H) (good : lawful (stage S K H J) c)
    (hw : ∀ w ∈ W, w ∉ H)
    (load : ∀ w ∈ W, B ⊆ labels (stage S K H J) c w)
    (i : V) (hi : i ∈ B) :
    W.card ≤ (∑ e ∈ K.filter fun e => c e = i, (e ∩ W).card) + J.card := by
  obtain ⟨U,cu,away⟩ := outerUsed h good hw i
  let F := K.filter fun e => c e = i
  have sub : W ⊆ (F.biUnion fun e => e ∩ W) ∪ U := by
    intro w ww
    by_cases wu : w ∈ U
    · exact mem_union_right _ wu
    obtain ⟨e,he,ci⟩ := mem_image.mp (load w ww hi)
    obtain ⟨ef,we⟩ := mem_filter.mp he
    exact mem_union_left _ (mem_biUnion.mpr
      ⟨e,mem_filter.mpr ⟨away w ww wu e ef we ci,ci⟩,mem_inter.mpr ⟨we,ww⟩⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_biUnion_le cu))

private theorem loneClass {S K : Fam} {H J W B : Edge} {c : Edge → V}
    (h : Basis S K H) (good : lawful (stage S K H J) c)
    (hw : ∀ w ∈ W, w ∉ H) (more : J.card < W.card)
    (load : ∀ w ∈ W, B ⊆ labels (stage S K H J) c w)
    (i : V) (hi : i ∈ B \ doubles K c) :
    ∃ b ∈ K, c b = i ∧ W.card ≤ (b ∩ W).card + J.card := by
  obtain ⟨bi,nottwo⟩ := mem_sdiff.mp hi
  have small : (K.filter fun e => c e = i).card ≤ 1 := by
    by_contra! two
    exact nottwo (mem_filter.mpr ⟨mem_univ _,two⟩)
  have ht := tripleLoad h good hw load i bi
  have nonzero : (K.filter fun e => c e = i).card ≠ 0 := by
    intro hz
    rw [card_eq_zero.mp hz,sum_empty,zero_add] at ht
    exact not_le_of_gt more ht
  obtain ⟨b,eq⟩ := card_eq_one.mp (show (K.filter fun e => c e = i).card = 1 by omega)
  rw [eq,sum_singleton] at ht
  have hb := mem_filter.mp (show b ∈ K.filter fun e => c e = i from eq.symm ▸ mem_singleton_self _)
  exact ⟨b,hb.1,hb.2,ht⟩

-- Two centers. At the second row any color of B must cover at least
-- a-1 points by at most two triples. Their ordered pairs have a limit.
private theorem twoArithmetic {a b s d : ℕ} (ba : b ≤ 4) (hs : s ≤ 3)
    (dc : d+s ≤ 12) (room : a+s ≤ d) (bad : 12 < a+b+s)
    (size : a ≤ 7) (price : 4*(b*a) ≤ a*(a-1)+16*b) : False := by
  interval_cases a <;> norm_num at price <;> omega

private theorem twoCenters {S K : Fam} {H J W B : Edge} {x : V} {c : Edge → V}
    (h : Basis S K H) (p : Paint K H c)
    (hx : x ∈ H) (hh : H.card = 2) (jh : J ⊆ H) (jx : x ∉ J)
    (good : lawful (stage S K H J) c)
    (hw : ∀ w ∈ W, w ∉ H)
    (load : ∀ w ∈ W, B ⊆ labels (stage S K H J) c w)
    (hb : B.card < H.card+4)
    (sd : W.card + degree (stage S K H J) x ≤ degree S x)
    (bad : 12 < W.card + B.card + degree (stage S K H J) x) : False := by
  have front := boundTitle h hx jh jx
  have busy := h.shape.busy x hx
  obtain ⟨ht,hk,_⟩ := h.top x hx
  have jc := card_lt_card (show J ⊂ H from ⟨jh,fun hj => jx (hj hx)⟩)
  have ja : J.card ≤ 1 := by omega
  have ac : 5 ≤ W.card := by omega
  let F (i : V) := K.filter fun e => c e = i
  have per (i : V) (hi : i ∈ B) :
      W.card ≤ (∑ e ∈ F i, (e ∩ W).card) + 1 :=
    (tripleLoad h good hw load i hi).trans (Nat.add_le_add_left ja _)
  have few : B.card ≤ 4 := by
    by_contra! no
    have ext := le_card_sdiff (doubles K c) B
    have ex := p.excess
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (B \ doubles K c).card by omega)
    obtain ⟨e,he,_,lo⟩ := loneClass h good hw (by omega) load i hi
    have top := (card_le_card (show e ∩ W ⊆ e from inter_subset_left)).trans
      (h.size e (basePart h he)).2
    omega
  have hit : W.card ≤ 7 := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < B.card by omega)
    have lo := per i hi
    have up : (∑ e ∈ F i, (e ∩ W).card) ≤ ∑ _e ∈ F i, 3 :=
      sum_le_sum fun e he => (card_le_card inter_subset_left).trans
        (h.size e (basePart h (mem_filter.mp he).1)).2
    rw [sum_const,smul_eq_mul] at up
    have cf : (F i).card ≤ 2 := p.limit i
    omega
  let cost (e : Edge) := (e ∩ W).card * ((e ∩ W).card - 1)
  have perCost (i : V) (hi : i ∈ B) : 4 * W.card ≤ (∑ e ∈ F i, cost e) + 16 := by
    have hi' : ∑ e ∈ F i, 4*(e ∩ W).card ≤ ∑ e ∈ F i, (cost e + 6) := by
      refine sum_le_sum ?_
      intro e he
      have hc := (card_le_card (show e ∩ W ⊆ e from inter_subset_left)).trans
        (h.size e (basePart h (mem_filter.mp he).1)).2
      unfold cost
      interval_cases (e ∩ W).card <;> decide
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at hi'
    have cf : (F i).card ≤ 2 := p.limit i
    have lo := per i hi
    omega
  have allCost : (∑ i ∈ B, ∑ e ∈ F i, cost e) ≤ W.card*(W.card-1) := by
    have up : (∑ e ∈ K, cost e) ≤ W.card*(W.card-1) := h.cost K (basePart h) W
    rw [← sum_fiberwise_of_maps_to (g := c) (t := univ) (fun _ _ => mem_univ _)] at up
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun _ _ _ => Nat.zero_le _).trans up
  have tot := sum_le_sum perCost
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    mul_left_comm B.card 4,mul_comm B.card 16] at tot
  exact twoArithmetic few (by omega) (by omega) sd bad hit
    (tot.trans (Nat.add_le_add_right allCost _))

-- A double color on two tags avoiding z can cover at most four low
-- points. Every colored pair through a low point uses a prior center.
private theorem spareDouble {S K : Fam} {H J W B : Edge} {z : V} {c : Edge → V}
    (h : Basis S K H) (p : Paint K H c) (hh : H.card = 3)
    (jh : J ⊆ H) (jz : z ∉ J) (fin : Final K H c z)
    (good : lawful (stage S K H J) c)
    (hw : ∀ w ∈ W, w ∉ H) (ac : 5 ≤ W.card)
    (load : ∀ w ∈ W, B ⊆ labels (stage S K H J) c w) :
    ∃ i ∈ doubles K c, i ∉ B ∧ i ∉ (K.filter fun e => z ∈ e).image c := by
  obtain ⟨zh,_,a,ha,b,hb,ne,eq,za,zb,ah,bh⟩ := fin hh
  have same : K.filter (fun e => c e = c a) = {a,b} := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · exact insert_subset_iff.mpr ⟨mem_filter.mpr ⟨ha,rfl⟩,
        singleton_subset_iff.mpr (mem_filter.mpr ⟨hb,eq.symm⟩)⟩
    · rw [card_pair ne]
      exact p.limit _
  have doubled : c a ∈ doubles K c :=
    mem_filter.mpr ⟨mem_univ _,by rw [same,card_pair ne]⟩
  have zfree : c a ∉ (K.filter fun e => z ∈ e).image c := by
    intro hz
    obtain ⟨e,he,ec⟩ := mem_image.mp hz
    obtain ⟨ek,ze⟩ := mem_filter.mp he
    have et : e ∈ ({a,b} : Fam) := same ▸ mem_filter.mpr ⟨ek,ec⟩
    rcases mem_insert.mp et with rfl | eb
    · exact za ze
    exact zb (mem_singleton.mp eb ▸ ze)
  refine ⟨c a,doubled,?_,zfree⟩
  intro ca
  let T := (stage S K H J).filter fun e => c e = c a
  let P := H.erase z
  have cover : W ⊆ T.biUnion fun e => e ∩ W := by
    intro w ww
    obtain ⟨e,he,ce⟩ := mem_image.mp (load w ww ca)
    obtain ⟨ef,we⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨ef,ce⟩,mem_inter.mpr ⟨we,ww⟩⟩
  have dis : (↑T : Set Edge).PairwiseDisjoint (fun e => e ∩ P) := by
    intro e he f hf ne
    obtain ⟨ef,ei⟩ := mem_filter.mp (mem_coe.mp he)
    obtain ⟨ff,fi⟩ := mem_filter.mp (mem_coe.mp hf)
    have apart : Disjoint e f := by
      by_contra hit
      exact good _ ef _ ff ne (not_disjoint_iff_nonempty_inter.mp hit) (ei.trans fi.symm)
    exact apart.mono inter_subset_left inter_subset_left
  have charge (e : Edge) (he : e ∈ T) : (e ∩ W).card ≤ 2 * (e ∩ P).card := by
    obtain ⟨ef,ei⟩ := mem_filter.mp he
    by_cases hit : (e ∩ W).Nonempty
    · have used : (e ∩ P).Nonempty := by
        by_cases ek : e ∈ K
        · have et : e ∈ ({a,b} : Fam) := same ▸ mem_filter.mpr ⟨ek,ei⟩
          have px (f : Edge) (hf : (f ∩ H).Nonempty) (zf : z ∉ f) : (f ∩ P).Nonempty := by
            obtain ⟨w,hw⟩ := hf
            obtain ⟨wf,wh⟩ := mem_inter.mp hw
            exact ⟨w,mem_inter.mpr ⟨wf,mem_erase.mpr ⟨fun eq => zf (eq ▸ wf),wh⟩⟩⟩
          rcases mem_insert.mp et with rfl | eb
          · exact px _ ah za
          rw [mem_singleton.mp eb]
          exact px _ bh zb
        obtain ⟨w,ww⟩ := hit
        obtain ⟨we,wh⟩ := mem_inter.mp ww
        have side := (simpleCross h ef ek).2.resolve_left (fun eh => hw w wh (eh we))
        obtain ⟨v,hv⟩ := side
        obtain ⟨ve,vj⟩ := mem_inter.mp hv
        exact ⟨v,mem_inter.mpr ⟨ve,mem_erase.mpr ⟨fun eq => jz (eq ▸ vj),jh vj⟩⟩⟩
      have pos := card_pos.mpr used
      obtain ⟨v,hv⟩ := used
      obtain ⟨ve,vp⟩ := mem_inter.mp hv
      have sub : e ∩ W ⊆ e.erase v := by
        intro w ww
        obtain ⟨we,wh⟩ := mem_inter.mp ww
        exact mem_erase.mpr ⟨fun eq => hw w wh (eq.symm ▸ mem_of_mem_erase vp),we⟩
      have up := card_le_card sub
      rw [card_erase_of_mem ve] at up
      have := (h.size e (stagePart h ef)).2
      omega
    rw [not_nonempty_iff_eq_empty.mp hit,card_empty]
    exact Nat.zero_le _
  have cap : W.card ≤ 2 * P.card := by
    calc
      _ ≤ ∑ e ∈ T, (e ∩ W).card := (card_le_card cover).trans card_biUnion_le
      _ ≤ ∑ e ∈ T, 2 * (e ∩ P).card := sum_le_sum charge
      _ = 2 * (T.biUnion fun e => e ∩ P).card := by rw [← mul_sum,card_biUnion dis]
      _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card (by
        intro v hv
        obtain ⟨e,_,hv⟩ := mem_biUnion.mp hv
        exact (mem_inter.mp hv).2))
  have cp : P.card = 2 := by rw [show P = H.erase z from rfl,card_erase_of_mem zh,hh]
  omega

private theorem threeCenters {S K : Fam} {H J W B : Edge} {x z : V} {c : Edge → V}
    (h : Basis S K H) (p : Paint K H c)
    (hx : x ∈ H) (hh : H.card = 3) (jh : J ⊆ H) (jx : x ∉ J) (jz : z ∉ J)
    (fin : Final K H c z) (good : lawful (stage S K H J) c)
    (hw : ∀ w ∈ W, w ∉ H)
    (pair : ∀ w ∈ W, ({x,w} : Edge) ∈ S)
    (fresh : ∀ w ∈ W, ({x,w} : Edge) ∉ stage S K H J)
    (load : ∀ w ∈ W, B ⊆ labels (stage S K H J) c w)
    (free : ∀ i ∈ B, i ∉ labels (stage S K H J) c x)
    (hb : B.card < H.card+4)
    (sd : W.card + degree (stage S K H J) x ≤ degree S x)
    (bad : 12 < W.card + B.card + degree (stage S K H J) x) : False := by
  have front := boundTitle h hx jh jx
  have busy := h.shape.busy x hx
  have top := (h.top x hx).2.2 hh
  have bc : 4 ≤ B.card := by omega
  have jt : J.card ≤ 2 := by
    have := card_lt_card (show J ⊂ H from ⟨jh,fun hj => jx (hj hx)⟩)
    omega
  let F := chosen (K \ tags K H) c B
  have fs : F ⊆ S := (filter_subset _ _).trans (sdiff_subset.trans (basePart h))
  have hit (w : V) (ww : w ∈ W) : B.card ≤ degree F w + 2 :=
    tagLoad h hh hx (hw w ww) (pair w ww) (fresh w ww) (load w ww)
  have fb : F.card ≤ B.card := chosenBound B (p.marked hh)
  have ac : 5 ≤ W.card := by
    have c2 := capCount h fs hit 2 2 (fun n hn => by interval_cases n <;> decide)
    by_contra! small
    interval_cases W.card <;> norm_num at c2 <;> omega
  obtain ⟨i,idb,ib,iz⟩ := spareDouble h p hh jh jz fin good hw ac load
  let Z := B \ doubles K c
  have zm : 0 < Z.card := by
    have s : B ∩ doubles K c ⊆ (doubles K c).erase i := by
      intro j hj
      exact mem_erase.mpr ⟨fun eq => ib (eq ▸ (mem_inter.mp hj).1),(mem_inter.mp hj).2⟩
    have up := card_le_card s
    rw [card_erase_of_mem idb] at up
    have db := p.excess
    change 0 < (B \ doubles K c).card
    rw [card_sdiff,inter_comm]
    omega
  have one := loneClass h good hw (by omega) load
  have xz : x = z := by
    obtain ⟨u,hu⟩ := card_pos.mp zm
    obtain ⟨e,he,_,lo⟩ := one u hu
    have top := (card_le_card (show e ∩ W ⊆ e from inter_subset_left)).trans
      (h.size e (basePart h he)).2
    have sub : insert x J ⊆ H := insert_subset_iff.mpr ⟨hx,jh⟩
    have same := eq_of_subset_of_card_le sub (by rw [card_insert_of_notMem jx]; omega)
    exact (mem_insert.mp (show z ∈ insert x J by rw [same]; exact (fin hh).1)).resolve_right jz
      |>.symm
  subst x
  let R := K.filter fun e => z ∈ e
  have inj : Set.InjOn c (↑R : Set Edge) := by
    intro a ha b hb eq
    obtain ⟨ak,za⟩ := mem_filter.mp (mem_coe.mp ha)
    obtain ⟨bk,zb⟩ := mem_filter.mp (mem_coe.mp hb)
    by_contra ne
    exact p.proper _ ak _ bk ne ⟨z,mem_inter.mpr ⟨za,zb⟩⟩ eq
  have dd : insert i (R.image c) ⊆ doubles K c := by
    refine insert_subset_iff.mpr ⟨idb,?_⟩
    intro k hk
    obtain ⟨e,he,rfl⟩ := mem_image.mp hk
    exact (fin hh).2.1 e (mem_filter.mp he).1 (mem_filter.mp he).2
  have dis : Disjoint (B ∩ doubles K c) (insert i (R.image c)) := by
    refine disjoint_left.mpr ?_
    intro k hk he
    have kb := (mem_inter.mp hk).1
    rcases mem_insert.mp he with rfl | kr
    · exact ib kb
    obtain ⟨e,he,ek⟩ := mem_image.mp kr
    exact free _ kb (mem_image.mpr ⟨e,mem_filter.mpr
      ⟨firstPart (mem_filter.mp he).1,(mem_filter.mp he).2⟩,ek⟩)
  have n : 3 ≤ Z.card := by
    have cb := (card_le_card (union_subset (show B ∩ doubles K c ⊆ doubles K c from
      inter_subset_right) dd)).trans p.excess
    rw [card_union_of_disjoint dis,card_insert_of_notMem iz,card_image_of_injOn inj] at cb
    have cr : R.card = 2 := h.shape.two hh z hx
    change 3 ≤ (B \ doubles K c).card
    rw [card_sdiff,inter_comm]
    omega
  exact noWitnessSet (W := W) (Z := Z) (c := c) h ac jt zm (fun _ => by omega) one

private theorem rowHall {S K : Fam} {H J : Edge} {x z : V} {c : Edge → V}
    (h : Basis S K H) (p : Paint K H c)
    (hx : x ∈ H) (jh : J ⊆ H) (jx : x ∉ J) (jz : z ∉ J)
    (fin : Final K H c z) (good : lawful (stage S K H J) c)
    (W : Edge) (hw : W ⊆ crossRow S H x) :
    W.card ≤ (W.biUnion (choicesAt (stage S K H J) c x)).card := by
  let F := stage S K H J
  let U := W.biUnion (choicesAt F c x)
  let B := (labels F c x ∪ U)ᶜ
  have low (w : V) (ww : w ∈ W) : w ∉ H := mem_compl.mp (mem_filter.mp (hw ww)).1
  have pair (w : V) (ww : w ∈ W) : ({x,w} : Edge) ∈ S := (mem_filter.mp (hw ww)).2
  have fresh (w : V) (ww : w ∈ W) : ({x,w} : Edge) ∉ F := rowFresh h hx jh jx w (hw ww)
  have free (i : V) (hi : i ∈ B) : i ∉ labels F c x :=
    fun hi' => mem_compl.mp hi (mem_union_left _ hi')
  have loaded (w : V) (ww : w ∈ W) : B ⊆ labels F c w := by
    intro i hi
    by_contra nw
    have avail : i ∈ choicesAt F c x w := mem_compl.mpr fun he =>
      nw ((mem_union.mp he).resolve_left (free i hi))
    exact mem_compl.mp hi (mem_union_right _ (mem_biUnion.mpr ⟨w,ww,avail⟩))
  change W.card ≤ U.card
  by_contra! small
  obtain ⟨w,ww⟩ := card_pos.mp (show 0 < W.card by omega)
  have prev := beforeSmaller (stagePart h) (pair w ww) (fresh w ww)
  change degree F w < degree S w at prev
  have ld := h.low w (low w ww)
  have hb : B.card < H.card+4 := lt_of_le_of_lt (card_le_card (loaded w ww))
    (lt_of_le_of_lt card_image_le (show degree F w < H.card+4 by omega))
  have bad : 12 < W.card + B.card + degree F x := by
    have used : (labels F c x).card ≤ degree F x := card_image_le
    have le := card_union_le (labels F c x) U
    have eq : B.card = 12 - (labels F c x ∪ U).card := by rw [card_compl,Fintype.card_fin]
    omega
  have room := rowRoom hx (stagePart h) hw fresh
  rcases show H.card = 2 ∨ H.card = 3 from by
    have := h.high
    have := h.shape.few
    omega with hi|hi
  · exact twoCenters h p hx hi jh jx good low loaded hb room bad
  · exact threeCenters h p hx hi jh jx jz fin good low pair fresh loaded free hb room bad

-- A star extension leaves the restrictions to K unchanged.
private theorem copyPaint {K : Fam} {H : Edge} {c f : Edge → V} {z : V}
    (p : Paint K H c) (fin : Final K H c z)
    (same : ∀ e ∈ K, f e = c e) : Paint K H f ∧ Final K H f z := by
  have cls (i : V) :
      K.filter (fun e => f e = i) = K.filter (fun e => c e = i) := by
    ext e
    by_cases ek : e ∈ K
    · simp [ek,same e ek]
    simp [ek]
  have db : doubles K f = doubles K c := by
    unfold doubles
    exact filter_congr fun i _ => by rw [cls i]
  have last : Final K H f z := by
    intro eq
    obtain ⟨hz,allz,a,ha,b,hb,ne,co,both⟩ := fin eq
    exact ⟨hz,fun e he ze => by rw [same e he,db]; exact allz _ he ze,
      a,ha,b,hb,ne,by rw [same a ha,same b hb,co],both⟩
  refine ⟨⟨?_,?_,by rw [db]; exact p.excess,fun eq => ⟨z,last eq⟩,?_⟩,last⟩
  · intro a ha b hb ne hit
    rw [same a ha,same b hb]
    exact p.proper a ha b hb ne hit
  · intro i
    rw [cls i]
    exact p.limit _
  · intro eq a ha b hb co
    rw [same a (mem_sdiff.mp ha).1,same b (mem_sdiff.mp hb).1] at co
    exact p.marked eq ha hb co

private def ready (S K : Fam) (H J : Edge) (z : V) : Prop :=
  ∃ c : Edge → V, lawful (stage S K H J) c ∧ Paint K H c ∧ Final K H c z

private theorem seed {S K : Fam} {H : Edge} (h : Basis S K H)
    {c : Edge → V} {z : V} (p : Paint K H c) (fin : Final K H c z) :
    ready S K H ∅ z := by
  have hd : Disjoint K (inner S H) := by
    refine disjoint_left.mpr ?_
    intro b hb hi
    have := h.shape.tri b hb
    have := (mem_filter.mp hi).2.1
    omega
  have hall : ∀ W ⊆ inner S H, W.Nonempty → ∃ e ∈ W, W.card + (around K e).card ≤ 12 := by
    rintro W hw ⟨e,he⟩
    have sub : W ⊆ H.powersetCard 2 := by
      intro b hb
      obtain ⟨_,two,bh⟩ := mem_filter.mp (hw hb)
      exact mem_powersetCard.mpr ⟨bh,two⟩
    have cap := card_le_card sub
    rw [card_powersetCard] at cap
    have few := h.shape.few
    obtain ⟨_,two,eh⟩ := mem_filter.mp (hw he)
    have bound : (around K e).card ≤ e.card * 2 := around_le _ fun x xe => h.shape.busy x (eh xe)
    refine ⟨e,he,?_⟩
    have upper : H.card.choose 2 ≤ 3 := by interval_cases H.card <;> decide
    omega
  obtain ⟨f,hf,_,keep⟩ := grow_colors p.proper hd hall
  refine ⟨f,?_,copyPaint p fin keep⟩
  simpa [stage] using hf

private theorem addRow {S K : Fam} {H J : Edge} {x z : V}
    (h : Basis S K H) (hx : x ∈ H) (jh : J ⊆ H) (jx : x ∉ J) (jz : z ∉ J)
    (prev : ready S K H J z) : ready S K H (insert x J) z := by
  obtain ⟨c,gc,p,fin⟩ := prev
  let Y := crossRow S H x
  let F := stage S K H J
  let L := choicesAt F c x
  have hall (W : Finset Y) : W.card ≤ (W.biUnion fun w => L w.val).card := by
    have ha := rowHall h p hx jh jx jz fin gc (W.image Subtype.val) (by
      intro v hv
      obtain ⟨w,_,rfl⟩ := mem_image.mp hv
      exact w.property)
    rw [card_image_of_injective _ Subtype.val_injective,image_biUnion] at ha
    exact ha
  obtain ⟨g,gi,gl⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun w : Y => L w.val)).mp hall
  let R : Edge → Prop := fun e => ∃ w : Y, e = {x,w.val}
  let f := fun e : Edge => if hp : R e then g (Classical.choose hp) else c e
  have same (e : Edge) (he : e ∈ F) : f e = c e := by
    have out : ¬ R e := by
      rintro ⟨w,rfl⟩
      exact rowFresh h hx jh jx _ w.property he
    simp only [f,dif_neg out]
  have row (w : Y) : f {x,w.val} = g w := by
    have inR : R {x,w.val} := ⟨w,rfl⟩
    dsimp only [f]
    rw [dif_pos inR]
    exact congrArg g (Subtype.ext (rowInv hx (Classical.choose inR).property w.property
      (Classical.choose_spec inR).symm))
  have split (e : Edge) (he : e ∈ stage S K H (insert x J)) : e ∈ F ∨ R e := by
    rw [rowGrows h hx] at he
    rcases mem_union.mp he with hf | hr
    · exact Or.inl hf
    obtain ⟨w,hw,eq⟩ := mem_image.mp hr
    exact Or.inr ⟨⟨w,hw⟩,eq.symm⟩
  have sep (w : Y) (b : Edge) (hb : b ∈ F) (hit : (({x,w.val} : Edge) ∩ b).Nonempty) :
      f {x,w.val} ≠ f b := by
    rw [row,same b hb]
    intro eq
    apply mem_compl.mp (show g w ∈ (labels F c x ∪ labels F c w.val)ᶜ from gl w)
    obtain ⟨u,hu⟩ := hit
    obtain ⟨uw,ub⟩ := mem_inter.mp hu
    rcases mem_insert.mp uw with ux | uw
    · exact mem_union_left _ (mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,ux ▸ ub⟩,eq.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,mem_singleton.mp uw ▸ ub⟩,eq.symm⟩)
  have keep (e : Edge) (he : e ∈ K) : f e = c e := same e (firstPart he)
  refine ⟨f,?_,copyPaint p fin keep⟩
  · intro a ha b hb ne hit
    rcases split a ha with ao | ⟨w,rfl⟩ <;> rcases split b hb with bo | ⟨v,rfl⟩
    · rw [same a ao,same b bo]
      exact gc _ ao _ bo ne hit
    · exact (sep v a ao (by rwa [inter_comm])).symm
    · exact sep w b bo hit
    rw [row,row]
    intro eq
    exact ne (by rw [gi eq])

-- Hold z until the last star.
private theorem allRows {S K : Fam} {H : Edge} {c : Edge → V}
    (h : Basis S K H) (p : Paint K H c) : ∃ c, lawful S c := by
  obtain ⟨z,hz,fin⟩ : ∃ z ∈ H, Final K H c z := by
    by_cases eq : H.card = 3
    · obtain ⟨z,hz,hz'⟩ := p.last eq
      exact ⟨z,hz,fun _ => ⟨hz,hz'⟩⟩
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < H.card from lt_of_lt_of_le (by decide) h.high)
    exact ⟨z,hz,fun he => (eq he).elim⟩
  have steps (J : Edge) (jh : J ⊆ H) (jz : z ∉ J) : ready S K H J z := by
    induction J using Finset.induction_on with
    | empty => exact seed h p fin
    | @insert x J jx ih =>
      obtain ⟨xh,jh⟩ := insert_subset_iff.mp jh
      have no : z ∉ J := fun hmem => jz (mem_insert_of_mem hmem)
      exact addRow h xh jh jx no (ih jh no)
  have done := addRow h hz (erase_subset z H) (notMem_erase _ _) (notMem_erase _ _)
    (steps (H.erase z) (erase_subset z H) (notMem_erase _ _))
  rw [insert_erase hz] at done
  obtain ⟨f,hf,_⟩ := done
  have sub : S ⊆ stage S K H H := by
    intro b hb
    by_cases two : b.card = 2
    · exact mem_union_right _ (mem_filter.mpr ⟨hb,h.cover b hb two⟩)
    apply firstPart
    rw [h.big]
    have := (h.size b hb).1
    exact mem_filter.mpr ⟨hb,by omega⟩
  exact ⟨f,fun a ha b hb => hf a (sub ha) b (sub hb)⟩

open private exists_min_uncolorable colorable_iff_subtype sum_pairs_in_subset
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

private theorem vol84 {L K : Fam} (h : Full L K) : (∑ b ∈ L, b.card) = 84 := by
  have e (b : Edge) (hb : b ∈ L) : b.card = 2 + if 3 ≤ b.card then 1 else 0 := by
    have := h.size b hb
    split <;> omega
  have big : (L.filter fun b => 3 ≤ b.card).card = 16 := by
    change (large L).card = 16
    rw [← h.big,h.count]
  rw [sum_congr rfl e,sum_add_distrib,sum_const,smul_eq_mul,← card_filter,big,h.total]

private theorem addTriples {L K S : Fam} (f : Full L K) (sub : S ⊆ L)
    (high : 2 ≤ (highs S).card) (sh : Shape K (highs S))
    (pairs : ∀ e ∈ S, e.card = 2 → (e ∩ highs S).Nonempty)
    (degL : ∀ x, degree L x ≤ 10 ∧ degree L x + degree K x ≤ 11)
    (three : (highs S).card = 3 → ∀ x ∈ highs S, degree L x = 9) :
    Basis (K ∪ S) K (highs S) := by
  let T := K ∪ S
  let H := highs S
  have kl : K ⊆ L := by rw [f.big]; exact filter_subset _ _
  have tl : T ⊆ L := union_subset kl sub
  have bound (x : V) : degree T x ≤ degree L x := card_le_card (filter_subset_filter _ tl)
  have touch (b : Edge) (bt : b ∈ T) (out : b ∉ K) : (b ∩ H).Nonempty := by
    have bs := (mem_union.mp bt).resolve_left out
    have size := f.size b (tl bt)
    have small : b.card < 3 := by
      by_contra! big
      exact out (f.big.symm ▸ (show b ∈ large L from mem_filter.mpr ⟨tl bt,big⟩))
    exact pairs b bs (by omega)
  refine ⟨sh,high,fun b bt => f.size b (tl bt),
    fun a at' b bt => f.joint a (tl at') b (tl bt),?_,?_,?_,?_,?_⟩
  · intro b bt two
    exact touch b bt (fun bk => by have := sh.tri b bk; omega)
  · ext e
    constructor
    · intro ek
      exact mem_filter.mpr ⟨mem_union_left _ ek,(sh.tri e ek).ge⟩
    intro he
    obtain ⟨et,big⟩ := mem_filter.mp he
    rw [f.big]
    exact mem_filter.mpr ⟨tl et,big⟩
  · intro w low
    have lc : degree (T \ K) w ≤ H.card := by
      refine startsAt f.joint low (sdiff_subset.trans tl) ?_
      intro e he _
      exact touch _ (mem_sdiff.mp he).1 (mem_sdiff.mp he).2
    have decomp : degree T w ≤ degree K w + degree (T \ K) w := by
      refine (card_le_card ?_).trans (card_union_le (K.filter (w ∈ ·)) ((T \ K).filter (w ∈ ·)))
      intro e he
      obtain ⟨et,we⟩ := mem_filter.mp he
      by_cases ek : e ∈ K
      · exact mem_union_left _ (mem_filter.mpr ⟨ek,we⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨et,ek⟩,we⟩)
    have hb := (degL w).2
    have up := bound w
    change degree T w ≤ H.card + 4
    change 2 ≤ H.card at high
    omega
  · intro x hx
    have up := bound x
    exact ⟨up.trans (degL x).1,(Nat.add_le_add_right up _).trans (degL x).2,
      fun eq => up.trans (three eq _ hx).le⟩
  · intro F fT W
    exact sum_pairs_in_subset (fun a ha b hb => f.joint a (tl (fT ha)) b (tl (fT hb))) W

private theorem solve {L K : Fam} (f : Full L K) :
    ∃ c : L → Fin 12, ∀ a b, a ≠ b → (a.val ∩ b.val).Nonempty → c a ≠ c b := by
  apply colorable_iff_subtype.mp
  by_contra bad
  obtain ⟨S,sub,no,del⟩ := exists_min_uncolorable bad
  have v : (∑ b ∈ S, b.card) ≤ 84 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans (vol84 f).le
  have h : Critical S := ⟨fun b hb => f.size _ (sub hb),
    fun a ha b hb => f.joint a (sub ha) b (sub hb),v,no,del⟩
  obtain ⟨sh,cover,deg,three⟩ := structure_points f sub (spokes h)
  have high : 2 ≤ (highs S).card :=
    E19H4H1Kempe.h8_card_ge_two_fin12 L S (fun b hb => (f.size b hb).1) f.joint f.cover
      (fun b hb => (f.size b hb).2.trans (by decide)) (by rw [f.total]; decide)
      sub h.bad h.erase
  obtain ⟨c,p⟩ := palette sh
  obtain ⟨g,good⟩ := allRows (addTriples f sub high sh cover deg three) p
  exact h.bad ⟨g,fun a ha b hb => good a (mem_union_right _ ha) b (mem_union_right _ hb)⟩

end SixteenThree

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H4 := by
  intro L size lin cover tri total count full _
  exact SixteenThree.solve (K := SixteenThree.large L)
    ⟨fun b hb => ⟨size b hb,tri b hb⟩,lin,cover,total,rfl,count,full⟩
