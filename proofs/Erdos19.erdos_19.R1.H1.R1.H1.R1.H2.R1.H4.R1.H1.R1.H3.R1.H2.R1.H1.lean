import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-!
# Coloring the three-center core on twelve points

Prepared with Codex for @sturdy4days. This proves H1 of
PR #287175. The follow-up PR #299292 treats up to twelve large blocks
by Hall's theorem at the three high points. It proposes three further
hypotheses above that threshold. We use the three-star idea and the ordered
pair count, with a different initial coloring and obstruction argument that
also works for thirteen to sixteen large blocks.

Sources
* https://github.com/lefttosolve2/open-math-agents/pull/287175
* https://github.com/lefttosolve2/open-math-agents/pull/299292
* https://github.com/lefttosolve2/open-math-agents/commit/fbd97d4fdb710606912748838d6e49cb93192225

Select the excess large blocks among those containing at most two low
points. Give distinct colors to the other large blocks, then color the
selected ones injectively from the same palette. The selection also fixes
a useful order on the three centers.

A Hall obstruction at one center would contain at least five low neighbors,
and at least three colors would have to occur at every one of them. The
first center is ruled out by an ordered pair count. At each later center
enough of the obstructing colors belong to a single relevant large block.
Those blocks would have to cover too much of the same set of low points,
contrary to linearity.
-/

namespace ThreeCenters
open Finset
open scoped Classical

private abbrev V := Fin 12
private abbrev Edge := Finset V
private abbrev Fam := Finset Edge

private def degree (S : Fam) (x : V) := (S.filter fun b => x ∈ b).card

private def lawful (S : Fam) (c : Edge → V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b

private def inner (S : Fam) (H : Edge) : Fam := S.filter fun e => e.card = 2 ∧ e ⊆ H

private structure Basis (S K : Fam) (H : Edge) : Prop where
  high : H.card = 3
  size : ∀ b ∈ S, 2 ≤ b.card ∧ b.card ≤ 4
  linear : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1
  cover : ∀ b ∈ S, b.card = 2 → (b ∩ H).Nonempty
  big : K = S.filter (fun b => 3 ≤ b.card)
  bound : K.card ≤ 16
  low : ∀ x ∉ H, degree S x ≤ 7
  top : ∀ x ∈ H, degree S x ≤ 10 ∧ degree K x ≤ 3 ∧ degree S x + degree K x ≤ 11
  budget : ∀ x, degree K x ≤ 5
  quad : ∀ x ∈ H, ∀ b ∈ K, x ∈ b → b.card = 4 → degree K x ≤ 2
  dense : K.card = 16 → ∃ x ∈ H, ∀ y ∈ H, y ≠ x → degree S y ≤ 8
  cost : ∀ F ⊆ S, ∀ W : Edge,
    ∑ b ∈ F, (b ∩ W).card * ((b ∩ W).card - 1) ≤ W.card * (W.card - 1)

private structure Marks (K : Fam) (H : Edge) (D : Fam) : Prop where
  sub : D ⊆ K
  count : D.card = K.card - 12
  short : ∀ b ∈ D, (b \ H).card ≤ 2
  overlap : 3 ≤ D.card → ∃ e ∈ D, ∃ f ∈ D, e ≠ f ∧ (e ∩ f).Nonempty
  four : D.card = 4 →
    (∃ x ∈ H, 3 ≤ degree D x) ∨
    (∀ b ∈ D, b.card = 3 ∧ ∃ x ∈ H, x ∈ b ∧ degree K x = degree D x)

private def timely (S D : Fam) (x : V) (t : ℕ) : Prop :=
  degree S x ≤ 8 ∨ (D.filter (fun e => x ∉ e)).card + t ≤ 3

/- A large block is available as a mark if it uses at most two of the
nine outside points. An outside ordered pair can belong to only one
block. A short block buys back at most six pairs, and at most twice
one plus the number of centers it uses. -/
private def markPool (K : Fam) (H : Edge) : Fam := K.filter fun b => (b \ H).card ≤ 2

private theorem mark_charge {S K : Fam} {H : Edge} (h : Basis S K H) :
    K.card - 12 ≤ (markPool K H).card ∧
    3 * (K.card - 12) ≤ (markPool K H).card +
      ∑ b ∈ markPool K H, (b ∩ H).card := by
  have hK : K ⊆ S := by rw [h.big]; exact filter_subset _ _
  have cost := h.cost K hK (univ \ H)
  have ho : (univ \ H).card = 9 := by
    rw [card_sdiff_of_subset (subset_univ H), h.high]
    decide
  have diff (b : Edge) : b ∩ (univ \ H) = b \ H := by ext; simp
  simp only [diff, ho] at cost
  let q (b : Edge) := 1 + min (b ∩ H).card 2
  have hp : ∑ _b ∈ K, 6 ≤ (∑ b ∈ K, (b \ H).card * ((b \ H).card - 1)) +
      2 * ∑ b ∈ markPool K H, q b := by
    rw [markPool, sum_filter, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun b hb => ?_
    have hb3 := (mem_filter.mp (h.big ▸ hb : b ∈ S.filter (fun b => 3 ≤ b.card))).2
    have hb4 := (h.size b (hK hb)).2
    have hw := card_sdiff_add_card_inter b H
    have ht : (b \ H).card ≤ 4 := by omega
    unfold q
    interval_cases (b \ H).card <;> norm_num <;> omega
  have small : (∑ b ∈ markPool K H, q b) ≤ ∑ _b ∈ markPool K H, 3 :=
    sum_le_sum fun b _ => by unfold q; omega
  have total : (∑ b ∈ markPool K H, q b) ≤
      ∑ b ∈ markPool K H, (1 + (b ∩ H).card) :=
    sum_le_sum fun b _ => by unfold q; omega
  conv at total => rhs; rw [sum_add_distrib]
  simp only [sum_const, smul_eq_mul] at hp small total
  omega

private theorem mark_hits {S K : Fam} {H : Edge} (h : Basis S K H)
    {b : Edge} (hb : b ∈ markPool K H) : 1 ≤ (b ∩ H).card := by
  obtain ⟨hk, hs⟩ := mem_filter.mp hb
  rw [h.big] at hk
  have := (mem_filter.mp hk).2
  have := card_sdiff_add_card_inter b H
  omega

private theorem mark_sides (M : Fam) (H : Edge) :
    (∑ b ∈ M, (b ∩ H).card) = ∑ x ∈ H, degree M x := by
  calc
    _ = ∑ b ∈ M, ∑ x ∈ H, if x ∈ b then (1 : ℕ) else 0 := by
      refine sum_congr rfl fun b _ => ?_
      simp [inter_comm]
    _ = _ := by rw [sum_comm]; simp [degree]

private theorem mark_order {H : Edge} (hc : H.card = 3) (f : V → ℕ) :
    ∃ x y z, H = {x,y,z} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ f x ≤ f y ∧ f y ≤ f z := by
  obtain ⟨z, hz, hm⟩ := exists_max_image H f (card_pos.mp (by omega))
  have he : (H.erase z).card = 2 := by rw [card_erase_of_mem hz, hc]
  obtain ⟨x,y,hxy,hp⟩ := card_eq_two.mp he
  have ⟨hxz,hx⟩ := mem_erase.mp (show x ∈ H.erase z by rw [hp]; simp)
  have ⟨hyz,hy⟩ := mem_erase.mp (show y ∈ H.erase z by rw [hp]; simp)
  have hh : H = {z,x,y} := by conv => lhs; rw [← insert_erase hz, hp]
  rcases le_total (f x) (f y) with h | h
  · refine ⟨x,y,z,?_,hxy,hxz,hyz,h,hm y hy⟩
    rw [hh]; ext; simp; tauto
  · refine ⟨y,x,z,?_,hxy.symm,hyz,hxz,h,hm x hx⟩
    rw [hh]; ext; simp; tauto

private theorem mark_overlap {D : Fam} {z : V} (h : 2 ≤ degree D z) :
    ∃ e ∈ D, ∃ f ∈ D, e ≠ f ∧ (e ∩ f).Nonempty := by
  obtain ⟨e, he, f, hf, hef⟩ := one_lt_card.mp (show 1 < (D.filter (fun b => z ∈ b)).card from h)
  exact ⟨e, (mem_filter.mp he).1, f, (mem_filter.mp hf).1, hef, z,
    mem_inter.mpr ⟨(mem_filter.mp he).2,(mem_filter.mp hf).2⟩⟩

private theorem mark_le {A B : Fam} (h : A ⊆ B) (x : V) :
    degree A x ≤ degree B x := card_le_card (filter_subset_filter _ h)

private theorem mark_exact {S K : Fam} {H : Edge} (h : Basis S K H)
    {x : V} (hx : x ∈ H) (hd : degree (markPool K H) x ≤ 2) : degree K x ≤ 2 := by
  by_contra! hbig
  have hsub : K.filter (fun b => x ∈ b) ⊆ (markPool K H).filter (fun b => x ∈ b) := by
    intro b hb
    obtain ⟨hbK, hxb⟩ := mem_filter.mp hb
    have hn : b.card ≠ 4 := fun h4 => (Nat.not_le.mpr hbig) (h.quad x hx b hbK hxb h4)
    have hbS : b ∈ S := (mem_filter.mp (h.big ▸ hbK : b ∈ S.filter (fun b => 3 ≤ b.card))).1
    have h4 := (h.size b hbS).2
    have hw := card_sdiff_add_card_inter b H
    have hh := card_pos.mpr (show (b ∩ H).Nonempty from ⟨x, mem_inter.mpr ⟨hxb,hx⟩⟩)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hbK, by omega⟩,hxb⟩
  exact (Nat.not_le.mpr hbig) ((card_le_card hsub).trans hd)

private theorem mark_degree {A D : Fam} {M : Fam} {x : V}
    (hs : A ⊆ M.filter (fun b => x ∈ b)) (ht : A ⊆ D) :
    A.card ≤ degree D x :=
  card_le_card fun _ hb => mem_filter.mpr ⟨ht hb, (mem_filter.mp (hs hb)).2⟩

/- With sixteen large blocks and no center supporting three short ones,
all three centers support exactly two. Equality in the incidence bound
makes the three pairs disjoint, and each selected block is a triple. -/
private theorem mark_balanced {S K : Fam} {H : Edge} (h : Basis S K H)
    (hk : K.card = 16) {y z : V} (hy : y ∈ H) (hz : z ∈ H) (hyz : y ≠ z)
    (dy : degree (markPool K H) y = 2) (dz : degree (markPool K H) z = 2)
    (total : (markPool K H).card = ∑ b ∈ markPool K H, (b ∩ H).card) :
    ∃ D, Marks K H D := by
  let M := markPool K H
  have one : ∀ b ∈ M, 1 = (b ∩ H).card := by
    apply (sum_eq_sum_iff_of_le (fun b hb => mark_hits h hb)).mp
    simpa using total
  let Y := M.filter fun b => y ∈ b
  let Z := M.filter fun b => z ∈ b
  have hdisj : Disjoint Y Z := by
    rw [disjoint_left]
    intro b by' bz
    obtain ⟨bm, yb⟩ := mem_filter.mp by'
    have eq := one b bm
    have h2 := one_lt_card.mpr (show ∃ e ∈ b ∩ H, ∃ f ∈ b ∩ H, e ≠ f from
      ⟨y,mem_inter.mpr ⟨yb,hy⟩,z,mem_inter.mpr ⟨(mem_filter.mp bz).2,hz⟩,hyz⟩)
    omega
  let D := Y ∪ Z
  have sub : D ⊆ M := union_subset (filter_subset _ _) (filter_subset _ _)
  have card : D.card = 4 := by
    rw [show D = Y ∪ Z from rfl, card_union_of_disjoint hdisj,
      show Y.card = 2 from dy, show Z.card = 2 from dz]
  have dy' : 2 ≤ degree D y :=
    (show 2 = Y.card from dy.symm).le.trans (mark_degree (M := M) (Subset.refl Y) subset_union_left)
  have dz' : 2 ≤ degree D z :=
    (show 2 = Z.card from dz.symm).le.trans (mark_degree (M := M) (Subset.refl Z) subset_union_right)
  have hs : D ⊆ K := sub.trans (filter_subset _ _)
  refine ⟨D,hs,by omega,fun b hb => (mem_filter.mp (sub hb)).2,fun _ => mark_overlap dy',?_⟩
  intro _
  right
  intro b hb
  have eq := one b (sub hb)
  obtain ⟨hbK,short⟩ := mem_filter.mp (sub hb)
  have hb3 := (mem_filter.mp (h.big ▸ hbK : b ∈ S.filter (fun b => 3 ≤ b.card))).2
  have hc := card_sdiff_add_card_inter b H
  refine ⟨by omega,?_⟩
  rcases mem_union.mp hb with hY | hZ
  · exact ⟨y,hy,(mem_filter.mp hY).2,le_antisymm
      ((mark_exact h hy dy.le).trans dy') (mark_le hs y)⟩
  · exact ⟨z,hz,(mem_filter.mp hZ).2,le_antisymm
      ((mark_exact h hz dz.le).trans dz') (mark_le hs z)⟩

private theorem mark_dense {S K : Fam} {H : Edge} (h : Basis S K H)
    (hk : K.card = 16) (D : Fam) :
    ∃ x y z, H = {x,y,z} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ timely S D y 1 ∧ timely S D z 2 := by
  obtain ⟨x,hx,hl⟩ := h.dense hk
  obtain ⟨y,z,hyz,hp⟩ := card_eq_two.mp (show (H.erase x).card = 2 by
    rw [card_erase_of_mem hx,h.high])
  have ⟨hyx,hy⟩ := mem_erase.mp (show y ∈ H.erase x by rw [hp]; simp)
  have ⟨hzx,hz⟩ := mem_erase.mp (show z ∈ H.erase x by rw [hp]; simp)
  refine ⟨x,y,z,?_,hyx.symm,hzx.symm,hyz,Or.inl (hl y hy hyx),Or.inl (hl z hz hzx)⟩
  conv => lhs; rw [← insert_erase hx,hp]

private theorem mark_timely {S D : Fam} (x : V) (t : ℕ)
    (h : D.card + t ≤ 3 + degree D x) : timely S D x t := by
  right
  have hp := D.card_filter_add_card_filter_not (fun b => x ∈ b)
  unfold degree at h
  omega

/- Mark as many as needed at each of the two busiest centers. If their
choices overlap, enlarge the union to exactly the required size. -/
private theorem mark_select {K : Fam} {H : Edge} {y z : V} (hz : z ∈ H)
    (h0 : K.card - 12 ≤ (markPool K H).card) (h4 : K.card ≤ 16)
    (hy : (if K.card = 16 then 0 else K.card - 14) ≤ degree (markPool K H) y)
    (hz' : K.card - 13 ≤ degree (markPool K H) z) :
    ∃ D, Marks K H D ∧
      (K.card < 16 → D.card + 1 ≤ 3 + degree D y ∧ D.card + 2 ≤ 3 + degree D z) := by
  let M := markPool K H
  obtain ⟨Y,hY,cy⟩ := exists_subset_card_eq (show
    (if K.card = 16 then 0 else K.card - 14) ≤ (M.filter (fun b => y ∈ b)).card from hy)
  obtain ⟨Z,hZ,cz⟩ := exists_subset_card_eq (show
    K.card - 13 ≤ (M.filter (fun b => z ∈ b)).card from hz')
  have sub : Y ∪ Z ⊆ M :=
    union_subset (hY.trans (filter_subset _ _)) (hZ.trans (filter_subset _ _))
  have le : (Y ∪ Z).card ≤ K.card - 12 := by
    have := card_union_le Y Z
    split at cy <;> omega
  obtain ⟨D,hU,subD,hd⟩ := exists_subsuperset_card_eq sub le h0
  have dy := mark_degree hY (subset_union_left.trans hU)
  have dz := mark_degree hZ (subset_union_right.trans hU)
  refine ⟨D,⟨subD.trans (filter_subset _ _),hd,fun b hb => (mem_filter.mp (subD hb)).2,
    fun h3 => mark_overlap (z := z) (by omega),fun hD => Or.inl ⟨z,hz,by omega⟩⟩,?_⟩
  intro hlt
  rw [if_neg (ne_of_lt hlt)] at cy
  omega
private theorem design {S K : Fam} {H : Edge} (h : Basis S K H) :
    ∃ (D : Fam) (x y z : V), Marks K H D ∧ H = {x,y,z} ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ timely S D y 1 ∧ timely S D z 2 := by
  let M := markPool K H
  obtain ⟨x,y,z,hH,hxy,hxz,hyz,dxy,dyz⟩ := mark_order h.high (degree M)
  have hy : y ∈ H := by rw [hH]; simp
  have hz : z ∈ H := by rw [hH]; simp
  have eq : (∑ b ∈ M, (b ∩ H).card) = degree M x + degree M y + degree M z := by
    rw [mark_sides, hH]
    simp [hxy,hxz,hyz,add_assoc]
  have low : M.card ≤ ∑ b ∈ M, (b ∩ H).card := by
    have le : (∑ _b ∈ M, 1) ≤ ∑ b ∈ M, (b ∩ H).card :=
      sum_le_sum fun _ hb => mark_hits h hb
    simpa using le
  have cz : degree M z ≤ 3 :=
    (mark_le (show M ⊆ K from filter_subset _ _) z).trans (h.top z hz).2.1
  obtain ⟨h0,h1⟩ := mark_charge h
  change 3 * (K.card - 12) ≤ M.card + ∑ b ∈ M, (b ∩ H).card at h1
  have h4 := h.bound
  by_cases special : K.card = 16 ∧ degree M z ≤ 2
  · obtain ⟨hk, hdz⟩ := special
    have dy : degree M y = 2 := by omega
    have dz : degree M z = 2 := by omega
    have ht : M.card = ∑ b ∈ M, (b ∩ H).card := by omega
    obtain ⟨D,hD⟩ := mark_balanced h hk hy hz hyz dy dz ht
    obtain ⟨a,b,c,habc,rest⟩ := mark_dense h hk D
    exact ⟨D,a,b,c,hD,habc,rest⟩
  have hy' : (if K.card = 16 then 0 else K.card - 14) ≤ degree M y := by
    split <;> omega
  have hz' : K.card - 13 ≤ degree M z := by omega
  obtain ⟨D,hD,ht⟩ := mark_select hz h0 h4 hy' hz'
  rcases lt_or_eq_of_le h4 with hsmall | hk
  · exact ⟨D,x,y,z,hD,hH,hxy,hxz,hyz,mark_timely y 1 (ht hsmall).1,
      mark_timely z 2 (ht hsmall).2⟩
  · obtain ⟨a,b,c,habc,rest⟩ := mark_dense h hk D
    exact ⟨D,a,b,c,hD,habc,rest⟩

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

/- Start with different colors on K \ D. For each batch added later use a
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

private theorem reduced_degree {K : Fam} {b : Edge} {x : V} (hb : b ∈ K) (hx : x ∈ b) :
    degree (K.erase b) x + 1 = degree K x := by
  rw [degree, degree, filter_erase]
  exact card_erase_add_one (mem_filter.mpr ⟨hb,hx⟩)

/- A marked triple has at most two low points with four other large blocks
and one high point with two. For a quad the two high points each cost one. -/
private theorem marked_count {S K D : Fam} {H b : Edge} (h : Basis S K H) (p : Marks K H D)
    (hb : b ∈ D) : (around K b).card ≤ 11 := by
  have hk := p.sub hb
  have hs : b ∈ S := by
    have hm := hk
    rw [h.big] at hm
    exact (mem_filter.mp hm).1
  have hmax := (h.size b hs).2
  have hshort := p.short b hb
  have lo : (around (K.erase b) (b \ H)).card ≤ (b \ H).card * 4 := by
    apply around_le
    intro x hx
    have := reduced_degree hk (mem_sdiff.mp hx).1
    have := h.budget x
    omega
  let m := if b.card = 4 then 1 else 2
  have hi : (around (K.erase b) (b ∩ H)).card ≤ (b ∩ H).card * m := by
    apply around_le
    intro x hx
    obtain ⟨hx,hH⟩ := mem_inter.mp hx
    have hr := reduced_degree hk hx
    unfold m
    split_ifs with hq
    · have := h.quad x hH b hk hx hq
      omega
    · have := (h.top x hH).2.1
      omega
  have split : around (K.erase b) b =
      around (K.erase b) (b \ H) ∪ around (K.erase b) (b ∩ H) := by
    unfold around
    rw [← union_biUnion, sdiff_union_inter]
  have tot : (around (K.erase b) b).card ≤ 10 := by
    rw [split]
    have hu := card_union_le (around (K.erase b) (b \ H)) (around (K.erase b) (b ∩ H))
    have hc := card_sdiff_add_card_inter b H
    unfold m at hi
    split_ifs at hi <;> omega
  have sub : around K b ⊆ insert b (around (K.erase b) b) := by
    intro e he
    obtain ⟨he,hm⟩ := mem_around.mp he
    by_cases eq : e = b
    · exact mem_insert.mpr (Or.inl eq)
    exact mem_insert.mpr (Or.inr (mem_around.mpr ⟨mem_erase.mpr ⟨eq,he⟩,hm⟩))
  have := (card_le_card sub).trans (card_insert_le _ _)
  omega

private theorem marked_saving {S K D : Fam} {H b : Edge} (h : Basis S K H) (p : Marks K H D)
    (hb : b ∈ D) {x : V} (hx : x ∈ b) :
    (around (K \ D) b).card + degree D x ≤ 11 := by
  let row := D.filter fun e => x ∈ e
  have hd : Disjoint (around (K \ D) b) row :=
    disjoint_left.mpr fun _ ha hr =>
      (mem_sdiff.mp (mem_around.mp ha).1).2 (mem_filter.mp hr).1
  have hs : around (K \ D) b ∪ row ⊆ around K b := by
    intro e he
    rcases mem_union.mp he with ha | hr
    · obtain ⟨he,hm⟩ := mem_around.mp ha
      exact mem_around.mpr ⟨(mem_sdiff.mp he).1,hm⟩
    obtain ⟨he,hex⟩ := mem_filter.mp hr
    exact mem_around.mpr ⟨p.sub he,x,mem_inter.mpr ⟨hx,hex⟩⟩
  change (around (K \ D) b).card + row.card ≤ 11
  rw [← card_union_of_disjoint hd]
  exact (card_le_card hs).trans (marked_count h p hb)

private theorem marked_pair {S K D : Fam} {H b : Edge} (h : Basis S K H) (p : Marks K H D)
    (hb : b ∈ D) (hc : b.card = 3) {x : V} (hx : x ∈ b)
    (ht : degree K x = degree D x) : (around (K \ D) b).card ≤ 8 := by
  have same : D.filter (fun e => x ∈ e) = K.filter (fun e => x ∈ e) := by
    refine eq_of_subset_of_card_le ?_ ht.le
    intro e he
    exact mem_filter.mpr ⟨p.sub (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  have sub : around (K \ D) b ⊆ around (K.erase b) (b.erase x) := by
    intro e he
    obtain ⟨he,y,hy⟩ := mem_around.mp he
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    obtain ⟨hy,hy'⟩ := mem_inter.mp hy
    have hne : e ≠ b := fun eq => hn (eq.symm ▸ hb)
    have hyx : y ≠ x := by
      intro eq
      have hm : e ∈ K.filter (fun a => x ∈ a) := mem_filter.mpr ⟨he,eq ▸ hy'⟩
      rw [← same] at hm
      exact hn (mem_filter.mp hm).1
    exact mem_around.mpr ⟨mem_erase.mpr ⟨hne,he⟩,y,mem_inter.mpr ⟨mem_erase.mpr ⟨hyx,hy⟩,hy'⟩⟩
  have hm : (around (K.erase b) (b.erase x)).card ≤ (b.erase x).card * 4 := by
    apply around_le
    intro y hy
    have hr := reduced_degree (p.sub hb) (mem_erase.mp hy).2
    have := h.budget y
    omega
  have := card_erase_add_one hx
  exact (card_le_card sub).trans (hm.trans (by omega))

private theorem marked_hall {S K D : Fam} {H : Edge} (h : Basis S K H) (p : Marks K H D) :
    ∀ W ⊆ D, W.Nonempty → ∃ b ∈ W, W.card + (around (K \ D) b).card ≤ 12 := by
  rintro W hw ⟨b,hb⟩
  have hc := p.count
  have hmax := h.bound
  have hwc := card_le_card hw
  by_cases tiny : W.card ≤ 2
  · have hk := p.sub (hw hb)
    rw [h.big] at hk
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < b.card from lt_of_lt_of_le (show 0 < 3 by decide) (mem_filter.mp hk).2)
    have hn : 0 < degree D x := card_pos.mpr ⟨b,mem_filter.mpr ⟨hw hb,hx⟩⟩
    have hs := marked_saving h p (hw hb) hx
    exact ⟨b,hb,by omega⟩
  by_cases four : D.card = 4
  · rcases p.four four with ⟨x,_,hx⟩ | hp
    · have hex : ∃ e ∈ W, x ∈ e := by
        by_contra! hno
        have sub : W ⊆ D \ (D.filter fun e => x ∈ e) := by
          intro e he
          exact mem_sdiff.mpr ⟨hw he,fun hm => hno e he (mem_filter.mp hm).2⟩
        have nw := card_le_card sub
        rw [card_sdiff_of_subset (filter_subset _ _)] at nw
        unfold degree at hx
        omega
      obtain ⟨e,he,hm⟩ := hex
      have := marked_saving h p (hw he) hm
      exact ⟨e,he,by omega⟩
    obtain ⟨hn,x,_,hx,ht⟩ := hp b (hw hb)
    have := marked_pair h p (hw hb) hn hx ht
    exact ⟨b,hb,by omega⟩
  have eq : W = D := eq_of_subset_of_card_le hw (by omega)
  obtain ⟨e,he,f,hf,hne,x,hx⟩ := p.overlap (by omega)
  obtain ⟨hx,hy⟩ := mem_inter.mp hx
  have two : 2 ≤ degree D x := by
    have sub : ({e,f} : Fam) ⊆ D.filter fun d => x ∈ d := by
      intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · exact mem_filter.mpr ⟨he,hx⟩
      obtain rfl := mem_singleton.mp hd
      exact mem_filter.mpr ⟨hf,hy⟩
    simpa [degree,hne] using card_le_card sub
  have := marked_saving h p he hx
  exact ⟨e,eq.symm ▸ he,by omega⟩

private theorem inner_hall {S K : Fam} {H : Edge} (h : Basis S K H) :
    ∀ W ⊆ inner S H, W.Nonempty → ∃ b ∈ W, W.card + (around K b).card ≤ 12 := by
  rintro W hw ⟨b,hb⟩
  have hs : W ⊆ S := hw.trans (filter_subset _ _)
  have bound := h.cost W hs H
  have hh : ∀ e ∈ W, (e ∩ H).card * ((e ∩ H).card - 1) = 2 := by
    intro e he
    obtain ⟨_,hc,hsub⟩ := mem_filter.mp (hw he)
    rw [inter_eq_left.mpr hsub,hc]
  rw [sum_congr rfl hh, sum_const, smul_eq_mul, h.high] at bound
  obtain ⟨_,hc,hsub⟩ := mem_filter.mp (hw hb)
  have hn : (around K b).card ≤ b.card * 3 :=
    around_le _ fun x hx => (h.top x (hsub hx)).2.1
  exact ⟨b,hb,by omega⟩

private theorem palette {S K D : Fam} {H : Edge} (h : Basis S K H) (p : Marks K H D) :
    ∃ c : Edge → V, lawful (K ∪ inner S H) c ∧
      Set.InjOn c (↑(K \ D) : Set Edge) ∧ Set.InjOn c (↑D : Set Edge) := by
  have small : (K \ D).card ≤ 12 := by
    rw [card_sdiff_of_subset p.sub, p.count]
    omega
  have empty : lawful ∅ (fun _ => 0) := by simp [lawful]
  have first : ∀ W ⊆ K \ D, W.Nonempty → ∃ b ∈ W, W.card + (around ∅ b).card ≤ 12 := by
    rintro W hw ⟨b,hb⟩
    refine ⟨b,hb,?_⟩
    have hzero : (around ∅ b).card ≤ b.card * 0 := around_le _ (by simp [degree])
    have := card_le_card hw
    omega
  obtain ⟨c,hc,hi,_⟩ := grow_colors empty (by simp) first
  rw [empty_union] at hc
  obtain ⟨g,hg,hj,keep⟩ := grow_colors hc sdiff_disjoint (marked_hall h p)
  rw [sdiff_union_of_subset p.sub] at hg
  have hd : Disjoint K (inner S H) := by
    refine disjoint_left.mpr ?_
    intro b hb hi
    rw [h.big] at hb
    have := (mem_filter.mp hb).2
    have := (mem_filter.mp hi).2.1
    omega
  obtain ⟨f,hf,_,hold⟩ := grow_colors hg hd (inner_hall h)
  refine ⟨f,hf,?_,?_⟩
  · intro a ha b hb eq
    rw [hold a (mem_sdiff.mp ha).1, hold b (mem_sdiff.mp hb).1, keep a ha, keep b hb] at eq
    exact hi ha hb eq
  · intro a ha b hb eq
    rw [hold a (p.sub ha), hold b (p.sub hb)] at eq
    exact hj ha hb eq

-- Count the available incidences in a collection of blocks by counting
-- the ordered pairs of distinct points inside W. The three slopes are
-- supporting lines to n ↦ n(n−1) at the consecutive integer breakpoints.
private theorem capCount {S K : Fam} {H W : Edge} (h : Basis S K H)
    {F : Fam} (sub : F ⊆ S) {b r : ℕ}
    (hit : ∀ w ∈ W, b ≤ degree F w + r)
    (u v : ℕ) (line : ∀ n ≤ 4, u*n ≤ n*(n-1) + v) :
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

private theorem fewCommon {a b s d : ℕ} (ha : a ≤ 9) (hb : b ≤ 6)
    (hs : s ≤ 5) (hd : d ≤ 10) (hsd : a+s ≤ d) (hcap : s+d ≤ 13)
    (bad : 12 < a+b+s)
    (h₂ : 2*(a*b) ≤ a*(a-1) + 2*b + 2*(a*2))
    (h₄ : 4*(a*b) ≤ a*(a-1) + 6*b + 4*(a*2)) :
    5 ≤ a ∧ 3 ≤ b ∧ b ≤ 4 ∧ 9 ≤ d ∧ (a ≤ 6 → b = 4) := by
  have : b ≤ 4 := by
    interval_cases a <;> norm_num at h₂ h₄ <;> omega
  omega

private theorem firstImpossible {a b : ℕ} (ha : a ≤ 9) (hl : 5 ≤ a) (hb : 3 ≤ b)
    (h₄ : 4*(a*b) ≤ a*(a-1) + 6*(2*b))
    (h₆ : 6*(a*b) ≤ a*(a-1) + 12*(2*b)) : False := by
  interval_cases a <;> norm_num at h₄ h₆ <;> omega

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

private theorem doubleBound {K D : Fam} {c : Edge → V} (B : Edge)
    (hin : Set.InjOn c (↑(K \ D) : Set Edge))
    (hin' : Set.InjOn c (↑D : Set Edge)) : (chosen K c B).card ≤ 2 * B.card := by
  have sub : chosen K c B ⊆ chosen (K \ D) c B ∪ chosen D c B := by
    intro b hb
    obtain ⟨hk,hi⟩ := mem_filter.mp hb
    by_cases hd : b ∈ D
    · exact mem_union_right _ (mem_filter.mpr ⟨hd,hi⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hk,hd⟩,hi⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (chosenBound B hin) (chosenBound B hin')))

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
private theorem startsAt {S K F : Fam} {H U : Edge} {w : V} (h : Basis S K H)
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
    have one := h.linear _ (sub (mem_filter.mp a.property).1)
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
    degree (stage S K H J) x ≤ degree K x + 2 := by
  let A := stage S K H J
  have val : degree (A \ K) x ≤ (H.erase x).card := by
    refine startsAt h (notMem_erase _ _) (sdiff_subset.trans (stagePart h)) ?_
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
  rw [card_erase_of_mem hx,h.high] at val
  have sub : A.filter (x ∈ ·) ⊆ K.filter (x ∈ ·) ∪ (A \ K).filter (x ∈ ·) := by
    intro b hb
    obtain ⟨hb,hx⟩ := mem_filter.mp hb
    by_cases hk : b ∈ K
    · exact mem_union_left _ (mem_filter.mpr ⟨hk,hx⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,hk⟩,hx⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left val _))

-- If the pair xw is still missing, every previously colored block through
-- w other than the unmarked large ones uses one of the OTHER two centers.
private theorem tagLoad {S K D : Fam} {H J B : Edge} {x w : V} {c : Edge → V}
    (h : Basis S K H) (p : Marks K H D) (hx : x ∈ H) (hw : w ∉ H)
    (pair : ({x,w} : Edge) ∈ S) (fresh : ({x,w} : Edge) ∉ stage S K H J)
    (hit : B ⊆ labels (stage S K H J) c w) :
    B.card ≤ degree (chosen (K \ D) c B) w + 2 := by
  let F := stage S K H J
  let R := F \ (K \ D)
  have load : degree R w ≤ (H.erase x).card := by
    refine startsAt h (fun hw' => hw (mem_of_mem_erase hw')) (sdiff_subset.trans (stagePart h)) ?_
    intro e he we
    obtain ⟨ef,et⟩ := mem_sdiff.mp he
    have es := stagePart h ef
    have mark : (e ∩ H).Nonempty := by
      by_cases ek : e ∈ K
      · have ed : e ∈ D := by
          by_contra en
          exact et (mem_sdiff.mpr ⟨ek,en⟩)
        have big : 3 ≤ e.card := (mem_filter.mp (h.big ▸ ek : e ∈ S.filter (fun b => 3 ≤ b.card))).2
        by_contra en
        have no := not_nonempty_iff_eq_empty.mp en
        have small := p.short e ed
        rw [card_sdiff,inter_comm,no,card_empty] at small
        omega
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
  rw [card_erase_of_mem hx,h.high] at load
  have sub : B ⊆ ((chosen (K \ D) c B).filter (w ∈ ·) ∪ R.filter (w ∈ ·)).image c := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp (hit hi)
    obtain ⟨ef,we⟩ := mem_filter.mp he
    refine mem_image.mpr ⟨e,?_,rfl⟩
    by_cases et : e ∈ K \ D
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨et,hi⟩,we⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ef,et⟩,we⟩)
  exact (card_le_card sub).trans (card_image_le.trans ((card_union_le _ _).trans
    (Nat.add_le_add_left load _)))

private theorem firstLoad {S K : Fam} {H B : Edge} {w : V} {c : Edge → V}
    (hw : w ∉ H) (hit : B ⊆ labels (stage S K H ∅) c w) :
    B.card ≤ degree (chosen K c B) w + 0 := by
  have sub : B ⊆ ((chosen K c B).filter (w ∈ ·)).image c := by
    intro i hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (hit hi)
    obtain ⟨fb,wb⟩ := mem_filter.mp hb
    have bk : b ∈ K := by
      rcases mem_union.mp fb with xin | rem
      · exact (mem_union.mp xin).resolve_right fun hi => hw ((mem_filter.mp hi).2.2 wb)
      · simpa using (mem_filter.mp rem).2
    exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_filter.mpr ⟨bk,hi⟩,wb⟩,rfl⟩
  exact (card_le_card sub).trans card_image_le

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

private theorem uniqueWitness {S K D : Fam} {H J W B : Edge} {x : V} {c : Edge → V}
    (h : Basis S K H) (good : lawful (stage S K H J) c)
    (inj : Set.InjOn c (↑(K \ D) : Set Edge))
    (hw : ∀ w ∈ W, w ∉ H) (more : J.card < W.card)
    (free : ∀ i ∈ B, i ∉ labels (stage S K H J) c x)
    (loaded : ∀ w ∈ W, B ⊆ labels (stage S K H J) c w)
    (i : V) (hi : i ∈ B \ (D.filter fun e => x ∉ e).image c) :
    ∃ b ∈ K, c b = i ∧ W.card ≤ (b ∩ W).card + J.card := by
  obtain ⟨bi,out⟩ := mem_sdiff.mp hi
  obtain ⟨U,small,away⟩ := outerUsed h good hw i
  have witness (w : V) (ww : w ∈ W) (wn : w ∉ U) :
      ∃ b ∈ K \ D, w ∈ b ∧ c b = i := by
    obtain ⟨b,hb,ci⟩ := mem_image.mp (loaded w ww bi)
    obtain ⟨hb,wb⟩ := mem_filter.mp hb
    have bk := away w ww wn b hb wb ci
    have bx : x ∉ b := fun hx => free i bi (mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hx⟩,ci⟩)
    have bn : b ∉ D := fun bd => out (mem_image.mpr ⟨b,mem_filter.mpr ⟨bd,bx⟩,ci⟩)
    exact ⟨b,mem_sdiff.mpr ⟨bk,bn⟩,wb,ci⟩
  obtain ⟨w,ww,wn⟩ := exists_mem_notMem_of_card_lt_card (small.trans_lt more)
  obtain ⟨e,he,_,ce⟩ := witness w ww wn
  refine ⟨e,(mem_sdiff.mp he).1,ce,?_⟩
  have sub : W ⊆ e ∩ W ∪ U := by
    intro v hv
    by_cases vu : v ∈ U
    · exact mem_union_right _ vu
    obtain ⟨b,hb,vb,cb⟩ := witness v hv vu
    have be : b = e := inj hb he (cb.trans ce.symm)
    exact mem_union_left _ (mem_inter.mpr ⟨be ▸ vb,hv⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left small _))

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

private theorem noCommon {S K D : Fam} {H J W B : Edge} {x : V} {c : Edge → V}
    (h : Basis S K H) (p : Marks K H D)
    (hx : x ∈ H) (jh : J ⊆ H) (jx : x ∉ J) (jt : J.card ≤ 2)
    (order : J.card = 0 ∨ timely S D x J.card)
    (good : lawful (stage S K H J) c)
    (inj : Set.InjOn c (↑(K \ D) : Set Edge))
    (inj' : Set.InjOn c (↑D : Set Edge))
    (hw : ∀ w ∈ W, w ∉ H)
    (pair : ∀ w ∈ W, ({x,w} : Edge) ∈ S)
    (fresh : ∀ w ∈ W, ({x,w} : Edge) ∉ stage S K H J)
    (load : ∀ w ∈ W, B ⊆ labels (stage S K H J) c w)
    (free : ∀ i ∈ B, i ∉ labels (stage S K H J) c x)
    (hb : B.card ≤ 6)
    (sd : W.card + degree (stage S K H J) x ≤ degree S x)
    (bad : 12 < W.card + B.card + degree (stage S K H J) x) : False := by
  have cnt : W.card ≤ 9 := by
    have hh := card_le_card (show W ⊆ Hᶜ from fun w wh => mem_compl.mpr (hw w wh))
    rw [card_compl,h.high,Fintype.card_fin] at hh
    exact hh
  let F := chosen (K \ D) c B
  have fs : F ⊆ S := (filter_subset _ _).trans (sdiff_subset.trans (basePart h))
  have hit (w : V) (ww : w ∈ W) : B.card ≤ degree F w + 2 :=
    tagLoad h p hx (hw w ww) (pair w ww) (fresh w ww) (load w ww)
  have fbound : F.card ≤ B.card := chosenBound B inj
  have c2 := capCount h fs hit 2 2 (fun n hn => by interval_cases n <;> decide)
  have c4 := capCount h fs hit 4 6 (fun n hn => by interval_cases n <;> decide)
  have front := boundTitle h hx jh jx
  obtain ⟨ht,hk,htk⟩ := h.top x hx
  obtain ⟨lo,bmin,_,dmin,bmax⟩ :=
    fewCommon cnt hb (by omega) ht sd (by omega) bad (by omega) (by omega)
  by_cases hzero : J.card = 0
  · obtain rfl : J = ∅ := card_eq_zero.mp hzero
    let T := chosen K c B
    have ts : T ⊆ S := (filter_subset _ _).trans (basePart h)
    have tit (w : V) (ww : w ∈ W) : B.card ≤ degree T w + 0 :=
      firstLoad (hw w ww) (load w ww)
    have fb : T.card ≤ 2*B.card := doubleBound B inj inj'
    have u4 := capCount h ts tit 4 6 (fun n hn => by interval_cases n <;> decide)
    have u6 := capCount h ts tit 6 12 (fun n hn => by interval_cases n <;> decide)
    simp only [Nat.mul_zero,Nat.add_zero] at u4 u6
    exact firstImpossible cnt lo bmin (by omega) (by omega)
  · have time := order.resolve_left hzero
    have cap := time.resolve_left (by omega)
    let T := (D.filter fun e => x ∉ e).image c
    let Z := B \ T
    have bound : T.card + J.card ≤ 3 := (Nat.add_le_add_right card_image_le _).trans cap
    have miss : B.card - T.card ≤ Z.card := le_card_sdiff T B
    exact noWitnessSet (W := W) (Z := Z) (c := c) h lo jt (by omega)
      (fun a => by have := bmax a; omega) (uniqueWitness h good inj hw (by omega) free load)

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

private theorem rowHall {S K D : Fam} {H J : Edge} {x : V} {c : Edge → V}
    (h : Basis S K H) (p : Marks K H D)
    (hx : x ∈ H) (jh : J ⊆ H) (jx : x ∉ J) (jt : J.card ≤ 2)
    (order : J.card = 0 ∨ timely S D x J.card)
    (good : lawful (stage S K H J) c)
    (inj : Set.InjOn c (↑(K \ D) : Set Edge))
    (inj' : Set.InjOn c (↑D : Set Edge)) (W : Edge) (hw : W ⊆ crossRow S H x) :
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
  have hb : B.card ≤ 6 := (card_le_card (loaded w ww)).trans
    (card_image_le.trans (show degree F w ≤ 6 by omega))
  have bad : 12 < W.card + B.card + degree F x := by
    have used : (labels F c x).card ≤ degree F x := card_image_le
    have le := card_union_le (labels F c x) U
    have eq : B.card = 12 - (labels F c x ∪ U).card := by rw [card_compl,Fintype.card_fin]
    omega
  exact noCommon h p hx jh jx jt order good inj inj' low pair fresh loaded free hb
    (rowRoom hx (stagePart h) hw fresh) bad

private def ready (S K D : Fam) (H J : Edge) : Prop :=
  ∃ c : Edge → V, lawful (stage S K H J) c ∧
    Set.InjOn c (↑(K \ D) : Set Edge) ∧ Set.InjOn c (↑D : Set Edge)

private theorem addRow {S K D : Fam} {H J : Edge} {x : V}
    (h : Basis S K H) (p : Marks K H D)
    (hx : x ∈ H) (jh : J ⊆ H) (jx : x ∉ J) (jt : J.card ≤ 2)
    (order : J.card = 0 ∨ timely S D x J.card)
    (prev : ready S K D H J) : ready S K D H (insert x J) := by
  obtain ⟨c,gc,inj,inj'⟩ := prev
  let Y := crossRow S H x
  let F := stage S K H J
  let L := choicesAt F c x
  have hall (W : Finset Y) : W.card ≤ (W.biUnion fun w => L w.val).card := by
    have ha := rowHall h p hx jh jx jt order gc inj inj' (W.image Subtype.val) (by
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
  refine ⟨f,?_,?_,?_⟩
  · intro a ha b hb ne hit
    rcases split a ha with ao | ⟨w,rfl⟩ <;> rcases split b hb with bo | ⟨v,rfl⟩
    · rw [same a ao,same b bo]
      exact gc _ ao _ bo ne hit
    · exact (sep v a ao (by rwa [inter_comm])).symm
    · exact sep w b bo hit
    rw [row,row]
    intro eq
    exact ne (by rw [gi eq])
  · intro a ha b hb eq
    rw [keep a (mem_sdiff.mp ha).1,keep b (mem_sdiff.mp hb).1] at eq
    exact inj ha hb eq
  · intro a ha b hb eq
    rw [keep a (p.sub ha),keep b (p.sub hb)] at eq
    exact inj' ha hb eq

set_option maxHeartbeats 800000 in
private theorem allRows {S K D : Fam} {H : Edge} {x y z : V}
    (h : Basis S K H) (p : Marks K H D)
    (e : H = {x,y,z}) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ytime : timely S D y 1) (ztime : timely S D z 2)
    (start : ∃ c : Edge → V, lawful (K ∪ inner S H) c ∧
      Set.InjOn c (↑(K \ D) : Set Edge) ∧ Set.InjOn c (↑D : Set Edge)) :
    ∃ c, lawful S c := by
  have seed : ready S K D H ∅ := by
    have init : stage S K H ∅ = K ∪ inner S H := by simp [stage]
    unfold ready
    rw [init]
    exact start
  have xh : x ∈ H := by simp [e]
  have yh : y ∈ H := by simp [e]
  have zh : z ∈ H := by simp [e]
  have fx : ready S K D H {x} := addRow (J := ∅) h p xh (empty_subset _) (by simp)
    (by simp) (Or.inl card_empty) seed
  have fy : ready S K D H {y,x} := addRow (J := {x}) h p yh (singleton_subset_iff.mpr xh)
    (by simp [xy.symm]) (by simp) (Or.inr (by simpa using ytime)) fx
  have fz : ready S K D H {z,y,x} := addRow (J := {y,x}) h p zh
    (insert_subset_iff.mpr ⟨yh,singleton_subset_iff.mpr xh⟩)
    (by simp [xz.symm,yz.symm]) (by rw [card_pair xy.symm])
    (Or.inr (by rw [card_pair xy.symm]; exact ztime)) fy
  have same : ({z,y,x} : Edge) = H := by
    ext v
    simp only [e,mem_insert,mem_singleton]
    tauto
  rw [same] at fz
  obtain ⟨f,hf,_⟩ := fz
  have sub : S ⊆ stage S K H H := by
    intro b hb
    by_cases two : b.card = 2
    · exact mem_union_right _ (mem_filter.mpr ⟨hb,h.cover b hb two⟩)
    apply firstPart
    rw [h.big]
    have := (h.size b hb).1
    exact mem_filter.mpr ⟨hb,by omega⟩
  exact ⟨f,fun a ha b hb => hf a (sub ha) b (sub hb)⟩

private theorem colorable {S K : Fam} {H : Edge} (h : Basis S K H) :
    ∃ c, lawful S c := by
  obtain ⟨D,x,y,z,p,e,xy,xz,yz,ty,tz⟩ := design h
  exact allRows h p e xy xz yz ty tz (palette h p)

end ThreeCenters

-- The ancestor's degree and pair counts transfer directly to the hypotheses
-- of the coloring theorem. We do not need the additional Kempe obstruction.
open private Block Space Frame CriticalCore E2 L3 highPoints deg inc IsProper
  Colorable Frame.size Frame.linear Frame.size_le Frame.has_four
  CriticalCore.sub CriticalCore.uncolorable CriticalCore.degree_le
  CriticalCore.two_degree_lower CriticalCore.vertex_cover CriticalCore.high_degree_sum_pairs
  counts deg_add_deg_L3_le_11 deg_E2_add_two_L3_le_11
  sum_inc_card_sub_one_le_11 sum_pairs_in_subset
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

namespace ThreeCenters

open Finset
open scoped Classical

private theorem quadTight {S : Space} (hs : ∀ e ∈ S, 2 ≤ e.card)
    (hl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
    (x : V) (hx : 8 ≤ deg S x) (b : Edge) (hb : b ∈ L3 S)
    (xb : x ∈ b) (four : b.card = 4) : deg (L3 S) x ≤ 2 := by
  have pick : b ∈ inc S x := mem_filter.mpr ⟨(mem_filter.mp hb).1,xb⟩
  have estimate (e : Edge) (he : e ∈ inc S x) :
      1 + (if 3 ≤ e.card then 1 else 0) + (if e = b then 1 else 0) ≤ e.card - 1 := by
    have := hs _ (mem_filter.mp he).1
    by_cases eb : e = b
    · subst e
      simp [four]
    simp only [if_neg eb]
    split <;> omega
  have total := (sum_le_sum estimate).trans (sum_inc_card_sub_one_le_11 hl x)
  have same : ((inc S x).filter fun e => 3 ≤ e.card) = inc (L3 S) x := by
    ext e
    simp [inc,L3,and_comm,and_left_comm]
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,
    ← card_filter, same] at total
  have one : (∑ e ∈ inc S x, if e = b then 1 else 0) = 1 := by simp [pick]
  rw [one] at total
  change 8 ≤ (inc S x).card at hx
  change (inc (L3 S) x).card ≤ 2
  omega

private theorem oneTall {L S : Space} (f : Frame L) (m : CriticalCore L S)
    (hh : (highPoints S).card = 3) (full : (L3 S).card = 16) :
    ∃ x ∈ highPoints S, ∀ y ∈ highPoints S, y ≠ x → degree S y ≤ 8 := by
  have el : (E2 S).card ≤ (E2 L).card :=
    card_le_card (filter_subset_filter _ (CriticalCore.sub m))
  have kl : (L3 S).card ≤ (L3 L).card :=
    card_le_card (filter_subset_filter _ (CriticalCore.sub m))
  obtain ⟨base,cost,_⟩ := counts f
  have quad : 1 ≤ (L.filter fun b => b.card = 4).card := by
    obtain ⟨a,ha,ha4⟩ := Frame.has_four f
    exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,ha4⟩⟩
  have ep : (E2 S).card ≤ 15 := by omega
  have weight := CriticalCore.high_degree_sum_pairs m
  rw [hh] at weight
  have charge (v : V) (hv : v ∈ highPoints S) :
      5 + 2*(if 9 ≤ deg S v then 1 else 0) ≤ deg (E2 S) v := by
    have hd : 8 ≤ deg S v := (mem_filter.mp hv).2
    have := CriticalCore.two_degree_lower m v
    split <;> omega
  let T := (highPoints S).filter (fun v => 9 ≤ deg S v)
  have small : T.card ≤ 1 := by
    have total := sum_le_sum charge
    rw [sum_add_distrib,sum_const,smul_eq_mul,hh,← mul_sum,← card_filter] at total
    change 3 * 5 + 2 * T.card ≤ ∑ v ∈ highPoints S, deg (E2 S) v at total
    omega
  by_cases tall : T.Nonempty
  · obtain ⟨x,hx⟩ := tall
    refine ⟨x,(mem_filter.mp hx).1,?_⟩
    intro y hy ne
    change deg S y ≤ 8
    by_contra! big
    exact ne ((card_le_one_iff.mp small) (mem_filter.mpr ⟨hy,big⟩) hx)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (highPoints S).card by omega)
  refine ⟨x,hx,?_⟩
  intro y hy _
  change deg S y ≤ 8
  by_contra! big
  exact tall ⟨y,mem_filter.mpr ⟨hy,big⟩⟩

private theorem convertCore {L S : Space} (f : Frame L) (m : CriticalCore L S)
    (pe : 13 ≤ (E2 L).card) (hh : (highPoints S).card = 3) :
    Basis S (L3 S) (highPoints S) := by
  have ss (b : Edge) (hb : b ∈ S) := Frame.size f b (CriticalCore.sub m hb)
  have lin (a : Edge) (ha : a ∈ S) (b : Edge) (hb : b ∈ S) :=
    Frame.linear f a (CriticalCore.sub m ha) b (CriticalCore.sub m hb)
  refine ⟨hh,fun b hb => ⟨ss b hb,Frame.size_le f b (CriticalCore.sub m hb)⟩,
    lin,?_,rfl,?_,?_,?_,?_,?_,oneTall f m hh,?_⟩
  · intro e he two
    obtain ⟨x,hx,xe⟩ := CriticalCore.vertex_cover m e (mem_filter.mpr ⟨he,two⟩)
    exact ⟨x,mem_inter.mpr ⟨xe,hx⟩⟩
  · have kl : (L3 S).card ≤ (L3 L).card :=
      card_le_card (filter_subset_filter _ (CriticalCore.sub m))
    obtain ⟨base,cost,_⟩ := counts f
    have quad : 1 ≤ (L.filter fun b => b.card = 4).card := by
      obtain ⟨a,ha,ha4⟩ := Frame.has_four f
      exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,ha4⟩⟩
    omega
  · intro x hx
    change deg S x ≤ 7
    by_contra! big
    exact hx (mem_filter.mpr ⟨mem_univ _,big⟩)
  · intro x hx
    have hi : 8 ≤ deg S x := (mem_filter.mp hx).2
    have budget := deg_add_deg_L3_le_11 ss lin x
    exact ⟨CriticalCore.degree_le m x,show deg (L3 S) x ≤ 3 by omega,budget⟩
  · intro x
    have := deg_E2_add_two_L3_le_11 ss lin x
    change deg (L3 S) x ≤ 5
    omega
  · intro x hx
    exact quadTight ss lin x (mem_filter.mp hx).2
  · intro F sub W
    exact sum_pairs_in_subset (fun a ha b hb => lin a (sub ha) b (sub hb)) W

end ThreeCenters

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro L S f m pe hh _
  exact CriticalCore.uncolorable m (ThreeCenters.colorable (ThreeCenters.convertCore f m pe hh))
