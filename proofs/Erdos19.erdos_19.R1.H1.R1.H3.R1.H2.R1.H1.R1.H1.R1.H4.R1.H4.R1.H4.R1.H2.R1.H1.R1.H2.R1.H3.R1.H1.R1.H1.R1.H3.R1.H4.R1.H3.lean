import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
import Mathlib

/-! Proof of Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3. -/

namespace E19H1BalK6

open Finset Function E19BatchAEngine E19H1Infra E19H1Closers1
open scoped Classical

structure Bal6Ctx where
  L : Finset (Finset (Fin 13))
  hsize : ∀ a ∈ L, 2 ≤ a.card
  hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  hb3 : ∀ b ∈ L, b.card ≤ 3
  hL12 : (L.filter fun b => 3 ≤ b.card).card = 12
  hd5 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5
  v0 : Fin 13
  c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6
  hc3_prop : ∀ A B : ↑(L.filter fun b => 3 ≤ b.card),
    A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  sOf : Fin 5 → Finset (Fin 13)
  bOf : Fin 5 → Finset (Fin 13)
  b5a : Finset (Fin 13)
  b5b : Finset (Fin 13)
  hsOf_mem : ∀ c : Fin 5, sOf c ∈ L.filter fun b => 3 ≤ b.card
  hbOf_mem : ∀ c : Fin 5, bOf c ∈ L.filter fun b => 3 ≤ b.card
  hb5a_mem : b5a ∈ L.filter fun b => 3 ≤ b.card
  hb5b_mem : b5b ∈ L.filter fun b => 3 ≤ b.card
  hsOf_v0 : ∀ c : Fin 5, v0 ∈ sOf c
  hbOf_nv0 : ∀ c : Fin 5, v0 ∉ bOf c
  hb5a_nv0 : v0 ∉ b5a
  hb5b_nv0 : v0 ∉ b5b
  hsOf_col : ∀ c : Fin 5, c3 ⟨sOf c, hsOf_mem c⟩ = c.castSucc
  hbOf_col : ∀ c : Fin 5, c3 ⟨bOf c, hbOf_mem c⟩ = c.castSucc
  hb5a_col : c3 ⟨b5a, hb5a_mem⟩ = 5
  hb5b_col : c3 ⟨b5b, hb5b_mem⟩ = 5
  hb5_ne : b5a ≠ b5b
  hL3_eq : ∀ b ∈ L.filter (fun b => 3 ≤ b.card),
    (∃ c : Fin 5, b = sOf c ∨ b = bOf c) ∨ b = b5a ∨ b = b5b


namespace Bal6Ctx

abbrev L3 (ctx : Bal6Ctx) : Finset (Finset (Fin 13)) := ctx.L.filter fun b => 3 ≤ b.card


def d3 (ctx : Bal6Ctx) (v : Fin 13) : ℕ := (ctx.L3.filter fun b => v ∈ b).card


def U (ctx : Bal6Ctx) : Fin 6 → Finset (Fin 13) :=
  Fin.lastCases (ctx.b5a ∪ ctx.b5b) (fun c => ctx.sOf c ∪ ctx.bOf c)


def U5 (ctx : Bal6Ctx) (c : Fin 5) : Finset (Fin 13) := ctx.sOf c ∪ ctx.bOf c


def Ulast (ctx : Bal6Ctx) : Finset (Fin 13) := ctx.b5a ∪ ctx.b5b


def Vstar (ctx : Bal6Ctx) : Finset (Fin 13) := univ.biUnion fun c : Fin 5 => (ctx.sOf c).erase ctx.v0


def Out (ctx : Bal6Ctx) : Finset (Fin 13) := (univ.erase ctx.v0) \ ctx.Vstar


def W5 (ctx : Bal6Ctx) : Finset (Fin 13) := univ \ ctx.Ulast


def W5' (ctx : Bal6Ctx) : Finset (Fin 13) := ctx.W5.erase ctx.v0


def Act (ctx : Bal6Ctx) : Finset (Fin 13) := univ.filter fun v => ctx.d3 v ≤ 2


def A5 (ctx : Bal6Ctx) : Finset (Fin 13) := ctx.Act ∩ ctx.W5'


def Z (ctx : Bal6Ctx) : Finset (Fin 13) := ctx.W5'.filter fun v => ctx.d3 v ≤ 1


def K5 (ctx : Bal6Ctx) : Finset (Finset (Fin 13)) :=
  (ctx.L.filter fun e => e.card = 2).filter fun e => e ⊆ ctx.W5


def N3 (ctx : Bal6Ctx) (v : Fin 13) : Finset (Fin 13) :=
  univ.filter fun w => w ≠ v ∧ ∃ b ∈ ctx.L3, v ∈ b ∧ w ∈ b


lemma card3 (ctx : Bal6Ctx) {b : Finset (Fin 13)} (hb : b ∈ ctx.L3) : b.card = 3 := by
  have h1 := (mem_filter.mp hb).2
  have h2 := ctx.hb3 b (mem_filter.mp hb).1
  omega


lemma hlin3 (ctx : Bal6Ctx) {a b : Finset (Fin 13)} (ha : a ∈ ctx.L3) (hb : b ∈ ctx.L3)
    (hne : a ≠ b) : (a ∩ b).card ≤ 1 :=
  ctx.hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne


lemma disj_sOf_bOf (ctx : Bal6Ctx) (c : Fin 5) : Disjoint (ctx.sOf c) (ctx.bOf c) := by
  rw [disjoint_iff_inter_eq_empty]
  by_contra hne
  have hne' : (ctx.sOf c ∩ ctx.bOf c).Nonempty := nonempty_iff_ne_empty.mpr hne
  have hneq : (⟨ctx.sOf c, ctx.hsOf_mem c⟩ : ↑ctx.L3) ≠ ⟨ctx.bOf c, ctx.hbOf_mem c⟩ := by
    intro h
    have : ctx.sOf c = ctx.bOf c := congrArg Subtype.val h
    exact ctx.hbOf_nv0 c (this ▸ ctx.hsOf_v0 c)
  have hc := ctx.hc3_prop ⟨ctx.sOf c, ctx.hsOf_mem c⟩ ⟨ctx.bOf c, ctx.hbOf_mem c⟩ hneq hne'
  rw [ctx.hsOf_col c, ctx.hbOf_col c] at hc
  exact hc rfl


lemma disj_b5 (ctx : Bal6Ctx) : Disjoint ctx.b5a ctx.b5b := by
  rw [disjoint_iff_inter_eq_empty]
  by_contra hne
  have hne' : (ctx.b5a ∩ ctx.b5b).Nonempty := nonempty_iff_ne_empty.mpr hne
  have hneq : (⟨ctx.b5a, ctx.hb5a_mem⟩ : ↑ctx.L3) ≠ ⟨ctx.b5b, ctx.hb5b_mem⟩ := by
    intro h; exact ctx.hb5_ne (congrArg Subtype.val h)
  have hc := ctx.hc3_prop ⟨ctx.b5a, ctx.hb5a_mem⟩ ⟨ctx.b5b, ctx.hb5b_mem⟩ hneq hne'
  rw [ctx.hb5a_col, ctx.hb5b_col] at hc
  exact hc rfl


lemma sOf_inj (ctx : Bal6Ctx) : Injective ctx.sOf := by
  intro c1 c2 h
  have hsub : (⟨ctx.sOf c1, ctx.hsOf_mem c1⟩ : ↑(ctx.L.filter fun b => 3 ≤ b.card)) =
      ⟨ctx.sOf c2, ctx.hsOf_mem c2⟩ := Subtype.ext h
  have h1 := ctx.hsOf_col c1
  rw [hsub, ctx.hsOf_col c2] at h1
  exact Fin.castSucc_injective 5 h1.symm


lemma bOf_inj (ctx : Bal6Ctx) : Injective ctx.bOf := by
  intro c1 c2 h
  have hsub : (⟨ctx.bOf c1, ctx.hbOf_mem c1⟩ : ↑(ctx.L.filter fun b => 3 ≤ b.card)) =
      ⟨ctx.bOf c2, ctx.hbOf_mem c2⟩ := Subtype.ext h
  have h1 := ctx.hbOf_col c1
  rw [hsub, ctx.hbOf_col c2] at h1
  exact Fin.castSucc_injective 5 h1.symm


lemma card_U5 (ctx : Bal6Ctx) (c : Fin 5) : (ctx.U5 c).card = 6 := by
  rw [U5, card_union_of_disjoint (ctx.disj_sOf_bOf c),
    ctx.card3 (ctx.hsOf_mem c), ctx.card3 (ctx.hbOf_mem c)]


lemma card_Ulast (ctx : Bal6Ctx) : ctx.Ulast.card = 6 := by
  rw [Ulast, card_union_of_disjoint ctx.disj_b5,
    ctx.card3 ctx.hb5a_mem, ctx.card3 ctx.hb5b_mem]


lemma v0_notMem_Ulast (ctx : Bal6Ctx) : ctx.v0 ∉ ctx.Ulast := by
  simp [Ulast, ctx.hb5a_nv0, ctx.hb5b_nv0]


lemma v0_mem_U5 (ctx : Bal6Ctx) (c : Fin 5) : ctx.v0 ∈ ctx.U5 c :=
  mem_union_left _ (ctx.hsOf_v0 c)


lemma v0_mem_W5 (ctx : Bal6Ctx) : ctx.v0 ∈ ctx.W5 :=
  mem_sdiff.mpr ⟨mem_univ _, ctx.v0_notMem_Ulast⟩


lemma card_W5 (ctx : Bal6Ctx) : ctx.W5.card = 7 := by
  have h := card_sdiff_add_card_eq_card (subset_univ ctx.Ulast)
  rw [card_univ, Fintype.card_fin, ctx.card_Ulast] at h
  change (univ \ ctx.Ulast).card = 7; omega


lemma card_W5' (ctx : Bal6Ctx) : ctx.W5'.card = 6 := by
  rw [W5', card_erase_of_mem ctx.v0_mem_W5, ctx.card_W5]


lemma star_disj (ctx : Bal6Ctx) {c1 c2 : Fin 5} (hne : c1 ≠ c2) :
    Disjoint ((ctx.sOf c1).erase ctx.v0) ((ctx.sOf c2).erase ctx.v0) := by
  rw [disjoint_left]
  intro x h1 h2
  have hxne : x ≠ ctx.v0 := (mem_erase.mp h1).1
  have hsub : ({ctx.v0, x} : Finset (Fin 13)) ⊆ ctx.sOf c1 ∩ ctx.sOf c2 :=
    insert_subset (mem_inter.mpr ⟨ctx.hsOf_v0 c1, ctx.hsOf_v0 c2⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩))
  have hle := (card_le_card hsub).trans
    (ctx.hlin3 (ctx.hsOf_mem c1) (ctx.hsOf_mem c2) (fun h => hne (ctx.sOf_inj h)))
  rw [card_pair hxne.symm] at hle; omega


lemma card_Vstar (ctx : Bal6Ctx) : ctx.Vstar.card = 10 := by
  rw [Vstar, card_biUnion (fun c1 _ c2 _ hne => ctx.star_disj hne)]
  have h2 : ∀ c ∈ (univ : Finset (Fin 5)), ((ctx.sOf c).erase ctx.v0).card = 2 := fun c _ => by
    rw [card_erase_of_mem (ctx.hsOf_v0 c), ctx.card3 (ctx.hsOf_mem c)]
  rw [sum_congr rfl h2, sum_const, card_univ, Fintype.card_fin]; rfl


lemma v0_notMem_Vstar (ctx : Bal6Ctx) : ctx.v0 ∉ ctx.Vstar := by
  simp [Vstar]


lemma Vstar_sub_erase_v0 (ctx : Bal6Ctx) : ctx.Vstar ⊆ univ.erase ctx.v0 := by
  intro x hx
  exact mem_erase.mpr ⟨fun h => ctx.v0_notMem_Vstar (h ▸ hx), mem_univ x⟩


lemma card_Out (ctx : Bal6Ctx) : ctx.Out.card = 2 := by
  have h := card_sdiff_add_card_eq_card ctx.Vstar_sub_erase_v0
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, ctx.card_Vstar] at h
  change ((univ.erase ctx.v0) \ ctx.Vstar).card = 2; omega


lemma star_filter_eq (ctx : Bal6Ctx) :
    ctx.L3.filter (fun b => ctx.v0 ∈ b) = univ.image ctx.sOf := by
  ext b
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨hbL, hv0b⟩
    rcases ctx.hL3_eq b hbL with ⟨c, rfl | rfl⟩ | rfl | rfl
    · exact ⟨c, mem_univ _, rfl⟩
    · exact absurd hv0b (ctx.hbOf_nv0 c)
    · exact absurd hv0b ctx.hb5a_nv0
    · exact absurd hv0b ctx.hb5b_nv0
  · rintro ⟨c, _, rfl⟩
    exact ⟨ctx.hsOf_mem c, ctx.hsOf_v0 c⟩


lemma d3_v0 (ctx : Bal6Ctx) : ctx.d3 ctx.v0 = 5 := by
  rw [d3, ctx.star_filter_eq, card_image_of_injective _ ctx.sOf_inj, card_univ, Fintype.card_fin]


lemma v0_notMem_Act (ctx : Bal6Ctx) : ctx.v0 ∉ ctx.Act := by
  simp [Act, ctx.d3_v0]


lemma v0_notMem_A5 (ctx : Bal6Ctx) : ctx.v0 ∉ ctx.A5 := fun h =>
  ctx.v0_notMem_Act (mem_inter.mp h).1


lemma v0_notMem_Z (ctx : Bal6Ctx) : ctx.v0 ∉ ctx.Z := by
  simp [Z, W5']


lemma Z_sub_A5 (ctx : Bal6Ctx) : ctx.Z ⊆ ctx.A5 := by
  intro v hv
  rcases mem_filter.mp hv with ⟨hvW, hd⟩
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, hvW⟩


lemma d3_ge_1_of_Vstar (ctx : Bal6Ctx) {v : Fin 13} (hv : v ∈ ctx.Vstar) : 1 ≤ ctx.d3 v := by
  obtain ⟨c, _, hvc⟩ := mem_biUnion.mp hv
  exact card_pos.mpr ⟨ctx.sOf c, mem_filter.mpr ⟨ctx.hsOf_mem c, (mem_erase.mp hvc).2⟩⟩


lemma pair_mem_K5_iff (ctx : Bal6Ctx) {x y : Fin 13} (hxy : x ≠ y)
    (hx : x ∈ ctx.W5) (hy : y ∈ ctx.W5) :
    ({x, y} : Finset (Fin 13)) ∈ ctx.K5 ↔ ¬ ∃ b ∈ ctx.L3, x ∈ b ∧ y ∈ b := by
  constructor
  · intro hmem ⟨b, hbL3, hxb, hyb⟩
    have hmemL : ({x, y} : Finset (Fin 13)) ∈ ctx.L := (mem_filter.mp (mem_filter.mp hmem).1).1
    have hne : ({x, y} : Finset (Fin 13)) ≠ b := by
      intro h
      have h2 : ({x, y} : Finset (Fin 13)).card = 2 := card_pair hxy
      have h3 := ctx.card3 hbL3
      rw [h] at h2; omega
    have hsub : ({x, y} : Finset (Fin 13)) ⊆ {x, y} ∩ b :=
      insert_subset (mem_inter.mpr ⟨mem_insert_self _ _, hxb⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hyb⟩))
    have hle := (card_le_card hsub).trans (ctx.hlin _ hmemL b (mem_filter.mp hbL3).1 hne)
    rw [card_pair hxy] at hle; omega
  · intro hno
    obtain ⟨e, heL, hxe, hye⟩ := ctx.hcov x y hxy
    have he2 : e.card = 2 := by
      have hge := ctx.hsize e heL
      have hle := ctx.hb3 e heL
      by_contra hne2
      have h3 : 3 ≤ e.card := by omega
      exact hno ⟨e, mem_filter.mpr ⟨heL, h3⟩, hxe, hye⟩
    have he_eq : e = {x, y} := (eq_of_subset_of_card_le
      (insert_subset hxe (singleton_subset_iff.mpr hye))
      (by rw [card_pair hxy, he2])).symm
    rw [← he_eq]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he2⟩, ?_⟩
    rw [he_eq]; exact insert_subset hx (singleton_subset_iff.mpr hy)


lemma K5_mem_eq_pair (ctx : Bal6Ctx) {e : Finset (Fin 13)} (he : e ∈ ctx.K5) :
    ∃ x y : Fin 13, x ≠ y ∧ x ∈ ctx.W5 ∧ y ∈ ctx.W5 ∧ e = {x, y} := by
  have he2 : e.card = 2 := (mem_filter.mp (mem_filter.mp he).1).2
  have heW : e ⊆ ctx.W5 := (mem_filter.mp he).2
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he2
  exact ⟨x, y, hxy, heW (mem_insert_self _ _), heW (mem_insert_of_mem (mem_singleton_self _)), rfl⟩


lemma v0_pair_mem_K5_iff (ctx : Bal6Ctx) {y : Fin 13} (hy : y ∈ ctx.W5') :
    ({ctx.v0, y} : Finset (Fin 13)) ∈ ctx.K5 ↔ y ∈ ctx.Out := by
  have hne : ctx.v0 ≠ y := (mem_erase.mp hy).1.symm
  have hyW : y ∈ ctx.W5 := (mem_erase.mp hy).2
  rw [ctx.pair_mem_K5_iff hne ctx.v0_mem_W5 hyW]
  constructor
  · intro hno
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne.symm, mem_univ _⟩, ?_⟩
    intro hyV
    obtain ⟨c, _, hys⟩ := mem_biUnion.mp hyV
    exact hno ⟨ctx.sOf c, ctx.hsOf_mem c, ctx.hsOf_v0 c, (mem_erase.mp hys).2⟩
  · intro hyO ⟨b, hbL3, hv0b, hyb⟩
    have hb_im : b ∈ univ.image ctx.sOf := by
      rw [← ctx.star_filter_eq]; exact mem_filter.mpr ⟨hbL3, hv0b⟩
    obtain ⟨c, _, rfl⟩ := mem_image.mp hb_im
    have hyV : y ∈ ctx.Vstar :=
      mem_biUnion.mpr ⟨c, mem_univ _, mem_erase.mpr ⟨hne.symm, hyb⟩⟩
    exact (mem_sdiff.mp hyO).2 hyV


lemma N3_card_le (ctx : Bal6Ctx) (v : Fin 13) : (ctx.N3 v).card ≤ 2 * ctx.d3 v := by
  have hsub : ctx.N3 v ⊆ (ctx.L3.filter fun b => v ∈ b).biUnion (fun b => b.erase v) := by
    intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hwne, b, hbL3, hvb, hwb⟩
    exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hbL3, hvb⟩, mem_erase.mpr ⟨hwne, hwb⟩⟩
  calc (ctx.N3 v).card
      ≤ ((ctx.L3.filter fun b => v ∈ b).biUnion (fun b => b.erase v)).card := card_le_card hsub
    _ ≤ ∑ b ∈ ctx.L3.filter (fun b => v ∈ b), (b.erase v).card := card_biUnion_le
    _ = ∑ _b ∈ ctx.L3.filter (fun b => v ∈ b), 2 := sum_congr rfl fun b hb => by
        rw [card_erase_of_mem (mem_filter.mp hb).2, ctx.card3 (mem_filter.mp hb).1]
    _ = 2 * ctx.d3 v := by rw [sum_const, smul_eq_mul, mul_comm]; rfl


lemma N3_W5'_card_le_of_Vstar (ctx : Bal6Ctx) {v : Fin 13} (hv : v ∈ ctx.Vstar) :
    (ctx.N3 v ∩ ctx.W5').card ≤ 2 * ctx.d3 v - 1 := by
  have hv0N : ctx.v0 ∈ ctx.N3 v := by
    obtain ⟨c, _, hvc⟩ := mem_biUnion.mp hv
    exact mem_filter.mpr ⟨mem_univ _, (mem_erase.mp hvc).1.symm, ctx.sOf c, ctx.hsOf_mem c,
      (mem_erase.mp hvc).2, ctx.hsOf_v0 c⟩
  have hsub : ctx.N3 v ∩ ctx.W5' ⊆ (ctx.N3 v).erase ctx.v0 := by
    intro w hw
    exact mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hw).2).1, (mem_inter.mp hw).1⟩
  calc (ctx.N3 v ∩ ctx.W5').card
      ≤ ((ctx.N3 v).erase ctx.v0).card := card_le_card hsub
    _ = (ctx.N3 v).card - 1 := card_erase_of_mem hv0N
    _ ≤ 2 * ctx.d3 v - 1 := Nat.sub_le_sub_right (ctx.N3_card_le v) 1


lemma deg_K5_W5'_ge_of_Vstar (ctx : Bal6Ctx) {v : Fin 13}
    (hvW : v ∈ ctx.W5') (hvV : v ∈ ctx.Vstar) :
    6 - 2 * ctx.d3 v ≤ (ctx.W5'.filter fun w => ({v, w} : Finset (Fin 13)) ∈ ctx.K5).card := by
  have hsub : (ctx.W5'.erase v) \ (ctx.N3 v ∩ ctx.W5') ⊆
      ctx.W5'.filter fun w => ({v, w} : Finset (Fin 13)) ∈ ctx.K5 := by
    intro w hw
    rcases mem_sdiff.mp hw with ⟨hwE, hwN⟩
    rcases mem_erase.mp hwE with ⟨hwne, hwW'⟩
    refine mem_filter.mpr ⟨hwW', ?_⟩
    rw [ctx.pair_mem_K5_iff hwne.symm (mem_erase.mp hvW).2 (mem_erase.mp hwW').2]
    intro ⟨b, hbL3, hvb, hwb⟩
    exact hwN (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hwne, b, hbL3, hvb, hwb⟩, hwW'⟩)
  have h1 := card_le_card hsub
  have h2 := card_sdiff_add_card_inter (ctx.W5'.erase v) (ctx.N3 v ∩ ctx.W5')
  have h3 : (ctx.W5'.erase v).card = 5 := by rw [card_erase_of_mem hvW, ctx.card_W5']
  have h4 : ((ctx.W5'.erase v) ∩ (ctx.N3 v ∩ ctx.W5')).card ≤ (ctx.N3 v ∩ ctx.W5').card :=
    card_le_card inter_subset_right
  have h5 := ctx.N3_W5'_card_le_of_Vstar hvV
  have hd1 := ctx.d3_ge_1_of_Vstar hvV
  omega


lemma deg_K5_W5'_ge_of_Out (ctx : Bal6Ctx) {v : Fin 13} (hvW : v ∈ ctx.W5') :
    5 - 2 * ctx.d3 v ≤ (ctx.W5'.filter fun w => ({v, w} : Finset (Fin 13)) ∈ ctx.K5).card := by
  have hsub : (ctx.W5'.erase v) \ ctx.N3 v ⊆
      ctx.W5'.filter fun w => ({v, w} : Finset (Fin 13)) ∈ ctx.K5 := by
    intro w hw
    rcases mem_sdiff.mp hw with ⟨hwE, hwN⟩
    rcases mem_erase.mp hwE with ⟨hwne, hwW'⟩
    refine mem_filter.mpr ⟨hwW', ?_⟩
    rw [ctx.pair_mem_K5_iff hwne.symm (mem_erase.mp hvW).2 (mem_erase.mp hwW').2]
    intro ⟨b, hbL3, hvb, hwb⟩
    exact hwN (mem_filter.mpr ⟨mem_univ _, hwne, b, hbL3, hvb, hwb⟩)
  have h1 := card_le_card hsub
  have h2 := card_sdiff_add_card_inter (ctx.W5'.erase v) (ctx.N3 v)
  have h3 : (ctx.W5'.erase v).card = 5 := by rw [card_erase_of_mem hvW, ctx.card_W5']
  have h4 : ((ctx.W5'.erase v) ∩ ctx.N3 v).card ≤ (ctx.N3 v).card := card_le_card inter_subset_right
  have h5 := ctx.N3_card_le v
  omega


lemma deg_K5_ge_of_W5' (ctx : Bal6Ctx) {v : Fin 13} (hvW : v ∈ ctx.W5') :
    6 - 2 * ctx.d3 v ≤ (ctx.W5.filter fun w => ({v, w} : Finset (Fin 13)) ∈ ctx.K5).card := by
  by_cases hvV : v ∈ ctx.Vstar
  · have h1 := ctx.deg_K5_W5'_ge_of_Vstar hvW hvV
    have hsub : ctx.W5'.filter (fun w => ({v, w} : Finset (Fin 13)) ∈ ctx.K5) ⊆
        ctx.W5.filter (fun w => ({v, w} : Finset (Fin 13)) ∈ ctx.K5) :=
      fun w hw => mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp hw).1).2, (mem_filter.mp hw).2⟩
    exact h1.trans (card_le_card hsub)
  · have hvO : v ∈ ctx.Out :=
      mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hvW).1, mem_univ _⟩, hvV⟩
    have h1 := ctx.deg_K5_W5'_ge_of_Out hvW
    have hv0K : ({v, ctx.v0} : Finset (Fin 13)) ∈ ctx.K5 := by
      rw [pair_comm]; exact (ctx.v0_pair_mem_K5_iff hvW).mpr hvO
    have hsub : insert ctx.v0 (ctx.W5'.filter fun w => ({v, w} : Finset (Fin 13)) ∈ ctx.K5) ⊆
        ctx.W5.filter fun w => ({v, w} : Finset (Fin 13)) ∈ ctx.K5 := by
      refine insert_subset (mem_filter.mpr ⟨ctx.v0_mem_W5, hv0K⟩) ?_
      intro w hw
      exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp hw).1).2, (mem_filter.mp hw).2⟩
    have hv0n : ctx.v0 ∉ ctx.W5'.filter fun w => ({v, w} : Finset (Fin 13)) ∈ ctx.K5 := by
      simp [W5']
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hv0n] at hle
    omega


lemma deg_K5_ge_4_of_Z (ctx : Bal6Ctx) {z : Fin 13} (hz : z ∈ ctx.Z) :
    4 ≤ (ctx.W5.filter fun w => ({z, w} : Finset (Fin 13)) ∈ ctx.K5).card := by
  rcases mem_filter.mp hz with ⟨hzW, hd⟩
  have h := ctx.deg_K5_ge_of_W5' hzW
  omega


lemma deg_K5_ge_2_of_A5 (ctx : Bal6Ctx) {a : Fin 13} (ha : a ∈ ctx.A5) :
    2 ≤ (ctx.W5.filter fun w => ({a, w} : Finset (Fin 13)) ∈ ctx.K5).card := by
  rcases mem_inter.mp ha with ⟨haA, haW⟩
  have hd : ctx.d3 a ≤ 2 := (mem_filter.mp haA).2
  have h := ctx.deg_K5_ge_of_W5' haW
  omega


lemma no_5IS_with_two_A5 (ctx : Bal6Ctx) {I : Finset (Fin 13)}
    (hIW : I ⊆ ctx.W5) (hI5 : I.card = 5)
    (hIS : ∀ x ∈ I, ∀ y ∈ I, ({x, y} : Finset (Fin 13)) ∉ ctx.K5)
    {a1 a2 : Fin 13} (ha1 : a1 ∈ I) (ha2 : a2 ∈ I) (hne : a1 ≠ a2)
    (ha1A : a1 ∈ ctx.A5) (ha2A : a2 ∈ ctx.A5) : False := by
  have hd1 : ctx.d3 a1 ≤ 2 := (mem_filter.mp (mem_inter.mp ha1A).1).2
  have hd2 : ctx.d3 a2 ≤ 2 := (mem_filter.mp (mem_inter.mp ha2A).1).2
  have hN3_pair : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ∃ b ∈ ctx.L3, x ∈ b ∧ y ∈ b := fun x hx y hy hxy => by
    by_contra hno
    exact hIS x hx y hy ((ctx.pair_mem_K5_iff hxy (hIW hx) (hIW hy)).mpr hno)
  -- Every vertex in `I \ {a1}` lies in `N3 a1`, so `4 ≤ (N3 a1 ∩ I).card`
  have hI_sub_N3 : ∀ a ∈ I, I.erase a ⊆ ctx.N3 a := fun a ha y hy => by
    rcases mem_erase.mp hy with ⟨hyne, hyI⟩
    exact mem_filter.mpr ⟨mem_univ _, hyne, hN3_pair a ha y hyI hyne.symm⟩
  have hN3_a1_ge4 : 4 ≤ (ctx.N3 a1).card := by
    have h := card_le_card (hI_sub_N3 a1 ha1)
    rw [card_erase_of_mem ha1, hI5] at h; exact h
  have hd1_eq2 : ctx.d3 a1 = 2 := by have := ctx.N3_card_le a1; omega
  have hN3_a2_ge4 : 4 ≤ (ctx.N3 a2).card := by
    have h := card_le_card (hI_sub_N3 a2 ha2)
    rw [card_erase_of_mem ha2, hI5] at h; exact h
  have hd2_eq2 : ctx.d3 a2 = 2 := by have := ctx.N3_card_le a2; omega
  -- So `a1` lies in exactly 2 triples `b1, b2 ∈ L3` whose 4 other vertices are EXACTLY `I.erase a1`!
  have hcard_f1 : (ctx.L3.filter fun b => a1 ∈ b).card = 2 := hd1_eq2
  obtain ⟨b1, b2, hb12, hf1_eq⟩ := card_eq_two.mp hcard_f1
  have hb1_in : b1 ∈ ctx.L3 ∧ a1 ∈ b1 := mem_filter.mp (hf1_eq ▸ mem_insert_self _ _)
  have hb2_in : b2 ∈ ctx.L3 ∧ a1 ∈ b2 :=
    mem_filter.mp (hf1_eq ▸ mem_insert_of_mem (mem_singleton_self _))
  have hcov1 : I.erase a1 ⊆ (b1.erase a1) ∪ (b2.erase a1) := by
    intro y hy
    rcases mem_erase.mp hy with ⟨hyne, hyI⟩
    obtain ⟨b, hbL3, ha1b, hyb⟩ := hN3_pair a1 ha1 y hyI hyne.symm
    have hbf : b ∈ ({b1, b2} : Finset (Finset (Fin 13))) :=
      hf1_eq ▸ mem_filter.mpr ⟨hbL3, ha1b⟩
    rcases mem_insert.mp hbf with rfl | hb2'
    · exact mem_union_left _ (mem_erase.mpr ⟨hyne, hyb⟩)
    · have hb_eq : b = b2 := mem_singleton.mp hb2'
      rw [hb_eq] at hyb; exact mem_union_right _ (mem_erase.mpr ⟨hyne, hyb⟩)
  have hcard_u : ((b1.erase a1) ∪ (b2.erase a1)).card ≤ 4 := by
    calc ((b1.erase a1) ∪ (b2.erase a1)).card
        ≤ (b1.erase a1).card + (b2.erase a1).card := card_union_le _ _
      _ = 2 + 2 := by
          rw [card_erase_of_mem hb1_in.2, ctx.card3 hb1_in.1,
              card_erase_of_mem hb2_in.2, ctx.card3 hb2_in.1]
  have hI_eq_u : I.erase a1 = (b1.erase a1) ∪ (b2.erase a1) :=
    eq_of_subset_of_card_le hcov1 (by rw [card_erase_of_mem ha1, hI5]; exact hcard_u)
  have hdisj_b12 : Disjoint (b1.erase a1) (b2.erase a1) := by
    rw [disjoint_left]
    intro x hx1 hx2
    have hxne : x ≠ a1 := (mem_erase.mp hx1).1
    have hsub : ({a1, x} : Finset (Fin 13)) ⊆ b1 ∩ b2 :=
      insert_subset (mem_inter.mpr ⟨hb1_in.2, hb2_in.2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩))
    have hle := (card_le_card hsub).trans (ctx.hlin3 hb1_in.1 hb2_in.1 hb12)
    rw [card_pair hxne.symm] at hle; omega
  -- `a2 ∈ I.erase a1`, so `a2 ∈ b1.erase a1` or `a2 ∈ b2.erase a1`. WLOG consider whichever contains `a2`:
  have hcontra : ∀ (ba bb : Finset (Fin 13)),
      ba ∈ ctx.L3 → bb ∈ ctx.L3 → ba ≠ bb → a1 ∈ ba → a1 ∈ bb →
      I.erase a1 = (ba.erase a1) ∪ (bb.erase a1) →
      Disjoint (ba.erase a1) (bb.erase a1) →
      a2 ∈ ba.erase a1 → False := by
    intro ba bb hba hbb hne_ab ha1_ba ha1_bb hI_eq hdisj ha2_ba
    -- `bb.erase a1` has 2 distinct elements `r, s ∈ I`, both `≠ a2` (by disjointness)
    have hcard_bb : (bb.erase a1).card = 2 := by rw [card_erase_of_mem ha1_bb, ctx.card3 hbb]
    obtain ⟨r, s, hrs, hbb_eq⟩ := card_eq_two.mp hcard_bb
    have hr_bb : r ∈ bb.erase a1 := hbb_eq ▸ mem_insert_self _ _
    have hs_bb : s ∈ bb.erase a1 := hbb_eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hr_I : r ∈ I := (mem_erase.mp (hI_eq.symm ▸ mem_union_right _ hr_bb)).2
    have hs_I : s ∈ I := (mem_erase.mp (hI_eq.symm ▸ mem_union_right _ hs_bb)).2
    have ha2_ne_r : a2 ≠ r := fun h => disjoint_left.mp hdisj ha2_ba (h ▸ hr_bb)
    have ha2_ne_s : a2 ≠ s := fun h => disjoint_left.mp hdisj ha2_ba (h ▸ hs_bb)
    obtain ⟨br, hbrL, ha2_br, hr_br⟩ := hN3_pair a2 ha2 r hr_I ha2_ne_r
    obtain ⟨bs, hbsL, ha2_bs, hs_bs⟩ := hN3_pair a2 ha2 s hs_I ha2_ne_s
    -- `ba`, `br`, `bs` are 3 distinct triples containing `a2`!
    have hba_ne_br : ba ≠ br := by
      intro h; rw [← h] at hr_br
      exact disjoint_left.mp hdisj (mem_erase.mpr ⟨(mem_erase.mp hr_bb).1, hr_br⟩) hr_bb
    have hba_ne_bs : ba ≠ bs := by
      intro h; rw [← h] at hs_bs
      exact disjoint_left.mp hdisj (mem_erase.mpr ⟨(mem_erase.mp hs_bb).1, hs_bs⟩) hs_bb
    have hbr_ne_bs : br ≠ bs := by
      intro h; rw [← h] at hs_bs
      have hbr_ne_bb : br ≠ bb := by
        intro h2; rw [h2] at ha2_br
        exact disjoint_left.mp hdisj ha2_ba (mem_erase.mpr ⟨(mem_erase.mp ha2_ba).1, ha2_br⟩)
      have hsub : ({r, s} : Finset (Fin 13)) ⊆ br ∩ bb :=
        insert_subset (mem_inter.mpr ⟨hr_br, (mem_erase.mp hr_bb).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hs_bs, (mem_erase.mp hs_bb).2⟩))
      have hle := (card_le_card hsub).trans (ctx.hlin3 hbrL hbb hbr_ne_bb)
      rw [card_pair hrs] at hle; omega
    have hsub3 : ({ba, br, bs} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => a2 ∈ b :=
      insert_subset (mem_filter.mpr ⟨hba, (mem_erase.mp ha2_ba).2⟩)
        (insert_subset (mem_filter.mpr ⟨hbrL, ha2_br⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hbsL, ha2_bs⟩)))
    have hcard3 : ({ba, br, bs} : Finset (Finset (Fin 13))).card = 3 := by
      rw [card_insert_of_notMem (by simp [hba_ne_br, hba_ne_bs]), card_pair hbr_ne_bs]
    have hle := card_le_card hsub3
    rw [hcard3] at hle
    change 3 ≤ ctx.d3 a2 at hle
    omega
  have ha2_u : a2 ∈ (b1.erase a1) ∪ (b2.erase a1) := hI_eq_u ▸ mem_erase.mpr ⟨hne.symm, ha2⟩
  rcases mem_union.mp ha2_u with h1 | h2
  · exact hcontra b1 b2 hb1_in.1 hb2_in.1 hb12 hb1_in.2 hb2_in.2 hI_eq_u hdisj_b12 h1
  · exact hcontra b2 b1 hb2_in.1 hb1_in.1 hb12.symm hb2_in.2 hb1_in.2
      (by rw [hI_eq_u, union_comm]) hdisj_b12.symm h2


def IsK5Matching (ctx : Bal6Ctx) (M : Finset (Finset (Fin 13))) : Prop :=
  M ⊆ ctx.K5 ∧ ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2


lemma card_biUnion_matching (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M) : (M.biUnion id).card = 2 * M.card := by
  have hpw : (M : Set (Finset (Fin 13))).PairwiseDisjoint id := fun e1 h1 e2 h2 hne =>
    hM.2 e1 (mem_coe.mp h1) e2 (mem_coe.mp h2) hne
  rw [card_biUnion hpw]
  have h2 : ∀ e ∈ M, (id e).card = 2 := fun e he => (mem_filter.mp (mem_filter.mp (hM.1 he)).1).2
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]


lemma card_matching_le_3 (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M) : M.card ≤ 3 := by
  have hsub : M.biUnion id ⊆ ctx.W5 := by
    intro v hv
    obtain ⟨e, heM, hve⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp (hM.1 heM)).2 hve
  have hle := card_le_card hsub
  rw [ctx.card_biUnion_matching hM, ctx.card_W5] at hle
  omega


lemma isK5Matching_insert (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M) {x y : Fin 13}
    (hxy : ({x, y} : Finset (Fin 13)) ∈ ctx.K5)
    (hx : x ∉ M.biUnion id) (hy : y ∉ M.biUnion id) :
    ctx.IsK5Matching (insert {x, y} M) ∧
    (insert ({x, y} : Finset (Fin 13)) M).biUnion id = insert x (insert y (M.biUnion id)) := by
  have hdisj : ∀ e ∈ M, Disjoint ({x, y} : Finset (Fin 13)) e := fun e he => by
    rw [disjoint_left]
    intro z hz hze
    rcases mem_insert.mp hz with rfl | hzy
    · exact hx (mem_biUnion.mpr ⟨e, he, hze⟩)
    · rw [mem_singleton.mp hzy] at hze; exact hy (mem_biUnion.mpr ⟨e, he, hze⟩)
  refine ⟨⟨insert_subset hxy hM.1, ?_⟩, ?_⟩
  · intro e1 h1 e2 h2 hne
    rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
    · exact absurd rfl hne
    · exact hdisj e2 h2'
    · exact (hdisj e1 h1').symm
    · exact hM.2 e1 h1' e2 h2' hne
  · rw [biUnion_insert, id_eq]; ext z; simp


lemma biUnion_erase_matching (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M) {e : Finset (Fin 13)} (he : e ∈ M) :
    ctx.IsK5Matching (M.erase e) ∧
    (M.erase e).biUnion id = (M.biUnion id) \ e := by
  refine ⟨⟨(erase_subset _ _).trans hM.1, fun e1 h1 e2 h2 hne =>
    hM.2 e1 (mem_of_mem_erase h1) e2 (mem_of_mem_erase h2) hne⟩, ?_⟩
  ext z
  simp only [mem_biUnion, mem_erase, id_eq, mem_sdiff]
  constructor
  · rintro ⟨e', ⟨hne, he'M⟩, hze'⟩
    refine ⟨⟨e', he'M, hze'⟩, fun hze => ?_⟩
    exact disjoint_left.mp (hM.2 e' he'M e he hne) hze' hze
  · rintro ⟨⟨e', he'M, hze'⟩, hzne⟩
    refine ⟨e', ⟨fun h => hzne (h ▸ hze'), he'M⟩, hze'⟩


def matchScore (ctx : Bal6Ctx) (M : Finset (Finset (Fin 13))) : ℕ :=
  1000 * (ctx.Z ∩ M.biUnion id).card +
  100 * (ctx.A5 ∩ M.biUnion id).card +
  10 * M.card +
  if ctx.v0 ∈ M.biUnion id then 1 else 0


lemma exists_partner_of_mem_matching (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M) {x : Fin 13} (hx : x ∈ M.biUnion id) :
    ∃ y : Fin 13, x ≠ y ∧ y ∈ ctx.W5 ∧ ({x, y} : Finset (Fin 13)) ∈ M := by
  obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hx
  obtain ⟨a, b, hab, haW, hbW, rfl⟩ := ctx.K5_mem_eq_pair (hM.1 heM)
  rcases mem_insert.mp hxe with rfl | hxb
  · exact ⟨b, hab, hbW, heM⟩
  · rw [mem_singleton.mp hxb]
    exact ⟨a, hab.symm, haW, by rwa [pair_comm]⟩


lemma swap1_matching (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M) {a b c : Fin 13}
    (hab : ({a, b} : Finset (Fin 13)) ∈ M)
    (hc : c ∉ M.biUnion id) (hcb : ({c, b} : Finset (Fin 13)) ∈ ctx.K5) :
    let M' := insert ({c, b} : Finset (Fin 13)) (M.erase {a, b})
    ctx.IsK5Matching M' ∧ M'.card = M.card ∧
    M'.biUnion id = insert c ((M.biUnion id).erase a) := by
  intro M'
  have he1 := ctx.biUnion_erase_matching hM hab
  have hne_ab : a ≠ b := by
    obtain ⟨x, y, hxy, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 hab)
    intro h; subst h; rw [pair_eq_singleton] at heq
    have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hxy] at h1; omega
  have hc_e : c ∉ (M.erase {a, b}).biUnion id := fun h =>
    hc (mem_sdiff.mp (he1.2 ▸ h)).1
  have hb_e : b ∉ (M.erase {a, b}).biUnion id := fun h =>
    (mem_sdiff.mp (he1.2 ▸ h)).2 (mem_insert_of_mem (mem_singleton_self _))
  have hi := ctx.isK5Matching_insert he1.1 hcb hc_e hb_e
  have hcb_nm : ({c, b} : Finset (Fin 13)) ∉ M.erase {a, b} := fun h =>
    hc_e (mem_biUnion.mpr ⟨{c, b}, h, mem_insert_self _ _⟩)
  refine ⟨hi.1, ?_, ?_⟩
  · rw [card_insert_of_notMem hcb_nm, card_erase_of_mem hab]
    have hpos : 1 ≤ M.card := card_pos.mpr ⟨_, hab⟩; omega
  · rw [hi.2, he1.2]
    ext z
    simp only [mem_insert, mem_sdiff, mem_erase, mem_singleton]
    have hbM : b ∈ M.biUnion id := mem_biUnion.mpr ⟨{a, b}, hab, mem_insert_of_mem (mem_singleton_self _)⟩
    by_cases hzc : z = c
    · subst hzc; simp
    · by_cases hzb : z = b
      · subst hzb; simp [hne_ab.symm, hbM]
      · simp only [hzc, hzb, false_or, or_false]
        by_cases hza : z = a <;> simp [hza]


lemma aug1_matching (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M) {a b c d : Fin 13}
    (hab : ({a, b} : Finset (Fin 13)) ∈ M) (hcd : c ≠ d)
    (hc : c ∉ M.biUnion id) (hd : d ∉ M.biUnion id)
    (hca : ({c, a} : Finset (Fin 13)) ∈ ctx.K5) (hdb : ({d, b} : Finset (Fin 13)) ∈ ctx.K5) :
    let M' := insert ({d, b} : Finset (Fin 13)) (insert ({c, a} : Finset (Fin 13)) (M.erase {a, b}))
    ctx.IsK5Matching M' ∧ M'.card = M.card + 1 ∧
    M'.biUnion id = insert d (insert c (M.biUnion id)) := by
  intro M'
  have he1 := ctx.biUnion_erase_matching hM hab
  have hne_ab : a ≠ b := by
    obtain ⟨x, y, hxy, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 hab)
    intro h; subst h; rw [pair_eq_singleton] at heq
    have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hxy] at h1; omega
  have hc_e : c ∉ (M.erase {a, b}).biUnion id := fun h => hc (mem_sdiff.mp (he1.2 ▸ h)).1
  have ha_e : a ∉ (M.erase {a, b}).biUnion id := fun h =>
    (mem_sdiff.mp (he1.2 ▸ h)).2 (mem_insert_self _ _)
  have hi1 := ctx.isK5Matching_insert he1.1 hca hc_e ha_e
  have hd_1 : d ∉ (insert ({c, a} : Finset (Fin 13)) (M.erase {a, b})).biUnion id := by
    rw [hi1.2, he1.2]; simp only [mem_insert, mem_sdiff, not_or]
    have haM : a ∈ M.biUnion id := mem_biUnion.mpr ⟨{a, b}, hab, mem_insert_self _ _⟩
    exact ⟨hcd.symm, fun h => hd (h ▸ haM), fun h => hd h.1⟩
  have hb_1 : b ∉ (insert ({c, a} : Finset (Fin 13)) (M.erase {a, b})).biUnion id := by
    rw [hi1.2, he1.2]; simp only [mem_insert, mem_sdiff, mem_singleton, not_or]
    have hbM : b ∈ M.biUnion id := mem_biUnion.mpr ⟨{a, b}, hab, mem_insert_of_mem (mem_singleton_self _)⟩
    exact ⟨fun h => hc (h ▸ hbM), hne_ab.symm, fun h => h.2.2 trivial⟩
  have hi2 := ctx.isK5Matching_insert hi1.1 hdb hd_1 hb_1
  have hca_nm : ({c, a} : Finset (Fin 13)) ∉ M.erase {a, b} := fun h =>
    hc_e (mem_biUnion.mpr ⟨_, h, mem_insert_self _ _⟩)
  have hdb_nm : ({d, b} : Finset (Fin 13)) ∉ insert ({c, a} : Finset (Fin 13)) (M.erase {a, b}) :=
    fun h => hd_1 (mem_biUnion.mpr ⟨_, h, mem_insert_self _ _⟩)
  refine ⟨hi2.1, ?_, ?_⟩
  · rw [card_insert_of_notMem hdb_nm, card_insert_of_notMem hca_nm, card_erase_of_mem hab]
    have hpos : 1 ≤ M.card := card_pos.mpr ⟨_, hab⟩; omega
  · rw [hi2.2, hi1.2, he1.2]
    have haM : a ∈ M.biUnion id := mem_biUnion.mpr ⟨{a, b}, hab, mem_insert_self _ _⟩
    have hbM : b ∈ M.biUnion id := mem_biUnion.mpr ⟨{a, b}, hab, mem_insert_of_mem (mem_singleton_self _)⟩
    ext z; simp only [mem_insert, mem_sdiff, mem_singleton]
    by_cases hza : z = a
    · subst hza; simp [haM]
    · by_cases hzb : z = b
      · subst hzb; simp [hbM]
      · simp [hza, hzb]


lemma swap2_matching (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M) {a b p q z : Fin 13}
    (hab : ({a, b} : Finset (Fin 13)) ∈ M) (hpq : ({p, q} : Finset (Fin 13)) ∈ M)
    (hne_e : ({a, b} : Finset (Fin 13)) ≠ {p, q})
    (hz : z ∉ M.biUnion id)
    (hbp : ({b, p} : Finset (Fin 13)) ∈ ctx.K5) (hzq : ({z, q} : Finset (Fin 13)) ∈ ctx.K5) :
    let M' := insert ({z, q} : Finset (Fin 13)) (insert ({b, p} : Finset (Fin 13))
      ((M.erase {a, b}).erase {p, q}))
    ctx.IsK5Matching M' ∧ M'.card = M.card ∧
    M'.biUnion id = insert z ((M.biUnion id).erase a) := by
  intro M'
  have hdisj_e : Disjoint ({a, b} : Finset (Fin 13)) {p, q} := hM.2 _ hab _ hpq hne_e
  have hne_ab : a ≠ b := by
    obtain ⟨x, y, hxy, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 hab)
    intro h; subst h; rw [pair_eq_singleton] at heq
    have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hxy] at h1; omega
  have hne_pq : p ≠ q := by
    obtain ⟨x, y, hxy, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 hpq)
    intro h; subst h; rw [pair_eq_singleton] at heq
    have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hxy] at h1; omega
  have ha_ne_p : a ≠ p := fun h =>
    disjoint_left.mp hdisj_e (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
  have ha_ne_q : a ≠ q := fun h =>
    disjoint_left.mp hdisj_e (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
  have hb_ne_p : b ≠ p := fun h =>
    disjoint_left.mp hdisj_e (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
  have hb_ne_q : b ≠ q := fun h =>
    disjoint_left.mp hdisj_e (mem_insert_of_mem (mem_singleton_self _))
      (h ▸ mem_insert_of_mem (mem_singleton_self _))
  have he1 := ctx.biUnion_erase_matching hM hab
  have hpq1 : ({p, q} : Finset (Fin 13)) ∈ M.erase {a, b} := mem_erase.mpr ⟨hne_e.symm, hpq⟩
  have he2 := ctx.biUnion_erase_matching he1.1 hpq1
  have hb_e2 : b ∉ ((M.erase {a, b}).erase {p, q}).biUnion id := by
    rw [he2.2, he1.2]; simp
  have hp_e2 : p ∉ ((M.erase {a, b}).erase {p, q}).biUnion id := by
    rw [he2.2, he1.2]; simp
  have hi1 := ctx.isK5Matching_insert he2.1 hbp hb_e2 hp_e2
  have hz_1 : z ∉ (insert ({b, p} : Finset (Fin 13)) ((M.erase {a, b}).erase {p, q})).biUnion id := by
    rw [hi1.2, he2.2, he1.2]
    have hbM : b ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hab, mem_insert_of_mem (mem_singleton_self _)⟩
    have hpM : p ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hpq, mem_insert_self _ _⟩
    simp only [mem_insert, mem_sdiff, not_or]
    exact ⟨fun h => hz (h ▸ hbM), fun h => hz (h ▸ hpM), fun h => hz h.1.1⟩
  have hq_1 : q ∉ (insert ({b, p} : Finset (Fin 13)) ((M.erase {a, b}).erase {p, q})).biUnion id := by
    rw [hi1.2, he2.2, he1.2]
    simp [hb_ne_q.symm, hne_pq.symm]
  have hi2 := ctx.isK5Matching_insert hi1.1 hzq hz_1 hq_1
  have hbp_nm : ({b, p} : Finset (Fin 13)) ∉ (M.erase {a, b}).erase {p, q} := fun h =>
    hb_e2 (mem_biUnion.mpr ⟨_, h, mem_insert_self _ _⟩)
  have hzq_nm : ({z, q} : Finset (Fin 13)) ∉ insert ({b, p} : Finset (Fin 13))
      ((M.erase {a, b}).erase {p, q}) := fun h =>
    hz_1 (mem_biUnion.mpr ⟨_, h, mem_insert_self _ _⟩)
  refine ⟨hi2.1, ?_, ?_⟩
  · rw [card_insert_of_notMem hzq_nm, card_insert_of_notMem hbp_nm,
      card_erase_of_mem hpq1, card_erase_of_mem hab]
    have h2 : 2 ≤ M.card := by
      have hsub : ({({a, b} : Finset (Fin 13)), {p, q}} : Finset _) ⊆ M :=
        insert_subset hab (singleton_subset_iff.mpr hpq)
      have := card_le_card hsub; rwa [card_pair hne_e] at this
    omega
  · rw [hi2.2, hi1.2, he2.2, he1.2]
    have hbM : b ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hab, mem_insert_of_mem (mem_singleton_self _)⟩
    have hpM : p ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hpq, mem_insert_self _ _⟩
    have hqM : q ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hpq, mem_insert_of_mem (mem_singleton_self _)⟩
    ext x; simp only [mem_insert, mem_sdiff, mem_erase, mem_singleton]
    by_cases hxz : x = z
    · subst hxz; simp
    · by_cases hxb : x = b
      · subst hxb; simp [hne_ab.symm, hbM]
      · by_cases hxp : x = p
        · subst hxp; simp [ha_ne_p.symm, hpM]
        · by_cases hxq : x = q
          · subst hxq; simp [ha_ne_q.symm, hqM]
          · simp only [hxz, hxb, hxp, hxq, false_or, or_false]
            by_cases hxa : x = a <;> simp [hxa]


lemma matchScore_lt_of_Z_lt (ctx : Bal6Ctx) {M M' : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M) (hZ : (ctx.Z ∩ M.biUnion id).card < (ctx.Z ∩ M'.biUnion id).card) :
    ctx.matchScore M < ctx.matchScore M' := by
  have hA : (ctx.A5 ∩ M.biUnion id).card ≤ 6 := by
    calc (ctx.A5 ∩ M.biUnion id).card ≤ ctx.W5'.card :=
          card_le_card (inter_subset_left.trans inter_subset_right)
      _ = 6 := ctx.card_W5'
  have hMc : M.card ≤ 3 := ctx.card_matching_le_3 hM
  dsimp only [matchScore]
  split_ifs <;> omega


lemma matchScore_lt_of_A5_lt (ctx : Bal6Ctx) {M M' : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M)
    (hZ : (ctx.Z ∩ M.biUnion id).card ≤ (ctx.Z ∩ M'.biUnion id).card)
    (hA : (ctx.A5 ∩ M.biUnion id).card < (ctx.A5 ∩ M'.biUnion id).card) :
    ctx.matchScore M < ctx.matchScore M' := by
  have hMc : M.card ≤ 3 := ctx.card_matching_le_3 hM
  dsimp only [matchScore]
  split_ifs <;> omega


lemma matchScore_lt_of_card_lt (ctx : Bal6Ctx) {M M' : Finset (Finset (Fin 13))}
    (hZ : (ctx.Z ∩ M.biUnion id).card ≤ (ctx.Z ∩ M'.biUnion id).card)
    (hA : (ctx.A5 ∩ M.biUnion id).card ≤ (ctx.A5 ∩ M'.biUnion id).card)
    (hMc : M.card < M'.card) :
    ctx.matchScore M < ctx.matchScore M' := by
  dsimp only [matchScore]
  split_ifs <;> omega


lemma Z_subset_VM5 (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M) :
    ctx.Z ⊆ M.biUnion id := by
  intro z hz
  by_contra hznM
  have hzW' : z ∈ ctx.W5' := (mem_filter.mp hz).1
  have hzW : z ∈ ctx.W5 := (mem_erase.mp hzW').2
  have hzd1 : ctx.d3 z ≤ 1 := (mem_filter.mp hz).2
  -- No `K5`-neighbor of `z` can be outside `M.biUnion id`
  have hN_sub : ctx.W5.filter (fun w => ({z, w} : Finset (Fin 13)) ∈ ctx.K5) ⊆ M.biUnion id := by
    intro w hw
    by_contra hwnM
    have hi := ctx.isK5Matching_insert hM (mem_filter.mp hw).2 hznM hwnM
    have hZlt : (ctx.Z ∩ M.biUnion id).card <
        (ctx.Z ∩ (insert ({z, w} : Finset (Fin 13)) M).biUnion id).card := by
      rw [hi.2]
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro x hx
        exact mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_insert_of_mem (mem_insert_of_mem (mem_inter.mp hx).2)⟩
      · intro heq
        have hz_in : z ∈ ctx.Z ∩ insert z (insert w (M.biUnion id)) :=
          mem_inter.mpr ⟨hz, mem_insert_self _ _⟩
        rw [← heq] at hz_in
        exact hznM (mem_inter.mp hz_in).2
    exact absurd (hmax _ hi.1) (not_le_of_gt (ctx.matchScore_lt_of_Z_lt hM hZlt))
  have hdeg4 : 4 ≤ (ctx.W5.filter fun w => ({z, w} : Finset (Fin 13)) ∈ ctx.K5).card :=
    ctx.deg_K5_ge_4_of_Z hz
  have hVM_ge4 : 4 ≤ (M.biUnion id).card := hdeg4.trans (card_le_card hN_sub)
  rw [ctx.card_biUnion_matching hM] at hVM_ge4
  have hMc_le3 : M.card ≤ 3 := ctx.card_matching_le_3 hM
  -- Helper: swapping `a ∉ Z` out of `M` for `z ∈ Z` increases `|Z ∩ VM|`
  have hZ_swap_lt : ∀ {a : Fin 13}, a ∉ ctx.Z →
      (ctx.Z ∩ M.biUnion id).card < (ctx.Z ∩ insert z ((M.biUnion id).erase a)).card := by
    intro a haZ
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro x hx
      rcases mem_inter.mp hx with ⟨hxZ, hxM⟩
      have hxa : x ≠ a := fun h => haZ (h ▸ hxZ)
      exact mem_inter.mpr ⟨hxZ, mem_insert_of_mem (mem_erase.mpr ⟨hxa, hxM⟩)⟩
    · intro heq
      have hzin : z ∈ ctx.Z ∩ insert z ((M.biUnion id).erase a) :=
        mem_inter.mpr ⟨hz, mem_insert_self _ _⟩
      rw [← heq] at hzin
      exact hznM (mem_inter.mp hzin).2
  -- Split on `M.card = 2` vs `M.card = 3`
  have hM23 : M.card = 2 ∨ M.card = 3 := by omega
  rcases hM23 with hM2 | hM3
  · -- Case `M.card = 2`: `|VM| = 4`, so `z` is `K5`-adj to ALL 4 vertices of `VM`!
    have hVM4 : (M.biUnion id).card = 4 := by rw [ctx.card_biUnion_matching hM, hM2]
    have hN_eq : ctx.W5.filter (fun w => ({z, w} : Finset (Fin 13)) ∈ ctx.K5) = M.biUnion id :=
      eq_of_subset_of_card_le hN_sub (by omega)
    have hz_adj_all : ∀ u ∈ M.biUnion id, ({z, u} : Finset (Fin 13)) ∈ ctx.K5 := fun u hu => by
      have hu' : u ∈ ctx.W5.filter (fun w => ({z, w} : Finset (Fin 13)) ∈ ctx.K5) := hN_eq.symm ▸ hu
      exact (mem_filter.mp hu').2
    -- Every `u ∈ M.biUnion id` must lie in `Z`!
    have hVM_sub_Z : M.biUnion id ⊆ ctx.Z := by
      intro u hu
      by_contra hunZ
      obtain ⟨w, _, _, huw⟩ := ctx.exists_partner_of_mem_matching hM hu
      have hwM : w ∈ M.biUnion id := mem_biUnion.mpr ⟨_, huw, mem_insert_of_mem (mem_singleton_self _)⟩
      have hsw := ctx.swap1_matching hM huw hznM (hz_adj_all w hwM)
      have hZlt : (ctx.Z ∩ M.biUnion id).card <
          (ctx.Z ∩ (insert ({z, w} : Finset (Fin 13)) (M.erase {u, w})).biUnion id).card := by
        rw [hsw.2.2]; exact hZ_swap_lt hunZ
      exact absurd (hmax _ hsw.1) (not_le_of_gt (ctx.matchScore_lt_of_Z_lt hM hZlt))
    -- In particular `v0 ∉ M.biUnion id`, so `W5 \ VM` has size 3 and contains `z` and `v0`
    have hv0nM : ctx.v0 ∉ M.biUnion id := fun h => ctx.v0_notMem_Z (hVM_sub_Z h)
    have hVM_sub_W5 : M.biUnion id ⊆ ctx.W5 := fun x hx => by
      obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hx; exact (mem_filter.mp (hM.1 heM)).2 hxe
    have hWdiff3 : (ctx.W5 \ M.biUnion id).card = 3 := by
      have h := card_sdiff_add_card_eq_card hVM_sub_W5
      rw [ctx.card_W5, hVM4] at h; omega
    have hz_d : z ∈ ctx.W5 \ M.biUnion id := mem_sdiff.mpr ⟨hzW, hznM⟩
    have hv0_d : ctx.v0 ∈ ctx.W5 \ M.biUnion id := mem_sdiff.mpr ⟨ctx.v0_mem_W5, hv0nM⟩
    have hznev0 : z ≠ ctx.v0 := (mem_erase.mp hzW').1
    have hrem1 : (((ctx.W5 \ M.biUnion id).erase z).erase ctx.v0).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hznev0.symm, hv0_d⟩), card_erase_of_mem hz_d, hWdiff3]
    obtain ⟨y, hy_eq⟩ := card_eq_one.mp hrem1
    have hy_in : y ∈ ((ctx.W5 \ M.biUnion id).erase z).erase ctx.v0 := hy_eq ▸ mem_singleton_self y
    have hyv0 : y ≠ ctx.v0 := (mem_erase.mp hy_in).1
    have hyz : y ≠ z := (mem_erase.mp (mem_erase.mp hy_in).2).1
    have hyW : y ∈ ctx.W5 := (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hy_in).2).2).1
    have hynM : y ∉ M.biUnion id := (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hy_in).2).2).2
    -- `z` is NOT `K5`-adj to `v0` (else `v0 ∈ VM`, contradiction!), so `z ∈ Vstar`
    have hzv0_nK : ({z, ctx.v0} : Finset (Fin 13)) ∉ ctx.K5 := fun h =>
      hv0nM (hN_sub (mem_filter.mpr ⟨ctx.v0_mem_W5, h⟩))
    have hzy_nK : ({z, y} : Finset (Fin 13)) ∉ ctx.K5 := fun h =>
      hynM (hN_sub (mem_filter.mpr ⟨hyW, h⟩))
    obtain ⟨b1, hb1L, hzb1, hv0b1⟩ :=
      not_not.mp ((ctx.pair_mem_K5_iff hznev0 hzW ctx.v0_mem_W5).not.mp hzv0_nK)
    obtain ⟨b2, hb2L, hzb2, hyb2⟩ :=
      not_not.mp ((ctx.pair_mem_K5_iff hyz.symm hzW hyW).not.mp hzy_nK)
    have hb12 : b1 = b2 := by
      by_contra hne
      have hsub : ({b1, b2} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => z ∈ b :=
        insert_subset (mem_filter.mpr ⟨hb1L, hzb1⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hb2L, hzb2⟩))
      have hle := card_le_card hsub; rw [card_pair hne] at hle; change 2 ≤ ctx.d3 z at hle; omega
    subst hb12
    -- Every `u ∈ M.biUnion id` must lie in `Out`! (If `u ∈ Vstar`, `{u, y} ∈ K5`, giving an augmentation!)
    have hVM_sub_Out : M.biUnion id ⊆ ctx.Out := by
      intro u hu
      have huZ := hVM_sub_Z hu
      have huW' : u ∈ ctx.W5' := (mem_filter.mp huZ).1
      have hud1 : ctx.d3 u ≤ 1 := (mem_filter.mp huZ).2
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp huW').1, mem_univ _⟩, ?_⟩
      intro huV
      -- `u ∈ Vstar`, `d3 u = 1`, so its ONLY triple is `sOf cu`. Since `u ∉ b1` (as `u ∈ VM` and `b1 = {v0, z, y}`), `{u, y} ∈ K5`!
      have hb1_eq : b1 = {ctx.v0, z, y} := by
        refine (eq_of_subset_of_card_le
          (insert_subset hv0b1 (insert_subset hzb1 (singleton_subset_iff.mpr hyb2))) ?_).symm
        rw [card_insert_of_notMem (by simp [hznev0.symm, hyv0.symm]), card_pair hyz.symm, ctx.card3 hb1L]
      have huy_ne : u ≠ y := fun h => hynM (h ▸ hu)
      have huy_K : ({u, y} : Finset (Fin 13)) ∈ ctx.K5 := by
        rw [ctx.pair_mem_K5_iff huy_ne (mem_erase.mp huW').2 hyW]
        rintro ⟨bu, hbuL, hubu, hybu⟩
        obtain ⟨cu, _, hucu⟩ := mem_biUnion.mp huV
        have hbu_eq : bu = ctx.sOf cu := by
          by_contra hne
          have hsub : ({bu, ctx.sOf cu} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => u ∈ b :=
            insert_subset (mem_filter.mpr ⟨hbuL, hubu⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨ctx.hsOf_mem cu, (mem_erase.mp hucu).2⟩))
          have hle := card_le_card hsub; rw [card_pair hne] at hle; change 2 ≤ ctx.d3 u at hle; omega
        subst hbu_eq
        have hsb : ctx.sOf cu = b1 := by
          by_contra hne
          have hsub : ({ctx.v0, y} : Finset (Fin 13)) ⊆ ctx.sOf cu ∩ b1 :=
            insert_subset (mem_inter.mpr ⟨ctx.hsOf_v0 cu, hv0b1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hybu, hyb2⟩))
          have hle := (card_le_card hsub).trans (ctx.hlin3 (ctx.hsOf_mem cu) hb1L hne)
          rw [card_pair hyv0.symm] at hle; omega
        rw [hsb, hb1_eq] at hubu
        rcases mem_insert.mp hubu with rfl | h2'
        · exact hv0nM hu
        · rcases mem_insert.mp h2' with rfl | h3'
          · exact hznM hu
          · exact hynM (mem_singleton.mp h3' ▸ hu)
      -- Augment `M` with `{y, u}` and `{z, w}`!
      obtain ⟨w, _, _, huw⟩ := ctx.exists_partner_of_mem_matching hM hu
      have hwM : w ∈ M.biUnion id := mem_biUnion.mpr ⟨_, huw, mem_insert_of_mem (mem_singleton_self _)⟩
      have haug := ctx.aug1_matching hM huw hyz hynM hznM (by rwa [pair_comm]) (hz_adj_all w hwM)
      have hZlt : (ctx.Z ∩ M.biUnion id).card <
          (ctx.Z ∩ (insert ({z, w} : Finset (Fin 13))
            (insert ({y, u} : Finset (Fin 13)) (M.erase {u, w}))).biUnion id).card := by
        rw [haug.2.2]
        refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro x hx
          exact mem_inter.mpr ⟨(mem_inter.mp hx).1,
            mem_insert_of_mem (mem_insert_of_mem (mem_inter.mp hx).2)⟩
        · intro heq
          have hzin : z ∈ ctx.Z ∩ insert z (insert y (M.biUnion id)) :=
            mem_inter.mpr ⟨hz, mem_insert_self _ _⟩
          rw [← heq] at hzin; exact hznM (mem_inter.mp hzin).2
      exact absurd (hmax _ haug.1) (not_le_of_gt (ctx.matchScore_lt_of_Z_lt hM hZlt))
    have hle := card_le_card hVM_sub_Out
    rw [hVM4, ctx.card_Out] at hle; omega
  · -- Case `M.card = 3`: `|VM| = 6`, so `W5 \ VM = {z}`, `v0 ∈ VM`
    have hVM6 : (M.biUnion id).card = 6 := by rw [ctx.card_biUnion_matching hM, hM3]
    have hVM_sub_W5 : M.biUnion id ⊆ ctx.W5 := fun x hx => by
      obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hx; exact (mem_filter.mp (hM.1 heM)).2 hxe
    have hWdiff1 : (ctx.W5 \ M.biUnion id).card = 1 := by
      have h := card_sdiff_add_card_eq_card hVM_sub_W5
      rw [ctx.card_W5, hVM6] at h; omega
    have hv0M : ctx.v0 ∈ M.biUnion id := by
      by_contra h
      have hsub : ({z, ctx.v0} : Finset (Fin 13)) ⊆ ctx.W5 \ M.biUnion id :=
        insert_subset (mem_sdiff.mpr ⟨hzW, hznM⟩)
          (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ctx.v0_mem_W5, h⟩))
      have hle := card_le_card hsub
      rw [card_pair (mem_erase.mp hzW').1, hWdiff1] at hle; omega
    obtain ⟨u, hv0u_ne, huW, hv0u_M⟩ := ctx.exists_partner_of_mem_matching hM hv0M
    have huW' : u ∈ ctx.W5' := mem_erase.mpr ⟨hv0u_ne.symm, huW⟩
    have huO : u ∈ ctx.Out := (ctx.v0_pair_mem_K5_iff huW').mp (hM.1 hv0u_M)
    -- `{z, u} ∉ K5` (else swap `{v0, u}` to `{z, u}`)
    have hzu_nK : ({z, u} : Finset (Fin 13)) ∉ ctx.K5 := by
      intro hzuK
      have hsw := ctx.swap1_matching hM hv0u_M hznM hzuK
      have hZlt : (ctx.Z ∩ M.biUnion id).card <
          (ctx.Z ∩ (insert ({z, u} : Finset (Fin 13)) (M.erase {ctx.v0, u})).biUnion id).card := by
        rw [hsw.2.2]; exact hZ_swap_lt ctx.v0_notMem_Z
      exact absurd (hmax _ hsw.1) (not_le_of_gt (ctx.matchScore_lt_of_Z_lt hM hZlt))
    have hzu_ne : z ≠ u := fun h => hznM (h ▸ mem_biUnion.mpr ⟨_, hv0u_M, mem_insert_of_mem (mem_singleton_self _)⟩)
    obtain ⟨bz, hbzL, hzbz, hubz⟩ :=
      not_not.mp ((ctx.pair_mem_K5_iff hzu_ne hzW huW).not.mp hzu_nK)
    have hv0_nbz : ctx.v0 ∉ bz := fun hv0bz => by
      have h1 : bz ∈ univ.image ctx.sOf := by
        rw [← ctx.star_filter_eq]; exact mem_filter.mpr ⟨hbzL, hv0bz⟩
      obtain ⟨c, _, rfl⟩ := mem_image.mp h1
      exact (mem_sdiff.mp huO).2 (mem_biUnion.mpr ⟨c, mem_univ _, mem_erase.mpr ⟨hv0u_ne.symm, hubz⟩⟩)
    -- Hence `z ∈ Out` (since `z ∈ Vstar` would give `d3 z ≥ 2`)!
    have hzO : z ∈ ctx.Out := by
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hzW').1, mem_univ _⟩, ?_⟩
      intro hzV
      obtain ⟨cz, _, hzsc⟩ := mem_biUnion.mp hzV
      have hne : ctx.sOf cz ≠ bz := fun h => hv0_nbz (h ▸ ctx.hsOf_v0 cz)
      have hsub : ({ctx.sOf cz, bz} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => z ∈ b :=
        insert_subset (mem_filter.mpr ⟨ctx.hsOf_mem cz, (mem_erase.mp hzsc).2⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hbzL, hzbz⟩))
      have hle := card_le_card hsub; rw [card_pair hne] at hle; change 2 ≤ ctx.d3 z at hle; omega
    -- So `Out = {z, u}`!
    have hOut_eq : ctx.Out = {z, u} :=
      (eq_of_subset_of_card_le (insert_subset hzO (singleton_subset_iff.mpr huO))
        (by rw [card_pair hzu_ne, ctx.card_Out])).symm
    -- `bz` has 1 third vertex `w` (`bz.erase z |>.erase u`). Among the 2 edges of `M.erase {v0, u}`,
    -- at least one edge `e = {a, b}` is disjoint from `bz`!
    have hbz_rem1 : ((bz.erase z).erase u).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hzu_ne.symm, hubz⟩),
        card_erase_of_mem hzbz, ctx.card3 hbzL]
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp hbz_rem1
    have hMrem2 : (M.erase {ctx.v0, u}).card = 2 := by rw [card_erase_of_mem hv0u_M, hM3]
    have hex_e : ∃ e ∈ M.erase {ctx.v0, u}, w ∉ e := by
      by_contra hall; push Not at hall
      obtain ⟨e1, e2, he12, hMeq⟩ := card_eq_two.mp hMrem2
      have h1 : e1 ∈ M.erase {ctx.v0, u} := hMeq ▸ mem_insert_self _ _
      have h2 : e2 ∈ M.erase {ctx.v0, u} := hMeq ▸ mem_insert_of_mem (mem_singleton_self _)
      exact disjoint_left.mp (hM.2 e1 (mem_of_mem_erase h1) e2 (mem_of_mem_erase h2) he12)
        (hall e1 h1) (hall e2 h2)
    obtain ⟨e, heM', hwn_e⟩ := hex_e
    have heM : e ∈ M := mem_of_mem_erase heM'
    have he_ne : e ≠ {ctx.v0, u} := (mem_erase.mp heM').1
    obtain ⟨a, b, hab_ne, haW, hbW, rfl⟩ := ctx.K5_mem_eq_pair (hM.1 heM)
    have hdisj_e : Disjoint ({a, b} : Finset (Fin 13)) {ctx.v0, u} := hM.2 _ heM _ hv0u_M he_ne
    have ha_ne_v0 : a ≠ ctx.v0 := fun h =>
      disjoint_left.mp hdisj_e (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
    have ha_ne_u : a ≠ u := fun h =>
      disjoint_left.mp hdisj_e (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hb_ne_u : b ≠ u := fun h =>
      disjoint_left.mp hdisj_e (mem_insert_of_mem (mem_singleton_self _))
        (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have ha_ne_z : a ≠ z := fun h => hznM (h ▸ mem_biUnion.mpr ⟨_, heM, mem_insert_self _ _⟩)
    have hb_ne_z : b ≠ z := fun h =>
      hznM (h ▸ mem_biUnion.mpr ⟨_, heM, mem_insert_of_mem (mem_singleton_self _)⟩)
    have ha_nbz : a ∉ bz := fun habz => by
      have ha_in : a ∈ (bz.erase z).erase u := mem_erase.mpr ⟨ha_ne_u, mem_erase.mpr ⟨ha_ne_z, habz⟩⟩
      rw [hw_eq, mem_singleton] at ha_in
      exact hwn_e (ha_in ▸ mem_insert_self _ _)
    have hb_nbz : b ∉ bz := fun hbbz => by
      have hb_in : b ∈ (bz.erase z).erase u := mem_erase.mpr ⟨hb_ne_u, mem_erase.mpr ⟨hb_ne_z, hbbz⟩⟩
      rw [hw_eq, mem_singleton] at hb_in
      exact hwn_e (hb_in ▸ mem_insert_of_mem (mem_singleton_self _))
    -- `bz` is the unique triple containing `z`, so `{z, b} ∈ K5`!
    have hzb_K : ({z, b} : Finset (Fin 13)) ∈ ctx.K5 := by
      rw [ctx.pair_mem_K5_iff hb_ne_z.symm hzW hbW]
      rintro ⟨b', hb'L, hzb', hbb'⟩
      have hb'_eq : b' = bz := by
        by_contra hne
        have hsub : ({b', bz} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => z ∈ b :=
          insert_subset (mem_filter.mpr ⟨hb'L, hzb'⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨hbzL, hzbz⟩))
        have hle := card_le_card hsub; rw [card_pair hne] at hle; change 2 ≤ ctx.d3 z at hle; omega
      exact hb_nbz (hb'_eq ▸ hbb')
    -- Hence `a ∈ Z` (else swap `{a, b}` to `{z, b}`)!
    have haZ : a ∈ ctx.Z := by
      by_contra hanZ
      have hsw := ctx.swap1_matching hM heM hznM hzb_K
      have hZlt : (ctx.Z ∩ M.biUnion id).card <
          (ctx.Z ∩ (insert ({z, b} : Finset (Fin 13)) (M.erase {a, b})).biUnion id).card := by
        rw [hsw.2.2]; exact hZ_swap_lt hanZ
      exact absurd (hmax _ hsw.1) (not_le_of_gt (ctx.matchScore_lt_of_Z_lt hM hZlt))
    -- Since `Out = {z, u}` and `a ≠ z, u, v0`, `a ∈ Vstar` with `d3 a = 1`, so `{u, a} ∈ K5`!
    have haV : a ∈ ctx.Vstar := by
      by_contra hanV
      have haO : a ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨ha_ne_v0, mem_univ _⟩, hanV⟩
      rw [hOut_eq] at haO
      rcases mem_insert.mp haO with rfl | h2
      · exact ha_ne_z rfl
      · exact ha_ne_u (mem_singleton.mp h2)
    have hua_K : ({u, a} : Finset (Fin 13)) ∈ ctx.K5 := by
      rw [ctx.pair_mem_K5_iff ha_ne_u.symm huW haW]
      rintro ⟨b', hb'L, hub', hab'⟩
      obtain ⟨ca, _, haca⟩ := mem_biUnion.mp haV
      have hb'_eq : b' = ctx.sOf ca := by
        by_contra hne
        have hsub : ({b', ctx.sOf ca} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => a ∈ b :=
          insert_subset (mem_filter.mpr ⟨hb'L, hab'⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨ctx.hsOf_mem ca, (mem_erase.mp haca).2⟩))
        have hle := card_le_card hsub; rw [card_pair hne] at hle
        have had1 : ctx.d3 a ≤ 1 := (mem_filter.mp haZ).2
        change 2 ≤ ctx.d3 a at hle; omega
      rw [hb'_eq] at hub'
      exact (mem_sdiff.mp huO).2 (mem_biUnion.mpr ⟨ca, mem_univ _, mem_erase.mpr ⟨hv0u_ne.symm, hub'⟩⟩)
    -- Swap `{v0, u}, {a, b}` -> `{u, a}, {z, b}` (drops `v0 ∉ Z`, adds `z ∈ Z`)!
    have hsw2 := ctx.swap2_matching hM hv0u_M heM he_ne.symm hznM hua_K hzb_K
    have hZlt : (ctx.Z ∩ M.biUnion id).card <
        (ctx.Z ∩ (insert ({z, b} : Finset (Fin 13))
          (insert ({u, a} : Finset (Fin 13)) ((M.erase {ctx.v0, u}).erase {a, b}))).biUnion id).card := by
      rw [hsw2.2.2]; exact hZ_swap_lt ctx.v0_notMem_Z
    exact absurd (hmax _ hsw2.1) (not_le_of_gt (ctx.matchScore_lt_of_Z_lt hM hZlt))


lemma aug2_matching (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M) {x1 y1 x2 y2 c d : Fin 13}
    (he1 : ({x1, y1} : Finset (Fin 13)) ∈ M) (he2 : ({x2, y2} : Finset (Fin 13)) ∈ M)
    (hne12 : ({x1, y1} : Finset (Fin 13)) ≠ {x2, y2}) (hcd : c ≠ d)
    (hc : c ∉ M.biUnion id) (hd : d ∉ M.biUnion id)
    (hcx1 : ({c, x1} : Finset (Fin 13)) ∈ ctx.K5)
    (hy1x2 : ({y1, x2} : Finset (Fin 13)) ∈ ctx.K5)
    (hdy2 : ({d, y2} : Finset (Fin 13)) ∈ ctx.K5) :
    let M' := insert ({d, y2} : Finset (Fin 13))
      (insert ({y1, x2} : Finset (Fin 13))
        (insert ({c, x1} : Finset (Fin 13)) ((M.erase {x1, y1}).erase {x2, y2})))
    ctx.IsK5Matching M' ∧ M'.card = M.card + 1 ∧
    M'.biUnion id = insert d (insert c (M.biUnion id)) := by
  intro M'
  have hdisj_e : Disjoint ({x1, y1} : Finset (Fin 13)) {x2, y2} := hM.2 _ he1 _ he2 hne12
  have hne_1 : x1 ≠ y1 := by
    obtain ⟨a, b, hab, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 he1)
    intro h; subst h; rw [pair_eq_singleton] at heq
    have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hab] at h1; omega
  have hne_2 : x2 ≠ y2 := by
    obtain ⟨a, b, hab, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 he2)
    intro h; subst h; rw [pair_eq_singleton] at heq
    have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hab] at h1; omega
  have hx1_ne_x2 : x1 ≠ x2 := fun h =>
    disjoint_left.mp hdisj_e (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
  have hx1_ne_y2 : x1 ≠ y2 := fun h =>
    disjoint_left.mp hdisj_e (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
  have hy1_ne_x2 : y1 ≠ x2 := fun h =>
    disjoint_left.mp hdisj_e (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
  have hy1_ne_y2 : y1 ≠ y2 := fun h =>
    disjoint_left.mp hdisj_e (mem_insert_of_mem (mem_singleton_self _))
      (h ▸ mem_insert_of_mem (mem_singleton_self _))
  have hx1M : x1 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, he1, mem_insert_self _ _⟩
  have hy1M : y1 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, he1, mem_insert_of_mem (mem_singleton_self _)⟩
  have hx2M : x2 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, he2, mem_insert_self _ _⟩
  have hy2M : y2 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, he2, mem_insert_of_mem (mem_singleton_self _)⟩
  have hrm1 := ctx.biUnion_erase_matching hM he1
  have he2' : ({x2, y2} : Finset (Fin 13)) ∈ M.erase {x1, y1} := mem_erase.mpr ⟨hne12.symm, he2⟩
  have hrm2 := ctx.biUnion_erase_matching hrm1.1 he2'
  have hc0 : c ∉ ((M.erase {x1, y1}).erase {x2, y2}).biUnion id := by
    rw [hrm2.2, hrm1.2]; simp [hc]
  have hx10 : x1 ∉ ((M.erase {x1, y1}).erase {x2, y2}).biUnion id := by
    rw [hrm2.2, hrm1.2]; simp
  have hi1 := ctx.isK5Matching_insert hrm2.1 hcx1 hc0 hx10
  have hy11 : y1 ∉ (insert ({c, x1} : Finset (Fin 13)) ((M.erase {x1, y1}).erase {x2, y2})).biUnion id := by
    rw [hi1.2, hrm2.2, hrm1.2]
    simp only [mem_insert, mem_sdiff, mem_singleton, not_or]
    exact ⟨fun h => hc (h ▸ hy1M), hne_1.symm, fun h => h.1.2.2 trivial⟩
  have hx21 : x2 ∉ (insert ({c, x1} : Finset (Fin 13)) ((M.erase {x1, y1}).erase {x2, y2})).biUnion id := by
    rw [hi1.2, hrm2.2, hrm1.2]
    simp only [mem_insert, mem_sdiff, mem_singleton, not_or]
    exact ⟨fun h => hc (h ▸ hx2M), hx1_ne_x2.symm, fun h => h.2.1 trivial⟩
  have hi2 := ctx.isK5Matching_insert hi1.1 hy1x2 hy11 hx21
  have hd2 : d ∉ (insert ({y1, x2} : Finset (Fin 13))
      (insert ({c, x1} : Finset (Fin 13)) ((M.erase {x1, y1}).erase {x2, y2}))).biUnion id := by
    rw [hi2.2, hi1.2, hrm2.2, hrm1.2]
    simp only [mem_insert, mem_sdiff, not_or]
    exact ⟨fun h => hd (h ▸ hy1M), fun h => hd (h ▸ hx2M), hcd.symm, fun h => hd (h ▸ hx1M), fun h => hd h.1.1⟩
  have hy22 : y2 ∉ (insert ({y1, x2} : Finset (Fin 13))
      (insert ({c, x1} : Finset (Fin 13)) ((M.erase {x1, y1}).erase {x2, y2}))).biUnion id := by
    rw [hi2.2, hi1.2, hrm2.2, hrm1.2]
    simp only [mem_insert, mem_sdiff, mem_singleton, not_or]
    exact ⟨hy1_ne_y2.symm, hne_2.symm, fun h => hc (h ▸ hy2M), hx1_ne_y2.symm, fun h => h.2.2 trivial⟩
  have hi3 := ctx.isK5Matching_insert hi2.1 hdy2 hd2 hy22
  have h1nm : ({c, x1} : Finset (Fin 13)) ∉ (M.erase {x1, y1}).erase {x2, y2} := fun h =>
    hc0 (mem_biUnion.mpr ⟨_, h, mem_insert_self _ _⟩)
  have h2nm : ({y1, x2} : Finset (Fin 13)) ∉ insert ({c, x1} : Finset (Fin 13))
      ((M.erase {x1, y1}).erase {x2, y2}) := fun h =>
    hy11 (mem_biUnion.mpr ⟨_, h, mem_insert_self _ _⟩)
  have h3nm : ({d, y2} : Finset (Fin 13)) ∉ insert ({y1, x2} : Finset (Fin 13))
      (insert ({c, x1} : Finset (Fin 13)) ((M.erase {x1, y1}).erase {x2, y2})) := fun h =>
    hd2 (mem_biUnion.mpr ⟨_, h, mem_insert_self _ _⟩)
  refine ⟨hi3.1, ?_, ?_⟩
  · rw [card_insert_of_notMem h3nm, card_insert_of_notMem h2nm, card_insert_of_notMem h1nm,
      card_erase_of_mem he2', card_erase_of_mem he1]
    have h2 : 2 ≤ M.card := by
      have hsub : ({({x1, y1} : Finset (Fin 13)), {x2, y2}} : Finset _) ⊆ M :=
        insert_subset he1 (singleton_subset_iff.mpr he2)
      have := card_le_card hsub; rwa [card_pair hne12] at this
    omega
  · rw [hi3.2, hi2.2, hi1.2, hrm2.2, hrm1.2]
    ext z; simp only [mem_insert, mem_sdiff, mem_singleton]
    by_cases hzd : z = d; · subst hzd; simp
    by_cases hzc : z = c; · subst hzc; simp
    by_cases hzx1 : z = x1; · subst hzx1; simp [hx1M]
    by_cases hzy1 : z = y1; · subst hzy1; simp [hy1M]
    by_cases hzx2 : z = x2; · subst hzx2; simp [hx2M]
    by_cases hzy2 : z = y2; · subst hzy2; simp [hy2M]
    simp [hzd, hzc, hzx1, hzy1, hzx2, hzy2]


lemma isolated_3A5_structure (ctx : Bal6Ctx) {C : Finset (Fin 13)}
    (hCA : C ⊆ ctx.A5) (hC3 : C.card = 3)
    (hno : ∀ c ∈ C, ∀ d ∈ ctx.W5 \ C, ({c, d} : Finset (Fin 13)) ∉ ctx.K5) :
    let D := ctx.W5 \ C
    ctx.v0 ∈ D ∧ C ⊆ ctx.Vstar ∧ D.erase ctx.v0 ⊆ ctx.Vstar ∧
    ctx.Out ⊆ ctx.Ulast ∧ ctx.Z = ∅ ∧
    (∀ c ∈ C, ctx.d3 c = 2) ∧
    (∀ x ∈ D.erase ctx.v0, ∀ y ∈ D.erase ctx.v0, x ≠ y →
      ∃ c ∈ C, ({c, x, y} : Finset (Fin 13)) ∈ ctx.L3) ∧
    (∀ x ∈ D, ∀ y ∈ D, ({x, y} : Finset (Fin 13)) ∉ ctx.K5) := by
  intro D
  have hCW : C ⊆ ctx.W5 := fun c hc => (mem_erase.mp (mem_inter.mp (hCA hc)).2).2
  have hv0nC : ctx.v0 ∉ C := fun h => ctx.v0_notMem_A5 (hCA h)
  have hv0D : ctx.v0 ∈ D := mem_sdiff.mpr ⟨ctx.v0_mem_W5, hv0nC⟩
  have hD4 : D.card = 4 := by
    have h := card_sdiff_add_card_eq_card hCW
    rw [ctx.card_W5, hC3] at h; dsimp only [D]; omega
  have hD'3 : (D.erase ctx.v0).card = 3 := by rw [card_erase_of_mem hv0D, hD4]
  -- Every `c ∈ C` is `N3`-adjacent to every `d ∈ D`!
  have hcd_N3 : ∀ c ∈ C, ∀ d ∈ D, ∃ b ∈ ctx.L3, c ∈ b ∧ d ∈ b := fun c hc d hd => by
    have hne : c ≠ d := fun h => (mem_sdiff.mp hd).2 (h ▸ hc)
    exact not_not.mp ((ctx.pair_mem_K5_iff hne (hCW hc) (mem_sdiff.mp hd).1).not.mp (hno c hc d hd))
  -- Since `v0 ∈ D`, every `c ∈ C` is in `Vstar`!
  have hCV : C ⊆ ctx.Vstar := by
    intro c hc
    obtain ⟨b, hbL, hcb, hv0b⟩ := hcd_N3 c hc ctx.v0 hv0D
    have h1 : b ∈ univ.image ctx.sOf := by
      rw [← ctx.star_filter_eq]; exact mem_filter.mpr ⟨hbL, hv0b⟩
    obtain ⟨col, _, rfl⟩ := mem_image.mp h1
    exact mem_biUnion.mpr ⟨col, mem_univ _, mem_erase.mpr ⟨fun h => hv0nC (h ▸ hc), hcb⟩⟩
  -- Every `c ∈ C` has `D ⊆ N3 c`, hence `4 ≤ (N3 c).card`, hence `d3 c = 2`!
  have hCd2 : ∀ c ∈ C, ctx.d3 c = 2 := fun c hc => by
    have hsub : D ⊆ ctx.N3 c := fun d hd =>
      mem_filter.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp hd).2 (h ▸ hc), hcd_N3 c hc d hd⟩
    have h4 : 4 ≤ (ctx.N3 c).card := hD4 ▸ card_le_card hsub
    have hle := ctx.N3_card_le c
    have hd2 : ctx.d3 c ≤ 2 := (mem_filter.mp (mem_inter.mp (hCA hc)).1).2
    omega
  -- For each `c ∈ C`, its 2 triples are `sOf (col c)` (hitting `v0` + 1 vertex `p(c) ∈ D'`)
  -- and ONE non-star triple `B(c) = {c} ∪ (D' \ {p(c)})`!
  have hC_decomp : ∀ c ∈ C, ∃ (col : Fin 5) (p : Fin 13),
      p ∈ D.erase ctx.v0 ∧ ctx.sOf col = {ctx.v0, c, p} ∧
      ∃ B ∈ ctx.L3, ctx.v0 ∉ B ∧ B = insert c ((D.erase ctx.v0).erase p) := by
    intro c hc
    obtain ⟨col, _, hcs⟩ := mem_biUnion.mp (hCV hc)
    have hcs_mem : ctx.sOf col ∈ ctx.L3.filter fun b => c ∈ b :=
      mem_filter.mpr ⟨ctx.hsOf_mem col, (mem_erase.mp hcs).2⟩
    have hf2 : (ctx.L3.filter fun b => c ∈ b).card = 2 := hCd2 c hc
    have hf1 : ((ctx.L3.filter fun b => c ∈ b).erase (ctx.sOf col)).card = 1 := by
      rw [card_erase_of_mem hcs_mem, hf2]
    obtain ⟨B, hBeq⟩ := card_eq_one.mp hf1
    have hB_in : B ∈ (ctx.L3.filter fun b => c ∈ b).erase (ctx.sOf col) :=
      hBeq ▸ mem_singleton_self B
    have hB_ne : B ≠ ctx.sOf col := (mem_erase.mp hB_in).1
    have hBL : B ∈ ctx.L3 := (mem_filter.mp (mem_erase.mp hB_in).2).1
    have hcB : c ∈ B := (mem_filter.mp (mem_erase.mp hB_in).2).2
    have hv0nB : ctx.v0 ∉ B := fun hv0B => by
      have hsub : ({ctx.v0, c} : Finset (Fin 13)) ⊆ B ∩ ctx.sOf col :=
        insert_subset (mem_inter.mpr ⟨hv0B, ctx.hsOf_v0 col⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hcB, (mem_erase.mp hcs).2⟩))
      have hle := (card_le_card hsub).trans (ctx.hlin3 hBL (ctx.hsOf_mem col) hB_ne)
      rw [card_pair (mem_erase.mp hcs).1.symm] at hle; omega
    -- `D' ⊆ (sOf col \ {v0, c}) ∪ (B \ {c})` (card ≤ 1 + 2 = 3 = |D'|)!
    have hD'sub : D.erase ctx.v0 ⊆ ((ctx.sOf col).erase ctx.v0).erase c ∪ (B.erase c) := by
      intro d hd
      rcases mem_erase.mp hd with ⟨hdv0, hdD⟩
      obtain ⟨b, hbL, hcb, hdb⟩ := hcd_N3 c hc d hdD
      have hbf : b ∈ ctx.L3.filter fun b => c ∈ b := mem_filter.mpr ⟨hbL, hcb⟩
      by_cases hb_eq : b = ctx.sOf col
      · rw [hb_eq] at hdb
        exact mem_union_left _ (mem_erase.mpr ⟨fun h => (mem_sdiff.mp hdD).2 (h ▸ hc),
          mem_erase.mpr ⟨hdv0, hdb⟩⟩)
      · have hbB : b = B := by
          have : b ∈ (ctx.L3.filter fun b => c ∈ b).erase (ctx.sOf col) :=
            mem_erase.mpr ⟨hb_eq, hbf⟩
          rw [hBeq, mem_singleton] at this; exact this
        rw [hbB] at hdb
        exact mem_union_right _ (mem_erase.mpr ⟨fun h => (mem_sdiff.mp hdD).2 (h ▸ hc), hdb⟩)
    have h1c : (((ctx.sOf col).erase ctx.v0).erase c).card = 1 := by
      rw [card_erase_of_mem hcs, card_erase_of_mem (ctx.hsOf_v0 col), ctx.card3 (ctx.hsOf_mem col)]
    have h2c : (B.erase c).card = 2 := by rw [card_erase_of_mem hcB, ctx.card3 hBL]
    obtain ⟨p, hpeq⟩ := card_eq_one.mp h1c
    have huc : (((ctx.sOf col).erase ctx.v0).erase c ∪ (B.erase c)).card ≤ 3 :=
      (card_union_le _ _).trans (by omega)
    have hD'eq : D.erase ctx.v0 = ((ctx.sOf col).erase ctx.v0).erase c ∪ (B.erase c) :=
      eq_of_subset_of_card_le hD'sub (by omega)
    have hp_in : p ∈ ((ctx.sOf col).erase ctx.v0).erase c := hpeq ▸ mem_singleton_self p
    have hpD' : p ∈ D.erase ctx.v0 := hD'eq.symm ▸ mem_union_left _ hp_in
    have hp_nB : p ∉ B.erase c := by
      intro hpB
      have hcard_lt : (((ctx.sOf col).erase ctx.v0).erase c ∪ (B.erase c)).card ≤ 2 := by
        rw [hpeq, singleton_union, insert_eq_of_mem hpB, h2c]
      rw [← hD'eq, hD'3] at hcard_lt; omega
    have hBeq_er : B.erase c = (D.erase ctx.v0).erase p := by
      rw [hD'eq, hpeq, singleton_union, erase_insert hp_nB]
    have hB_eq : B = insert c ((D.erase ctx.v0).erase p) := by
      rw [← hBeq_er, insert_erase hcB]
    have hsOf_eq : ctx.sOf col = {ctx.v0, c, p} := by
      have hp_mem : p ∈ ctx.sOf col := (mem_erase.mp (mem_erase.mp hp_in).2).2
      have hpc : p ≠ c := (mem_erase.mp hp_in).1
      have hpv0 : p ≠ ctx.v0 := (mem_erase.mp (mem_erase.mp hp_in).2).1
      have hcv0 : c ≠ ctx.v0 := (mem_erase.mp hcs).1
      refine (eq_of_subset_of_card_le
        (insert_subset (ctx.hsOf_v0 col) (insert_subset (mem_erase.mp hcs).2
          (singleton_subset_iff.mpr hp_mem))) ?_).symm
      rw [card_insert_of_notMem (by simp [hcv0.symm, hpv0.symm]), card_pair hpc.symm,
        ctx.card3 (ctx.hsOf_mem col)]
    exact ⟨col, p, hpD', hsOf_eq, B, hBL, hv0nB, hB_eq⟩
  -- The map `c ↦ p(c)` from `C` (size 3) to `D'` (size 3) is INJECTIVE (distinct `c1, c2` can't share `p`!)
  let pOf : Fin 13 → Fin 13 := fun c => if h : c ∈ C then (hC_decomp c h).choose_spec.choose else ctx.v0
  have hpOf_mem : ∀ c ∈ C, pOf c ∈ D.erase ctx.v0 := fun c hc => by
    dsimp only [pOf]; rw [dif_pos hc]; exact (hC_decomp c hc).choose_spec.choose_spec.1
  have hpOf_inj : Set.InjOn pOf C := by
    intro c1 h1 c2 h2 heq
    have h1' : c1 ∈ C := mem_coe.mp h1
    have h2' : c2 ∈ C := mem_coe.mp h2
    dsimp only [pOf] at heq; rw [dif_pos h1', dif_pos h2'] at heq
    set col1 := (hC_decomp c1 h1').choose
    set p1 := (hC_decomp c1 h1').choose_spec.choose
    set col2 := (hC_decomp c2 h2').choose
    set p2 := (hC_decomp c2 h2').choose_spec.choose
    have hs1 := (hC_decomp c1 h1').choose_spec.choose_spec.2.1
    have hs2 := (hC_decomp c2 h2').choose_spec.choose_spec.2.1
    have hp1_ne_v0 : p1 ≠ ctx.v0 := (mem_erase.mp (hC_decomp c1 h1').choose_spec.choose_spec.1).1
    have hcol : col1 = col2 := by
      by_contra hne
      have hsub : ({ctx.v0, p1} : Finset (Fin 13)) ⊆ ctx.sOf col1 ∩ ctx.sOf col2 :=
        insert_subset (mem_inter.mpr ⟨ctx.hsOf_v0 col1, ctx.hsOf_v0 col2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr
            ⟨hs1.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
             heq ▸ hs2.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩))
      have hle := (card_le_card hsub).trans
        (ctx.hlin3 (ctx.hsOf_mem col1) (ctx.hsOf_mem col2) (fun h => hne (ctx.sOf_inj h)))
      rw [card_pair hp1_ne_v0.symm] at hle; omega
    have hs1' : ctx.sOf col1 = {ctx.v0, c1, p1} := hs1
    have hs2' : ctx.sOf col2 = {ctx.v0, c2, p2} := hs2
    rw [hcol] at hs1'
    rw [hs1'] at hs2'
    -- `{v0, c1, p1} = {v0, c2, p1}` with `c1 ≠ v0, p1` and `c2 ≠ v0, p1` implies `c1 = c2`!
    have hc1_in : c1 ∈ ({ctx.v0, c2, p2} : Finset (Fin 13)) :=
      hs2' ▸ mem_insert_of_mem (mem_insert_self _ _)
    have hc1_ne_v0 : c1 ≠ ctx.v0 := fun h => hv0nC (h ▸ h1')
    have hp2nC : p2 ∉ C := (mem_sdiff.mp (mem_erase.mp (hC_decomp c2 h2').choose_spec.choose_spec.1).2).2
    have hc1_ne_p2 : c1 ≠ p2 := fun h => hp2nC (h ▸ h1')
    rcases mem_insert.mp hc1_in with h | h
    · exact absurd h hc1_ne_v0
    · rcases mem_insert.mp h with h | h
      · exact h
      · exact absurd (mem_singleton.mp h) hc1_ne_p2
  -- Therefore `C.image pOf = D.erase ctx.v0` (surjective onto `D'`!)
  have him_eq : C.image pOf = D.erase ctx.v0 := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨c, hcC, rfl⟩ := mem_image.mp hx; exact hpOf_mem c hcC
    · rw [card_image_of_injOn hpOf_inj, hC3, hD'3]
  -- Hence every `p ∈ D'` lies in `sOf col`, so `D' ⊆ Vstar`!
  have hD'V : D.erase ctx.v0 ⊆ ctx.Vstar := by
    intro x hx
    obtain ⟨c, hcC, rfl⟩ := mem_image.mp (him_eq.symm ▸ hx)
    dsimp only [pOf]; rw [dif_pos hcC]
    set col := (hC_decomp c hcC).choose
    set p := (hC_decomp c hcC).choose_spec.choose
    have hs := (hC_decomp c hcC).choose_spec.choose_spec.2.1
    have hpv0 : p ≠ ctx.v0 := (mem_erase.mp (hC_decomp c hcC).choose_spec.choose_spec.1).1
    exact mem_biUnion.mpr ⟨col, mem_univ _,
      mem_erase.mpr ⟨hpv0, hs.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩⟩
  -- Since `W5' = C ∪ D' ⊆ Vstar`, `Out ⊆ Ulast`!
  have hW5'_V : ctx.W5' ⊆ ctx.Vstar := by
    intro x hx
    by_cases hxC : x ∈ C
    · exact hCV hxC
    · exact hD'V (mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_sdiff.mpr ⟨(mem_erase.mp hx).2, hxC⟩⟩)
  have hOut_Ulast : ctx.Out ⊆ ctx.Ulast := by
    intro o ho
    by_contra honU
    have hoW' : o ∈ ctx.W5' := mem_erase.mpr
      ⟨(mem_erase.mp (mem_sdiff.mp ho).1).1, mem_sdiff.mpr ⟨mem_univ _, honU⟩⟩
    exact (mem_sdiff.mp ho).2 (hW5'_V hoW')
  -- Every pair `{x, y} ⊆ D'` (`x ≠ y`) is covered by `B(c)` where `pOf c` is the 3rd element of `D'`!
  have hD'_pairs : ∀ x ∈ D.erase ctx.v0, ∀ y ∈ D.erase ctx.v0, x ≠ y →
      ∃ c ∈ C, ({c, x, y} : Finset (Fin 13)) ∈ ctx.L3 := by
    intro x hx y hy hxy
    have hrem1 : (((D.erase ctx.v0).erase x).erase y).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), card_erase_of_mem hx, hD'3]
    obtain ⟨z, hzeq⟩ := card_eq_one.mp hrem1
    have hz_in : z ∈ ((D.erase ctx.v0).erase x).erase y := hzeq ▸ mem_singleton_self z
    have hzy : z ≠ y := (mem_erase.mp hz_in).1
    have hzx : z ≠ x := (mem_erase.mp (mem_erase.mp hz_in).2).1
    have hzD' : z ∈ D.erase ctx.v0 := (mem_erase.mp (mem_erase.mp hz_in).2).2
    obtain ⟨c, hcC, hpc⟩ := mem_image.mp (him_eq.symm ▸ hzD')
    dsimp only [pOf] at hpc; rw [dif_pos hcC] at hpc
    obtain ⟨B, hBL, _, hBeq⟩ := (hC_decomp c hcC).choose_spec.choose_spec.2.2
    have hD'er : (D.erase ctx.v0).erase z = {x, y} := by
      refine (eq_of_subset_of_card_le
        (insert_subset (mem_erase.mpr ⟨hzx.symm, hx⟩)
          (singleton_subset_iff.mpr (mem_erase.mpr ⟨hzy.symm, hy⟩))) ?_).symm
      rw [card_pair hxy, card_erase_of_mem hzD', hD'3]
    rw [hpc, hD'er] at hBeq
    exact ⟨c, hcC, hBeq ▸ hBL⟩
  -- Every `x ∈ D'` has `d3 x ≥ 3` (1 star triple + 2 non-star triples with the other 2 of `D'`), so `Z = ∅`!
  have hD'_d3 : ∀ x ∈ D.erase ctx.v0, 3 ≤ ctx.d3 x := by
    intro x hx
    have hrem2 : ((D.erase ctx.v0).erase x).card = 2 := by rw [card_erase_of_mem hx, hD'3]
    obtain ⟨y1, y2, hy12, hreq⟩ := card_eq_two.mp hrem2
    have hy1_in : y1 ∈ (D.erase ctx.v0).erase x := hreq ▸ mem_insert_self _ _
    have hy2_in : y2 ∈ (D.erase ctx.v0).erase x := hreq ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨c1, hc1C, hB1⟩ := hD'_pairs x hx y1 (mem_erase.mp hy1_in).2 (mem_erase.mp hy1_in).1.symm
    obtain ⟨c2, hc2C, hB2⟩ := hD'_pairs x hx y2 (mem_erase.mp hy2_in).2 (mem_erase.mp hy2_in).1.symm
    obtain ⟨col, _, hxs⟩ := mem_biUnion.mp (hD'V hx)
    have hv0_nB1 : ctx.v0 ∉ ({c1, x, y1} : Finset (Fin 13)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => hv0nC (h ▸ hc1C), (mem_erase.mp hx).1.symm,
        (mem_erase.mp (mem_erase.mp hy1_in).2).1.symm⟩
    have hv0_nB2 : ctx.v0 ∉ ({c2, x, y2} : Finset (Fin 13)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => hv0nC (h ▸ hc2C), (mem_erase.mp hx).1.symm,
        (mem_erase.mp (mem_erase.mp hy2_in).2).1.symm⟩
    have hs_ne1 : ctx.sOf col ≠ {c1, x, y1} := fun h => hv0_nB1 (h ▸ ctx.hsOf_v0 col)
    have hs_ne2 : ctx.sOf col ≠ {c2, x, y2} := fun h => hv0_nB2 (h ▸ ctx.hsOf_v0 col)
    have hB1_ne2 : ({c1, x, y1} : Finset (Fin 13)) ≠ {c2, x, y2} := by
      intro heq
      have hy1_in2 : y1 ∈ ({c2, x, y2} : Finset (Fin 13)) :=
        heq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      have hy1_ne_c2 : y1 ≠ c2 := fun h =>
        (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hy1_in).2).2).2 (h ▸ hc2C)
      rcases mem_insert.mp hy1_in2 with h | h
      · exact hy1_ne_c2 h
      · rcases mem_insert.mp h with h | h
        · exact (mem_erase.mp hy1_in).1 h
        · exact hy12 (mem_singleton.mp h)
    have hsub3 : ({ctx.sOf col, {c1, x, y1}, {c2, x, y2}} : Finset (Finset (Fin 13))) ⊆
        ctx.L3.filter fun b => x ∈ b :=
      insert_subset (mem_filter.mpr ⟨ctx.hsOf_mem col, (mem_erase.mp hxs).2⟩)
        (insert_subset (mem_filter.mpr ⟨hB1, mem_insert_of_mem (mem_insert_self _ _)⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hB2, mem_insert_of_mem (mem_insert_self _ _)⟩)))
    have hle := card_le_card hsub3
    rw [card_insert_of_notMem (by simp [hs_ne1, hs_ne2]), card_pair hB1_ne2] at hle
    exact hle
  have hZ_empty : ctx.Z = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro v hv
    rcases mem_filter.mp hv with ⟨hvW', hvd1⟩
    by_cases hvC : v ∈ C
    · have := hCd2 v hvC; omega
    · have hvD' : v ∈ D.erase ctx.v0 :=
        mem_erase.mpr ⟨(mem_erase.mp hvW').1, mem_sdiff.mpr ⟨(mem_erase.mp hvW').2, hvC⟩⟩
      have := hD'_d3 v hvD'; omega
  -- Finally, `D` is an independent set in `K5`!
  have hD_IS : ∀ x ∈ D, ∀ y ∈ D, ({x, y} : Finset (Fin 13)) ∉ ctx.K5 := by
    intro x hx y hy hxyK
    have hne : x ≠ y := by
      obtain ⟨a, b, hab, _, _, heq⟩ := ctx.K5_mem_eq_pair hxyK
      intro h; subst h; rw [pair_eq_singleton] at heq
      have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hab] at h1; omega
    rw [ctx.pair_mem_K5_iff hne (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1] at hxyK
    by_cases hxv0 : x = ctx.v0
    · subst hxv0
      have hyD' : y ∈ D.erase ctx.v0 := mem_erase.mpr ⟨hne.symm, hy⟩
      obtain ⟨col, _, hys⟩ := mem_biUnion.mp (hD'V hyD')
      exact hxyK ⟨ctx.sOf col, ctx.hsOf_mem col, ctx.hsOf_v0 col, (mem_erase.mp hys).2⟩
    · by_cases hyv0 : y = ctx.v0
      · subst hyv0
        have hxD' : x ∈ D.erase ctx.v0 := mem_erase.mpr ⟨hxv0, hx⟩
        obtain ⟨col, _, hxs⟩ := mem_biUnion.mp (hD'V hxD')
        exact hxyK ⟨ctx.sOf col, ctx.hsOf_mem col, (mem_erase.mp hxs).2, ctx.hsOf_v0 col⟩
      · obtain ⟨c, _, hB⟩ := hD'_pairs x (mem_erase.mpr ⟨hxv0, hx⟩) y (mem_erase.mpr ⟨hyv0, hy⟩) hne
        exact hxyK ⟨{c, x, y}, hB, mem_insert_of_mem (mem_insert_self _ _),
          mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩
  exact ⟨hv0D, hCV, hD'V, hOut_Ulast, hZ_empty, hCd2, hD'_pairs, hD_IS⟩


lemma A5_sdiff_VM5_le_1 (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM : ctx.IsK5Matching M)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M) :
    (ctx.A5 \ M.biUnion id).card ≤ 1 := by
  have hZsub : ctx.Z ⊆ M.biUnion id := ctx.Z_subset_VM5 hM hmax
  by_contra hgt; push Not at hgt
  obtain ⟨a1, ha1, a2, ha2, hne12⟩ := one_lt_card.mp hgt
  rcases mem_sdiff.mp ha1 with ⟨ha1A, ha1nM⟩
  rcases mem_sdiff.mp ha2 with ⟨ha2A, ha2nM⟩
  have hVM_sub_W5 : M.biUnion id ⊆ ctx.W5 := fun x hx => by
    obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hx; exact (mem_filter.mp (hM.1 heM)).2 hxe
  -- No `K5`-edge lies inside `W5 \ M.biUnion id`
  have hIS_out : ∀ x ∈ ctx.W5 \ M.biUnion id, ∀ y ∈ ctx.W5 \ M.biUnion id,
      ({x, y} : Finset (Fin 13)) ∉ ctx.K5 := by
    intro x hx y hy hxyK
    have hi := ctx.isK5Matching_insert hM hxyK (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2
    have hsubM : M.biUnion id ⊆ (insert ({x, y} : Finset (Fin 13)) M).biUnion id := by
      rw [hi.2]; intro z hz; exact mem_insert_of_mem (mem_insert_of_mem hz)
    have hZle : (ctx.Z ∩ M.biUnion id).card ≤
        (ctx.Z ∩ (insert ({x, y} : Finset (Fin 13)) M).biUnion id).card :=
      card_le_card fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hsubM (mem_inter.mp hz).2⟩
    have hAle : (ctx.A5 ∩ M.biUnion id).card ≤
        (ctx.A5 ∩ (insert ({x, y} : Finset (Fin 13)) M).biUnion id).card :=
      card_le_card fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hsubM (mem_inter.mp hz).2⟩
    have hnm : ({x, y} : Finset (Fin 13)) ∉ M := fun h =>
      (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨_, h, mem_insert_self _ _⟩)
    have hMlt : M.card < (insert ({x, y} : Finset (Fin 13)) M).card := by
      rw [card_insert_of_notMem hnm]; omega
    exact absurd (hmax _ hi.1) (not_le_of_gt (ctx.matchScore_lt_of_card_lt hZle hAle hMlt))
  have hN_sub : ∀ a ∈ ctx.A5 \ M.biUnion id,
      ctx.W5.filter (fun w => ({a, w} : Finset (Fin 13)) ∈ ctx.K5) ⊆ M.biUnion id := by
    intro a ha w hw
    by_contra hwnM
    have haW : a ∈ ctx.W5 := (mem_erase.mp (mem_inter.mp (mem_sdiff.mp ha).1).2).2
    exact hIS_out a (mem_sdiff.mpr ⟨haW, (mem_sdiff.mp ha).2⟩)
      w (mem_sdiff.mpr ⟨(mem_filter.mp hw).1, hwnM⟩) (mem_filter.mp hw).2
  have hdeg1 := ctx.deg_K5_ge_2_of_A5 ha1A
  have hdeg2 := ctx.deg_K5_ge_2_of_A5 ha2A
  have hVM_ge2 : 2 ≤ (M.biUnion id).card := hdeg1.trans (card_le_card (hN_sub a1 ha1))
  have hWdiff_ge2 : 2 ≤ (ctx.W5 \ M.biUnion id).card := by
    have hsub : ({a1, a2} : Finset (Fin 13)) ⊆ ctx.W5 \ M.biUnion id :=
      insert_subset (mem_sdiff.mpr ⟨(mem_erase.mp (mem_inter.mp ha1A).2).2, ha1nM⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(mem_erase.mp (mem_inter.mp ha2A).2).2, ha2nM⟩))
    have h := card_le_card hsub; rwa [card_pair hne12] at h
  have hsd := card_sdiff_add_card_eq_card hVM_sub_W5
  rw [ctx.card_W5, ctx.card_biUnion_matching hM] at hsd
  rw [ctx.card_biUnion_matching hM] at hVM_ge2
  -- Helper: augmenting on `{x, y} ∈ M` with `{c, x}` and `{d, y}` where `c ∈ {a1, a2}` or `d ∈ {a1, a2}`
  have hno_aug1_any : ∀ x y c d : Fin 13, ({x, y} : Finset (Fin 13)) ∈ M →
      c ≠ d → c ∉ M.biUnion id → d ∉ M.biUnion id → c ∈ ctx.A5 →
      ({c, x} : Finset (Fin 13)) ∈ ctx.K5 → ({d, y} : Finset (Fin 13)) ∈ ctx.K5 → False := by
    intro x y c d hxy hcd hcM hdM hcA hcx hdy
    have haug := ctx.aug1_matching hM hxy hcd hcM hdM hcx hdy
    let M' := insert ({d, y} : Finset (Fin 13)) (insert ({c, x} : Finset (Fin 13)) (M.erase {x, y}))
    have hsubM : M.biUnion id ⊆ M'.biUnion id := by
      rw [haug.2.2]; intro z hz; exact mem_insert_of_mem (mem_insert_of_mem hz)
    have hZle : (ctx.Z ∩ M.biUnion id).card ≤ (ctx.Z ∩ M'.biUnion id).card :=
      card_le_card fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hsubM (mem_inter.mp hz).2⟩
    have hAlt : (ctx.A5 ∩ M.biUnion id).card < (ctx.A5 ∩ M'.biUnion id).card := by
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hsubM (mem_inter.mp hz).2⟩, ?_⟩)
      intro heq
      have hcin : c ∈ ctx.A5 ∩ M'.biUnion id := by
        rw [haug.2.2]; exact mem_inter.mpr ⟨hcA, mem_insert_of_mem (mem_insert_self _ _)⟩
      rw [← heq] at hcin; exact hcM (mem_inter.mp hcin).2
    exact absurd (hmax M' haug.1) (not_le_of_gt (ctx.matchScore_lt_of_A5_lt hM hZle hAlt))
  have hno_aug2_any : ∀ x1 y1 x2 y2 c d : Fin 13,
      ({x1, y1} : Finset (Fin 13)) ∈ M → ({x2, y2} : Finset (Fin 13)) ∈ M →
      ({x1, y1} : Finset (Fin 13)) ≠ {x2, y2} → c ≠ d →
      c ∉ M.biUnion id → d ∉ M.biUnion id → c ∈ ctx.A5 →
      ({c, x1} : Finset (Fin 13)) ∈ ctx.K5 → ({y1, x2} : Finset (Fin 13)) ∈ ctx.K5 →
      ({d, y2} : Finset (Fin 13)) ∈ ctx.K5 → False := by
    intro x1 y1 x2 y2 c d he1 he2 hne hcd hcM hdM hcA h1 h2 h3
    have haug := ctx.aug2_matching hM he1 he2 hne hcd hcM hdM h1 h2 h3
    let M' := insert ({d, y2} : Finset (Fin 13))
      (insert ({y1, x2} : Finset (Fin 13))
        (insert ({c, x1} : Finset (Fin 13)) ((M.erase {x1, y1}).erase {x2, y2})))
    have hsubM : M.biUnion id ⊆ M'.biUnion id := by
      rw [haug.2.2]; intro z hz; exact mem_insert_of_mem (mem_insert_of_mem hz)
    have hZle : (ctx.Z ∩ M.biUnion id).card ≤ (ctx.Z ∩ M'.biUnion id).card :=
      card_le_card fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hsubM (mem_inter.mp hz).2⟩
    have hAlt : (ctx.A5 ∩ M.biUnion id).card < (ctx.A5 ∩ M'.biUnion id).card := by
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hsubM (mem_inter.mp hz).2⟩, ?_⟩)
      intro heq
      have hcin : c ∈ ctx.A5 ∩ M'.biUnion id := by
        rw [haug.2.2]; exact mem_inter.mpr ⟨hcA, mem_insert_of_mem (mem_insert_self _ _)⟩
      rw [← heq] at hcin; exact hcM (mem_inter.mp hcin).2
    exact absurd (hmax M' haug.1) (not_le_of_gt (ctx.matchScore_lt_of_A5_lt hM hZle hAlt))
  have hswap1_A5 : ∀ x y c : Fin 13, ({x, y} : Finset (Fin 13)) ∈ M →
      c ∉ M.biUnion id → c ∈ ctx.A5 → ({c, y} : Finset (Fin 13)) ∈ ctx.K5 → x ∈ ctx.A5 := by
    intro x y c hxy hcM hcA hcy
    by_contra hxnA
    have hxnZ : x ∉ ctx.Z := fun h => hxnA (ctx.Z_sub_A5 h)
    have hsw := ctx.swap1_matching hM hxy hcM hcy
    have hZle : (ctx.Z ∩ M.biUnion id).card ≤
        (ctx.Z ∩ (insert ({c, y} : Finset (Fin 13)) (M.erase {x, y})).biUnion id).card := by
      rw [hsw.2.2]; refine card_le_card fun z hz => ?_
      rcases mem_inter.mp hz with ⟨hzZ, hzM⟩
      exact mem_inter.mpr ⟨hzZ, mem_insert_of_mem (mem_erase.mpr ⟨fun h => hxnZ (h ▸ hzZ), hzM⟩)⟩
    have hAlt : (ctx.A5 ∩ M.biUnion id).card <
        (ctx.A5 ∩ (insert ({c, y} : Finset (Fin 13)) (M.erase {x, y})).biUnion id).card := by
      rw [hsw.2.2]; refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, ?_⟩)
      · rcases mem_inter.mp hz with ⟨hzA, hzM⟩
        exact mem_inter.mpr ⟨hzA, mem_insert_of_mem (mem_erase.mpr ⟨fun h => hxnA (h ▸ hzA), hzM⟩)⟩
      · intro heq
        have hcin : c ∈ ctx.A5 ∩ insert c ((M.biUnion id).erase x) :=
          mem_inter.mpr ⟨hcA, mem_insert_self _ _⟩
        rw [← heq] at hcin; exact hcM (mem_inter.mp hcin).2
    exact absurd (hmax _ hsw.1) (not_le_of_gt (ctx.matchScore_lt_of_A5_lt hM hZle hAlt))
  have hM12 : M.card = 1 ∨ M.card = 2 := by omega
  rcases hM12 with hM1 | hM2
  · obtain ⟨e, heq⟩ := card_eq_one.mp hM1
    have heM : e ∈ M := heq ▸ mem_singleton_self e
    obtain ⟨x, y, hxy, _, _, rfl⟩ := ctx.K5_mem_eq_pair (hM.1 heM)
    have hVM_eq : M.biUnion id = {x, y} := by rw [heq, singleton_biUnion, id_eq]
    have hN1 : ctx.W5.filter (fun w => ({a1, w} : Finset (Fin 13)) ∈ ctx.K5) = {x, y} :=
      eq_of_subset_of_card_le (hVM_eq ▸ hN_sub a1 ha1) (by rw [card_pair hxy]; exact hdeg1)
    have hN2 : ctx.W5.filter (fun w => ({a2, w} : Finset (Fin 13)) ∈ ctx.K5) = {x, y} :=
      eq_of_subset_of_card_le (hVM_eq ▸ hN_sub a2 ha2) (by rw [card_pair hxy]; exact hdeg2)
    have hxN1 : x ∈ ctx.W5.filter (fun w => ({a1, w} : Finset (Fin 13)) ∈ ctx.K5) :=
      hN1.symm ▸ mem_insert_self _ _
    have hyN2 : y ∈ ctx.W5.filter (fun w => ({a2, w} : Finset (Fin 13)) ∈ ctx.K5) :=
      hN2.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    exact hno_aug1_any x y a1 a2 heM hne12 ha1nM ha2nM ha1A
      (mem_filter.mp hxN1).2 (mem_filter.mp hyN2).2
  · -- Case `M.card = 2`: `M = {{x1, y1}, {x2, y2}}`, `W5 \ VM = {a1, a2, w}`
    obtain ⟨e1, e2, he12, hMeq⟩ := card_eq_two.mp hM2
    have he1M : e1 ∈ M := hMeq ▸ mem_insert_self _ _
    have he2M : e2 ∈ M := hMeq ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨x1, y1, hxy1, hx1W, hy1W, rfl⟩ := ctx.K5_mem_eq_pair (hM.1 he1M)
    obtain ⟨x2, y2, hxy2, hx2W, hy2W, rfl⟩ := ctx.K5_mem_eq_pair (hM.1 he2M)
    have hdisj12 : Disjoint ({x1, y1} : Finset (Fin 13)) {x2, y2} := hM.2 _ he1M _ he2M he12
    have hx1M : x1 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, he1M, mem_insert_self _ _⟩
    have hy1M : y1 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, he1M, mem_insert_of_mem (mem_singleton_self _)⟩
    have hx2M : x2 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, he2M, mem_insert_self _ _⟩
    have hy2M : y2 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, he2M, mem_insert_of_mem (mem_singleton_self _)⟩
    have hVM_eq : M.biUnion id = {x1, y1, x2, y2} := by
      rw [hMeq, biUnion_insert, singleton_biUnion, id_eq, id_eq]; ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
    -- Helper: kill the symmetric case where `a1` hits BOTH `p1, q1` of one edge `ep` and `a2` hits BOTH `p2, q2` of the other `eq`
    have hkill_split : ∀ (p1 q1 p2 q2 : Fin 13),
        ({p1, q1} : Finset (Fin 13)) ∈ M → ({p2, q2} : Finset (Fin 13)) ∈ M →
        ({p1, q1} : Finset (Fin 13)) ≠ {p2, q2} →
        ({a1, p1} : Finset (Fin 13)) ∈ ctx.K5 → ({a1, q1} : Finset (Fin 13)) ∈ ctx.K5 →
        ({a2, p2} : Finset (Fin 13)) ∈ ctx.K5 → ({a2, q2} : Finset (Fin 13)) ∈ ctx.K5 → False := by
      intro p1 q1 p2 q2 hpM hqM hpq_ne h1p h1q h2p h2q
      have hpM' : ({q1, p1} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact hpM
      have hqM' : ({q2, p2} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact hqM
      have hpq_ne1 : ({q1, p1} : Finset (Fin 13)) ≠ {p2, q2} := by rw [pair_comm]; exact hpq_ne
      have hpq_ne2 : ({p1, q1} : Finset (Fin 13)) ≠ {q2, p2} := by rw [pair_comm q2 p2]; exact hpq_ne
      have hpq_ne3 : ({q1, p1} : Finset (Fin 13)) ≠ {q2, p2} := by rw [pair_comm q1 p1, pair_comm q2 p2]; exact hpq_ne
      have hp1A : p1 ∈ ctx.A5 := hswap1_A5 p1 q1 a1 hpM ha1nM ha1A h1q
      have hq1A : q1 ∈ ctx.A5 := hswap1_A5 q1 p1 a1 hpM' ha1nM ha1A h1p
      have hdisj_pq : Disjoint ({p1, q1} : Finset (Fin 13)) {p2, q2} := hM.2 _ hpM _ hqM hpq_ne
      have hp1q1_ne : p1 ≠ q1 := by
        obtain ⟨a, b, hab, _, _, heq⟩ := ctx.K5_mem_eq_pair (hM.1 hpM)
        intro h; subst h; rw [pair_eq_singleton] at heq
        have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hab] at h1; omega
      have ha1_ne_p1 : a1 ≠ p1 := fun h => ha1nM (h ▸ mem_biUnion.mpr ⟨_, hpM, mem_insert_self _ _⟩)
      have ha1_ne_q1 : a1 ≠ q1 := fun h =>
        ha1nM (h ▸ mem_biUnion.mpr ⟨_, hpM, mem_insert_of_mem (mem_singleton_self _)⟩)
      let C : Finset (Fin 13) := {a1, p1, q1}
      have hCA : C ⊆ ctx.A5 := insert_subset ha1A (insert_subset hp1A (singleton_subset_iff.mpr hq1A))
      have hC3 : C.card = 3 := by
        rw [card_insert_of_notMem (by simp [ha1_ne_p1, ha1_ne_q1]), card_pair hp1q1_ne]
      have hnoC : ∀ c ∈ C, ∀ d ∈ ctx.W5 \ C, ({c, d} : Finset (Fin 13)) ∉ ctx.K5 := by
        intro c hc d hd hcdK
        have hdW : d ∈ ctx.W5 := (mem_sdiff.mp hd).1
        have hdnC : d ∉ C := (mem_sdiff.mp hd).2
        have hVM_eq' : M.biUnion id = {p1, q1, p2, q2} := by
          have hMeq' : M = {{p1, q1}, {p2, q2}} :=
            (eq_of_subset_of_card_le (insert_subset hpM (singleton_subset_iff.mpr hqM))
              (by rw [card_pair hpq_ne, hM2])).symm
          rw [hMeq', biUnion_insert, singleton_biUnion, id_eq, id_eq]; ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
        by_cases hdM : d ∈ M.biUnion id
        · have hd_p2q2 : d = p2 ∨ d = q2 := by
            rw [hVM_eq'] at hdM
            have h1 : d ≠ p1 := fun h => hdnC (h ▸ mem_insert_of_mem (mem_insert_self _ _))
            have h2 : d ≠ q1 := fun h => hdnC (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
            simp only [mem_insert, mem_singleton] at hdM
            rcases hdM with rfl | rfl | rfl | rfl
            · exact absurd rfl h1
            · exact absurd rfl h2
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases mem_insert.mp hc with hc_a1 | hc'
          · rw [hc_a1] at hcdK
            rcases hd_p2q2 with hd_p2 | hd_q2
            · rw [hd_p2] at hcdK; exact hno_aug1_any p2 q2 a1 a2 hqM hne12 ha1nM ha2nM ha1A hcdK h2q
            · rw [hd_q2] at hcdK; exact hno_aug1_any q2 p2 a1 a2 hqM' hne12 ha1nM ha2nM ha1A hcdK h2p
          · rcases mem_insert.mp hc' with hc_p1 | hc''
            · rw [hc_p1] at hcdK
              rcases hd_p2q2 with hd_p2 | hd_q2
              · rw [hd_p2] at hcdK
                exact hno_aug2_any q1 p1 p2 q2 a1 a2 hpM' hqM hpq_ne1 hne12 ha1nM ha2nM ha1A h1q hcdK h2q
              · rw [hd_q2] at hcdK
                exact hno_aug2_any q1 p1 q2 p2 a1 a2 hpM' hqM' hpq_ne3 hne12 ha1nM ha2nM ha1A h1q hcdK h2p
            · rw [mem_singleton.mp hc''] at hcdK
              rcases hd_p2q2 with hd_p2 | hd_q2
              · rw [hd_p2] at hcdK
                exact hno_aug2_any p1 q1 p2 q2 a1 a2 hpM hqM hpq_ne hne12 ha1nM ha2nM ha1A h1p hcdK h2q
              · rw [hd_q2] at hcdK
                exact hno_aug2_any p1 q1 q2 p2 a1 a2 hpM hqM' hpq_ne2 hne12 ha1nM ha2nM ha1A h1p hcdK h2p
        · have hda1 : a1 ≠ d := fun h => hdnC (h ▸ mem_insert_self _ _)
          rcases mem_insert.mp hc with hc_a1 | hc'
          · rw [hc_a1] at hcdK
            exact hIS_out a1 (mem_sdiff.mpr ⟨(mem_erase.mp (mem_inter.mp ha1A).2).2, ha1nM⟩)
              d (mem_sdiff.mpr ⟨hdW, hdM⟩) hcdK
          · rcases mem_insert.mp hc' with hc_p1 | hc''
            · rw [hc_p1] at hcdK
              exact hno_aug1_any q1 p1 a1 d hpM' hda1 ha1nM hdM ha1A h1q (by rw [pair_comm]; exact hcdK)
            · rw [mem_singleton.mp hc''] at hcdK
              exact hno_aug1_any p1 q1 a1 d hpM hda1 ha1nM hdM ha1A h1p (by rw [pair_comm]; exact hcdK)
      have hiso := ctx.isolated_3A5_structure hCA hC3 hnoC
      have hp2D : p2 ∈ ctx.W5 \ C := mem_sdiff.mpr ⟨(mem_filter.mp (hM.1 hqM)).2 (mem_insert_self _ _), by
        simp only [C, mem_insert, mem_singleton, not_or]
        exact ⟨fun h => ha1nM (h ▸ mem_biUnion.mpr ⟨_, hqM, mem_insert_self _ _⟩),
          fun h => disjoint_left.mp hdisj_pq (h ▸ mem_insert_self _ _) (mem_insert_self _ _),
          fun h => disjoint_left.mp hdisj_pq (h ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)⟩⟩
      have hq2D : q2 ∈ ctx.W5 \ C := mem_sdiff.mpr
        ⟨(mem_filter.mp (hM.1 hqM)).2 (mem_insert_of_mem (mem_singleton_self _)), by
        simp only [C, mem_insert, mem_singleton, not_or]
        exact ⟨fun h => ha1nM (h ▸ mem_biUnion.mpr ⟨_, hqM, mem_insert_of_mem (mem_singleton_self _)⟩),
          fun h => disjoint_left.mp hdisj_pq (h ▸ mem_insert_self _ _)
            (mem_insert_of_mem (mem_singleton_self _)),
          fun h => disjoint_left.mp hdisj_pq (h ▸ mem_insert_of_mem (mem_singleton_self _))
            (mem_insert_of_mem (mem_singleton_self _))⟩⟩
      exact hiso.2.2.2.2.2.2.2 p2 hp2D q2 hq2D (hM.1 hqM)
    -- Helper: kill the symmetric case where `N(a1) = N(a2) = {p1, p2}` (`p1 ∈ e1`, `p2 ∈ e2`, `q1, q2` non-adj to `a1, a2`)
    have hkill_same : ∀ (p1 q1 p2 q2 : Fin 13),
        ({p1, q1} : Finset (Fin 13)) ∈ M → ({p2, q2} : Finset (Fin 13)) ∈ M →
        ({p1, q1} : Finset (Fin 13)) ≠ {p2, q2} →
        ({a1, p1} : Finset (Fin 13)) ∈ ctx.K5 → ({a1, p2} : Finset (Fin 13)) ∈ ctx.K5 →
        ({a2, p1} : Finset (Fin 13)) ∈ ctx.K5 → ({a2, p2} : Finset (Fin 13)) ∈ ctx.K5 → False := by
      intro p1 q1 p2 q2 hpM hqM hpq_ne h1p1 h1p2 h2p1 h2p2
      have hqM' : ({q2, p2} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact hqM
      have hpq_ne2 : ({p1, q1} : Finset (Fin 13)) ≠ {q2, p2} := by rw [pair_comm q2 p2]; exact hpq_ne
      have hdisj_pq : Disjoint ({p1, q1} : Finset (Fin 13)) {p2, q2} := hM.2 _ hpM _ hqM hpq_ne
      have hq1_ne_q2 : q1 ≠ q2 := fun h =>
        disjoint_left.mp hdisj_pq (mem_insert_of_mem (mem_singleton_self _))
          (h ▸ mem_insert_of_mem (mem_singleton_self _))
      have hq1M : q1 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hpM, mem_insert_of_mem (mem_singleton_self _)⟩
      have hq2M : q2 ∈ M.biUnion id := mem_biUnion.mpr ⟨_, hqM, mem_insert_of_mem (mem_singleton_self _)⟩
      have hq1W : q1 ∈ ctx.W5 := hVM_sub_W5 hq1M
      have hq2W : q2 ∈ ctx.W5 := hVM_sub_W5 hq2M
      let I : Finset (Fin 13) := insert q1 (insert q2 (ctx.W5 \ M.biUnion id))
      have hIW : I ⊆ ctx.W5 := insert_subset hq1W (insert_subset hq2W sdiff_subset)
      have hWdiff3 : (ctx.W5 \ M.biUnion id).card = 3 := by omega
      have hq1_nd : q1 ∉ ctx.W5 \ M.biUnion id := fun h => (mem_sdiff.mp h).2 hq1M
      have hq2_nd : q2 ∉ ctx.W5 \ M.biUnion id := fun h => (mem_sdiff.mp h).2 hq2M
      have hI5 : I.card = 5 := by
        rw [card_insert_of_notMem (by simp [hq1_ne_q2, hq1_nd]),
          card_insert_of_notMem hq2_nd, hWdiff3]
      have hq1_no : ∀ w ∈ ctx.W5 \ M.biUnion id, ({q1, w} : Finset (Fin 13)) ∉ ctx.K5 := by
        intro w hw hqwK
        have hwM : w ∉ M.biUnion id := (mem_sdiff.mp hw).2
        by_cases hwa1 : w = a1
        · have hqwK' : ({a1, q1} : Finset (Fin 13)) ∈ ctx.K5 := by rw [pair_comm, ← hwa1]; exact hqwK
          exact hno_aug1_any p1 q1 a2 a1 hpM hne12.symm ha2nM ha1nM ha2A h2p1 hqwK'
        · exact hno_aug1_any p1 q1 a1 w hpM (Ne.symm hwa1) ha1nM hwM ha1A h1p1 (by rw [pair_comm]; exact hqwK)
      have hq2_no : ∀ w ∈ ctx.W5 \ M.biUnion id, ({q2, w} : Finset (Fin 13)) ∉ ctx.K5 := by
        intro w hw hqwK
        have hwM : w ∉ M.biUnion id := (mem_sdiff.mp hw).2
        by_cases hwa1 : w = a1
        · have hqwK' : ({a1, q2} : Finset (Fin 13)) ∈ ctx.K5 := by rw [pair_comm, ← hwa1]; exact hqwK
          exact hno_aug1_any p2 q2 a2 a1 hqM hne12.symm ha2nM ha1nM ha2A h2p2 hqwK'
        · exact hno_aug1_any p2 q2 a1 w hqM (Ne.symm hwa1) ha1nM hwM ha1A h1p2 (by rw [pair_comm]; exact hqwK)
      have hq1q2_no : ({q1, q2} : Finset (Fin 13)) ∉ ctx.K5 := fun hq12 =>
        hno_aug2_any p1 q1 q2 p2 a1 a2 hpM hqM' hpq_ne2 hne12 ha1nM ha2nM ha1A h1p1 hq12 h2p2
      have hIIS : ∀ u ∈ I, ∀ v ∈ I, ({u, v} : Finset (Fin 13)) ∉ ctx.K5 := by
        intro u hu v hv huvK
        have hne_uv : u ≠ v := by
          obtain ⟨a, b, hab, _, _, heq⟩ := ctx.K5_mem_eq_pair huvK
          intro h; subst h; rw [pair_eq_singleton] at heq
          have h1 := congrArg Finset.card heq; rw [card_singleton, card_pair hab] at h1; omega
        rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
        · exact hne_uv rfl
        · rcases mem_insert.mp hv' with rfl | hv''
          · exact hq1q2_no huvK
          · exact hq1_no v hv'' huvK
        · rcases mem_insert.mp hu' with rfl | hu''
          · exact hq1q2_no (by rw [pair_comm]; exact huvK)
          · exact hq1_no u hu'' (by rw [pair_comm]; exact huvK)
        · rcases mem_insert.mp hu' with rfl | hu'' <;> rcases mem_insert.mp hv' with rfl | hv''
          · exact hne_uv rfl
          · exact hq2_no v hv'' huvK
          · exact hq2_no u hu'' (by rw [pair_comm]; exact huvK)
          · exact hIS_out u hu'' v hv'' huvK
      exact ctx.no_5IS_with_two_A5 hIW hI5 hIIS
        (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨(mem_erase.mp (mem_inter.mp ha1A).2).2, ha1nM⟩)))
        (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨(mem_erase.mp (mem_inter.mp ha2A).2).2, ha2nM⟩)))
        hne12 ha1A ha2A
    -- Clean 15-line dispatch (no 36-way blowup!):
    have hN_sub4 : ∀ a ∈ ctx.A5 \ M.biUnion id,
        ctx.W5.filter (fun w => ({a, w} : Finset (Fin 13)) ∈ ctx.K5) ⊆ {x1, y1, x2, y2} :=
      fun a ha => hVM_eq ▸ hN_sub a ha
    have h2_of_miss2 : ∀ a ∈ ctx.A5 \ M.biUnion id,
        (2 ≤ (ctx.W5.filter fun w => ({a, w} : Finset (Fin 13)) ∈ ctx.K5).card) →
        ∀ p q r s : Fin 13, ({x1, y1, x2, y2} : Finset (Fin 13)) ⊆ {p, q, r, s} →
          ({a, p} : Finset (Fin 13)) ∉ ctx.K5 → ({a, q} : Finset (Fin 13)) ∉ ctx.K5 →
          ({a, r} : Finset (Fin 13)) ∈ ctx.K5 ∧ ({a, s} : Finset (Fin 13)) ∈ ctx.K5 := by
      intro a ha hd p q r s hsub4 hnp hnq
      have hsub2 : ctx.W5.filter (fun w => ({a, w} : Finset (Fin 13)) ∈ ctx.K5) ⊆ {r, s} := by
        intro w hw
        have hm := hsub4 (hN_sub4 a ha hw)
        simp only [mem_insert, mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl
        · exact absurd (mem_filter.mp hw).2 hnp
        · exact absurd (mem_filter.mp hw).2 hnq
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hcard2 : ({r, s} : Finset (Fin 13)).card ≤ 2 := card_le_two
      have heq2 : ctx.W5.filter (fun w => ({a, w} : Finset (Fin 13)) ∈ ctx.K5) = {r, s} :=
        eq_of_subset_of_card_le hsub2 (hcard2.trans hd)
      have hr_in : r ∈ ctx.W5.filter (fun w => ({a, w} : Finset (Fin 13)) ∈ ctx.K5) :=
        heq2.symm ▸ mem_insert_self _ _
      have hs_in : s ∈ ctx.W5.filter (fun w => ({a, w} : Finset (Fin 13)) ∈ ctx.K5) :=
        heq2.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      exact ⟨(mem_filter.mp hr_in).2, (mem_filter.mp hs_in).2⟩
    have he1M' : ({y1, x1} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact he1M
    have he2M' : ({y2, x2} : Finset (Fin 13)) ∈ M := by rw [pair_comm]; exact he2M
    have he12_1 : ({y1, x1} : Finset (Fin 13)) ≠ {x2, y2} := by rw [pair_comm]; exact he12
    have he12_2 : ({x1, y1} : Finset (Fin 13)) ≠ {y2, x2} := by rw [pair_comm y2 x2]; exact he12
    have he12_3 : ({y1, x1} : Finset (Fin 13)) ≠ {y2, x2} := by rw [pair_comm y1 x1, pair_comm y2 x2]; exact he12
    have hboth_p1 : ∀ p1 q1 : Fin 13,
        ({p1, q1} : Finset (Fin 13)) ∈ M → ({p1, q1} : Finset (Fin 13)) ≠ {x2, y2} →
        ({x1, y1, x2, y2} : Finset (Fin 13)) ⊆ {x2, y2, p1, q1} →
        ({a1, p1} : Finset (Fin 13)) ∈ ctx.K5 → ({a2, p1} : Finset (Fin 13)) ∈ ctx.K5 → False := by
      intro p1 q1 hpM hpne hsub4 h1p1 h2p1
      have hpne2 : ({p1, q1} : Finset (Fin 13)) ≠ {y2, x2} := by rw [pair_comm y2 x2]; exact hpne
      by_cases h1x2 : ({a1, x2} : Finset (Fin 13)) ∈ ctx.K5
      · by_cases h2y2 : ({a2, y2} : Finset (Fin 13)) ∈ ctx.K5
        · exact hno_aug1_any x2 y2 a1 a2 he2M hne12 ha1nM ha2nM ha1A h1x2 h2y2
        · by_cases h2x2 : ({a2, x2} : Finset (Fin 13)) ∈ ctx.K5
          · exact hkill_same p1 q1 x2 y2 hpM he2M hpne h1p1 h1x2 h2p1 h2x2
          · have h2q1 := (h2_of_miss2 a2 ha2 hdeg2 x2 y2 p1 q1 hsub4 h2x2 h2y2).2
            exact hno_aug1_any p1 q1 a1 a2 hpM hne12 ha1nM ha2nM ha1A h1p1 h2q1
      · by_cases h1y2 : ({a1, y2} : Finset (Fin 13)) ∈ ctx.K5
        · by_cases h2x2 : ({a2, x2} : Finset (Fin 13)) ∈ ctx.K5
          · exact hno_aug1_any y2 x2 a1 a2 he2M' hne12 ha1nM ha2nM ha1A h1y2 h2x2
          · by_cases h2y2 : ({a2, y2} : Finset (Fin 13)) ∈ ctx.K5
            · exact hkill_same p1 q1 y2 x2 hpM he2M' hpne2 h1p1 h1y2 h2p1 h2y2
            · have h2q1 := (h2_of_miss2 a2 ha2 hdeg2 x2 y2 p1 q1 hsub4 h2x2 h2y2).2
              exact hno_aug1_any p1 q1 a1 a2 hpM hne12 ha1nM ha2nM ha1A h1p1 h2q1
        · have h1q1 := (h2_of_miss2 a1 ha1 hdeg1 x2 y2 p1 q1 hsub4 h1x2 h1y2).2
          exact hno_aug1_any q1 p1 a1 a2 (by rw [pair_comm]; exact hpM) hne12 ha1nM ha2nM ha1A h1q1 h2p1
    have hsub_21 : ({x1, y1, x2, y2} : Finset (Fin 13)) ⊆ {x2, y2, x1, y1} :=
      insert_subset (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
        (insert_subset (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
          (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self _ _)))))
    have hsub_21' : ({x1, y1, x2, y2} : Finset (Fin 13)) ⊆ {x2, y2, y1, x1} :=
      insert_subset (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
        (insert_subset (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
          (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self _ _)))))
    have hsub_y1x2 : ({x1, y1, x2, y2} : Finset (Fin 13)) ⊆ {y1, x2, x1, y2} :=
      insert_subset (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
        (insert_subset (mem_insert_self _ _)
          (insert_subset (mem_insert_of_mem (mem_insert_self _ _))
            (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))))
    have hsub_x1x2 : ({x1, y1, x2, y2} : Finset (Fin 13)) ⊆ {x1, x2, y1, y2} :=
      insert_subset (mem_insert_self _ _)
        (insert_subset (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
          (insert_subset (mem_insert_of_mem (mem_insert_self _ _))
            (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))))
    by_cases h1x1 : ({a1, x1} : Finset (Fin 13)) ∈ ctx.K5
    · by_cases h2y1 : ({a2, y1} : Finset (Fin 13)) ∈ ctx.K5
      · exact hno_aug1_any x1 y1 a1 a2 he1M hne12 ha1nM ha2nM ha1A h1x1 h2y1
      · by_cases h2x1 : ({a2, x1} : Finset (Fin 13)) ∈ ctx.K5
        · exact hboth_p1 x1 y1 he1M he12 hsub_21 h1x1 h2x1
        · have ⟨h2x2, h2y2⟩ := h2_of_miss2 a2 ha2 hdeg2 x1 y1 x2 y2 Subset.rfl h2x1 h2y1
          by_cases h1y1 : ({a1, y1} : Finset (Fin 13)) ∈ ctx.K5
          · exact hkill_split x1 y1 x2 y2 he1M he2M he12 h1x1 h1y1 h2x2 h2y2
          · by_cases h1x2 : ({a1, x2} : Finset (Fin 13)) ∈ ctx.K5
            · exact hno_aug1_any x2 y2 a1 a2 he2M hne12 ha1nM ha2nM ha1A h1x2 h2y2
            · have h1y2 := (h2_of_miss2 a1 ha1 hdeg1 y1 x2 x1 y2 hsub_y1x2 h1y1 h1x2).2
              exact hno_aug1_any y2 x2 a1 a2 he2M' hne12 ha1nM ha2nM ha1A h1y2 h2x2
    · by_cases h1y1 : ({a1, y1} : Finset (Fin 13)) ∈ ctx.K5
      · by_cases h2x1 : ({a2, x1} : Finset (Fin 13)) ∈ ctx.K5
        · exact hno_aug1_any y1 x1 a1 a2 he1M' hne12 ha1nM ha2nM ha1A h1y1 h2x1
        · by_cases h2y1 : ({a2, y1} : Finset (Fin 13)) ∈ ctx.K5
          · exact hboth_p1 y1 x1 he1M' he12_1 hsub_21' h1y1 h2y1
          · have ⟨h2x2, h2y2⟩ := h2_of_miss2 a2 ha2 hdeg2 x1 y1 x2 y2 Subset.rfl h2x1 h2y1
            by_cases h1x2 : ({a1, x2} : Finset (Fin 13)) ∈ ctx.K5
            · exact hno_aug1_any x2 y2 a1 a2 he2M hne12 ha1nM ha2nM ha1A h1x2 h2y2
            · have h1y2 := (h2_of_miss2 a1 ha1 hdeg1 x1 x2 y1 y2 hsub_x1x2 h1x1 h1x2).2
              exact hno_aug1_any y2 x2 a1 a2 he2M' hne12 ha1nM ha2nM ha1A h1y2 h2x2
      · have ⟨h1x2, h1y2⟩ := h2_of_miss2 a1 ha1 hdeg1 x1 y1 x2 y2 Subset.rfl h1x1 h1y1
        by_cases h2x2 : ({a2, x2} : Finset (Fin 13)) ∈ ctx.K5
        · exact hno_aug1_any y2 x2 a1 a2 he2M' hne12 ha1nM ha2nM ha1A h1y2 h2x2
        · by_cases h2y2 : ({a2, y2} : Finset (Fin 13)) ∈ ctx.K5
          · exact hno_aug1_any x2 y2 a1 a2 he2M hne12 ha1nM ha2nM ha1A h1x2 h2y2
          · have ⟨h2x1, h2y1⟩ := h2_of_miss2 a2 ha2 hdeg2 x2 y2 x1 y1 hsub_21 h2x2 h2y2
            exact hkill_split x2 y2 x1 y1 he2M he1M he12.symm h1x2 h1y2 h2x1 h2y1


def need5 (ctx : Bal6Ctx) (tight2 : Finset (Fin 13)) (M : Finset (Finset (Fin 13)))
    (v : Fin 13) : ℕ :=
  if v ∈ ctx.Act then
    6 - 2 * ctx.d3 v - (if v ∈ tight2 then 1 else 0) - (if v ∈ M.biUnion id then 1 else 0)
  else 0


lemma mem_W5'_iff (ctx : Bal6Ctx) {v : Fin 13} :
    v ∈ ctx.W5' ↔ v ≠ ctx.v0 ∧ v ∉ ctx.Ulast := by
  simp [W5', W5]


def isWeakM5 (ctx : Bal6Ctx) (tight2 : Finset (Fin 13)) (M : Finset (Finset (Fin 13)))
    (v : Fin 13) (c : Fin 5) : Prop :=
  v ∉ ctx.U5 c ∧
  (v ∈ ctx.Vstar → v ∉ tight2) ∧
  ¬ (((ctx.U5 c).erase ctx.v0) ∩ ctx.N3 v).Nonempty ∧
  ¬ (∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (ctx.U5 c))


lemma not_mem_E0_imp_N3_or_M5 (ctx : Bal6Ctx) {M5 : Finset (Finset (Fin 13))} {c0 : Fin 5}
    {u w : Fin 13} (huw : u ≠ w) (hu : u ∉ ctx.U5 c0) (hw : w ∉ ctx.U5 c0)
    (hnE0 : ({u, w} : Finset (Fin 13)) ∉
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0)) :
    w ∈ ctx.N3 u ∨ ({u, w} : Finset (Fin 13)) ∈ M5 := by
  obtain ⟨e, heL, hue, hwe⟩ := ctx.hcov u w huw
  have he2 : 2 ≤ e.card := by
    have hsub : ({u, w} : Finset (Fin 13)) ⊆ e := fun x hx => by
      rcases mem_insert.mp hx with rfl | h
      · exact hue
      · exact mem_singleton.mp h ▸ hwe
    exact (card_pair huw).symm.le.trans (card_le_card hsub)
  have he3 := ctx.hb3 e heL
  by_cases h3 : e.card = 3
  · left
    exact mem_filter.mpr ⟨mem_univ _, huw.symm, e, mem_filter.mpr ⟨heL, by omega⟩, hue, hwe⟩
  · right
    have heq2 : e.card = 2 := by omega
    have he_eq : e = {u, w} := by
      have hsub : ({u, w} : Finset (Fin 13)) ⊆ e := fun x hx => by
        rcases mem_insert.mp hx with rfl | h
        · exact hue
        · exact mem_singleton.mp h ▸ hwe
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair huw, heq2])).symm
    subst he_eq
    by_contra hnM
    apply hnE0
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨heL, hnM⟩, heq2⟩, ?_⟩
    refine disjoint_left.mpr fun x hx => ?_
    rcases mem_insert.mp hx with rfl | h
    · exact hu
    · exact mem_singleton.mp h ▸ hw


lemma mem_M5_props (ctx : Bal6Ctx) {M5 : Finset (Finset (Fin 13))} (hM5 : ctx.IsK5Matching M5)
    {e : Finset (Fin 13)} (he : e ∈ M5) :
    e ∈ ctx.L ∧ e.card = 2 ∧ e ⊆ ctx.W5 := by
  have hK := hM5.1 he
  exact ⟨(mem_filter.mp (mem_filter.mp hK).1).1, (mem_filter.mp (mem_filter.mp hK).1).2, (mem_filter.mp hK).2⟩


lemma not_subset_L3_of_mem_M5 (ctx : Bal6Ctx) {M5 : Finset (Finset (Fin 13))} (hM5 : ctx.IsK5Matching M5)
    {e b : Finset (Fin 13)} (he : e ∈ M5) (hb : b ∈ ctx.L3) {u v : Fin 13} (huv : u ≠ v)
    (hue : u ∈ e) (hve : v ∈ e) (hub : u ∈ b) (hvb : v ∈ b) : False := by
  have ⟨heL, he2, _⟩ := ctx.mem_M5_props hM5 he
  have hne : b ≠ e := fun h => by have := ctx.card3 hb; rw [h, he2] at this; omega
  have hle := ctx.hlin b (mem_filter.mp hb).1 e heL hne
  have hsub : ({u, v} : Finset (Fin 13)) ⊆ b ∩ e := fun z hz => by
    rcases mem_insert.mp hz with rfl | h
    · exact mem_inter.mpr ⟨hub, hue⟩
    · rw [mem_singleton.mp h]; exact mem_inter.mpr ⟨hvb, hve⟩
  have := (card_pair huv).symm.le.trans ((card_le_card hsub).trans hle); omega


lemma weak_triple_disj (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {v : Fin 13} {c : Fin 5} {b : Finset (Fin 13)}
    (hb : b ∈ ctx.L3) (hvb : v ∈ b) (_hv0 : v ≠ ctx.v0)
    (hw : ctx.isWeakM5 tight2 M5 v c) :
    Disjoint (b.erase ctx.v0) (ctx.U5 c) := by
  rw [disjoint_left]
  intro w hw_er hwU
  have hw0 : w ≠ ctx.v0 := (mem_erase.mp hw_er).1
  have hwb : w ∈ b := (mem_erase.mp hw_er).2
  by_cases hvw : w = v
  · exact hw.1 (hvw ▸ hwU)
  · apply hw.2.2.1
    refine ⟨w, mem_inter.mpr ⟨mem_erase.mpr ⟨hw0, hwU⟩, ?_⟩⟩
    exact mem_filter.mpr ⟨mem_univ _, hvw, b, hb, hvb, hwb⟩


lemma U5_union_2_ge_7 (ctx : Bal6Ctx) {c0 c1 : Fin 5} (hne : c0 ≠ c1) :
    7 ≤ ((ctx.U5 c0 ∪ ctx.U5 c1).erase ctx.v0).card := by
  let S01 := (ctx.sOf c0).erase ctx.v0 ∪ (ctx.sOf c1).erase ctx.v0
  have hS01_card : S01.card = 4 := by
    rw [card_union_of_disjoint (ctx.star_disj hne),
      card_erase_of_mem (ctx.hsOf_v0 c0), card_erase_of_mem (ctx.hsOf_v0 c1),
      ctx.card3 (ctx.hsOf_mem c0), ctx.card3 (ctx.hsOf_mem c1)]
  have hsub : S01 ∪ (ctx.bOf c0 \ S01) ∪ (ctx.bOf c1 \ (S01 ∪ ctx.bOf c0)) ⊆
      (ctx.U5 c0 ∪ ctx.U5 c1).erase ctx.v0 := by
    intro w hw
    rcases mem_union.mp hw with hw | hw
    · rcases mem_union.mp hw with hw | hw
      · rcases mem_union.mp hw with hw | hw
        · exact mem_erase.mpr ⟨(mem_erase.mp hw).1, mem_union_left _ (mem_union_left _ (mem_erase.mp hw).2)⟩
        · exact mem_erase.mpr ⟨(mem_erase.mp hw).1, mem_union_right _ (mem_union_left _ (mem_erase.mp hw).2)⟩
      · have hwb := (mem_sdiff.mp hw).1
        exact mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c0 (h ▸ hwb), mem_union_left _ (mem_union_right _ hwb)⟩
    · have hwb := (mem_sdiff.mp hw).1
      exact mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c1 (h ▸ hwb), mem_union_right _ (mem_union_right _ hwb)⟩
  have hdisj1 : Disjoint S01 (ctx.bOf c0 \ S01) := disjoint_sdiff
  have hdisj2 : Disjoint (S01 ∪ (ctx.bOf c0 \ S01)) (ctx.bOf c1 \ (S01 ∪ ctx.bOf c0)) := by
    rw [union_sdiff_self_eq_union]; exact disjoint_sdiff
  have hb0_inter_S01 : (ctx.bOf c0 ∩ S01).card ≤ 1 := by
    have heq : ctx.bOf c0 ∩ S01 ⊆ ctx.bOf c0 ∩ ctx.sOf c1 := by
      intro w hw
      have hwb := (mem_inter.mp hw).1
      rcases mem_union.mp (mem_inter.mp hw).2 with hw0 | hw1
      · exact absurd (mem_erase.mp hw0).2 (disjoint_left.mp (ctx.disj_sOf_bOf c0).symm hwb)
      · exact mem_inter.mpr ⟨hwb, (mem_erase.mp hw1).2⟩
    have hne_bs : ctx.bOf c0 ≠ ctx.sOf c1 := fun h => ctx.hbOf_nv0 c0 (h ▸ ctx.hsOf_v0 c1)
    exact (card_le_card heq).trans (ctx.hlin3 (ctx.hbOf_mem c0) (ctx.hsOf_mem c1) hne_bs)
  have hb0_rem : 2 ≤ (ctx.bOf c0 \ S01).card := by
    have h := card_sdiff_add_card_inter (ctx.bOf c0) S01
    rw [ctx.card3 (ctx.hbOf_mem c0)] at h; omega
  have hb1_inter : (ctx.bOf c1 ∩ (S01 ∪ ctx.bOf c0)).card ≤ 2 := by
    have hsub1 : ctx.bOf c1 ∩ (S01 ∪ ctx.bOf c0) ⊆
        (ctx.bOf c1 ∩ ctx.sOf c0) ∪ (ctx.bOf c1 ∩ ctx.bOf c0) := by
      intro w hw
      have hwb := (mem_inter.mp hw).1
      rcases mem_union.mp (mem_inter.mp hw).2 with hwS | hwb0
      · rcases mem_union.mp hwS with hw0 | hw1
        · exact mem_union_left _ (mem_inter.mpr ⟨hwb, (mem_erase.mp hw0).2⟩)
        · exact absurd (mem_erase.mp hw1).2 (disjoint_left.mp (ctx.disj_sOf_bOf c1).symm hwb)
      · exact mem_union_right _ (mem_inter.mpr ⟨hwb, hwb0⟩)
    have hne1 : ctx.bOf c1 ≠ ctx.sOf c0 := fun h => ctx.hbOf_nv0 c1 (h ▸ ctx.hsOf_v0 c0)
    have hne2 : ctx.bOf c1 ≠ ctx.bOf c0 := fun h => hne (ctx.bOf_inj h).symm
    calc (ctx.bOf c1 ∩ (S01 ∪ ctx.bOf c0)).card
        ≤ ((ctx.bOf c1 ∩ ctx.sOf c0) ∪ (ctx.bOf c1 ∩ ctx.bOf c0)).card := card_le_card hsub1
      _ ≤ (ctx.bOf c1 ∩ ctx.sOf c0).card + (ctx.bOf c1 ∩ ctx.bOf c0).card := card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (ctx.hlin3 (ctx.hbOf_mem c1) (ctx.hsOf_mem c0) hne1)
          (ctx.hlin3 (ctx.hbOf_mem c1) (ctx.hbOf_mem c0) hne2)
      _ = 2 := rfl
  have hb1_rem : 1 ≤ (ctx.bOf c1 \ (S01 ∪ ctx.bOf c0)).card := by
    have h := card_sdiff_add_card_inter (ctx.bOf c1) (S01 ∪ ctx.bOf c0)
    rw [ctx.card3 (ctx.hbOf_mem c1)] at h; omega
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1, hS01_card] at hle
  omega


lemma U5_inter_2_props (ctx : Bal6Ctx) {c1 c2 : Fin 5} (hne : c1 ≠ c2) :
    ((ctx.U5 c1 ∩ ctx.U5 c2).erase ctx.v0).card ≤ 3 ∧
    ∀ v ∈ (ctx.U5 c1 ∩ ctx.U5 c2).erase ctx.v0, 2 ≤ ctx.d3 v := by
  have hsub : (ctx.U5 c1 ∩ ctx.U5 c2).erase ctx.v0 ⊆
      (ctx.sOf c1 ∩ ctx.bOf c2) ∪ (ctx.bOf c1 ∩ ctx.sOf c2) ∪ (ctx.bOf c1 ∩ ctx.bOf c2) := by
    intro v hv
    have hv0 := (mem_erase.mp hv).1
    have h1 := (mem_inter.mp (mem_erase.mp hv).2).1
    have h2 := (mem_inter.mp (mem_erase.mp hv).2).2
    rcases mem_union.mp h1 with hs1 | hb1 <;> rcases mem_union.mp h2 with hs2 | hb2
    · exact absurd (mem_erase.mpr ⟨hv0, hs2⟩) (disjoint_left.mp (ctx.star_disj hne) (mem_erase.mpr ⟨hv0, hs1⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hs1, hb2⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hb1, hs2⟩))
    · exact mem_union_right _ (mem_inter.mpr ⟨hb1, hb2⟩)
  have hne1 : ctx.sOf c1 ≠ ctx.bOf c2 := fun h => ctx.hbOf_nv0 c2 (h ▸ ctx.hsOf_v0 c1)
  have hne2 : ctx.bOf c1 ≠ ctx.sOf c2 := fun h => ctx.hbOf_nv0 c1 (h ▸ ctx.hsOf_v0 c2)
  have hne3 : ctx.bOf c1 ≠ ctx.bOf c2 := fun h => hne (ctx.bOf_inj h)
  constructor
  · calc ((ctx.U5 c1 ∩ ctx.U5 c2).erase ctx.v0).card
        ≤ ((ctx.sOf c1 ∩ ctx.bOf c2) ∪ (ctx.bOf c1 ∩ ctx.sOf c2) ∪ (ctx.bOf c1 ∩ ctx.bOf c2)).card :=
          card_le_card hsub
      _ ≤ (ctx.sOf c1 ∩ ctx.bOf c2).card + (ctx.bOf c1 ∩ ctx.sOf c2).card + (ctx.bOf c1 ∩ ctx.bOf c2).card :=
          (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      _ ≤ 1 + 1 + 1 := Nat.add_le_add (Nat.add_le_add
          (ctx.hlin3 (ctx.hsOf_mem c1) (ctx.hbOf_mem c2) hne1)
          (ctx.hlin3 (ctx.hbOf_mem c1) (ctx.hsOf_mem c2) hne2))
          (ctx.hlin3 (ctx.hbOf_mem c1) (ctx.hbOf_mem c2) hne3)
      _ = 3 := rfl
  · intro v hv
    have hm := hsub hv
    rcases mem_union.mp hm with hm | hm
    · rcases mem_union.mp hm with hm | hm
      · have h2 : ({ctx.sOf c1, ctx.bOf c2} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => v ∈ b := by
          intro b hb; rcases mem_insert.mp hb with rfl | hb
          · exact mem_filter.mpr ⟨ctx.hsOf_mem c1, (mem_inter.mp hm).1⟩
          · rw [mem_singleton.mp hb]; exact mem_filter.mpr ⟨ctx.hbOf_mem c2, (mem_inter.mp hm).2⟩
        have := card_le_card h2; rw [card_pair hne1] at this; exact this
      · have h2 : ({ctx.bOf c1, ctx.sOf c2} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => v ∈ b := by
          intro b hb; rcases mem_insert.mp hb with rfl | hb
          · exact mem_filter.mpr ⟨ctx.hbOf_mem c1, (mem_inter.mp hm).1⟩
          · rw [mem_singleton.mp hb]; exact mem_filter.mpr ⟨ctx.hsOf_mem c2, (mem_inter.mp hm).2⟩
        have := card_le_card h2; rw [card_pair hne2] at this; exact this
    · have h2 : ({ctx.bOf c1, ctx.bOf c2} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => v ∈ b := by
        intro b hb; rcases mem_insert.mp hb with rfl | hb
        · exact mem_filter.mpr ⟨ctx.hbOf_mem c1, (mem_inter.mp hm).1⟩
        · rw [mem_singleton.mp hb]; exact mem_filter.mpr ⟨ctx.hbOf_mem c2, (mem_inter.mp hm).2⟩
      have := card_le_card h2; rw [card_pair hne3] at this; exact this


lemma m5_max_unmatched_N3 (ctx : Bal6Ctx) {M5 : Finset (Finset (Fin 13))}
    (hM5 : ctx.IsK5Matching M5)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M5)
    {u v : Fin 13} (huv : u ≠ v) (huW : u ∈ ctx.W5) (hvW : v ∈ ctx.W5)
    (huM : u ∉ M5.biUnion id) (hvM : v ∉ M5.biUnion id) :
    v ∈ ctx.N3 u := by
  by_contra hnotN3
  obtain ⟨e, heL, hue, hve⟩ := ctx.hcov u v huv
  have he2_le : 2 ≤ e.card := by
    have hsub : ({u, v} : Finset (Fin 13)) ⊆ e := fun x hx => by
      rcases mem_insert.mp hx with rfl | hx; exact hue; rw [mem_singleton.mp hx]; exact hve
    exact (by rw [card_pair huv] : 2 ≤ ({u, v} : Finset (Fin 13)).card).trans (card_le_card hsub)
  have he_eq : e = {u, v} := by
    by_contra hne
    have he3 : 3 ≤ e.card := by
      have hne2 : e.card ≠ 2 := fun h2 => hne (eq_of_subset_of_card_le
        (fun x hx => by rcases mem_insert.mp hx with rfl | hx; exact hue; rw [mem_singleton.mp hx]; exact hve)
        (by rw [h2, card_pair huv])).symm
      omega
    exact hnotN3 (mem_filter.mpr ⟨mem_univ _, huv.symm, e, mem_filter.mpr ⟨heL, he3⟩, hue, hve⟩)
  subst he_eq
  have heK5 : ({u, v} : Finset (Fin 13)) ∈ ctx.K5 := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨heL, card_pair huv⟩, fun x hx => ?_⟩
    rcases mem_insert.mp hx with rfl | hx
    · exact huW
    · rw [mem_singleton.mp hx]; exact hvW
  have hnM : ({u, v} : Finset (Fin 13)) ∉ M5 := fun h => huM (mem_biUnion.mpr ⟨{u, v}, h, mem_insert_self _ _⟩)
  let M' := insert ({u, v} : Finset (Fin 13)) M5
  have hM' : ctx.IsK5Matching M' := by
    refine ⟨insert_subset heK5 hM5.1, fun e1 h1 e2 h2 hne => ?_⟩
    rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
    · exact absurd rfl hne
    · rw [disjoint_left]; intro x hx1 hx2
      rcases mem_insert.mp hx1 with rfl | hx1
      · exact huM (mem_biUnion.mpr ⟨e2, h2', hx2⟩)
      · rw [mem_singleton.mp hx1] at hx2; exact hvM (mem_biUnion.mpr ⟨e2, h2', hx2⟩)
    · rw [disjoint_right]; intro x hx2 hx1
      rcases mem_insert.mp hx2 with rfl | hx2
      · exact huM (mem_biUnion.mpr ⟨e1, h1', hx1⟩)
      · rw [mem_singleton.mp hx2] at hx1; exact hvM (mem_biUnion.mpr ⟨e1, h1', hx1⟩)
    · exact hM5.2 e1 h1' e2 h2' hne
  have hsubV : M5.biUnion id ⊆ M'.biUnion id := biUnion_subset_biUnion_of_subset_left id (subset_insert _ _)
  have hZ : (ctx.Z ∩ M5.biUnion id).card ≤ (ctx.Z ∩ M'.biUnion id).card :=
    card_le_card (subset_inter inter_subset_left (inter_subset_right.trans hsubV))
  have hA : (ctx.A5 ∩ M5.biUnion id).card ≤ (ctx.A5 ∩ M'.biUnion id).card :=
    card_le_card (subset_inter inter_subset_left (inter_subset_right.trans hsubV))
  have hv0 : (if ctx.v0 ∈ M5.biUnion id then 1 else 0) ≤ (if ctx.v0 ∈ M'.biUnion id then 1 else 0) := by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hsubV h1) h2
    · exact Nat.zero_le _
    · exact le_rfl
  have hcard : M'.card = M5.card + 1 := card_insert_of_notMem hnM
  have hle := hmax M' hM'
  dsimp only [matchScore] at hle
  omega


lemma m5_max_swap_v0 (ctx : Bal6Ctx) {M5 : Finset (Finset (Fin 13))}
    (hM5 : ctx.IsK5Matching M5)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M5)
    {u y : Fin 13} (huA : u ∈ ctx.Act) (huW : u ∈ ctx.W5) (huM : u ∉ M5.biUnion id)
    (heM : ({ctx.v0, y} : Finset (Fin 13)) ∈ M5) :
    y ∈ ctx.N3 u := by
  have hu0 : u ≠ ctx.v0 := fun h => ctx.v0_notMem_Act (h ▸ huA)
  have hyW : y ∈ ctx.W5 := (ctx.mem_M5_props hM5 heM).2.2 (mem_insert_of_mem (mem_singleton_self _))
  have huy : u ≠ y := fun h => huM (mem_biUnion.mpr ⟨{ctx.v0, y}, heM, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩)
  by_contra hnotN3
  obtain ⟨e, heL, hue, hye⟩ := ctx.hcov u y huy
  have he2_le : 2 ≤ e.card := by
    have hsub : ({u, y} : Finset (Fin 13)) ⊆ e := fun x hx => by
      rcases mem_insert.mp hx with rfl | hx; exact hue; rw [mem_singleton.mp hx]; exact hye
    exact (by rw [card_pair huy] : 2 ≤ ({u, y} : Finset (Fin 13)).card).trans (card_le_card hsub)
  have he_eq : e = {u, y} := by
    by_contra hne
    have he3 : 3 ≤ e.card := by
      have hne2 : e.card ≠ 2 := fun h2 => hne (eq_of_subset_of_card_le
        (fun x hx => by rcases mem_insert.mp hx with rfl | hx; exact hue; rw [mem_singleton.mp hx]; exact hye)
        (by rw [h2, card_pair huy])).symm
      omega
    exact hnotN3 (mem_filter.mpr ⟨mem_univ _, huy.symm, e, mem_filter.mpr ⟨heL, he3⟩, hue, hye⟩)
  subst he_eq
  have heK5 : ({u, y} : Finset (Fin 13)) ∈ ctx.K5 := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨heL, card_pair huy⟩, fun x hx => ?_⟩
    rcases mem_insert.mp hx with rfl | hx; exact huW; rw [mem_singleton.mp hx]; exact hyW
  have hnM : ({u, y} : Finset (Fin 13)) ∉ M5.erase {ctx.v0, y} := fun h =>
    huM (mem_biUnion.mpr ⟨{u, y}, mem_of_mem_erase h, mem_insert_self _ _⟩)
  let M' := insert ({u, y} : Finset (Fin 13)) (M5.erase {ctx.v0, y})
  have hM' : ctx.IsK5Matching M' := by
    refine ⟨insert_subset heK5 ((erase_subset _ _).trans hM5.1), fun e1 h1 e2 h2 hne => ?_⟩
    rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
    · exact absurd rfl hne
    · rw [disjoint_left]; intro x hx1 hx2
      have h2M := mem_of_mem_erase h2'
      have h2ne : e2 ≠ {ctx.v0, y} := (mem_erase.mp h2').1
      rcases mem_insert.mp hx1 with rfl | hx1
      · exact huM (mem_biUnion.mpr ⟨e2, h2M, hx2⟩)
      · rw [mem_singleton.mp hx1] at hx2
        exact disjoint_left.mp (hM5.2 _ h2M _ heM h2ne) hx2 (mem_insert_of_mem (mem_singleton_self _))
    · rw [disjoint_right]; intro x hx2 hx1
      have h1M := mem_of_mem_erase h1'
      have h1ne : e1 ≠ {ctx.v0, y} := (mem_erase.mp h1').1
      rcases mem_insert.mp hx2 with rfl | hx2
      · exact huM (mem_biUnion.mpr ⟨e1, h1M, hx1⟩)
      · rw [mem_singleton.mp hx2] at hx1
        exact disjoint_left.mp (hM5.2 _ h1M _ heM h1ne) hx1 (mem_insert_of_mem (mem_singleton_self _))
    · exact hM5.2 e1 (mem_of_mem_erase h1') e2 (mem_of_mem_erase h2') hne
  have hcard : M'.card = M5.card := by
    rw [card_insert_of_notMem hnM, card_erase_of_mem heM]
    have hpos : 1 ≤ M5.card := card_pos.mpr ⟨_, heM⟩
    omega
  have hsub_nonv0 : ∀ x : Fin 13, x ≠ ctx.v0 → x ∈ M5.biUnion id → x ∈ M'.biUnion id := by
    intro x hx0 hxM
    obtain ⟨e1, he1M, hxe1⟩ := mem_biUnion.mp hxM
    by_cases heq : e1 = {ctx.v0, y}
    · subst heq
      rcases mem_insert.mp hxe1 with rfl | hxy
      · exact absurd rfl hx0
      · rw [mem_singleton.mp hxy]
        exact mem_biUnion.mpr ⟨{u, y}, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩
    · exact mem_biUnion.mpr ⟨e1, mem_insert_of_mem (mem_erase.mpr ⟨heq, he1M⟩), hxe1⟩
  have hZ : (ctx.Z ∩ M5.biUnion id).card ≤ (ctx.Z ∩ M'.biUnion id).card :=
    card_le_card fun x hx =>
      have hxZ := (mem_inter.mp hx).1
      have hx0 : x ≠ ctx.v0 := (mem_erase.mp (mem_filter.mp hxZ).1).1
      mem_inter.mpr ⟨hxZ, hsub_nonv0 x hx0 (mem_inter.mp hx).2⟩
  have huA5 : u ∈ ctx.A5 := mem_inter.mpr ⟨huA, mem_erase.mpr ⟨hu0, huW⟩⟩
  have hA_sub : insert u (ctx.A5 ∩ M5.biUnion id) ⊆ ctx.A5 ∩ M'.biUnion id := by
    intro x hx
    rcases mem_insert.mp hx with hx | hx
    · rw [hx]; exact mem_inter.mpr ⟨huA5, mem_biUnion.mpr ⟨({u, y} : Finset (Fin 13)), mem_insert_self _ _, mem_insert_self _ _⟩⟩
    · have hxA5 := (mem_inter.mp hx).1
      have hx0 : x ≠ ctx.v0 := fun h => ctx.v0_notMem_Act (h ▸ (mem_inter.mp hxA5).1)
      exact mem_inter.mpr ⟨hxA5, hsub_nonv0 x hx0 (mem_inter.mp hx).2⟩
  have hA_lt : (ctx.A5 ∩ M5.biUnion id).card + 1 ≤ (ctx.A5 ∩ M'.biUnion id).card := by
    have hnot : u ∉ ctx.A5 ∩ M5.biUnion id := fun h => huM (mem_inter.mp h).2
    have := card_le_card hA_sub; rw [card_insert_of_notMem hnot] at this; exact this
  have hle := hmax M' hM'
  dsimp only [matchScore] at hle
  split_ifs at hle <;> omega


lemma at_most_two_triples_in_5 (ctx : Bal6Ctx) {R t1 t2 t3 : Finset (Fin 13)}
    (hR : R.card ≤ 5) (h1 : t1 ∈ ctx.L3) (h2 : t2 ∈ ctx.L3) (h3 : t3 ∈ ctx.L3)
    (hs1 : t1 ⊆ R) (hs2 : t2 ⊆ R) (hs3 : t3 ⊆ R)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3) : False := by
  have hi12 : (t1 ∩ t2).card ≤ 1 := ctx.hlin3 h1 h2 h12
  have hu12 : (t1 ∪ t2).card ≥ 5 := by
    have := card_union_add_card_inter t1 t2
    rw [ctx.card3 h1, ctx.card3 h2] at this; omega
  have hReq : t1 ∪ t2 = R := eq_of_subset_of_card_le (union_subset hs1 hs2) (by omega)
  have h3sub : t3 ⊆ (t3 ∩ t1) ∪ (t3 ∩ t2) := fun x hx => by
    have hxR : x ∈ t1 ∪ t2 := hReq.symm ▸ hs3 hx
    rcases mem_union.mp hxR with hx1 | hx2
    · exact mem_union_left _ (mem_inter.mpr ⟨hx, hx1⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hx, hx2⟩)
  have hle := (card_le_card h3sub).trans (card_union_le _ _)
  have hi13 : (t3 ∩ t1).card ≤ 1 := ctx.hlin3 h3 h1 h13.symm
  have hi23 : (t3 ∩ t2).card ≤ 1 := ctx.hlin3 h3 h2 h23.symm
  rw [ctx.card3 h3] at hle; omega


lemma card_compl_U5_union (ctx : Bal6Ctx) {c1 c2 : Fin 5} (_hne : c1 ≠ c2) :
    (univ \ (ctx.U5 c1 ∪ ctx.U5 c2)).card = 2 + ((ctx.U5 c1 ∩ ctx.U5 c2).erase ctx.v0).card := by
  have hv0 : ctx.v0 ∈ ctx.U5 c1 ∩ ctx.U5 c2 := mem_inter.mpr ⟨ctx.v0_mem_U5 c1, ctx.v0_mem_U5 c2⟩
  have hi : (ctx.U5 c1 ∩ ctx.U5 c2).card = ((ctx.U5 c1 ∩ ctx.U5 c2).erase ctx.v0).card + 1 := by
    rw [card_erase_of_mem hv0]
    have := card_pos.mpr ⟨ctx.v0, hv0⟩; omega
  have hu := card_union_add_card_inter (ctx.U5 c1) (ctx.U5 c2)
  rw [ctx.card_U5 c1, ctx.card_U5 c2] at hu
  have hc := card_sdiff_add_card_eq_card (subset_univ (ctx.U5 c1 ∪ ctx.U5 c2))
  rw [card_univ, Fintype.card_fin] at hc
  omega


lemma P3_forces_pq_in_U4 (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    (hM5 : ctx.IsK5Matching M5)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M5)
    {c0 c1 c_lo : Fin 5} (hc01 : c0 ≠ c1) (hc0l : c0 ≠ c_lo) (hc1l : c1 ≠ c_lo)
    {z p q : Fin 13}
    (hzp : z ≠ p) (hzq : z ≠ q) (hpq : p ≠ q)
    (hzw0 : ctx.isWeakM5 tight2 M5 z c0) (hzw1 : ctx.isWeakM5 tight2 M5 z c1)
    (hpw0 : ctx.isWeakM5 tight2 M5 p c0) (hqw0 : ctx.isWeakM5 tight2 M5 q c0)
    (hz_r1 : z ∈ ctx.U5 c_lo ∨ ctx.isWeakM5 tight2 M5 z c_lo)
    (hp_r1 : p ∈ ctx.U5 c_lo ∨ ctx.isWeakM5 tight2 M5 p c_lo)
    (hq_r1 : q ∈ ctx.U5 c_lo ∨ ctx.isWeakM5 tight2 M5 q c_lo)
    (hX2 : (ctx.U5 c1 \ ctx.U5 c0).card = 2)
    (hpX : p ∉ ctx.U5 c1 \ ctx.U5 c0) (hqX : q ∉ ctx.U5 c1 \ ctx.U5 c0)
    (hpq_nE : ({p, q} : Finset (Fin 13)) ∉
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0))
    (hp_nE : ∀ y : Fin 13, y ≠ z → y ∉ ctx.U5 c1 \ ctx.U5 c0 → ({p, y} : Finset (Fin 13)) ∉
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0))
    (hq_nE : ∀ y : Fin 13, y ≠ z → y ∉ ctx.U5 c1 \ ctx.U5 c0 → ({q, y} : Finset (Fin 13)) ∉
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0)) :
    p ∈ ctx.U5 c_lo ∧ q ∈ ctx.U5 c_lo := by
  let E0 := ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0)
  let X := ctx.U5 c1 \ ctx.U5 c0
  have hZM := ctx.Z_subset_VM5 hM5 hmax
  -- Symmetric helper: assuming a ∉ U5 c_lo for {a, b} = {p, q}, derive False!
  have kill_not_in : ∀ (a b : Fin 13),
      z ≠ a → z ≠ b → a ≠ b →
      ctx.isWeakM5 tight2 M5 a c0 → ctx.isWeakM5 tight2 M5 b c0 →
      (a ∈ ctx.U5 c_lo ∨ ctx.isWeakM5 tight2 M5 a c_lo) →
      (b ∈ ctx.U5 c_lo ∨ ctx.isWeakM5 tight2 M5 b c_lo) →
      a ∉ X → b ∉ X →
      ({a, b} : Finset (Fin 13)) ∉ E0 →
      (∀ y : Fin 13, y ≠ z → y ∉ X → ({a, y} : Finset (Fin 13)) ∉ E0) →
      (∀ y : Fin 13, y ≠ z → y ∉ X → ({b, y} : Finset (Fin 13)) ∉ E0) →
      a ∉ ctx.U5 c_lo → False := by
    intro a b hza hzb hab haw0 hbw0 ha_r1 hb_r1 haX hbX hab_nE ha_nE hb_nE hanUl
    have hz0 : z ≠ ctx.v0 := fun h => hzw0.1 (h ▸ ctx.v0_mem_U5 c0)
    have ha0 : a ≠ ctx.v0 := fun h => haw0.1 (h ▸ ctx.v0_mem_U5 c0)
    have hb0 : b ≠ ctx.v0 := fun h => hbw0.1 (h ▸ ctx.v0_mem_U5 c0)
    have haw_lo : ctx.isWeakM5 tight2 M5 a c_lo := ha_r1.resolve_left hanUl
    -- Step 1: U5 c_lo \ U5 c0 ⊆ insert z X!
    have hUl_sub : ctx.U5 c_lo \ ctx.U5 c0 ⊆ insert z X := fun x hx => by
      have hxUl := (mem_sdiff.mp hx).1
      have hxnU0 := (mem_sdiff.mp hx).2
      have hx0 : x ≠ ctx.v0 := fun h => hxnU0 (h ▸ ctx.v0_mem_U5 c0)
      have hax : a ≠ x := fun h => hanUl (h ▸ hxUl)
      have hx_nNa : x ∉ ctx.N3 a := fun hN =>
        haw_lo.2.2.1 ⟨x, mem_inter.mpr ⟨mem_erase.mpr ⟨hx0, hxUl⟩, hN⟩⟩
      have hx_nMa : ({a, x} : Finset (Fin 13)) ∉ M5 := fun hM =>
        haw_lo.2.2.2 ⟨({a, x} : Finset (Fin 13)), hM, mem_insert_self _ _,
          not_disjoint_iff.mpr ⟨x, mem_insert_of_mem (mem_singleton_self _), hxUl⟩⟩
      have haxE0 : ({a, x} : Finset (Fin 13)) ∈ E0 := by
        by_contra hnE
        exact (ctx.not_mem_E0_imp_N3_or_M5 hax haw0.1 hxnU0 hnE).elim hx_nNa hx_nMa
      by_contra hn
      exact ha_nE x (fun h => hn (h ▸ mem_insert_self _ _)) (fun h => hn (mem_insert_of_mem h)) haxE0
    -- Step 2: z ∉ U5 c_lo (by weak_triple_disj on z at c0 and c1)!
    have hznUl : z ∉ ctx.U5 c_lo := fun hzUl => by
      rcases mem_union.mp hzUl with hzs | hzb
      · have h2 : ((ctx.sOf c_lo).erase ctx.v0).card = 2 := by
          rw [card_erase_of_mem (ctx.hsOf_v0 c_lo), ctx.card3 (ctx.hsOf_mem c_lo)]
        have h1 : (((ctx.sOf c_lo).erase ctx.v0).erase z).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hz0, hzs⟩), h2]
        obtain ⟨y, hy_eq⟩ := card_eq_one.mp h1
        have hy_in : y ∈ ((ctx.sOf c_lo).erase ctx.v0).erase z := hy_eq.symm ▸ mem_singleton_self y
        have hyz : y ≠ z := (mem_erase.mp hy_in).1
        have hysk : y ∈ (ctx.sOf c_lo).erase ctx.v0 := (mem_erase.mp hy_in).2
        have hynU0 : y ∉ ctx.U5 c0 :=
          disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem c_lo) hzs hz0 hzw0) hysk
        have hynU1 : y ∉ ctx.U5 c1 :=
          disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem c_lo) hzs hz0 hzw1) hysk
        have hyX : y ∈ insert z X := hUl_sub (mem_sdiff.mpr ⟨mem_union_left _ (mem_erase.mp hysk).2, hynU0⟩)
        rcases mem_insert.mp hyX with h' | h'
        · exact hyz h'
        · exact hynU1 (mem_sdiff.mp h').1
      · have hpos : 0 < ((ctx.bOf c_lo).erase z).card := by
          rw [card_erase_of_mem hzb, ctx.card3 (ctx.hbOf_mem c_lo)]; omega
        obtain ⟨y, hy_in⟩ := card_pos.mp hpos
        have hyz : y ≠ z := (mem_erase.mp hy_in).1
        have hyb : y ∈ ctx.bOf c_lo := (mem_erase.mp hy_in).2
        have hy0 : y ≠ ctx.v0 := fun h => ctx.hbOf_nv0 c_lo (h ▸ hyb)
        have hynU0 : y ∉ ctx.U5 c0 :=
          disjoint_left.mp (ctx.weak_triple_disj (ctx.hbOf_mem c_lo) hzb hz0 hzw0) (mem_erase.mpr ⟨hy0, hyb⟩)
        have hynU1 : y ∉ ctx.U5 c1 :=
          disjoint_left.mp (ctx.weak_triple_disj (ctx.hbOf_mem c_lo) hzb hz0 hzw1) (mem_erase.mpr ⟨hy0, hyb⟩)
        have hyX : y ∈ insert z X := hUl_sub (mem_sdiff.mpr ⟨mem_union_right _ hyb, hynU0⟩)
        rcases mem_insert.mp hyX with h' | h'
        · exact hyz h'
        · exact hynU1 (mem_sdiff.mp h').1
    -- Step 3: U5 c_lo \ U5 c0 = X, so U5 c_lo ⊆ U5 c0 ∪ U5 c1!
    have hUl_sdiff_sub : ctx.U5 c_lo \ ctx.U5 c0 ⊆ X := fun x hx => by
      rcases mem_insert.mp (hUl_sub hx) with rfl | hxX
      · exact absurd (mem_sdiff.mp hx).1 hznUl
      · exact hxX
    have hUl_sdiff_ge2 : 2 ≤ (ctx.U5 c_lo \ ctx.U5 c0).card := by
      have h := card_sdiff_add_card_inter (ctx.U5 c_lo) (ctx.U5 c0)
      rw [ctx.card_U5 c_lo, inter_comm] at h
      have hv0_in : ctx.v0 ∈ ctx.U5 c0 ∩ ctx.U5 c_lo := mem_inter.mpr ⟨ctx.v0_mem_U5 c0, ctx.v0_mem_U5 c_lo⟩
      have hle := (ctx.U5_inter_2_props hc0l).1
      rw [card_erase_of_mem hv0_in] at hle
      have hpos := card_pos.mpr ⟨ctx.v0, hv0_in⟩
      omega
    have hUl_sdiff_eq : ctx.U5 c_lo \ ctx.U5 c0 = X :=
      eq_of_subset_of_card_le hUl_sdiff_sub (by dsimp only [X]; omega)
    have hUl_sub_U01 : ctx.U5 c_lo ⊆ ctx.U5 c0 ∪ ctx.U5 c1 := fun x hx => by
      by_cases hx0 : x ∈ ctx.U5 c0
      · exact mem_union_left _ hx0
      · have hxX : x ∈ X := hUl_sdiff_eq ▸ mem_sdiff.mpr ⟨hx, hx0⟩
        exact mem_union_right _ (mem_sdiff.mp hxX).1
    have hU01_eq_U0l : ctx.U5 c0 ∪ ctx.U5 c1 = ctx.U5 c0 ∪ ctx.U5 c_lo := by
      ext x; constructor
      · intro hx; rcases mem_union.mp hx with h0 | h1
        · exact mem_union_left _ h0
        · by_cases h0 : x ∈ ctx.U5 c0
          · exact mem_union_left _ h0
          · have hxX : x ∈ X := mem_sdiff.mpr ⟨h1, h0⟩
            rw [← hUl_sdiff_eq] at hxX
            exact mem_union_right _ (mem_sdiff.mp hxX).1
      · intro hx; rcases mem_union.mp hx with h0 | hl
        · exact mem_union_left _ h0
        · exact hUl_sub_U01 hl
    have hbnU1 : b ∉ ctx.U5 c1 := fun h => hbX (mem_sdiff.mpr ⟨h, hbw0.1⟩)
    have hbnUl : b ∉ ctx.U5 c_lo := fun h => (mem_union.mp (hUl_sub_U01 h)).elim hbw0.1 hbnU1
    have hzw_lo : ctx.isWeakM5 tight2 M5 z c_lo := hz_r1.resolve_left hznUl
    have hbw_lo : ctx.isWeakM5 tight2 M5 b c_lo := hb_r1.resolve_left hbnUl
    -- Step 4: V5 = univ \ (U0 ∪ U1) (size 5), S01l = sOf c0 ∪ sOf c1 ∪ sOf c_lo (size 7), W6 = sOf c2' ∪ sOf c3' ∪ Out (size 6)!
    let V5 := univ \ (ctx.U5 c0 ∪ ctx.U5 c1)
    have hV5_card : V5.card = 5 := by
      have hcomp := ctx.card_compl_U5_union hc01
      have h1 := card_sdiff_add_card_inter (ctx.U5 c1) (ctx.U5 c0)
      rw [hX2, ctx.card_U5 c1, inter_comm] at h1
      have hv0_in : ctx.v0 ∈ ctx.U5 c0 ∩ ctx.U5 c1 := mem_inter.mpr ⟨ctx.v0_mem_U5 c0, ctx.v0_mem_U5 c1⟩
      have h2 : ((ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0).card = 3 := by
        rw [card_erase_of_mem hv0_in]; omega
      dsimp only [V5]; omega
    have hU01_card : (ctx.U5 c0 ∪ ctx.U5 c1).card = 8 := by
      have h := card_sdiff_add_card_eq_card (subset_univ (ctx.U5 c0 ∪ ctx.U5 c1))
      rw [card_univ, Fintype.card_fin] at h; dsimp only [V5] at hV5_card; omega
    let C3 : Finset (Fin 5) := {c0, c1, c_lo}
    have hC3_card : C3.card = 3 := by
      dsimp only [C3]; rw [card_insert_of_notMem (by simp [hc01, hc0l]), card_pair hc1l]
    have hrem_card : (univ \ C3).card = 2 := by
      have h := card_sdiff_add_card_eq_card (subset_univ C3)
      rw [card_univ, Fintype.card_fin, hC3_card] at h; omega
    obtain ⟨c2, c3, hc23, hrem_eq⟩ := card_eq_two.mp hrem_card
    have hc2_nC3 : c2 ∉ C3 := (mem_sdiff.mp (hrem_eq.symm ▸ mem_insert_self _ _)).2
    have hc3_nC3 : c3 ∉ C3 := (mem_sdiff.mp (hrem_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2
    have hc2_ne0 : c2 ≠ c0 := fun h => hc2_nC3 (by simp [C3, h])
    have hc2_ne1 : c2 ≠ c1 := fun h => hc2_nC3 (by simp [C3, h])
    have hc2_nel : c2 ≠ c_lo := fun h => hc2_nC3 (by simp [C3, h])
    have hc3_ne0 : c3 ≠ c0 := fun h => hc3_nC3 (by simp [C3, h])
    have hc3_ne1 : c3 ≠ c1 := fun h => hc3_nC3 (by simp [C3, h])
    have hc3_nel : c3 ≠ c_lo := fun h => hc3_nC3 (by simp [C3, h])
    have hall_c : ∀ k : Fin 5, k = c0 ∨ k = c1 ∨ k = c_lo ∨ k = c2 ∨ k = c3 := fun k => by
      by_cases hk : k ∈ C3
      · simp only [C3, mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · have hk' : k ∈ univ \ C3 := mem_sdiff.mpr ⟨mem_univ _, hk⟩
        rw [hrem_eq] at hk'; rcases mem_insert.mp hk' with rfl | hk'
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_singleton.mp hk'))))
    let W6 := (ctx.sOf c2).erase ctx.v0 ∪ (ctx.sOf c3).erase ctx.v0 ∪ ctx.Out
    have hV5_sub_W6 : V5 ⊆ W6 := fun x hx => by
      have hxnU01 := (mem_sdiff.mp hx).2
      have hx0 : x ≠ ctx.v0 := fun h => hxnU01 (mem_union_left _ (h ▸ ctx.v0_mem_U5 c0))
      by_cases hxV : x ∈ ctx.Vstar
      · obtain ⟨k, _, hxk⟩ := mem_biUnion.mp hxV
        rcases hall_c k with rfl | rfl | rfl | rfl | rfl
        · exact absurd (mem_union_left _ (mem_union_left _ (mem_erase.mp hxk).2)) hxnU01
        · exact absurd (mem_union_right _ (mem_union_left _ (mem_erase.mp hxk).2)) hxnU01
        · exact absurd (hUl_sub_U01 (mem_union_left _ (mem_erase.mp hxk).2)) hxnU01
        · exact mem_union_left _ (mem_union_left _ hxk)
        · exact mem_union_left _ (mem_union_right _ hxk)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hx0, mem_univ _⟩, hxV⟩)
    have hW6_card : W6.card = 6 := by
      have hd1 : Disjoint ((ctx.sOf c2).erase ctx.v0) ((ctx.sOf c3).erase ctx.v0) := ctx.star_disj hc23
      have hd2 : Disjoint ((ctx.sOf c2).erase ctx.v0 ∪ (ctx.sOf c3).erase ctx.v0) ctx.Out :=
        disjoint_left.mpr fun x hx hxO => by
          rcases mem_union.mp hx with h2 | h3
          · exact (mem_sdiff.mp hxO).2 (mem_biUnion.mpr ⟨c2, mem_univ _, h2⟩)
          · exact (mem_sdiff.mp hxO).2 (mem_biUnion.mpr ⟨c3, mem_univ _, h3⟩)
      dsimp only [W6]
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1,
        card_erase_of_mem (ctx.hsOf_v0 c2), card_erase_of_mem (ctx.hsOf_v0 c3),
        ctx.card3 (ctx.hsOf_mem c2), ctx.card3 (ctx.hsOf_mem c3), ctx.card_Out]
    have hW6_sdiff_card : (W6 \ V5).card = 1 := by
      have h := card_sdiff_add_card_eq_card hV5_sub_W6
      rw [hW6_card, hV5_card] at h; omega
    obtain ⟨ustar, hustar_eq⟩ := card_eq_one.mp hW6_sdiff_card
    have hustar_in : ustar ∈ W6 \ V5 := hustar_eq.symm ▸ mem_singleton_self ustar
    have hustar_W6 : ustar ∈ W6 := (mem_sdiff.mp hustar_in).1
    have hustar_U01 : ustar ∈ ctx.U5 c0 ∪ ctx.U5 c1 := by
      by_contra hn; exact (mem_sdiff.mp hustar_in).2 (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
    have hV5_eq_er : V5 = W6.erase ustar := by
      ext x; simp only [mem_erase]; constructor
      · intro hx; exact ⟨fun h => (mem_sdiff.mp hustar_in).2 (h ▸ hx), hV5_sub_W6 hx⟩
      · rintro ⟨hxne, hxW6⟩
        by_contra hxnV5
        have hx1 : x ∈ W6 \ V5 := mem_sdiff.mpr ⟨hxW6, hxnV5⟩
        rw [hustar_eq] at hx1; exact hxne (mem_singleton.mp hx1)
    -- Any non-star triple containing a vertex of {z, a, b} is a subset of V5!
    have htri_sub_V5 : ∀ (u : Fin 13), u ∈ ({z, a, b} : Finset (Fin 13)) →
        ∀ (t : Finset (Fin 13)), t ∈ ctx.L3 → ctx.v0 ∉ t → u ∈ t → t ⊆ V5 := fun u hu t htL htnv0 hut x hx => by
      have hx0 : x ≠ ctx.v0 := fun h => htnv0 (h ▸ hx)
      refine mem_sdiff.mpr ⟨mem_univ _, fun hxU => ?_⟩
      rw [hU01_eq_U0l] at hxU
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · rcases mem_union.mp hxU with h0 | hl
        · exact disjoint_left.mp (ctx.weak_triple_disj htL hut hz0 hzw0) (mem_erase.mpr ⟨hx0, hx⟩) h0
        · exact disjoint_left.mp (ctx.weak_triple_disj htL hut hz0 hzw_lo) (mem_erase.mpr ⟨hx0, hx⟩) hl
      · rcases mem_union.mp hxU with h0 | hl
        · exact disjoint_left.mp (ctx.weak_triple_disj htL hut ha0 haw0) (mem_erase.mpr ⟨hx0, hx⟩) h0
        · exact disjoint_left.mp (ctx.weak_triple_disj htL hut ha0 haw_lo) (mem_erase.mpr ⟨hx0, hx⟩) hl
      · rcases mem_union.mp hxU with h0 | hl
        · exact disjoint_left.mp (ctx.weak_triple_disj htL hut hb0 hbw0) (mem_erase.mpr ⟨hx0, hx⟩) h0
        · exact disjoint_left.mp (ctx.weak_triple_disj htL hut hb0 hbw_lo) (mem_erase.mpr ⟨hx0, hx⟩) hl
    -- Every t ∈ Tin is one of bOf c2, bOf c3, b5a, b5b!
    let Tin := ctx.L3.filter fun t => t ⊆ V5
    have hTin_mem : ∀ t ∈ Tin, t = ctx.bOf c2 ∨ t = ctx.bOf c3 ∨ t = ctx.b5a ∨ t = ctx.b5b := fun t ht => by
      have htL := (mem_filter.mp ht).1
      have htV5 := (mem_filter.mp ht).2
      have htnv0 : ctx.v0 ∉ t := fun hv0 => (mem_sdiff.mp (htV5 hv0)).2 (mem_union_left _ (ctx.v0_mem_U5 c0))
      rcases ctx.hL3_eq t htL with ⟨k, rfl | rfl⟩ | rfl | rfl
      · exact absurd (ctx.hsOf_v0 k) htnv0
      · rcases hall_c k with hk | hk | hk | hk | hk
        · obtain ⟨x, hx⟩ := card_pos.mp (by rw [ctx.card3 (ctx.hbOf_mem c0)]; omega : 0 < (ctx.bOf c0).card)
          exact absurd (mem_union_left _ (mem_union_right _ hx)) (mem_sdiff.mp (htV5 (hk ▸ hx))).2
        · obtain ⟨x, hx⟩ := card_pos.mp (by rw [ctx.card3 (ctx.hbOf_mem c1)]; omega : 0 < (ctx.bOf c1).card)
          exact absurd (mem_union_right _ (mem_union_right _ hx)) (mem_sdiff.mp (htV5 (hk ▸ hx))).2
        · obtain ⟨x, hx⟩ := card_pos.mp (by rw [ctx.card3 (ctx.hbOf_mem c_lo)]; omega : 0 < (ctx.bOf c_lo).card)
          exact absurd (hUl_sub_U01 (mem_union_right _ hx)) (mem_sdiff.mp (htV5 (hk ▸ hx))).2
        · exact Or.inl (congrArg ctx.bOf hk)
        · exact Or.inr (Or.inl (congrArg ctx.bOf hk))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hTin_le2 : Tin.card ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ Tin.card := by omega
      obtain ⟨t1, ht1⟩ := card_pos.mp (by omega : 0 < Tin.card)
      have h2' : 2 ≤ (Tin.erase t1).card := by rw [card_erase_of_mem ht1]; omega
      obtain ⟨t2, ht2⟩ := card_pos.mp (by omega : 0 < (Tin.erase t1).card)
      have h1' : 1 ≤ ((Tin.erase t1).erase t2).card := by rw [card_erase_of_mem ht2]; omega
      obtain ⟨t3, ht3⟩ := card_pos.mp h1'
      have ht2_in := (mem_erase.mp ht2).2
      have ht3_in := (mem_erase.mp (mem_erase.mp ht3).2).2
      exact ctx.at_most_two_triples_in_5 (by omega : V5.card ≤ 5)
        (mem_filter.mp ht1).1 (mem_filter.mp ht2_in).1 (mem_filter.mp ht3_in).1
        (mem_filter.mp ht1).2 (mem_filter.mp ht2_in).2 (mem_filter.mp ht3_in).2
        (mem_erase.mp ht2).1.symm (mem_erase.mp (mem_erase.mp ht3).2).1.symm (mem_erase.mp ht3).1.symm
    have hV5_tri_bound : ∀ (t : Finset (Fin 13)), t ∈ Tin →
        (t ∩ (ctx.sOf c2).erase ctx.v0).card ≤ 1 ∧ (t ∩ (ctx.sOf c3).erase ctx.v0).card ≤ 1 := fun t ht => by
      have htL := (mem_filter.mp ht).1
      have htnv0 : ctx.v0 ∉ t := fun hv0 => (mem_sdiff.mp ((mem_filter.mp ht).2 hv0)).2 (mem_union_left _ (ctx.v0_mem_U5 c0))
      have hne2 : t ≠ ctx.sOf c2 := fun h => htnv0 (h ▸ ctx.hsOf_v0 c2)
      have hne3 : t ≠ ctx.sOf c3 := fun h => htnv0 (h ▸ ctx.hsOf_v0 c3)
      exact ⟨(card_le_card (inter_subset_inter_left (erase_subset _ _))).trans (ctx.hlin3 htL (ctx.hsOf_mem c2) hne2),
             (card_le_card (inter_subset_inter_left (erase_subset _ _))).trans (ctx.hlin3 htL (ctx.hsOf_mem c3) hne3)⟩
    have hzV5 : z ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hzw0.1 hzw1.1⟩
    have haV5 : a ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim haw0.1 (fun h1 => haX (mem_sdiff.mpr ⟨h1, haw0.1⟩))⟩
    have hbV5 : b ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hbw0.1 hbnU1⟩
    -- Split: Tin.card = 2 vs Tin.card ≤ 1!
    by_cases hTin2 : Tin.card = 2
    · obtain ⟨t1, t2, ht12, hTin_eq⟩ := card_eq_two.mp hTin2
      have ht1 : t1 ∈ Tin := hTin_eq.symm ▸ mem_insert_self _ _
      have ht2 : t2 ∈ Tin := hTin_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      -- ustar ∉ Out (else |V5 ∩ Out| = 1 forces both t1, t2 ∈ {b5a, b5b} containing the same vertex o, impossible!)
      have hustar_nO : ustar ∉ ctx.Out := fun huO => by
        have hO1 : (ctx.Out.erase ustar).card = 1 := by rw [card_erase_of_mem huO, ctx.card_Out]
        obtain ⟨o, ho_eq⟩ := card_eq_one.mp hO1
        have hforce_b5 : ∀ t ∈ Tin, o ∈ t ∧ (t = ctx.b5a ∨ t = ctx.b5b) := fun t ht => by
          have htL := (mem_filter.mp ht).1
          have htV5 := (mem_filter.mp ht).2
          have ht_sub : t ⊆ (t ∩ (ctx.sOf c2).erase ctx.v0) ∪ (t ∩ (ctx.sOf c3).erase ctx.v0) ∪ (t ∩ {o}) := fun x hx => by
            have hxW : x ∈ W6.erase ustar := hV5_eq_er ▸ htV5 hx
            have hxne := (mem_erase.mp hxW).1
            have hxW6 := (mem_erase.mp hxW).2
            rcases mem_union.mp hxW6 with h23 | hxO
            · rcases mem_union.mp h23 with h2 | h3
              · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx, h2⟩))
              · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx, h3⟩))
            · have : x ∈ ctx.Out.erase ustar := mem_erase.mpr ⟨hxne, hxO⟩
              rw [ho_eq] at this
              exact mem_union_right _ (mem_inter.mpr ⟨hx, this⟩)
          have hle := (card_le_card ht_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
          have h23 := hV5_tri_bound t ht
          have ho_le : (t ∩ ({o} : Finset (Fin 13))).card ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
          rw [ctx.card3 htL] at hle
          have hc2 : (t ∩ (ctx.sOf c2).erase ctx.v0).card = 1 := by omega
          have hc3 : (t ∩ (ctx.sOf c3).erase ctx.v0).card = 1 := by omega
          have hco : (t ∩ ({o} : Finset (Fin 13))).card = 1 := by omega
          obtain ⟨x2, hx2⟩ := card_pos.mp (by omega : 0 < (t ∩ (ctx.sOf c2).erase ctx.v0).card)
          obtain ⟨x3, hx3⟩ := card_pos.mp (by omega : 0 < (t ∩ (ctx.sOf c3).erase ctx.v0).card)
          obtain ⟨xo, hxo⟩ := card_pos.mp (by omega : 0 < (t ∩ ({o} : Finset (Fin 13))).card)
          have ho_in : o ∈ t := (mem_singleton.mp (mem_inter.mp hxo).2) ▸ (mem_inter.mp hxo).1
          have hb5 : t = ctx.b5a ∨ t = ctx.b5b := by
            rcases hTin_mem t ht with rfl | rfl | rfl | rfl
            · exact absurd (mem_inter.mp hx2).1 (disjoint_left.mp (ctx.disj_sOf_bOf c2) (mem_erase.mp (mem_inter.mp hx2).2).2)
            · exact absurd (mem_inter.mp hx3).1 (disjoint_left.mp (ctx.disj_sOf_bOf c3) (mem_erase.mp (mem_inter.mp hx3).2).2)
            · exact Or.inl rfl
            · exact Or.inr rfl
          exact ⟨ho_in, hb5⟩
        obtain ⟨ho1, hb1⟩ := hforce_b5 t1 ht1
        obtain ⟨ho2, hb2⟩ := hforce_b5 t2 ht2
        rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl
        · exact ht12 rfl
        · exact disjoint_left.mp ctx.disj_b5 ho1 ho2
        · exact disjoint_left.mp ctx.disj_b5 ho2 ho1
        · exact ht12 rfl
      -- Symmetric helper when ustar ∈ (sOf k2).erase v0 (with {k2, k3} = {c2, c3})!
      have kill_star_u : ∀ (k2 k3 : Fin 5), k2 ≠ k3 →
          (k2 = c2 ∧ k3 = c3 ∨ k2 = c3 ∧ k3 = c2) →
          ustar ∈ (ctx.sOf k2).erase ctx.v0 → False := by
        intro k2 k3 hk23 hk_pair hu_k2
        have hW6_eq : W6 = (ctx.sOf k2).erase ctx.v0 ∪ (ctx.sOf k3).erase ctx.v0 ∪ ctx.Out := by
          rcases hk_pair with ⟨hk2, hk3⟩ | ⟨hk2, hk3⟩
          · rw [hk2, hk3]
          · rw [hk2, hk3]; dsimp only [W6]; rw [union_comm ((ctx.sOf c2).erase ctx.v0)]
        have hk2_1 : (((ctx.sOf k2).erase ctx.v0).erase ustar).card = 1 := by
          rw [card_erase_of_mem hu_k2, card_erase_of_mem (ctx.hsOf_v0 k2), ctx.card3 (ctx.hsOf_mem k2)]
        obtain ⟨w2, hw2_eq⟩ := card_eq_one.mp hk2_1
        have hw2_in : w2 ∈ ((ctx.sOf k2).erase ctx.v0).erase ustar := hw2_eq.symm ▸ mem_singleton_self w2
        have hw2_ne_u : w2 ≠ ustar := (mem_erase.mp hw2_in).1
        have hw2_sk2 : w2 ∈ (ctx.sOf k2).erase ctx.v0 := (mem_erase.mp hw2_in).2
        have hw2_V5 : w2 ∈ V5 := hV5_eq_er.symm ▸ mem_erase.mpr ⟨hw2_ne_u, hW6_eq.symm ▸ mem_union_left _ (mem_union_left _ hw2_sk2)⟩
        have hOut_V5 : ctx.Out ⊆ V5 := fun x hx =>
          hV5_eq_er.symm ▸ mem_erase.mpr ⟨fun h => hustar_nO (h ▸ hx), hW6_eq.symm ▸ mem_union_right _ hx⟩
        have hsk3_V5 : (ctx.sOf k3).erase ctx.v0 ⊆ V5 := fun x hx =>
          hV5_eq_er.symm ▸ mem_erase.mpr ⟨fun h => disjoint_left.mp (ctx.star_disj hk23) (h ▸ hu_k2) hx,
            hW6_eq.symm ▸ mem_union_left _ (mem_union_right _ hx)⟩
        have hV5_decomp : V5 = insert w2 ((ctx.sOf k3).erase ctx.v0 ∪ ctx.Out) := by
          ext x; constructor
          · intro hx
            have hxW : x ∈ W6.erase ustar := hV5_eq_er ▸ hx
            have hxne := (mem_erase.mp hxW).1
            have hxW6 : x ∈ (ctx.sOf k2).erase ctx.v0 ∪ (ctx.sOf k3).erase ctx.v0 ∪ ctx.Out := hW6_eq ▸ (mem_erase.mp hxW).2
            rcases mem_union.mp hxW6 with h23 | hxO
            · rcases mem_union.mp h23 with h2 | h3
              · have : x ∈ ((ctx.sOf k2).erase ctx.v0).erase ustar := mem_erase.mpr ⟨hxne, h2⟩
                rw [hw2_eq] at this; exact (mem_singleton.mp this) ▸ mem_insert_self _ _
              · exact mem_insert_of_mem (mem_union_left _ h3)
            · exact mem_insert_of_mem (mem_union_right _ hxO)
          · intro hx; rcases mem_insert.mp hx with rfl | hx
            · exact hw2_V5
            · rcases mem_union.mp hx with h3 | hO; exact hsk3_V5 h3; exact hOut_V5 hO
        -- w2 ∉ {z, a, b} (since ustar ∈ (sOf k2).erase v0 ∩ (U0 ∪ U1) = (sOf k2).erase v0 ∩ (U0 ∪ U_lo))!
        have hw2_not_zab : w2 ≠ z ∧ w2 ≠ a ∧ w2 ≠ b := by
          have hu_in0l : ustar ∈ ctx.U5 c0 ∪ ctx.U5 c_lo := hU01_eq_U0l ▸ hustar_U01
          have kill_w2 : ∀ (u : Fin 13), ctx.isWeakM5 tight2 M5 u c0 → ctx.isWeakM5 tight2 M5 u c_lo → w2 ≠ u :=
            fun u hu0 hul h => by
              have hu_nv0 : u ≠ ctx.v0 := fun h0 => hu0.1 (h0 ▸ ctx.v0_mem_U5 c0)
              have hu_sk : u ∈ ctx.sOf k2 := h ▸ (mem_erase.mp hw2_sk2).2
              rcases mem_union.mp hu_in0l with h0 | hl
              · exact disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem k2) hu_sk hu_nv0 hu0) hu_k2 h0
              · exact disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem k2) hu_sk hu_nv0 hul) hu_k2 hl
          exact ⟨kill_w2 z hzw0 hzw_lo, kill_w2 a haw0 haw_lo, kill_w2 b hbw0 hbw_lo⟩
        -- Every t ∈ Tin with ¬ Out ⊆ t must be in {b5a, b5b} with w2 ∈ t, |t ∩ Out| = 1, |t ∩ sOf k3| = 1!
        have hnotO_props : ∀ t ∈ Tin, ¬ ctx.Out ⊆ t →
            w2 ∈ t ∧ (t = ctx.b5a ∨ t = ctx.b5b) ∧
            (t ∩ ctx.Out).card = 1 ∧ (t ∩ (ctx.sOf k3).erase ctx.v0).card = 1 := fun t ht hnoO => by
          have htL := (mem_filter.mp ht).1
          have htV5 := (mem_filter.mp ht).2
          have ht_O_le1 : (t ∩ ctx.Out).card ≤ 1 := by
            by_contra hgt
            have hge2 : 2 ≤ (t ∩ ctx.Out).card := by omega
            have heq : t ∩ ctx.Out = ctx.Out := eq_of_subset_of_card_le inter_subset_right (by rw [ctx.card_Out]; exact hge2)
            exact hnoO (heq ▸ inter_subset_left)
          have ht_k3_le1 : (t ∩ (ctx.sOf k3).erase ctx.v0).card ≤ 1 := by
            rcases hk_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact (hV5_tri_bound t ht).2
            · exact (hV5_tri_bound t ht).1
          have ht_sub : t ⊆ (t ∩ {w2}) ∪ (t ∩ (ctx.sOf k3).erase ctx.v0) ∪ (t ∩ ctx.Out) := fun x hx => by
            have hx5 := hV5_decomp ▸ htV5 hx
            rcases mem_insert.mp hx5 with rfl | hx5
            · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx, mem_singleton_self _⟩))
            · rcases mem_union.mp hx5 with h3 | hO
              · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx, h3⟩))
              · exact mem_union_right _ (mem_inter.mpr ⟨hx, hO⟩)
          have hle := (card_le_card ht_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
          have hw_le : (t ∩ ({w2} : Finset (Fin 13))).card ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
          rw [ctx.card3 htL] at hle
          have hcw : (t ∩ ({w2} : Finset (Fin 13))).card = 1 := by omega
          have hck3 : (t ∩ (ctx.sOf k3).erase ctx.v0).card = 1 := by omega
          have hcO : (t ∩ ctx.Out).card = 1 := by omega
          obtain ⟨xw, hxw⟩ := card_pos.mp (by omega : 0 < (t ∩ ({w2} : Finset (Fin 13))).card)
          have hw2_t : w2 ∈ t := (mem_singleton.mp (mem_inter.mp hxw).2) ▸ (mem_inter.mp hxw).1
          obtain ⟨x3, hx3⟩ := card_pos.mp (by omega : 0 < (t ∩ (ctx.sOf k3).erase ctx.v0).card)
          have hb5 : t = ctx.b5a ∨ t = ctx.b5b := by
            rcases hTin_mem t ht with rfl | rfl | rfl | rfl
            · rcases hk_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact absurd hw2_t (disjoint_left.mp (ctx.disj_sOf_bOf k2) (mem_erase.mp hw2_sk2).2)
              · exact absurd (mem_inter.mp hx3).1 (disjoint_left.mp (ctx.disj_sOf_bOf k3) (mem_erase.mp (mem_inter.mp hx3).2).2)
            · rcases hk_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact absurd (mem_inter.mp hx3).1 (disjoint_left.mp (ctx.disj_sOf_bOf k3) (mem_erase.mp (mem_inter.mp hx3).2).2)
              · exact absurd hw2_t (disjoint_left.mp (ctx.disj_sOf_bOf k2) (mem_erase.mp hw2_sk2).2)
            · exact Or.inl rfl
            · exact Or.inr rfl
          exact ⟨hw2_t, hb5, hcO, hck3⟩
        -- Between t1 and t2, exactly one contains Out and the other does not!
        have hnot_both_O : ¬ (ctx.Out ⊆ t1 ∧ ctx.Out ⊆ t2) := fun ⟨h1, h2⟩ => by
          have := (card_le_card (subset_inter h1 h2)).trans
            (ctx.hlin3 (mem_filter.mp ht1).1 (mem_filter.mp ht2).1 ht12)
          rw [ctx.card_Out] at this; omega
        have hnot_both_nO : ¬ (¬ ctx.Out ⊆ t1 ∧ ¬ ctx.Out ⊆ t2) := fun ⟨h1, h2⟩ => by
          obtain ⟨hw1, hb1, _, _⟩ := hnotO_props t1 ht1 h1
          obtain ⟨hw2', hb2, _, _⟩ := hnotO_props t2 ht2 h2
          rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl
          · exact ht12 rfl
          · exact disjoint_left.mp ctx.disj_b5 hw1 hw2'
          · exact disjoint_left.mp ctx.disj_b5 hw2' hw1
          · exact ht12 rfl
        have kill_pair : ∀ (ta tb : Finset (Fin 13)),
            ta ∈ Tin → tb ∈ Tin → ta ≠ tb → Tin = {ta, tb} →
            ctx.Out ⊆ ta → ¬ ctx.Out ⊆ tb → False := by
          intro ta tb hta htb htab hTin_ab hO_ta hnoO_tb
          obtain ⟨hw2_tb, hb5_tb, hcO_tb, hck3_tb⟩ := hnotO_props tb htb hnoO_tb
          obtain ⟨o1, ho1_eq⟩ := card_eq_one.mp hcO_tb
          obtain ⟨s3b, hs3b_eq⟩ := card_eq_one.mp hck3_tb
          have ho1_in : o1 ∈ tb ∩ ctx.Out := ho1_eq.symm ▸ mem_singleton_self o1
          have ho1_tb : o1 ∈ tb := (mem_inter.mp ho1_in).1
          have ho1_O : o1 ∈ ctx.Out := (mem_inter.mp ho1_in).2
          have hs3b_in : s3b ∈ tb ∩ (ctx.sOf k3).erase ctx.v0 := hs3b_eq.symm ▸ mem_singleton_self s3b
          have hs3b_tb : s3b ∈ tb := (mem_inter.mp hs3b_in).1
          have hs3b_sk3 : s3b ∈ (ctx.sOf k3).erase ctx.v0 := (mem_inter.mp hs3b_in).2
          have ho2_1 : (ctx.Out.erase o1).card = 1 := by rw [card_erase_of_mem ho1_O, ctx.card_Out]
          obtain ⟨o2, ho2_eq⟩ := card_eq_one.mp ho2_1
          have ho2_in : o2 ∈ ctx.Out.erase o1 := ho2_eq.symm ▸ mem_singleton_self o2
          have ho2_ne_o1 : o2 ≠ o1 := (mem_erase.mp ho2_in).1
          have ho2_O : o2 ∈ ctx.Out := (mem_erase.mp ho2_in).2
          have hs3a_1 : (((ctx.sOf k3).erase ctx.v0).erase s3b).card = 1 := by
            rw [card_erase_of_mem hs3b_sk3, card_erase_of_mem (ctx.hsOf_v0 k3), ctx.card3 (ctx.hsOf_mem k3)]
          obtain ⟨s3a, hs3a_eq⟩ := card_eq_one.mp hs3a_1
          have hs3a_in : s3a ∈ ((ctx.sOf k3).erase ctx.v0).erase s3b := hs3a_eq.symm ▸ mem_singleton_self s3a
          have hs3a_ne_b : s3a ≠ s3b := (mem_erase.mp hs3a_in).1
          have hs3a_sk3 : s3a ∈ (ctx.sOf k3).erase ctx.v0 := (mem_erase.mp hs3a_in).2
          have hOut_eq : ctx.Out = {o1, o2} := (eq_of_subset_of_card_le
            (fun x hx => by rcases mem_insert.mp hx with rfl | hx; exact ho1_O; rw [mem_singleton.mp hx]; exact ho2_O)
            (by rw [card_pair ho2_ne_o1.symm, ctx.card_Out])).symm
          have hsk3_eq : (ctx.sOf k3).erase ctx.v0 = {s3a, s3b} := (eq_of_subset_of_card_le
            (fun x hx => by rcases mem_insert.mp hx with rfl | hx; exact hs3a_sk3; rw [mem_singleton.mp hx]; exact hs3b_sk3)
            (by rw [card_pair hs3a_ne_b, card_erase_of_mem (ctx.hsOf_v0 k3), ctx.card3 (ctx.hsOf_mem k3)])).symm
          have htb_sub_Ul : tb ⊆ ctx.Ulast := by
            rcases hb5_tb with rfl | rfl; exact subset_union_left; exact subset_union_right
          have htb_eq : tb = {o1, w2, s3b} := (eq_of_subset_of_card_le
            (fun x hx => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl; exact ho1_tb; exact hw2_tb; exact hs3b_tb)
            (by
              have hne1 : o1 ≠ w2 := fun h => (mem_sdiff.mp ho1_O).2 (mem_biUnion.mpr ⟨k2, mem_univ _, h ▸ hw2_sk2⟩)
              have hne2 : o1 ≠ s3b := fun h => (mem_sdiff.mp ho1_O).2 (mem_biUnion.mpr ⟨k3, mem_univ _, h ▸ hs3b_sk3⟩)
              have hne3 : w2 ≠ s3b := fun h => disjoint_left.mp (ctx.star_disj hk23) hw2_sk2 (h ▸ hs3b_sk3)
              rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3, ctx.card3 (mem_filter.mp htb).1])).symm
          -- w2 ∉ ta and s3b ∉ ta (else |ta ∩ tb| ≥ 2 since o1 ∈ ta ∩ tb!), so ta = {o1, o2, s3a}!
          have hw2_nta : w2 ∉ ta := fun h => by
            have hne : o1 ≠ w2 := fun h' => (mem_sdiff.mp ho1_O).2 (mem_biUnion.mpr ⟨k2, mem_univ _, h' ▸ hw2_sk2⟩)
            have h2 : ({o1, w2} : Finset (Fin 13)) ⊆ ta ∩ tb := fun x hx => by
              rcases mem_insert.mp hx with rfl | hx
              · exact mem_inter.mpr ⟨hO_ta ho1_O, ho1_tb⟩
              · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨h, hw2_tb⟩
            have := (card_le_card h2).trans (ctx.hlin3 (mem_filter.mp hta).1 (mem_filter.mp htb).1 htab)
            rw [card_pair hne] at this; omega
          have hs3b_nta : s3b ∉ ta := fun h => by
            have hne : o1 ≠ s3b := fun h' => (mem_sdiff.mp ho1_O).2 (mem_biUnion.mpr ⟨k3, mem_univ _, h' ▸ hs3b_sk3⟩)
            have h2 : ({o1, s3b} : Finset (Fin 13)) ⊆ ta ∩ tb := fun x hx => by
              rcases mem_insert.mp hx with rfl | hx
              · exact mem_inter.mpr ⟨hO_ta ho1_O, ho1_tb⟩
              · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨h, hs3b_tb⟩
            have := (card_le_card h2).trans (ctx.hlin3 (mem_filter.mp hta).1 (mem_filter.mp htb).1 htab)
            rw [card_pair hne] at this; omega
          have hta_eq : ta = {o1, o2, s3a} := by
            have hsub : ta ⊆ ({o1, o2, s3a} : Finset (Fin 13)) := fun x hx => by
              have hx5 := hV5_decomp ▸ (mem_filter.mp hta).2 hx
              rw [hsk3_eq, hOut_eq] at hx5
              simp only [mem_insert, mem_union, mem_singleton] at hx5
              rcases hx5 with rfl | (rfl | rfl) | (rfl | rfl)
              · exact absurd hx hw2_nta
              · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
              · exact absurd hx hs3b_nta
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem (mem_insert_self _ _)
            have hne1 : o1 ≠ s3a := fun h => (mem_sdiff.mp ho1_O).2 (mem_biUnion.mpr ⟨k3, mem_univ _, h ▸ hs3a_sk3⟩)
            have hne2 : o2 ≠ s3a := fun h => (mem_sdiff.mp ho2_O).2 (mem_biUnion.mpr ⟨k3, mem_univ _, h ▸ hs3a_sk3⟩)
            exact eq_of_subset_of_card_le hsub
              (by rw [card_insert_of_notMem (by simp [ho2_ne_o1.symm, hne1]), card_pair hne2, ctx.card3 (mem_filter.mp hta).1])
          -- Claim 1: o2 ∉ {z, a, b} (else o2 ∈ Z ⊆ VM5, yet all other V5 vertices are in tb ⊆ Ulast or N3 o2)!
          have ho2_not_zab : o2 ∉ ({z, a, b} : Finset (Fin 13)) := fun ho2_in' => by
            have ho2_0 : o2 ≠ ctx.v0 := (mem_erase.mp (mem_sdiff.mp ho2_O).1).1
            have ho2_ntb : o2 ∉ tb := by
              rw [htb_eq]; simp only [mem_insert, mem_singleton]; rintro (h | h | h)
              · exact ho2_ne_o1 h
              · exact (mem_sdiff.mp ho2_O).2 (mem_biUnion.mpr ⟨k2, mem_univ _, h ▸ hw2_sk2⟩)
              · exact (mem_sdiff.mp ho2_O).2 (mem_biUnion.mpr ⟨k3, mem_univ _, h ▸ hs3b_sk3⟩)
            have ho2_only_ta : ∀ t ∈ ctx.L3, o2 ∈ t → t = ta := fun t htL ho2t => by
              have htnv0 : ctx.v0 ∉ t := fun hv0 => by
                rcases ctx.hL3_eq t htL with ⟨k, rfl | rfl⟩ | rfl | rfl
                · exact (mem_sdiff.mp ho2_O).2 (mem_biUnion.mpr ⟨k, mem_univ _, mem_erase.mpr ⟨ho2_0, ho2t⟩⟩)
                · exact ctx.hbOf_nv0 k hv0
                · exact ctx.hb5a_nv0 hv0
                · exact ctx.hb5b_nv0 hv0
              have htTin : t ∈ Tin := mem_filter.mpr ⟨htL, htri_sub_V5 o2 ho2_in' t htL htnv0 ho2t⟩
              rw [hTin_ab] at htTin
              rcases mem_insert.mp htTin with rfl | htb'
              · rfl
              · exact absurd (mem_singleton.mp htb' ▸ ho2t) ho2_ntb
            have ho2_d3 : ctx.d3 o2 = 1 := by
              have heq : ctx.L3.filter (fun t => o2 ∈ t) = {ta} := by
                ext t; simp only [mem_filter, mem_singleton]
                exact ⟨fun ⟨htL, ho2t⟩ => ho2_only_ta t (mem_filter.mpr htL) ho2t,
                  fun h => h ▸ ⟨mem_filter.mp (mem_filter.mp hta).1, hO_ta ho2_O⟩⟩
              rw [d3, heq, card_singleton]
            have ho2_nUl : o2 ∉ ctx.Ulast := fun hUl => by
              have hta_nb5 : ta ≠ ctx.b5a ∧ ta ≠ ctx.b5b := by
                rcases hb5_tb with htb_a | htb_b
                · refine ⟨htb_a ▸ htab, fun h => disjoint_left.mp ctx.disj_b5 (htb_a ▸ ho1_tb) (h ▸ hO_ta ho1_O)⟩
                · refine ⟨fun h => disjoint_left.mp ctx.disj_b5 (h ▸ hO_ta ho1_O) (htb_b ▸ ho1_tb), htb_b ▸ htab⟩
              rcases mem_union.mp hUl with ha5 | hb5
              · exact hta_nb5.1 (ho2_only_ta ctx.b5a ctx.hb5a_mem ha5).symm
              · exact hta_nb5.2 (ho2_only_ta ctx.b5b ctx.hb5b_mem hb5).symm
            have ho2_M : o2 ∈ M5.biUnion id :=
              hZM (mem_filter.mpr ⟨ctx.mem_W5'_iff.mpr ⟨ho2_0, ho2_nUl⟩, by omega⟩)
            obtain ⟨mo, hmo_ne, hmoW, hmoM⟩ := ctx.exists_partner_of_mem_matching hM5 ho2_M
            have hmo_V5 : mo ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun hU => by
              rw [hU01_eq_U0l] at hU
              simp only [mem_insert, mem_singleton] at ho2_in'
              rcases ho2_in' with h | h | h
              · rcases mem_union.mp hU with h0 | hl
                · exact hzw0.2.2.2 ⟨({o2, mo} : Finset (Fin 13)), hmoM, h ▸ mem_insert_self _ _,
                    not_disjoint_iff.mpr ⟨mo, mem_insert_of_mem (mem_singleton_self _), h0⟩⟩
                · exact hzw_lo.2.2.2 ⟨({o2, mo} : Finset (Fin 13)), hmoM, h ▸ mem_insert_self _ _,
                    not_disjoint_iff.mpr ⟨mo, mem_insert_of_mem (mem_singleton_self _), hl⟩⟩
              · rcases mem_union.mp hU with h0 | hl
                · exact haw0.2.2.2 ⟨({o2, mo} : Finset (Fin 13)), hmoM, h ▸ mem_insert_self _ _,
                    not_disjoint_iff.mpr ⟨mo, mem_insert_of_mem (mem_singleton_self _), h0⟩⟩
                · exact haw_lo.2.2.2 ⟨({o2, mo} : Finset (Fin 13)), hmoM, h ▸ mem_insert_self _ _,
                    not_disjoint_iff.mpr ⟨mo, mem_insert_of_mem (mem_singleton_self _), hl⟩⟩
              · rcases mem_union.mp hU with h0 | hl
                · exact hbw0.2.2.2 ⟨({o2, mo} : Finset (Fin 13)), hmoM, h ▸ mem_insert_self _ _,
                    not_disjoint_iff.mpr ⟨mo, mem_insert_of_mem (mem_singleton_self _), h0⟩⟩
                · exact hbw_lo.2.2.2 ⟨({o2, mo} : Finset (Fin 13)), hmoM, h ▸ mem_insert_self _ _,
                    not_disjoint_iff.mpr ⟨mo, mem_insert_of_mem (mem_singleton_self _), hl⟩⟩⟩
            rw [hV5_decomp, hsk3_eq, hOut_eq] at hmo_V5
            simp only [mem_insert, mem_union, mem_singleton] at hmo_V5
            rcases hmo_V5 with rfl | (rfl | rfl) | (rfl | rfl)
            · exact (mem_sdiff.mp hmoW).2 (htb_sub_Ul hw2_tb)
            · exact ctx.not_subset_L3_of_mem_M5 hM5 hmoM (mem_filter.mp hta).1 hmo_ne
                (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
                (hO_ta ho2_O) (hta_eq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
            · exact (mem_sdiff.mp hmoW).2 (htb_sub_Ul hs3b_tb)
            · exact (mem_sdiff.mp hmoW).2 (htb_sub_Ul ho1_tb)
            · exact hmo_ne rfl
          -- Therefore {z, a, b} = {o1, s3a, s3b}, so at least one of s3a, s3b is in {a, b}!
          have hzab_eq : ({z, a, b} : Finset (Fin 13)) = {o1, s3a, s3b} := by
            have hsub : ({z, a, b} : Finset (Fin 13)) ⊆ {o1, s3a, s3b} := fun x hx => by
              have hx5 : x ∈ V5 := by
                simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl | rfl; exact hzV5; exact haV5; exact hbV5
              rw [hV5_decomp, hsk3_eq, hOut_eq] at hx5
              simp only [mem_insert, mem_union, mem_singleton] at hx5
              rcases hx5 with rfl | (rfl | rfl) | (rfl | rfl)
              · simp only [mem_insert, mem_singleton] at hx
                rcases hx with h | h | h
                · exact absurd h hw2_not_zab.1
                · exact absurd h hw2_not_zab.2.1
                · exact absurd h hw2_not_zab.2.2
              · exact mem_insert_of_mem (mem_insert_self _ _)
              · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
              · exact mem_insert_self _ _
              · exact absurd hx ho2_not_zab
            have hne1 : o1 ≠ s3a := fun h => (mem_sdiff.mp ho1_O).2 (mem_biUnion.mpr ⟨k3, mem_univ _, h ▸ hs3a_sk3⟩)
            have hne2 : o1 ≠ s3b := fun h => (mem_sdiff.mp ho1_O).2 (mem_biUnion.mpr ⟨k3, mem_univ _, h ▸ hs3b_sk3⟩)
            exact eq_of_subset_of_card_le hsub (by
              rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hs3a_ne_b,
                  card_insert_of_notMem (by simp [hza, hzb]), card_pair hab])
          have hs3_in_ab : s3a ∈ ({a, b} : Finset (Fin 13)) ∨ s3b ∈ ({a, b} : Finset (Fin 13)) := by
            by_contra hnone; push Not at hnone
            have h1 : s3a ∈ ({z, a, b} : Finset (Fin 13)) := hzab_eq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
            have h2 : s3b ∈ ({z, a, b} : Finset (Fin 13)) := hzab_eq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
            have h3 : s3a = z := (mem_insert.mp h1).resolve_right hnone.1
            have h4 : s3b = z := (mem_insert.mp h2).resolve_right hnone.2
            exact hs3a_ne_b (h3.trans h4.symm)
          -- Helper: if u ∈ {a, b} and y ∈ V5 \ {z, u} has y ∉ N3 u and {u, y} ∉ M5, then {u, y} ∈ E0 -> False!
          have kill_E0 : ∀ (u y : Fin 13), u ∈ ({a, b} : Finset (Fin 13)) → y ∈ V5 → y ≠ u → y ≠ z →
              y ∉ ctx.N3 u → ({u, y} : Finset (Fin 13)) ∉ M5 → False := fun u y hu hyV5 hyu hyz hynN hynM => by
            have hynU0 : y ∉ ctx.U5 c0 := fun h => (mem_sdiff.mp hyV5).2 (mem_union_left _ h)
            have hynX : y ∉ X := fun h => (mem_sdiff.mp hyV5).2 (mem_union_right _ (mem_sdiff.mp h).1)
            rcases mem_insert.mp hu with hua | hub
            · rw [hua] at hyu hynN hynM
              exact (ctx.not_mem_E0_imp_N3_or_M5 hyu.symm haw0.1 hynU0 (ha_nE y hyz hynX)).elim hynN hynM
            · rw [mem_singleton.mp hub] at hyu hynN hynM
              exact (ctx.not_mem_E0_imp_N3_or_M5 hyu.symm hbw0.1 hynU0 (hb_nE y hyz hynX)).elim hynN hynM
          rcases hs3_in_ab with hs3a_ab | hs3b_ab
          · -- s3a ∈ {a, b}: {s3a, w2} ∈ E0!
            have hs3a_zab : s3a ∈ ({z, a, b} : Finset (Fin 13)) := mem_insert_of_mem hs3a_ab
            have hw2_nN : w2 ∉ ctx.N3 s3a := fun hN => by
              obtain ⟨_, t, htL, hs3at, hw2t⟩ := (mem_filter.mp hN).2
              by_cases hv0t : ctx.v0 ∈ t
              · rcases ctx.hL3_eq t htL with ⟨k, rfl | rfl⟩ | rfl | rfl
                · have hk : k = k3 := by
                    by_contra hne
                    exact disjoint_left.mp (ctx.star_disj hne) (mem_erase.mpr ⟨(mem_erase.mp hs3a_sk3).1, hs3at⟩) hs3a_sk3
                  exact disjoint_left.mp (ctx.star_disj hk23) hw2_sk2 (hk ▸ mem_erase.mpr ⟨(mem_erase.mp hw2_sk2).1, hw2t⟩)
                · exact ctx.hbOf_nv0 k hv0t
                · exact ctx.hb5a_nv0 hv0t
                · exact ctx.hb5b_nv0 hv0t
              · have htTin : t ∈ Tin := mem_filter.mpr ⟨htL, htri_sub_V5 s3a hs3a_zab t htL hv0t hs3at⟩
                rw [hTin_ab] at htTin
                rcases mem_insert.mp htTin with rfl | htb'
                · exact hw2_nta hw2t
                · rw [mem_singleton.mp htb', htb_eq] at hs3at
                  simp only [mem_insert, mem_singleton] at hs3at
                  rcases hs3at with h | h | h
                  · exact (mem_sdiff.mp ho1_O).2 (mem_biUnion.mpr ⟨k3, mem_univ _, h ▸ hs3a_sk3⟩)
                  · exact disjoint_left.mp (ctx.star_disj hk23) (h ▸ hw2_sk2) hs3a_sk3
                  · exact hs3a_ne_b h
            have hw2_nM : ({s3a, w2} : Finset (Fin 13)) ∉ M5 := fun hM =>
              (mem_sdiff.mp ((ctx.mem_M5_props hM5 hM).2.2 (mem_insert_of_mem (mem_singleton_self _)))).2 (htb_sub_Ul hw2_tb)
            exact kill_E0 s3a w2 hs3a_ab hw2_V5
              (fun h => disjoint_left.mp (ctx.star_disj hk23) hw2_sk2 (h ▸ hs3a_sk3))
              hw2_not_zab.1 hw2_nN hw2_nM
          · -- s3b ∈ {a, b}: {s3b, o2} ∈ E0!
            have hs3b_zab : s3b ∈ ({z, a, b} : Finset (Fin 13)) := mem_insert_of_mem hs3b_ab
            have ho2_nN : o2 ∉ ctx.N3 s3b := fun hN => by
              obtain ⟨_, t, htL, hs3bt, ho2t⟩ := (mem_filter.mp hN).2
              by_cases hv0t : ctx.v0 ∈ t
              · rcases ctx.hL3_eq t htL with ⟨k, rfl | rfl⟩ | rfl | rfl
                · exact (mem_sdiff.mp ho2_O).2 (mem_biUnion.mpr ⟨k, mem_univ _,
                    mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp ho2_O).1).1, ho2t⟩⟩)
                · exact ctx.hbOf_nv0 k hv0t
                · exact ctx.hb5a_nv0 hv0t
                · exact ctx.hb5b_nv0 hv0t
              · have htTin : t ∈ Tin := mem_filter.mpr ⟨htL, htri_sub_V5 s3b hs3b_zab t htL hv0t hs3bt⟩
                rw [hTin_ab] at htTin
                rcases mem_insert.mp htTin with rfl | htb'
                · exact hs3b_nta hs3bt
                · rw [mem_singleton.mp htb', htb_eq] at ho2t
                  simp only [mem_insert, mem_singleton] at ho2t
                  rcases ho2t with h | h | h
                  · exact ho2_ne_o1 h
                  · exact (mem_sdiff.mp ho2_O).2 (mem_biUnion.mpr ⟨k2, mem_univ _, h ▸ hw2_sk2⟩)
                  · exact (mem_sdiff.mp ho2_O).2 (mem_biUnion.mpr ⟨k3, mem_univ _, h ▸ hs3b_sk3⟩)
            have ho2_nM : ({s3b, o2} : Finset (Fin 13)) ∉ M5 := fun hM =>
              (mem_sdiff.mp ((ctx.mem_M5_props hM5 hM).2.2 (mem_insert_self _ _))).2 (htb_sub_Ul hs3b_tb)
            exact kill_E0 s3b o2 hs3b_ab (hOut_V5 ho2_O)
              (fun h => (mem_sdiff.mp ho2_O).2 (mem_biUnion.mpr ⟨k3, mem_univ _, h ▸ hs3b_sk3⟩))
              (fun h => ho2_not_zab (h ▸ mem_insert_self _ _)) ho2_nN ho2_nM
        by_cases h1O : ctx.Out ⊆ t1
        · exact kill_pair t1 t2 ht1 ht2 ht12 hTin_eq h1O (fun h2O => hnot_both_O ⟨h1O, h2O⟩)
        · have h2O : ctx.Out ⊆ t2 := by by_contra h2nO; exact hnot_both_nO ⟨h1O, h2nO⟩
          exact kill_pair t2 t1 ht2 ht1 ht12.symm (by rw [hTin_eq, pair_comm]) h2O h1O
      rcases mem_union.mp hustar_W6 with h23 | huO
      · rcases mem_union.mp h23 with hu2 | hu3
        · exact kill_star_u c2 c3 hc23 (Or.inl ⟨rfl, rfl⟩) hu2
        · exact kill_star_u c3 c2 hc23.symm (Or.inr ⟨rfl, rfl⟩) hu3
      · exact hustar_nO huO
    · -- Branch 1: Tin.card ≤ 1!
      have hTin_le1 : Tin.card ≤ 1 := by omega
      -- Partition V5 = {z, a, b} ∪ {r1, r2}!
      let T3 : Finset (Fin 13) := {z, a, b}
      have hT3_sub : T3 ⊆ V5 := fun x hx => by
        simp only [T3, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl; exact hzV5; exact haV5; exact hbV5
      have hT3_card : T3.card = 3 := by
        dsimp only [T3]; rw [card_insert_of_notMem (by simp [hza, hzb]), card_pair hab]
      let R := V5 \ T3
      have hR_card : R.card = 2 := by
        have h := card_sdiff_add_card_eq_card hT3_sub
        rw [hV5_card, hT3_card] at h; dsimp only [R]; omega
      obtain ⟨r1, r2, hr12, hReq⟩ := card_eq_two.mp hR_card
      have hr1R : r1 ∈ R := hReq.symm ▸ mem_insert_self _ _
      have hr2R : r2 ∈ R := hReq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      have hr1_ne_z : r1 ≠ z := fun h => (mem_sdiff.mp hr1R).2 (by simp [T3, h])
      have hr2_ne_z : r2 ≠ z := fun h => (mem_sdiff.mp hr2R).2 (by simp [T3, h])
      have hr1_ne_a : r1 ≠ a := fun h => (mem_sdiff.mp hr1R).2 (by simp [T3, h])
      have hr2_ne_a : r2 ≠ a := fun h => (mem_sdiff.mp hr2R).2 (by simp [T3, h])
      have hr1_ne_b : r1 ≠ b := fun h => (mem_sdiff.mp hr1R).2 (by simp [T3, h])
      have hr2_ne_b : r2 ≠ b := fun h => (mem_sdiff.mp hr2R).2 (by simp [T3, h])
      have hab_rel : b ∈ ctx.N3 a ∨ ({a, b} : Finset (Fin 13)) ∈ M5 :=
        ctx.not_mem_E0_imp_N3_or_M5 hab haw0.1 hbw0.1 hab_nE
      have hR_rel : ∀ u ∈ ({a, b} : Finset (Fin 13)),
          ∀ r ∈ R, r ∈ ctx.N3 u ∨ ({u, r} : Finset (Fin 13)) ∈ M5 := fun u hu r hr => by
        have hrV5 := (mem_sdiff.mp hr).1
        have hrn3 := (mem_sdiff.mp hr).2
        have hrnU0 : r ∉ ctx.U5 c0 := fun h => (mem_sdiff.mp hrV5).2 (mem_union_left _ h)
        have hrnX : r ∉ X := fun h => (mem_sdiff.mp hrV5).2 (mem_union_right _ (mem_sdiff.mp h).1)
        have hrz : r ≠ z := fun h => hrn3 (by simp [T3, h])
        rcases mem_insert.mp hu with hua | hub
        · rw [hua]
          have hur : a ≠ r := fun h => hrn3 (by simp [T3, h])
          exact ctx.not_mem_E0_imp_N3_or_M5 hur haw0.1 hrnU0 (ha_nE r hrz hrnX)
        · rw [mem_singleton.mp hub]
          have hur : b ≠ r := fun h => hrn3 (by simp [T3, h])
          exact ctx.not_mem_E0_imp_N3_or_M5 hur hbw0.1 hrnU0 (hb_nE r hrz hrnX)
      -- Each of a, b must belong to a non-star triple in Tin (since 3 verts of V5 \ {u, z} need ≥ 2 N3-neighbors)!
      have mem_Tin_of_ab : ∀ (u : Fin 13), u ∈ ({a, b} : Finset (Fin 13)) → ∃ t ∈ Tin, u ∈ t := fun u hu => by
        let S3 := (V5.erase z).erase u
        have hu_V5 : u ∈ V5 := by rcases mem_insert.mp hu with rfl | hu'; exact haV5; rw [mem_singleton.mp hu']; exact hbV5
        have huz : u ≠ z := by rcases mem_insert.mp hu with rfl | hu'; exact hza.symm; rw [mem_singleton.mp hu']; exact hzb.symm
        have hS3_card : S3.card = 3 := by
          dsimp only [S3]; rw [card_erase_of_mem (mem_erase.mpr ⟨huz, hu_V5⟩), card_erase_of_mem hzV5, hV5_card]
        have hS3_rel : ∀ x ∈ S3, x ∈ ctx.N3 u ∨ ({u, x} : Finset (Fin 13)) ∈ M5 := fun x hx => by
          have hxu := (mem_erase.mp hx).1
          have hx_ez := (mem_erase.mp hx).2
          have hxz := (mem_erase.mp hx_ez).1
          have hxV5 := (mem_erase.mp hx_ez).2
          by_cases hxT : x ∈ T3
          · simp only [T3, mem_insert, mem_singleton] at hxT
            rcases mem_insert.mp hu with hua | hub
            · rw [hua] at hxu ⊢
              rcases hxT with rfl | rfl | rfl
              · exact absurd rfl hxz
              · exact absurd rfl hxu
              · exact hab_rel
            · rw [mem_singleton.mp hub] at hxu ⊢
              rcases hxT with hxz' | hxa' | hxb'
              · exact absurd hxz' hxz
              · rw [hxa']
                rcases hab_rel with hN | hM
                · obtain ⟨_, B, hBL, haB, hbB⟩ := (mem_filter.mp hN).2
                  exact Or.inl (mem_filter.mpr ⟨mem_univ _, hab, B, hBL, hbB, haB⟩)
                · exact Or.inr (pair_comm a b ▸ hM)
              · exact absurd hxb' hxu
          · exact hR_rel u hu x (mem_sdiff.mpr ⟨hxV5, hxT⟩)
        have hM_le1 : (S3.filter fun x => ({u, x} : Finset (Fin 13)) ∈ M5).card ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ (S3.filter fun x => ({u, x} : Finset (Fin 13)) ∈ M5).card := by omega
          obtain ⟨x1, hx1⟩ := card_pos.mp (by omega : 0 < (S3.filter fun x => ({u, x} : Finset (Fin 13)) ∈ M5).card)
          obtain ⟨x2, hx2⟩ := card_pos.mp (by rw [card_erase_of_mem hx1]; omega : 0 < ((S3.filter fun x => ({u, x} : Finset (Fin 13)) ∈ M5).erase x1).card)
          have hx21 : x2 ≠ x1 := (mem_erase.mp hx2).1
          have hx1M := (mem_filter.mp hx1).2
          have hx2M := (mem_filter.mp (mem_erase.mp hx2).2).2
          have hne : ({u, x1} : Finset (Fin 13)) ≠ {u, x2} := fun heq => by
            have : x1 ∈ ({u, x2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp this with h' | h'
            · exact (mem_erase.mp (mem_filter.mp hx1).1).1 h'
            · exact hx21 (mem_singleton.mp h').symm
          exact disjoint_left.mp (hM5.2 _ hx1M _ hx2M hne) (mem_insert_self _ _) (mem_insert_self _ _)
        have hN_ge2 : 2 ≤ (S3.filter fun x => x ∈ ctx.N3 u).card := by
          have hsub : S3 ⊆ (S3.filter fun x => x ∈ ctx.N3 u) ∪ (S3.filter fun x => ({u, x} : Finset (Fin 13)) ∈ M5) :=
            fun x hx => (hS3_rel x hx).elim
              (fun h => mem_union_left _ (mem_filter.mpr ⟨hx, h⟩))
              (fun h => mem_union_right _ (mem_filter.mpr ⟨hx, h⟩))
          have := (card_le_card hsub).trans (card_union_le _ _)
          omega
        -- At most 1 of those ≥ 2 N3-neighbors can come from a star sOf k (which has only 1 vertex ≠ v0, u)!
        by_contra hnoTin
        push Not at hnoTin
        have hstar_nb : ∀ x ∈ S3.filter fun x => x ∈ ctx.N3 u, ∃ k : Fin 5, u ∈ ctx.sOf k ∧ x ∈ ctx.sOf k := fun x hx => by
          obtain ⟨_, t, htL, hut, hxt⟩ := (mem_filter.mp (mem_filter.mp hx).2).2
          by_cases hv0t : ctx.v0 ∈ t
          · rcases ctx.hL3_eq t htL with ⟨k, rfl | rfl⟩ | rfl | rfl
            · exact ⟨k, hut, hxt⟩
            · exact absurd hv0t (ctx.hbOf_nv0 k)
            · exact absurd hv0t ctx.hb5a_nv0
            · exact absurd hv0t ctx.hb5b_nv0
          · exact absurd hut (hnoTin t (mem_filter.mpr ⟨htL, htri_sub_V5 u (mem_insert_of_mem hu) t htL hv0t hut⟩))
        obtain ⟨x1, hx1⟩ := card_pos.mp (by omega : 0 < (S3.filter fun x => x ∈ ctx.N3 u).card)
        obtain ⟨x2, hx2⟩ := card_pos.mp (by rw [card_erase_of_mem hx1]; omega : 0 < ((S3.filter fun x => x ∈ ctx.N3 u).erase x1).card)
        have hx21 : x2 ≠ x1 := (mem_erase.mp hx2).1
        obtain ⟨k1, huk1, hx1k1⟩ := hstar_nb x1 hx1
        obtain ⟨k2, huk2, hx2k2⟩ := hstar_nb x2 (mem_erase.mp hx2).2
        have hu0 : u ≠ ctx.v0 := by rcases mem_insert.mp hu with rfl | hu'; exact ha0; rw [mem_singleton.mp hu']; exact hb0
        have hk12 : k1 = k2 := by
          by_contra hne
          exact disjoint_left.mp (ctx.star_disj hne) (mem_erase.mpr ⟨hu0, huk1⟩) (mem_erase.mpr ⟨hu0, huk2⟩)
        have h4 : ({ctx.v0, u, x1, x2} : Finset (Fin 13)) ⊆ ctx.sOf k1 := fun y hy => by
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact ctx.hsOf_v0 k1
          · exact huk1
          · exact hx1k1
          · exact hk12 ▸ hx2k2
        have hx10 : x1 ≠ ctx.v0 := fun h => (mem_sdiff.mp (mem_erase.mp (mem_erase.mp (mem_filter.mp hx1).1).2).2).2
          (mem_union_left _ (h ▸ ctx.v0_mem_U5 c0))
        have hx20 : x2 ≠ ctx.v0 := fun h => (mem_sdiff.mp (mem_erase.mp (mem_erase.mp (mem_filter.mp (mem_erase.mp hx2).2).1).2).2).2
          (mem_union_left _ (h ▸ ctx.v0_mem_U5 c0))
        have hx1u : x1 ≠ u := (mem_erase.mp (mem_filter.mp hx1).1).1
        have hx2u : x2 ≠ u := (mem_erase.mp (mem_filter.mp (mem_erase.mp hx2).2).1).1
        have := card_le_card h4
        rw [card_insert_of_notMem (by simp [hu0.symm, hx10.symm, hx20.symm]),
            card_insert_of_notMem (by simp [hx1u.symm, hx2u.symm]),
            card_pair hx21.symm, ctx.card3 (ctx.hsOf_mem k1)] at this; omega
      obtain ⟨t1, ht1_Tin, ha_t1⟩ := mem_Tin_of_ab a (mem_insert_self _ _)
      obtain ⟨t2, ht2_Tin, hb_t2⟩ := mem_Tin_of_ab b (mem_insert_of_mem (mem_singleton_self _))
      have ht_eq : t1 = t2 := by
        by_contra hne
        have h2 : ({t1, t2} : Finset (Finset (Fin 13))) ⊆ Tin := fun t ht => by
          rcases mem_insert.mp ht with rfl | ht; exact ht1_Tin; rw [mem_singleton.mp ht]; exact ht2_Tin
        have := card_le_card h2; rw [card_pair hne] at this; omega
      have hb_t1 : b ∈ t1 := ht_eq ▸ hb_t2
      have ht1L : t1 ∈ ctx.L3 := (mem_filter.mp ht1_Tin).1
      have ht1V5 : t1 ⊆ V5 := (mem_filter.mp ht1_Tin).2
      have hTin_eq : Tin = {t1} := (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr ht1_Tin) (by rw [card_singleton]; exact hTin_le1)).symm
      -- Find the 3rd vertex x3 of t1 = {a, b, x3} (x3 ∈ {z, r1, r2})!
      have hx3_1 : ((t1.erase a).erase b).card = 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb_t1⟩), card_erase_of_mem ha_t1, ctx.card3 ht1L]
      obtain ⟨x3, hx3_eq⟩ := card_eq_one.mp hx3_1
      have hx3_in : x3 ∈ (t1.erase a).erase b := hx3_eq.symm ▸ mem_singleton_self x3
      have hx3_b : x3 ≠ b := (mem_erase.mp hx3_in).1
      have hx3_a : x3 ≠ a := (mem_erase.mp (mem_erase.mp hx3_in).2).1
      have hx3_t1 : x3 ∈ t1 := (mem_erase.mp (mem_erase.mp hx3_in).2).2
      have ht1_eq : t1 = {a, b, x3} := (eq_of_subset_of_card_le
        (fun y hy => by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl | rfl; exact ha_t1; exact hb_t1; exact hx3_t1)
        (by rw [card_insert_of_notMem (by simp [hab, hx3_a.symm]), card_pair hx3_b.symm, ctx.card3 ht1L])).symm
      -- Helper: if u ∈ {a, b} and r ∈ R with r ∉ t1 and r ∈ N3 u, then r and u share a star sOf k!
      have star_of_N3_not_t1 : ∀ (u : Fin 13), u ∈ ({a, b} : Finset (Fin 13)) →
          ∀ (r : Fin 13), r ∉ t1 → r ∈ ctx.N3 u → ∃ k : Fin 5, u ∈ ctx.sOf k ∧ r ∈ ctx.sOf k := fun u hu r hrnt hrN => by
        obtain ⟨_, t, htL, hut, hrt⟩ := (mem_filter.mp hrN).2
        by_cases hv0t : ctx.v0 ∈ t
        · rcases ctx.hL3_eq t htL with ⟨k, rfl | rfl⟩ | rfl | rfl
          · exact ⟨k, hut, hrt⟩
          · exact absurd hv0t (ctx.hbOf_nv0 k)
          · exact absurd hv0t ctx.hb5a_nv0
          · exact absurd hv0t ctx.hb5b_nv0
        · have htTin : t ∈ Tin := mem_filter.mpr ⟨htL, htri_sub_V5 u (mem_insert_of_mem hu) t htL hv0t hut⟩
          rw [hTin_eq] at htTin
          exact absurd (mem_singleton.mp htTin ▸ hrt) hrnt
      -- Split on x3 = z vs x3 ∈ R!
      by_cases hx3z : x3 = z
      · -- Subcase 1a: t1 = {a, b, z}! Neither r1 nor r2 is in t1, so both a and b need {star-partner, M5-partner} = {r1, r2}!
        have hr1_nt1 : r1 ∉ t1 := fun h => by
          rw [ht1_eq, hx3z] at h; simp only [mem_insert, mem_singleton] at h
          rcases h with h' | h' | h'; exact hr1_ne_a h'; exact hr1_ne_b h'; exact hr1_ne_z h'
        have hr2_nt1 : r2 ∉ t1 := fun h => by
          rw [ht1_eq, hx3z] at h; simp only [mem_insert, mem_singleton] at h
          rcases h with h' | h' | h'; exact hr2_ne_a h'; exact hr2_ne_b h'; exact hr2_ne_z h'
        have split_ab : ∀ (u : Fin 13), u ∈ ({a, b} : Finset (Fin 13)) →
            (∃ k : Fin 5, u ∈ ctx.sOf k ∧ r1 ∈ ctx.sOf k ∧ ({u, r2} : Finset (Fin 13)) ∈ M5) ∨
            (∃ k : Fin 5, u ∈ ctx.sOf k ∧ r2 ∈ ctx.sOf k ∧ ({u, r1} : Finset (Fin 13)) ∈ M5) := fun u hu => by
          have hu0 : u ≠ ctx.v0 := by rcases mem_insert.mp hu with rfl | hu'; exact ha0; rw [mem_singleton.mp hu']; exact hb0
          have hu_r1 := hR_rel u hu r1 hr1R
          have hu_r2 := hR_rel u hu r2 hr2R
          by_cases hM1 : ({u, r1} : Finset (Fin 13)) ∈ M5
          · right
            have hM2 : ({u, r2} : Finset (Fin 13)) ∉ M5 := fun h2 => by
              have hne : ({u, r1} : Finset (Fin 13)) ≠ {u, r2} := fun heq => by
                have : r1 ∈ ({u, r2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
                rcases mem_insert.mp this with h' | h'
                · rcases mem_insert.mp hu with rfl | hu'; exact hr1_ne_a h'; rw [mem_singleton.mp hu'] at h'; exact hr1_ne_b h'
                · exact hr12 (mem_singleton.mp h')
              exact disjoint_left.mp (hM5.2 _ hM1 _ h2 hne) (mem_insert_self _ _) (mem_insert_self _ _)
            obtain ⟨k, huk, hr2k⟩ := star_of_N3_not_t1 u hu r2 hr2_nt1 (hu_r2.resolve_right hM2)
            exact ⟨k, huk, hr2k, hM1⟩
          · left
            obtain ⟨k, huk, hr1k⟩ := star_of_N3_not_t1 u hu r1 hr1_nt1 (hu_r1.resolve_right hM1)
            have hr2_nN : r2 ∉ ctx.N3 u := fun hN => by
              obtain ⟨k', huk', hr2k'⟩ := star_of_N3_not_t1 u hu r2 hr2_nt1 hN
              have hk : k = k' := by
                by_contra hne
                exact disjoint_left.mp (ctx.star_disj hne) (mem_erase.mpr ⟨hu0, huk⟩) (mem_erase.mpr ⟨hu0, huk'⟩)
              have h4 : ({ctx.v0, u, r1, r2} : Finset (Fin 13)) ⊆ ctx.sOf k := fun y hy => by
                simp only [mem_insert, mem_singleton] at hy
                rcases hy with rfl | rfl | rfl | rfl
                · exact ctx.hsOf_v0 k
                · exact huk
                · exact hr1k
                · exact hk ▸ hr2k'
              have hr10 : r1 ≠ ctx.v0 := fun h => (mem_sdiff.mp (mem_sdiff.mp hr1R).1).2 (mem_union_left _ (h ▸ ctx.v0_mem_U5 c0))
              have hr20 : r2 ≠ ctx.v0 := fun h => (mem_sdiff.mp (mem_sdiff.mp hr2R).1).2 (mem_union_left _ (h ▸ ctx.v0_mem_U5 c0))
              have hr1u : r1 ≠ u := by rcases mem_insert.mp hu with rfl | hu'; exact hr1_ne_a; rw [mem_singleton.mp hu']; exact hr1_ne_b
              have hr2u : r2 ≠ u := by rcases mem_insert.mp hu with rfl | hu'; exact hr2_ne_a; rw [mem_singleton.mp hu']; exact hr2_ne_b
              have := card_le_card h4
              rw [card_insert_of_notMem (by simp [hu0.symm, hr10.symm, hr20.symm]),
                  card_insert_of_notMem (by simp [hr1u.symm, hr2u.symm]),
                  card_pair hr12, ctx.card3 (ctx.hsOf_mem k)] at this; omega
            exact ⟨k, huk, hr1k, hu_r2.resolve_left hr2_nN⟩
        -- Helper: given {a, rm1} ∈ M5, {b, rm2} ∈ M5 (with {rm1, rm2} = {r1, r2}) and stars sOf ka = {v0, a, rm2}, sOf kb = {v0, b, rm1},
        -- z ∈ Out (no star available in V5), d3 z = 1, z ∈ W5, z ∉ VM5 -> contradicts Z ⊆ VM5!
        have kill_1a : ∀ (x1 x2 : Fin 13) (ka kb : Fin 5),
            x1 ≠ x2 → x1 ∈ R → x2 ∈ R →
            a ∈ ctx.sOf ka → x1 ∈ ctx.sOf ka → ({a, x2} : Finset (Fin 13)) ∈ M5 →
            b ∈ ctx.sOf kb → x2 ∈ ctx.sOf kb → ({b, x1} : Finset (Fin 13)) ∈ M5 → False := by
          intro x1 x2 ka kb hx12 hx1R hx2R haka hx1ka haM hbkb hx2kb hbM
          have hx1z : x1 ≠ z := fun h => (mem_sdiff.mp hx1R).2 (by simp [T3, h])
          have hx2z : x2 ≠ z := fun h => (mem_sdiff.mp hx2R).2 (by simp [T3, h])
          have hx1a : x1 ≠ a := fun h => (mem_sdiff.mp hx1R).2 (by simp [T3, h])
          have hx2a : x2 ≠ a := fun h => (mem_sdiff.mp hx2R).2 (by simp [T3, h])
          have hx1b : x1 ≠ b := fun h => (mem_sdiff.mp hx1R).2 (by simp [T3, h])
          have hx2b : x2 ≠ b := fun h => (mem_sdiff.mp hx2R).2 (by simp [T3, h])
          have hV5_5 : V5 = {z, a, b, x1, x2} := (eq_of_subset_of_card_le
            (fun y hy => by
              simp only [mem_insert, mem_singleton] at hy
              rcases hy with rfl | rfl | rfl | rfl | rfl
              · exact hzV5
              · exact haV5
              · exact hbV5
              · exact (mem_sdiff.mp hx1R).1
              · exact (mem_sdiff.mp hx2R).1)
            (by
              rw [card_insert_of_notMem (by simp [hza, hzb, hx1z.symm, hx2z.symm]),
                  card_insert_of_notMem (by simp [hab, hx1a.symm, hx2a.symm]),
                  card_insert_of_notMem (by simp [hx1b.symm, hx2b.symm]),
                  card_pair hx12, hV5_card])).symm
          have hka_ne_kb : ka ≠ kb := fun h => by
            have h2 : ({a, b} : Finset (Fin 13)) ⊆ t1 ∩ ctx.sOf ka := fun y hy => by
              rcases mem_insert.mp hy with rfl | hy
              · exact mem_inter.mpr ⟨ha_t1, haka⟩
              · rw [mem_singleton.mp hy]; exact mem_inter.mpr ⟨hb_t1, h ▸ hbkb⟩
            have hne : t1 ≠ ctx.sOf ka := fun h' =>
              (mem_sdiff.mp (ht1V5 (h' ▸ ctx.hsOf_v0 ka))).2 (mem_union_left _ (ctx.v0_mem_U5 c0))
            have := (card_le_card h2).trans (ctx.hlin3 ht1L (ctx.hsOf_mem ka) hne)
            rw [card_pair hab] at this; omega
          -- z ∉ Vstar (else z's star partner sz ∈ V5 \ {z} = {a, b, x1, x2} hits sOf ka or sOf kb)!
          have hznV : z ∉ ctx.Vstar := fun hzV => by
            obtain ⟨kz, _, hzk⟩ := mem_biUnion.mp hzV
            have h2 : ((ctx.sOf kz).erase ctx.v0).card = 2 := by
              rw [card_erase_of_mem (ctx.hsOf_v0 kz), ctx.card3 (ctx.hsOf_mem kz)]
            have h1 : (((ctx.sOf kz).erase ctx.v0).erase z).card = 1 := by rw [card_erase_of_mem hzk, h2]
            obtain ⟨sz, hsz_eq⟩ := card_eq_one.mp h1
            have hsz_in : sz ∈ ((ctx.sOf kz).erase ctx.v0).erase z := hsz_eq.symm ▸ mem_singleton_self sz
            have hsz_ne : sz ≠ z := (mem_erase.mp hsz_in).1
            have hsz_sk : sz ∈ (ctx.sOf kz).erase ctx.v0 := (mem_erase.mp hsz_in).2
            have hsz_V5 : sz ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun hU => by
              rcases mem_union.mp hU with h0 | h1
              · exact disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem kz) (mem_erase.mp hzk).2 hz0 hzw0) hsz_sk h0
              · exact disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem kz) (mem_erase.mp hzk).2 hz0 hzw1) hsz_sk h1⟩
            have hkz_ne_a : kz ≠ ka := fun h => by
              have hz_ka : z ∈ (ctx.sOf ka).erase ctx.v0 := h ▸ hzk
              have h4 : ({ctx.v0, a, x1, z} : Finset (Fin 13)) ⊆ ctx.sOf ka := fun y hy => by
                simp only [mem_insert, mem_singleton] at hy
                rcases hy with rfl | rfl | rfl | rfl
                · exact ctx.hsOf_v0 ka
                · exact haka
                · exact hx1ka
                · exact (mem_erase.mp hz_ka).2
              have hx10 : x1 ≠ ctx.v0 := fun h' => (mem_sdiff.mp (mem_sdiff.mp hx1R).1).2 (mem_union_left _ (h' ▸ ctx.v0_mem_U5 c0))
              have := card_le_card h4
              rw [card_insert_of_notMem (by simp [ha0.symm, hx10.symm, hz0.symm]),
                  card_insert_of_notMem (by simp [hx1a.symm, hza.symm]),
                  card_pair hx1z, ctx.card3 (ctx.hsOf_mem ka)] at this; omega
            have hkz_ne_b : kz ≠ kb := fun h => by
              have hz_kb : z ∈ (ctx.sOf kb).erase ctx.v0 := h ▸ hzk
              have h4 : ({ctx.v0, b, x2, z} : Finset (Fin 13)) ⊆ ctx.sOf kb := fun y hy => by
                simp only [mem_insert, mem_singleton] at hy
                rcases hy with rfl | rfl | rfl | rfl
                · exact ctx.hsOf_v0 kb
                · exact hbkb
                · exact hx2kb
                · exact (mem_erase.mp hz_kb).2
              have hx20 : x2 ≠ ctx.v0 := fun h' => (mem_sdiff.mp (mem_sdiff.mp hx2R).1).2 (mem_union_left _ (h' ▸ ctx.v0_mem_U5 c0))
              have := card_le_card h4
              rw [card_insert_of_notMem (by simp [hb0.symm, hx20.symm, hz0.symm]),
                  card_insert_of_notMem (by simp [hx2b.symm, hzb.symm]),
                  card_pair hx2z, ctx.card3 (ctx.hsOf_mem kb)] at this; omega
            rw [hV5_5] at hsz_V5
            simp only [mem_insert, mem_singleton] at hsz_V5
            rcases hsz_V5 with rfl | rfl | rfl | rfl | rfl
            · exact hsz_ne rfl
            · exact disjoint_left.mp (ctx.star_disj hkz_ne_a) hsz_sk (mem_erase.mpr ⟨ha0, haka⟩)
            · exact disjoint_left.mp (ctx.star_disj hkz_ne_b) hsz_sk (mem_erase.mpr ⟨hb0, hbkb⟩)
            · exact disjoint_left.mp (ctx.star_disj hkz_ne_a) hsz_sk
                (mem_erase.mpr ⟨(mem_erase.mp hsz_sk).1, hx1ka⟩)
            · exact disjoint_left.mp (ctx.star_disj hkz_ne_b) hsz_sk
                (mem_erase.mpr ⟨(mem_erase.mp hsz_sk).1, hx2kb⟩)
          -- z's only triple in L3 is t1 (so d3 z = 1), and t1 ∉ {b5a, b5b} (since a ∈ W5), so z ∈ Z ⊆ VM5!
          have hz_only : ∀ t ∈ ctx.L3, z ∈ t → t = t1 := fun t htL hzt => by
            have htnv0 : ctx.v0 ∉ t := fun hv0 => by
              rcases ctx.hL3_eq t htL with ⟨k, rfl | rfl⟩ | rfl | rfl
              · exact hznV (mem_biUnion.mpr ⟨k, mem_univ _, mem_erase.mpr ⟨hz0, hzt⟩⟩)
              · exact ctx.hbOf_nv0 k hv0
              · exact ctx.hb5a_nv0 hv0
              · exact ctx.hb5b_nv0 hv0
            have htTin : t ∈ Tin := mem_filter.mpr ⟨htL, htri_sub_V5 z (mem_insert_self _ _) t htL htnv0 hzt⟩
            rw [hTin_eq] at htTin; exact mem_singleton.mp htTin
          have hz_d3 : ctx.d3 z = 1 := by
            have heq : ctx.L3.filter (fun t => z ∈ t) = {t1} := by
              ext t; simp only [mem_filter, mem_singleton]
              exact ⟨fun ⟨htL, hzt⟩ => hz_only t (mem_filter.mpr htL) hzt,
                fun h => h ▸ ⟨mem_filter.mp ht1L, hx3z ▸ hx3_t1⟩⟩
            rw [d3, heq, card_singleton]
          have haW : a ∈ ctx.W5 := (ctx.mem_M5_props hM5 haM).2.2 (mem_insert_self _ _)
          have hz_nUl : z ∉ ctx.Ulast := fun hUl => by
            rcases mem_union.mp hUl with ha5 | hb5
            · exact (mem_sdiff.mp haW).2 (mem_union_left _ (hz_only ctx.b5a ctx.hb5a_mem ha5 ▸ ha_t1))
            · exact (mem_sdiff.mp haW).2 (mem_union_right _ (hz_only ctx.b5b ctx.hb5b_mem hb5 ▸ ha_t1))
          have hzM : z ∈ M5.biUnion id := hZM (mem_filter.mpr ⟨ctx.mem_W5'_iff.mpr ⟨hz0, hz_nUl⟩, by omega⟩)
          obtain ⟨mz, hmz_ne, _, hmzM⟩ := ctx.exists_partner_of_mem_matching hM5 hzM
          have hmz_V5 : mz ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun hU => by
            rcases mem_union.mp hU with h0 | h1
            · exact hzw0.2.2.2 ⟨({z, mz} : Finset (Fin 13)), hmzM, mem_insert_self _ _,
                not_disjoint_iff.mpr ⟨mz, mem_insert_of_mem (mem_singleton_self _), h0⟩⟩
            · exact hzw1.2.2.2 ⟨({z, mz} : Finset (Fin 13)), hmzM, mem_insert_self _ _,
                not_disjoint_iff.mpr ⟨mz, mem_insert_of_mem (mem_singleton_self _), h1⟩⟩⟩
          rw [hV5_5] at hmz_V5
          simp only [mem_insert, mem_singleton] at hmz_V5
          rcases hmz_V5 with h' | h' | h' | h' | h'
          · exact hmz_ne h'.symm
          · have hne : ({z, mz} : Finset (Fin 13)) ≠ {a, x2} := fun heq => by
              have : z ∈ ({a, x2} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
              rcases mem_insert.mp this with h1 | h1; exact hza h1; exact hx2z (mem_singleton.mp h1).symm
            exact disjoint_left.mp (hM5.2 _ hmzM _ haM hne)
              (h' ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
          · have hne : ({z, mz} : Finset (Fin 13)) ≠ {b, x1} := fun heq => by
              have : z ∈ ({b, x1} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
              rcases mem_insert.mp this with h1 | h1; exact hzb h1; exact hx1z (mem_singleton.mp h1).symm
            exact disjoint_left.mp (hM5.2 _ hmzM _ hbM hne)
              (h' ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
          · have hne : ({z, mz} : Finset (Fin 13)) ≠ {b, x1} := fun heq => by
              have : z ∈ ({b, x1} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
              rcases mem_insert.mp this with h1 | h1; exact hzb h1; exact hx1z (mem_singleton.mp h1).symm
            exact disjoint_left.mp (hM5.2 _ hmzM _ hbM hne)
              (h' ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
          · have hne : ({z, mz} : Finset (Fin 13)) ≠ {a, x2} := fun heq => by
              have : z ∈ ({a, x2} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
              rcases mem_insert.mp this with h1 | h1; exact hza h1; exact hx2z (mem_singleton.mp h1).symm
            exact disjoint_left.mp (hM5.2 _ hmzM _ haM hne)
              (h' ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
        rcases split_ab a (mem_insert_self _ _) with ⟨ka, haka, hr1ka, haM2⟩ | ⟨ka, haka, hr2ka, haM1⟩ <;>
          rcases split_ab b (mem_insert_of_mem (mem_singleton_self _)) with ⟨kb, hbkb, hr1kb, hbM2⟩ | ⟨kb, hbkb, hr2kb, hbM1⟩
        · have hne : ({a, r2} : Finset (Fin 13)) ≠ {b, r2} := fun heq => by
            have : a ∈ ({b, r2} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp this with h' | h'; exact hab h'; exact hr2_ne_a (mem_singleton.mp h').symm
          exact disjoint_left.mp (hM5.2 _ haM2 _ hbM2 hne)
            (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
        · exact kill_1a r1 r2 ka kb hr12 hr1R hr2R haka hr1ka haM2 hbkb hr2kb hbM1
        · exact kill_1a r2 r1 ka kb hr12.symm hr2R hr1R haka hr2ka haM1 hbkb hr1kb hbM2
        · have hne : ({a, r1} : Finset (Fin 13)) ≠ {b, r1} := fun heq => by
            have : a ∈ ({b, r1} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp this with h' | h'; exact hab h'; exact hr1_ne_a (mem_singleton.mp h').symm
          exact disjoint_left.mp (hM5.2 _ haM1 _ hbM1 hne)
            (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
      · -- Subcase 1b: x3 ≠ z, so x3 ∈ R = {r1, r2}! Let rm be the other element of R (rm ∉ t1)!
        have hx3R : x3 ∈ R := mem_sdiff.mpr ⟨ht1V5 hx3_t1, fun h => by
          simp only [T3, mem_insert, mem_singleton] at h
          rcases h with h' | h' | h'; exact hx3z h'; exact hx3_a h'; exact hx3_b h'⟩
        have hrm_1 : (R.erase x3).card = 1 := by rw [card_erase_of_mem hx3R, hR_card]
        obtain ⟨rm, hrm_eq⟩ := card_eq_one.mp hrm_1
        have hrm_in : rm ∈ R.erase x3 := hrm_eq.symm ▸ mem_singleton_self rm
        have hrm_ne_x3 : rm ≠ x3 := (mem_erase.mp hrm_in).1
        have hrmR : rm ∈ R := (mem_erase.mp hrm_in).2
        have hrm_ne_z : rm ≠ z := fun h => (mem_sdiff.mp hrmR).2 (by simp [T3, h])
        have hrm_ne_a : rm ≠ a := fun h => (mem_sdiff.mp hrmR).2 (by simp [T3, h])
        have hrm_ne_b : rm ≠ b := fun h => (mem_sdiff.mp hrmR).2 (by simp [T3, h])
        have hrm_nt1 : rm ∉ t1 := fun h => by
          rw [ht1_eq] at h; simp only [mem_insert, mem_singleton] at h
          rcases h with h' | h' | h'; exact hrm_ne_a h'; exact hrm_ne_b h'; exact hrm_ne_x3 h'
        have hrm0 : rm ≠ ctx.v0 := fun h => (mem_sdiff.mp (mem_sdiff.mp hrmR).1).2 (mem_union_left _ (h ▸ ctx.v0_mem_U5 c0))
        -- rm cannot be M5-partner of both a and b, and cannot share a star with both a and b!
        have hV5_5 : V5 = {z, a, b, x3, rm} := (eq_of_subset_of_card_le
          (fun y hy => by
            simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl
            · exact hzV5
            · exact haV5
            · exact hbV5
            · exact ht1V5 hx3_t1
            · exact (mem_sdiff.mp hrmR).1)
          (by
            rw [card_insert_of_notMem (by simp [hza, hzb, Ne.symm hx3z, hrm_ne_z.symm]),
                card_insert_of_notMem (by simp [hab, hx3_a.symm, hrm_ne_a.symm]),
                card_insert_of_notMem (by simp [hx3_b.symm, hrm_ne_b.symm]),
                card_pair hrm_ne_x3.symm, hV5_card])).symm
        have kill_1b : ∀ (u v : Fin 13) (ku : Fin 5),
            u ∈ ({a, b} : Finset (Fin 13)) → v ∈ ({a, b} : Finset (Fin 13)) → u ≠ v →
            u ∈ t1 → v ∈ t1 → u ∈ ctx.sOf ku → rm ∈ ctx.sOf ku →
            ({v, rm} : Finset (Fin 13)) ∈ M5 → False := by
          intro u v ku _ _ huv hut1 hvt1 huku hrmku hvM
          have hvW : v ∈ ctx.W5 := (ctx.mem_M5_props hM5 hvM).2.2 (mem_insert_self _ _)
          -- t1 ∉ {b5a, b5b} (since v ∈ t1 ∩ W5), and t1 ≠ bOf ku (since u ∈ t1 ∩ sOf ku)!
          have ht1_nb5a : t1 ≠ ctx.b5a := fun h => (mem_sdiff.mp hvW).2 (mem_union_left _ (h ▸ hvt1))
          have ht1_nb5b : t1 ≠ ctx.b5b := fun h => (mem_sdiff.mp hvW).2 (mem_union_right _ (h ▸ hvt1))
          have ht1_nbku : t1 ≠ ctx.bOf ku := fun h => disjoint_left.mp (ctx.disj_sOf_bOf ku) huku (h ▸ hut1)
          have ht1_is_b : ∃ ko : Fin 5, ko ≠ ku ∧ (ko = c2 ∨ ko = c3) ∧ t1 = ctx.bOf ko := by
            rcases hTin_mem t1 ht1_Tin with h2 | h3 | ha5 | hb5
            · exact ⟨c2, fun h => ht1_nbku (h ▸ h2), Or.inl rfl, h2⟩
            · exact ⟨c3, fun h => ht1_nbku (h ▸ h3), Or.inr rfl, h3⟩
            · exact absurd ha5 ht1_nb5a
            · exact absurd hb5 ht1_nb5b
          obtain ⟨ko, hko_ne_ku, hko_23, ht1_ko⟩ := ht1_is_b
          -- (sOf ko).erase v0 ⊆ W6 = insert ustar V5, and disjoint from t1 = {a, b, x3} and sOf ku (containing rm)!
          have hsko_sub : (ctx.sOf ko).erase ctx.v0 ⊆ ({ustar, z} : Finset (Fin 13)) := fun y hy => by
            have hyW6 : y ∈ W6 := by
              rcases hko_23 with rfl | rfl
              · exact mem_union_left _ (mem_union_left _ hy)
              · exact mem_union_left _ (mem_union_right _ hy)
            by_cases hyu : y = ustar
            · rw [hyu]; exact mem_insert_self _ _
            · have hyV5 : y ∈ V5 := hV5_eq_er.symm ▸ mem_erase.mpr ⟨hyu, hyW6⟩
              rw [hV5_5] at hyV5
              simp only [mem_insert, mem_singleton] at hyV5
              rcases hyV5 with rfl | rfl | rfl | rfl | rfl
              · exact mem_insert_of_mem (mem_singleton_self _)
              · exact absurd (ht1_ko ▸ ha_t1) (disjoint_left.mp (ctx.disj_sOf_bOf ko) (mem_erase.mp hy).2)
              · exact absurd (ht1_ko ▸ hb_t1) (disjoint_left.mp (ctx.disj_sOf_bOf ko) (mem_erase.mp hy).2)
              · exact absurd (ht1_ko ▸ hx3_t1) (disjoint_left.mp (ctx.disj_sOf_bOf ko) (mem_erase.mp hy).2)
              · exact absurd (mem_erase.mpr ⟨hrm0, hrmku⟩) (disjoint_left.mp (ctx.star_disj hko_ne_ku) hy)
          have hu_ne_z : ustar ≠ z := fun h => (mem_sdiff.mp hustar_in).2 (h ▸ hzV5)
          have hsko_eq : (ctx.sOf ko).erase ctx.v0 = {ustar, z} :=
            eq_of_subset_of_card_le hsko_sub
              (by rw [card_pair hu_ne_z, card_erase_of_mem (ctx.hsOf_v0 ko), ctx.card3 (ctx.hsOf_mem ko)])
          have hz_sko : z ∈ ctx.sOf ko := (mem_erase.mp (hsko_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2
          have hu_sko : ustar ∈ (ctx.sOf ko).erase ctx.v0 := hsko_eq.symm ▸ mem_insert_self _ _
          rcases mem_union.mp (hU01_eq_U0l ▸ hustar_U01) with h0 | hl
          · exact disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem ko) hz_sko hz0 hzw0) hu_sko h0
          · exact disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem ko) hz_sko hz0 hzw_lo) hu_sko hl
        rcases hR_rel a (mem_insert_self _ _) rm hrmR with haN | haM <;>
          rcases hR_rel b (mem_insert_of_mem (mem_singleton_self _)) rm hrmR with hbN | hbM
        · obtain ⟨ka, haka, hrmka⟩ := star_of_N3_not_t1 a (mem_insert_self _ _) rm hrm_nt1 haN
          obtain ⟨kb, hbkb, hrmkb⟩ := star_of_N3_not_t1 b (mem_insert_of_mem (mem_singleton_self _)) rm hrm_nt1 hbN
          have hk : ka = kb := by
            by_contra hne
            exact disjoint_left.mp (ctx.star_disj hne) (mem_erase.mpr ⟨hrm0, hrmka⟩) (mem_erase.mpr ⟨hrm0, hrmkb⟩)
          have h2 : ({a, b} : Finset (Fin 13)) ⊆ t1 ∩ ctx.sOf ka := fun y hy => by
            rcases mem_insert.mp hy with rfl | hy
            · exact mem_inter.mpr ⟨ha_t1, haka⟩
            · rw [mem_singleton.mp hy]; exact mem_inter.mpr ⟨hb_t1, hk ▸ hbkb⟩
          have hne : t1 ≠ ctx.sOf ka := fun h' =>
            (mem_sdiff.mp (ht1V5 (h' ▸ ctx.hsOf_v0 ka))).2 (mem_union_left _ (ctx.v0_mem_U5 c0))
          have := (card_le_card h2).trans (ctx.hlin3 ht1L (ctx.hsOf_mem ka) hne)
          rw [card_pair hab] at this; omega
        · obtain ⟨ka, haka, hrmka⟩ := star_of_N3_not_t1 a (mem_insert_self _ _) rm hrm_nt1 haN
          exact kill_1b a b ka (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hab ha_t1 hb_t1 haka hrmka hbM
        · obtain ⟨kb, hbkb, hrmkb⟩ := star_of_N3_not_t1 b (mem_insert_of_mem (mem_singleton_self _)) rm hrm_nt1 hbN
          exact kill_1b b a kb (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _) hab.symm hb_t1 ha_t1 hbkb hrmkb haM
        · have hne : ({a, rm} : Finset (Fin 13)) ≠ {b, rm} := fun heq => by
            have : a ∈ ({b, rm} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp this with h' | h'; exact hab h'; exact hrm_ne_a (mem_singleton.mp h').symm
          exact disjoint_left.mp (hM5.2 _ haM _ hbM hne)
            (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
  have hp_in : p ∈ ctx.U5 c_lo := by
    by_contra hpn
    exact kill_not_in p q hzp hzq hpq hpw0 hqw0 hp_r1 hq_r1 hpX hqX hpq_nE hp_nE hq_nE hpn
  have hq_in : q ∈ ctx.U5 c_lo := by
    by_contra hqn
    exact kill_not_in q p hzq hzp hpq.symm hqw0 hpw0 hq_r1 hp_r1 hqX hpX (pair_comm p q ▸ hpq_nE) hq_nE hp_nE hqn
  exact ⟨hp_in, hq_in⟩


lemma no_extra_triple_in_U5_erase (ctx : Bal6Ctx) (c : Fin 5)
    {t : Finset (Fin 13)} (htL : t ∈ ctx.L3) (htsub : t ⊆ (ctx.U5 c).erase ctx.v0) :
    t = ctx.bOf c := by
  by_contra hne
  have htnv0 : ctx.v0 ∉ t := fun hv0 => (mem_erase.mp (htsub hv0)).1 rfl
  have hne_s : t ≠ ctx.sOf c := fun h => htnv0 (h ▸ ctx.hsOf_v0 c)
  have hsub : t ⊆ (t ∩ ctx.sOf c) ∪ (t ∩ ctx.bOf c) := fun x hx => by
    rcases mem_union.mp (mem_erase.mp (htsub hx)).2 with hs | hb
    · exact mem_union_left _ (mem_inter.mpr ⟨hx, hs⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hx, hb⟩)
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  have h1 : (t ∩ ctx.sOf c).card ≤ 1 := ctx.hlin3 htL (ctx.hsOf_mem c) hne_s
  have h2 : (t ∩ ctx.bOf c).card ≤ 1 := ctx.hlin3 htL (ctx.hbOf_mem c) hne
  rw [ctx.card3 htL] at hle; omega


lemma sOf_cover_bOf_le_2 (ctx : Bal6Ctx)
    {M5 : Finset (Finset (Fin 13))} (hM5 : ctx.IsK5Matching M5)
    (c_lo : Fin 5) {s : Fin 13} (hs : s ∈ (ctx.sOf c_lo).erase ctx.v0) (hd2 : ctx.d3 s ≤ 2)
    (hcov : ∀ b ∈ ctx.bOf c_lo, b ∈ ctx.N3 s ∨ ({s, b} : Finset (Fin 13)) ∈ M5) :
    False := by
  have hM_le1 : ((ctx.bOf c_lo).filter fun b => ({s, b} : Finset (Fin 13)) ∈ M5).card ≤ 1 := by
    by_contra hgt
    obtain ⟨b1, hb1⟩ := card_pos.mp (by omega : 0 < ((ctx.bOf c_lo).filter fun b => ({s, b} : Finset (Fin 13)) ∈ M5).card)
    obtain ⟨b2, hb2⟩ := card_pos.mp (by rw [card_erase_of_mem hb1]; omega :
      0 < (((ctx.bOf c_lo).filter fun b => ({s, b} : Finset (Fin 13)) ∈ M5).erase b1).card)
    have hb21 : b2 ≠ b1 := (mem_erase.mp hb2).1
    have hb1_in := (mem_filter.mp hb1).1
    have hb1M := (mem_filter.mp hb1).2
    have hb2M := (mem_filter.mp (mem_erase.mp hb2).2).2
    have hsb1 : s ≠ b1 := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hs).2 (h ▸ hb1_in)
    have hne : ({s, b1} : Finset (Fin 13)) ≠ {s, b2} := fun heq => by
      have : b1 ∈ ({s, b2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp this with h' | h'
      · exact hsb1 h'.symm
      · exact hb21 (mem_singleton.mp h').symm
    exact disjoint_left.mp (hM5.2 _ hb1M _ hb2M hne) (mem_insert_self _ _) (mem_insert_self _ _)
  have hN_ge2 : 2 ≤ ((ctx.bOf c_lo).filter fun b => b ∈ ctx.N3 s).card := by
    have hsub : ctx.bOf c_lo ⊆ ((ctx.bOf c_lo).filter fun b => b ∈ ctx.N3 s) ∪
        ((ctx.bOf c_lo).filter fun b => ({s, b} : Finset (Fin 13)) ∈ M5) := fun b hb =>
      (hcov b hb).elim (fun h => mem_union_left _ (mem_filter.mpr ⟨hb, h⟩))
        (fun h => mem_union_right _ (mem_filter.mpr ⟨hb, h⟩))
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [ctx.card3 (ctx.hbOf_mem c_lo)] at this; omega
  obtain ⟨b1, hb1⟩ := card_pos.mp (by omega : 0 < ((ctx.bOf c_lo).filter fun b => b ∈ ctx.N3 s).card)
  obtain ⟨b2, hb2⟩ := card_pos.mp (by rw [card_erase_of_mem hb1]; omega :
    0 < (((ctx.bOf c_lo).filter fun b => b ∈ ctx.N3 s).erase b1).card)
  have hb21 : b2 ≠ b1 := (mem_erase.mp hb2).1
  have hb1_b4 := (mem_filter.mp hb1).1
  have hb2_b4 := (mem_filter.mp (mem_erase.mp hb2).2).1
  obtain ⟨_, t1, ht1L, hst1, hb1t1⟩ := (mem_filter.mp (mem_filter.mp hb1).2).2
  obtain ⟨_, t2, ht2L, hst2, hb2t2⟩ := (mem_filter.mp (mem_filter.mp (mem_erase.mp hb2).2).2).2
  have ht1_ns : t1 ≠ ctx.sOf c_lo := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (h ▸ hb1t1) hb1_b4
  have ht2_ns : t2 ≠ ctx.sOf c_lo := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (h ▸ hb2t2) hb2_b4
  have ht1_eq_t2 : t1 = t2 := by
    by_contra hne
    have h3 : ({ctx.sOf c_lo, t1, t2} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun t => s ∈ t := fun t ht => by
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨ctx.hsOf_mem c_lo, (mem_erase.mp hs).2⟩
      · exact mem_filter.mpr ⟨ht1L, hst1⟩
      · exact mem_filter.mpr ⟨ht2L, hst2⟩
    have := card_le_card h3
    rw [card_insert_of_notMem (by simp [ht1_ns.symm, ht2_ns.symm]), card_pair hne] at this
    change 3 ≤ ctx.d3 s at this; omega
  have ht1_nb4 : t1 ≠ ctx.bOf c_lo := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hs).2 (h ▸ hst1)
  have h2sub : ({b1, b2} : Finset (Fin 13)) ⊆ t1 ∩ ctx.bOf c_lo := fun x hx => by
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_inter.mpr ⟨hb1t1, hb1_b4⟩
    · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨ht1_eq_t2 ▸ hb2t2, hb2_b4⟩
  have := (card_le_card h2sub).trans (ctx.hlin3 ht1L (ctx.hbOf_mem c_lo) ht1_nb4)
  rw [card_pair hb21.symm] at this; omega

set_option maxHeartbeats 1200000 in


lemma P3_no_3_weak_in_U4 (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    (hM5 : ctx.IsK5Matching M5)
    {c0 c1 c2 c_lo : Fin 5} (hc01 : c0 ≠ c1) (hc02 : c0 ≠ c2) (hc12 : c1 ≠ c2)
    (hc0l : c0 ≠ c_lo) (hc1l : c1 ≠ c_lo) (hc2l : c2 ≠ c_lo)
    {z0 p0 q0 : Fin 13} (hz0p0 : z0 ≠ p0) (hz0q0 : z0 ≠ q0) (hp0q0 : p0 ≠ q0)
    (hp0_d2 : ctx.d3 p0 ≤ 2) (hq0_d2 : ctx.d3 q0 ≤ 2)
    (hzw0 : ctx.isWeakM5 tight2 M5 z0 c0) (hpw0 : ctx.isWeakM5 tight2 M5 p0 c0)
    (hqw0 : ctx.isWeakM5 tight2 M5 q0 c0) (hzw1 : ctx.isWeakM5 tight2 M5 z0 c1)
    (hp0_nU1 : p0 ∉ ctx.U5 c1) (hq0_nU1 : q0 ∉ ctx.U5 c1)
    (hz0_U4 : z0 ∈ ctx.U5 c_lo) (hp0_U4 : p0 ∈ ctx.U5 c_lo) (hq0_U4 : q0 ∈ ctx.U5 c_lo)
    (hX01_2 : (ctx.U5 c1 \ ctx.U5 c0).card = 2)
    (hp0_nE : ∀ y : Fin 13, y ≠ z0 → y ∉ ctx.U5 c1 \ ctx.U5 c0 → ({p0, y} : Finset (Fin 13)) ∉
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0))
    (hq0_nE : ∀ y : Fin 13, y ≠ z0 → y ∉ ctx.U5 c1 \ ctx.U5 c0 → ({q0, y} : Finset (Fin 13)) ∉
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0))
    {S : Finset (Fin 13)} (hS_sub : S ⊆ (ctx.U5 c_lo).erase ctx.v0) (hS_card : S.card = 3)
    (hS_w2 : ∀ v ∈ S, ctx.isWeakM5 tight2 M5 v c2) :
    False := by
  let U := (ctx.U5 c0 ∪ ctx.U5 c1).erase ctx.v0
  let V5 := univ \ (ctx.U5 c0 ∪ ctx.U5 c1)
  have hU_card : U.card = 7 := by
    have h1 := card_sdiff_add_card_inter (ctx.U5 c1) (ctx.U5 c0)
    rw [hX01_2, ctx.card_U5 c1, inter_comm] at h1
    have h2 := card_union_add_card_inter (ctx.U5 c0) (ctx.U5 c1)
    rw [ctx.card_U5 c0, ctx.card_U5 c1] at h2
    have hv0U : ctx.v0 ∈ ctx.U5 c0 ∪ ctx.U5 c1 := mem_union_left _ (ctx.v0_mem_U5 c0)
    dsimp only [U]; rw [card_erase_of_mem hv0U]; omega
  have hV5_card : V5.card = 5 := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ (ctx.U5 c0 ∪ ctx.U5 c1))
    have hv0U : ctx.v0 ∈ ctx.U5 c0 ∪ ctx.U5 c1 := mem_union_left _ (ctx.v0_mem_U5 c0)
    have hU8 : (ctx.U5 c0 ∪ ctx.U5 c1).card = 8 := by
      have := card_erase_of_mem hv0U; dsimp only [U] at hU_card; omega
    dsimp only [V5]; rw [card_univ, Fintype.card_fin, hU8] at h1; omega
  have hz0_nv0 : z0 ≠ ctx.v0 := fun h => hzw0.1 (h ▸ ctx.v0_mem_U5 c0)
  have hp0_nv0 : p0 ≠ ctx.v0 := fun h => hpw0.1 (h ▸ ctx.v0_mem_U5 c0)
  have hq0_nv0 : q0 ≠ ctx.v0 := fun h => hqw0.1 (h ▸ ctx.v0_mem_U5 c0)
  have hz0_U4e : z0 ∈ (ctx.U5 c_lo).erase ctx.v0 := mem_erase.mpr ⟨hz0_nv0, hz0_U4⟩
  have hp0_U4e : p0 ∈ (ctx.U5 c_lo).erase ctx.v0 := mem_erase.mpr ⟨hp0_nv0, hp0_U4⟩
  have hq0_U4e : q0 ∈ (ctx.U5 c_lo).erase ctx.v0 := mem_erase.mpr ⟨hq0_nv0, hq0_U4⟩
  have hz0_V5 : z0 ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hzw0.1 hzw1.1⟩
  have hp0_V5 : p0 ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hpw0.1 hp0_nU1⟩
  have hq0_V5 : q0 ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hqw0.1 hq0_nU1⟩
  have hU4e_card : ((ctx.U5 c_lo).erase ctx.v0).card = 5 := by
    rw [card_erase_of_mem (ctx.v0_mem_U5 c_lo), ctx.card_U5 c_lo]
  have hs_card : ∀ c : Fin 5, ((ctx.sOf c).erase ctx.v0).card = 2 := fun c => by
    rw [card_erase_of_mem (ctx.hsOf_v0 c), ctx.card3 (ctx.hsOf_mem c)]
  have hs_disj : ∀ a b : Fin 5, a ≠ b → Disjoint ((ctx.sOf a).erase ctx.v0) ((ctx.sOf b).erase ctx.v0) :=
    fun a b hab => disjoint_left.mpr fun x hxa hxb => by
      have hsub : ({ctx.v0, x} : Finset (Fin 13)) ⊆ ctx.sOf a ∩ ctx.sOf b :=
        insert_subset (mem_inter.mpr ⟨ctx.hsOf_v0 a, ctx.hsOf_v0 b⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
      have hle := (card_le_card hsub).trans (ctx.hlin3 (ctx.hsOf_mem a) (ctx.hsOf_mem b) (ctx.sOf_inj.ne hab))
      rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
  -- Unique 5th color c4 ∉ {c0, c1, c2, c_lo}
  have hc4_ex : ∃ c4 : Fin 5, c4 ≠ c0 ∧ c4 ≠ c1 ∧ c4 ≠ c2 ∧ c4 ≠ c_lo := by
    have h4 : (univ \ ({c0, c1, c2, c_lo} : Finset (Fin 5))).card = 1 := by
      have hcard4 : ({c0, c1, c2, c_lo} : Finset (Fin 5)).card = 4 := by
        rw [card_insert_of_notMem (by simp [hc01, hc02, hc0l]),
            card_insert_of_notMem (by simp [hc12, hc1l]), card_pair hc2l]
      have h := card_sdiff_add_card_eq_card (subset_univ ({c0, c1, c2, c_lo} : Finset (Fin 5)))
      rw [card_univ, Fintype.card_fin, hcard4] at h; omega
    obtain ⟨c4, hc4⟩ := card_pos.mp (by omega : 0 < (univ \ ({c0, c1, c2, c_lo} : Finset (Fin 5))).card)
    have hnot := (mem_sdiff.mp hc4).2
    simp only [mem_insert, mem_singleton, not_or] at hnot
    exact ⟨c4, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2⟩
  obtain ⟨c4, hc40, hc41, hc42, hc4l⟩ := hc4_ex
  -- Helper: covering inside V5 for p0 and q0
  have hcov_p : ∀ y ∈ V5, y ≠ z0 → y ≠ p0 → y ∈ ctx.N3 p0 ∨ ({p0, y} : Finset (Fin 13)) ∈ M5 :=
    fun y hy hyz hyp => ctx.not_mem_E0_imp_N3_or_M5 hyp.symm hpw0.1
      (fun h => (mem_sdiff.mp hy).2 (mem_union_left _ h))
      (hp0_nE y hyz (fun h => (mem_sdiff.mp hy).2 (mem_union_right _ (mem_sdiff.mp h).1)))
  have hcov_q : ∀ y ∈ V5, y ≠ z0 → y ≠ q0 → y ∈ ctx.N3 q0 ∨ ({q0, y} : Finset (Fin 13)) ∈ M5 :=
    fun y hy hyz hyq => ctx.not_mem_E0_imp_N3_or_M5 hyq.symm hqw0.1
      (fun h => (mem_sdiff.mp hy).2 (mem_union_left _ h))
      (hq0_nE y hyz (fun h => (mem_sdiff.mp hy).2 (mem_union_right _ (mem_sdiff.mp h).1)))
  -- Helper: Case 1 (p ∈ S, where {p, q} = {p0, q0})
  have hcase1 : ∀ p q : Fin 13, z0 ≠ p → z0 ≠ q → p ≠ q →
      ctx.d3 p ≤ 2 → ctx.d3 q ≤ 2 →
      ctx.isWeakM5 tight2 M5 p c0 → ctx.isWeakM5 tight2 M5 q c0 →
      p ∈ V5 → q ∈ V5 → p ∈ (ctx.U5 c_lo).erase ctx.v0 → q ∈ (ctx.U5 c_lo).erase ctx.v0 →
      (∀ y ∈ V5, y ≠ z0 → y ≠ p → y ∈ ctx.N3 p ∨ ({p, y} : Finset (Fin 13)) ∈ M5) →
      (∀ y ∈ V5, y ≠ z0 → y ≠ q → y ∈ ctx.N3 q ∨ ({q, y} : Finset (Fin 13)) ∈ M5) →
      p ∈ S → False := by
    intro p q hzp hzq hpq hpd2 hqd2 hpw hqw hpV5 hqV5 hpU4e hqU4e hcp hcq hpS
    have hpw2 : ctx.isWeakM5 tight2 M5 p c2 := hS_w2 p hpS
    -- Step 1: U5 c2 ∩ V5 ⊆ {z0}
    have hU2_V5 : ∀ u ∈ ctx.U5 c2, u ∈ V5 → u = z0 := fun u hu2 huV5 => by
      by_contra huz
      have hup : u ≠ p := fun h => hpw2.1 (h ▸ hu2)
      have huv0 : u ≠ ctx.v0 := fun h => (mem_sdiff.mp huV5).2 (mem_union_left _ (h ▸ ctx.v0_mem_U5 c0))
      rcases hcp u huV5 huz hup with hN | hM
      · exact hpw2.2.2.1 ⟨u, mem_inter.mpr ⟨mem_erase.mpr ⟨huv0, hu2⟩, hN⟩⟩
      · exact hpw2.2.2.2 ⟨{p, u}, hM, mem_insert_self _ _, not_disjoint_iff.mpr ⟨u, mem_insert_of_mem (mem_singleton_self _), hu2⟩⟩
    -- Step 2: z0 ∉ U5 c2
    have hz0_nU2 : z0 ∉ ctx.U5 c2 := fun hz2 => by
      rcases mem_union.mp (mem_erase.mp hz0_U4e).2 with hzs | hzb
      · -- z0 ∈ sOf c_lo -> z0 ∉ sOf c2 -> z0 ∈ bOf c2 -> bOf c2 ⊆ V5 (size 3!), contradicting hU2_V5!
        have hz_ns2 : z0 ∉ ctx.sOf c2 := fun h =>
          disjoint_left.mp (hs_disj c_lo c2 hc2l.symm) (mem_erase.mpr ⟨hz0_nv0, hzs⟩) (mem_erase.mpr ⟨hz0_nv0, h⟩)
        have hz_b2 : z0 ∈ ctx.bOf c2 := (mem_union.mp hz2).resolve_left hz_ns2
        have hb2_V5 : ctx.bOf c2 ⊆ V5 := fun x hx => mem_sdiff.mpr ⟨mem_univ _, fun hU => by
          rcases mem_union.mp hU with h0 | h1
          · exact disjoint_left.mp (ctx.weak_triple_disj (ctx.hbOf_mem c2) hz_b2 hz0_nv0 hzw0) (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c2 (h ▸ hx), hx⟩) h0
          · exact disjoint_left.mp (ctx.weak_triple_disj (ctx.hbOf_mem c2) hz_b2 hz0_nv0 hzw1) (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c2 (h ▸ hx), hx⟩) h1⟩
        have hb2_sub_z : ctx.bOf c2 ⊆ {z0} := fun x hx =>
          mem_singleton.mpr (hU2_V5 x (mem_union_right _ hx) (hb2_V5 hx))
        have hle := card_le_card hb2_sub_z
        rw [ctx.card3 (ctx.hbOf_mem c2), card_singleton] at hle; omega
      · -- z0 ∈ bOf c_lo -> S is disjoint from bOf c_lo -> S ⊆ (sOf c_lo).erase v0 (size 2!), contradicting |S| = 3!
        have hS_sub_s : S ⊆ (ctx.sOf c_lo).erase ctx.v0 := fun x hxS => by
          have hx4 := hS_sub hxS
          have hxn_b : x ∉ ctx.bOf c_lo := fun hxb => by
            have hxw2 := hS_w2 x hxS
            exact disjoint_left.mp (ctx.weak_triple_disj (ctx.hbOf_mem c_lo) hxb (mem_erase.mp hx4).1 hxw2) (mem_erase.mpr ⟨hz0_nv0, hzb⟩) hz2
          exact mem_erase.mpr ⟨(mem_erase.mp hx4).1, (mem_union.mp (mem_erase.mp hx4).2).resolve_right hxn_b⟩
        have hle := card_le_card hS_sub_s
        rw [hS_card, hs_card c_lo] at hle; omega
    -- Step 3: (U5 c2).erase v0 ⊆ U
    have hU2_sub_U : (ctx.U5 c2).erase ctx.v0 ⊆ U := fun x hx => by
      have hxv0 : x ≠ ctx.v0 := (mem_erase.mp hx).1
      have hx2 : x ∈ ctx.U5 c2 := (mem_erase.mp hx).2
      by_contra hxnU
      have hxV5 : x ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun h => hxnU (mem_erase.mpr ⟨hxv0, h⟩)⟩
      exact hz0_nU2 (hU2_V5 x hx2 hxV5 ▸ hx2)
    -- Step 4: U \ (s0 ∪ s1 ∪ s2) = {u7}, and u7 ∈ bOf c0 ∩ bOf c1 ∩ bOf c2, and (U5 c0 ∪ U5 c2).erase v0 = U!
    let s0e := (ctx.sOf c0).erase ctx.v0
    let s1e := (ctx.sOf c1).erase ctx.v0
    let s2e := (ctx.sOf c2).erase ctx.v0
    have hs0_sub : s0e ⊆ U := fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_union_left _ (mem_union_left _ (mem_erase.mp hx).2)⟩
    have hs1_sub : s1e ⊆ U := fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_union_right _ (mem_union_left _ (mem_erase.mp hx).2)⟩
    have hs2_sub : s2e ⊆ U := fun x hx => hU2_sub_U (mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_union_left _ (mem_erase.mp hx).2⟩)
    have hs012_card : (s0e ∪ s1e ∪ s2e).card = 6 := by
      have hd01 : Disjoint s0e s1e := hs_disj c0 c1 hc01
      have hd01_2 : Disjoint (s0e ∪ s1e) s2e := disjoint_union_left.mpr ⟨hs_disj c0 c2 hc02, hs_disj c1 c2 hc12⟩
      rw [card_union_of_disjoint hd01_2, card_union_of_disjoint hd01, hs_card c0, hs_card c1, hs_card c2]
    have hs012_sub : s0e ∪ s1e ∪ s2e ⊆ U := union_subset (union_subset hs0_sub hs1_sub) hs2_sub
    have hu7_1 : (U \ (s0e ∪ s1e ∪ s2e)).card = 1 := by
      have h := card_sdiff_add_card_eq_card hs012_sub; rw [hs012_card, hU_card] at h; omega
    obtain ⟨u7, hu7_eq⟩ := card_eq_one.mp hu7_1
    have hu7_mem : u7 ∈ U \ (s0e ∪ s1e ∪ s2e) := hu7_eq.symm ▸ mem_singleton_self u7
    have hu7_U : u7 ∈ U := (mem_sdiff.mp hu7_mem).1
    have hu7_ns : u7 ∉ s0e ∪ s1e ∪ s2e := (mem_sdiff.mp hu7_mem).2
    have hu7_nv0 : u7 ≠ ctx.v0 := (mem_erase.mp hu7_U).1
    have hU_eq_s012u : U = insert u7 (s0e ∪ s1e ∪ s2e) := by
      ext x; simp only [mem_insert]
      constructor
      · intro hx; by_cases hs : x ∈ s0e ∪ s1e ∪ s2e
        · exact Or.inr hs
        · exact Or.inl (mem_singleton.mp (hu7_eq ▸ mem_sdiff.mpr ⟨hx, hs⟩))
      · rintro (rfl | hs); exact hu7_U; exact hs012_sub hs
    have hb_hits_u7 : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
        ctx.bOf a ⊆ U → (ctx.sOf b).erase ctx.v0 ⊆ s0e ∪ s1e ∪ s2e → (ctx.sOf c).erase ctx.v0 ⊆ s0e ∪ s1e ∪ s2e →
        s0e ∪ s1e ∪ s2e ⊆ (ctx.sOf a).erase ctx.v0 ∪ (ctx.sOf b).erase ctx.v0 ∪ (ctx.sOf c).erase ctx.v0 →
        u7 ∈ ctx.bOf a := by
      intro a b c hab hac _ hba _ _ hcov_s
      by_contra hnu7
      have hsub : ctx.bOf a ⊆ (ctx.bOf a ∩ ctx.sOf b) ∪ (ctx.bOf a ∩ ctx.sOf c) := fun x hx => by
        have hxU : x ∈ insert u7 (s0e ∪ s1e ∪ s2e) := hU_eq_s012u ▸ hba hx
        have hxs : x ∈ s0e ∪ s1e ∪ s2e := (mem_insert.mp hxU).resolve_left (fun h => hnu7 (h ▸ hx))
        have hxabc := hcov_s hxs
        rcases mem_union.mp hxabc with hxab | hxc
        · rcases mem_union.mp hxab with hxa | hxb
          · exact (disjoint_left.mp (ctx.disj_sOf_bOf a) (mem_erase.mp hxa).2 hx).elim
          · exact mem_union_left _ (mem_inter.mpr ⟨hx, (mem_erase.mp hxb).2⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hx, (mem_erase.mp hxc).2⟩)
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      have h1 := ctx.hlin3 (ctx.hbOf_mem a) (ctx.hsOf_mem b) (fun h => ctx.hbOf_nv0 a (h ▸ ctx.hsOf_v0 b))
      have h2 := ctx.hlin3 (ctx.hbOf_mem a) (ctx.hsOf_mem c) (fun h => ctx.hbOf_nv0 a (h ▸ ctx.hsOf_v0 c))
      rw [ctx.card3 (ctx.hbOf_mem a)] at hle; omega
    have hb0_sub_U : ctx.bOf c0 ⊆ U := fun x hx =>
      mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c0 (h ▸ hx), mem_union_left _ (mem_union_right _ hx)⟩
    have hb1_sub_U : ctx.bOf c1 ⊆ U := fun x hx =>
      mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c1 (h ▸ hx), mem_union_right _ (mem_union_right _ hx)⟩
    have hb2_sub_U : ctx.bOf c2 ⊆ U := fun x hx =>
      hU2_sub_U (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c2 (h ▸ hx), mem_union_right _ hx⟩)
    have hu7_b0 : u7 ∈ ctx.bOf c0 := hb_hits_u7 c0 c1 c2 hc01 hc02 hc12 hb0_sub_U
      (subset_union_left.trans' subset_union_right) subset_union_right subset_rfl
    have hu7_b2 : u7 ∈ ctx.bOf c2 := hb_hits_u7 c2 c0 c1 hc02.symm hc12.symm hc01 hb2_sub_U
      (subset_union_left.trans' subset_union_left) (subset_union_left.trans' subset_union_right)
      (fun x hx => by
        rcases mem_union.mp hx with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1
          · exact mem_union_left _ (mem_union_right _ h0)
          · exact mem_union_right _ h1
        · exact mem_union_left _ (mem_union_left _ h2))
    have hu7_U0 : u7 ∈ ctx.U5 c0 := mem_union_right _ hu7_b0
    have hu7_U2 : u7 ∈ ctx.U5 c2 := mem_union_right _ hu7_b2
    -- Also (U5 c0 ∪ U5 c2).erase v0 = U!
    have hU02_eq_U : (ctx.U5 c0 ∪ ctx.U5 c2).erase ctx.v0 = U := by
      have hsub : (ctx.U5 c0 ∪ ctx.U5 c2).erase ctx.v0 ⊆ U := fun x hx => by
        rcases mem_union.mp (mem_erase.mp hx).2 with h0 | h2
        · exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_union_left _ h0⟩
        · exact hU2_sub_U (mem_erase.mpr ⟨(mem_erase.mp hx).1, h2⟩)
      have hge := ctx.U5_union_2_ge_7 hc02
      exact eq_of_subset_of_card_le hsub (by rw [hU_card]; exact hge)
    -- Helper: any vertex v ∈ V5 that is weak at c0 AND c2 has no triple hitting U
    have hweak02_sub_V5 : ∀ v ∈ V5, ctx.isWeakM5 tight2 M5 v c0 → ctx.isWeakM5 tight2 M5 v c2 →
        ∀ t ∈ ctx.L3, v ∈ t → ctx.v0 ∉ t → t ⊆ V5 := fun v hvV5 hvw0 hvw2 t htL hvt htnv0 x hxt => by
      have hxv0 : x ≠ ctx.v0 := fun h => htnv0 (h ▸ hxt)
      have hvv0 : v ≠ ctx.v0 := fun h => hvw0.1 (h ▸ ctx.v0_mem_U5 c0)
      have hx_n0 : x ∉ ctx.U5 c0 := disjoint_left.mp (ctx.weak_triple_disj htL hvt hvv0 hvw0) (mem_erase.mpr ⟨hxv0, hxt⟩)
      have hx_n2 : x ∉ ctx.U5 c2 := disjoint_left.mp (ctx.weak_triple_disj htL hvt hvv0 hvw2) (mem_erase.mpr ⟨hxv0, hxt⟩)
      have hx_nU : x ∉ U := by
        rw [← hU02_eq_U]; intro h; rcases mem_union.mp (mem_erase.mp h).2 with h0 | h2
        · exact hx_n0 h0
        · exact hx_n2 h2
      exact mem_sdiff.mpr ⟨mem_univ _, fun h => hx_nU (mem_erase.mpr ⟨hxv0, h⟩)⟩
    -- Step 5: Split on u7 ∈ sOf c_lo vs u7 ∉ sOf c_lo!
    by_cases hu7_slo : u7 ∈ ctx.sOf c_lo
    · -- Subcase 1.1: u7 ∈ sOf c_lo!
      -- None of {z0, p, q} can be in sOf c_lo (all weak at c0 and u7 ∈ U5 c0), so bOf c_lo = {z0, p, q}!
      have hns_lo : ∀ v, ctx.isWeakM5 tight2 M5 v c0 → v ∉ ctx.sOf c_lo := fun v hvw hvs =>
        disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem c_lo) hvs
          (fun h => hvw.1 (h ▸ ctx.v0_mem_U5 c0)) hvw) (mem_erase.mpr ⟨hu7_nv0, hu7_slo⟩) hu7_U0
      have hz_b4 : z0 ∈ ctx.bOf c_lo := (mem_union.mp (mem_erase.mp hz0_U4e).2).resolve_left (hns_lo z0 hzw0)
      have hp_b4 : p ∈ ctx.bOf c_lo := (mem_union.mp (mem_erase.mp hpU4e).2).resolve_left (hns_lo p hpw)
      have hq_b4 : q ∈ ctx.bOf c_lo := (mem_union.mp (mem_erase.mp hqU4e).2).resolve_left (hns_lo q hqw)
      have hb4_eq : ctx.bOf c_lo = {z0, p, q} := by
        have hsub : ({z0, p, q} : Finset (Fin 13)) ⊆ ctx.bOf c_lo :=
          insert_subset hz_b4 (insert_subset hp_b4 (singleton_subset_iff.mpr hq_b4))
        have h3 : ({z0, p, q} : Finset (Fin 13)).card = 3 := by
          rw [card_insert_of_notMem (by simp [hzp, hzq]), card_pair hpq]
        exact (eq_of_subset_of_card_le hsub (by rw [ctx.card3 (ctx.hbOf_mem c_lo), h3])).symm
      -- Also S = bOf c_lo = {z0, p, q} (since u7 ∈ U5 c2 kills both vertices of (sOf c_lo).erase v0 from S!), so q ∈ S too!
      have hS_eq_b4 : S = ctx.bOf c_lo := by
        have hsub : S ⊆ ctx.bOf c_lo := fun x hxS => by
          have hx4 := hS_sub hxS
          have hxn_s : x ∉ ctx.sOf c_lo := fun hxs =>
            disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem c_lo) hxs (mem_erase.mp hx4).1 (hS_w2 x hxS))
              (mem_erase.mpr ⟨hu7_nv0, hu7_slo⟩) hu7_U2
          exact (mem_union.mp (mem_erase.mp hx4).2).resolve_left hxn_s
        exact eq_of_subset_of_card_le hsub (by rw [ctx.card3 (ctx.hbOf_mem c_lo), hS_card])
      have hqw2 : ctx.isWeakM5 tight2 M5 q c2 := hS_w2 q (hS_eq_b4.symm ▸ hq_b4)
      -- Let {w1, w2} = V5 \ {z0, p, q} (size 2)!
      have hb4_sub_V5 : ctx.bOf c_lo ⊆ V5 := hb4_eq.symm ▸ insert_subset hz0_V5 (insert_subset hpV5 (singleton_subset_iff.mpr hqV5))
      have hW2_card : (V5 \ ctx.bOf c_lo).card = 2 := by
        have h := card_sdiff_add_card_eq_card hb4_sub_V5
        rw [ctx.card3 (ctx.hbOf_mem c_lo), hV5_card] at h; omega
      obtain ⟨w1, w2, hw12, hW2_eq⟩ := card_eq_two.mp hW2_card
      have hw1_V5 : w1 ∈ V5 := (mem_sdiff.mp (hW2_eq.symm ▸ mem_insert_self _ _)).1
      have hw2_V5 : w2 ∈ V5 := (mem_sdiff.mp (hW2_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
      have hw1_nb4 : w1 ∉ ctx.bOf c_lo := (mem_sdiff.mp (hW2_eq.symm ▸ mem_insert_self _ _)).2
      have hw2_nb4 : w2 ∉ ctx.bOf c_lo := (mem_sdiff.mp (hW2_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2
      -- sOf c4 ⊆ V5 (disjoint from s0, s1, s2, and sOf c_lo which contains u7)!
      have hs4_sub_V5 : (ctx.sOf c4).erase ctx.v0 ⊆ V5 := fun x hx => by
        have hxv0 : x ≠ ctx.v0 := (mem_erase.mp hx).1
        have hxnU : x ∉ U := by
          rw [hU_eq_s012u]; intro h
          rcases mem_insert.mp h with rfl | h012
          · exact disjoint_left.mp (hs_disj c4 c_lo hc4l) hx (mem_erase.mpr ⟨hu7_nv0, hu7_slo⟩)
          · rcases mem_union.mp h012 with h01 | h2
            · rcases mem_union.mp h01 with h0 | h1
              · exact disjoint_left.mp (hs_disj c4 c0 hc40) hx h0
              · exact disjoint_left.mp (hs_disj c4 c1 hc41) hx h1
            · exact disjoint_left.mp (hs_disj c4 c2 hc42) hx h2
        exact mem_sdiff.mpr ⟨mem_univ _, fun h => hxnU (mem_erase.mpr ⟨hxv0, h⟩)⟩
      -- sOf c4 hits {w1, w2} (since |sOf c4 \ {v0}| = 2 and |sOf c4 ∩ bOf c_lo| ≤ 1)!
      have hs4_hits_W2 : ((ctx.sOf c4).erase ctx.v0 ∩ {w1, w2}).Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        have hsub : (ctx.sOf c4).erase ctx.v0 ⊆ ctx.sOf c4 ∩ ctx.bOf c_lo := fun x hx => by
          have hxV5 := hs4_sub_V5 hx
          have hxb : x ∈ ctx.bOf c_lo := by
            by_contra hnb
            have hxW : x ∈ ({w1, w2} : Finset (Fin 13)) := hW2_eq ▸ mem_sdiff.mpr ⟨hxV5, hnb⟩
            exact absurd (mem_inter.mpr ⟨hx, hxW⟩) (by rw [hempty]; exact notMem_empty x)
          exact mem_inter.mpr ⟨(mem_erase.mp hx).2, hxb⟩
        have hle := (card_le_card hsub).trans (ctx.hlin3 (ctx.hsOf_mem c4) (ctx.hbOf_mem c_lo)
          (fun h => ctx.hbOf_nv0 c_lo (h ▸ ctx.hsOf_v0 c4)))
        rw [hs_card c4] at hle; omega
      -- Helper: any triple t = {x, w1, w2} with x ∈ {p, q} MUST be b5a or b5b, hence {w1, w2} ⊆ Ulast!
      have htriple_ulast : ∀ x ∈ ({p, q} : Finset (Fin 13)),
          ({x, w1, w2} : Finset (Fin 13)) ∈ ctx.L3 → w1 ∈ ctx.Ulast ∧ w2 ∈ ctx.Ulast := by
        intro x hx htL
        have hxb4 : x ∈ ctx.bOf c_lo := by
          rcases mem_insert.mp hx with rfl | hx'; exact hp_b4; rw [mem_singleton.mp hx']; exact hq_b4
        have hxV5 : x ∈ V5 := hb4_sub_V5 hxb4
        have htnv0 : ctx.v0 ∉ ({x, w1, w2} : Finset (Fin 13)) := fun hv0 => by
          simp only [mem_insert, mem_singleton] at hv0
          rcases hv0 with rfl | rfl | rfl
          · exact (mem_sdiff.mp hxV5).2 (mem_union_left _ (ctx.v0_mem_U5 c0))
          · exact (mem_sdiff.mp hw1_V5).2 (mem_union_left _ (ctx.v0_mem_U5 c0))
          · exact (mem_sdiff.mp hw2_V5).2 (mem_union_left _ (ctx.v0_mem_U5 c0))
        have hne_s : ∀ c : Fin 5, ({x, w1, w2} : Finset (Fin 13)) ≠ ctx.sOf c := fun c h => htnv0 (h ▸ ctx.hsOf_v0 c)
        have hne_b : ∀ c : Fin 5, ({x, w1, w2} : Finset (Fin 13)) ≠ ctx.bOf c := fun c h => by
          by_cases hc : c = c0 ∨ c = c1 ∨ c = c2
          · have hw1_in : w1 ∈ ctx.bOf c := h ▸ mem_insert_of_mem (mem_insert_self _ _)
            have hw1U : w1 ∈ U := by
              rcases hc with rfl | rfl | rfl
              · exact hb0_sub_U hw1_in
              · exact hb1_sub_U hw1_in
              · exact hb2_sub_U hw1_in
            exact (mem_sdiff.mp hw1_V5).2 (mem_erase.mp hw1U).2
          · push Not at hc
            by_cases hcl : c = c_lo
            · exact hw1_nb4 (hcl ▸ h ▸ mem_insert_of_mem (mem_insert_self _ _))
            · have hcc4 : c = c4 := by
                have hmem : c ∈ ({c0, c1, c2, c_lo, c4} : Finset (Fin 5)) := by
                  have h5 : ({c0, c1, c2, c_lo, c4} : Finset (Fin 5)) = univ :=
                    eq_univ_of_card _ (by
                      rw [card_insert_of_notMem (by simp [hc01, hc02, hc0l, hc40.symm]),
                          card_insert_of_notMem (by simp [hc12, hc1l, hc41.symm]),
                          card_insert_of_notMem (by simp [hc2l, hc42.symm]),
                          card_pair hc4l.symm, Fintype.card_fin])
                  rw [h5]; exact mem_univ c
                simp only [mem_insert, mem_singleton] at hmem
                rcases hmem with rfl | rfl | rfl | rfl | rfl
                · exact (hc.1 rfl).elim
                · exact (hc.2.1 rfl).elim
                · exact (hc.2.2 rfl).elim
                · exact (hcl rfl).elim
                · rfl
              rw [hcc4] at h
              obtain ⟨u, hu⟩ := hs4_hits_W2
              have hu_s4 : u ∈ ctx.sOf c4 := (mem_erase.mp (mem_inter.mp hu).1).2
              have hu_b4 : u ∈ ctx.bOf c4 := h ▸ mem_insert_of_mem (mem_inter.mp hu).2
              exact disjoint_left.mp (ctx.disj_sOf_bOf c4) hu_s4 hu_b4
        have htab : ({x, w1, w2} : Finset (Fin 13)) = ctx.b5a ∨ ({x, w1, w2} : Finset (Fin 13)) = ctx.b5b := by
          rcases ctx.hL3_eq _ htL with ⟨c, hc | hc⟩ | ha | hb
          · exact (hne_s c hc).elim
          · exact (hne_b c hc).elim
          · exact Or.inl ha
          · exact Or.inr hb
        rcases htab with ha | hb
        · exact ⟨mem_union_left _ (ha ▸ mem_insert_of_mem (mem_insert_self _ _)),
                 mem_union_left _ (ha ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))⟩
        · exact ⟨mem_union_right _ (hb ▸ mem_insert_of_mem (mem_insert_self _ _)),
                 mem_union_right _ (hb ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))⟩
      -- Helper: any x ∈ {p, q} with x ∉ sOf c4 MUST have {x, w1, w2} ∈ L3!
      have hout_forces_triple : ∀ x ∈ ({p, q} : Finset (Fin 13)),
          x ∉ ctx.sOf c4 →
          ctx.isWeakM5 tight2 M5 x c0 → ctx.isWeakM5 tight2 M5 x c2 →
          (∀ y ∈ V5, y ≠ z0 → y ≠ x → y ∈ ctx.N3 x ∨ ({x, y} : Finset (Fin 13)) ∈ M5) →
          ({x, w1, w2} : Finset (Fin 13)) ∈ ctx.L3 := by
        intro x hx hx_ns4 hxw0 hxw2 hcx
        have hxb4 : x ∈ ctx.bOf c_lo := by
          rcases mem_insert.mp hx with rfl | hx'; exact hp_b4; rw [mem_singleton.mp hx']; exact hq_b4
        have hxV5 : x ∈ V5 := hb4_sub_V5 hxb4
        have hxz : x ≠ z0 := by
          rcases mem_insert.mp hx with rfl | hx'; exact hzp.symm; rw [mem_singleton.mp hx']; exact hzq.symm
        have hw1z : w1 ≠ z0 := fun h => hw1_nb4 (h ▸ hz_b4)
        have hw2z : w2 ≠ z0 := fun h => hw2_nb4 (h ▸ hz_b4)
        have hw1x : w1 ≠ x := fun h => hw1_nb4 (h ▸ hxb4)
        have hw2x : w2 ≠ x := fun h => hw2_nb4 (h ▸ hxb4)
        -- x has NO star triple at all! (x ∈ V5 so x ∉ s0, s1, s2; x ∈ bOf c_lo so x ∉ sOf c_lo; x ∉ sOf c4 by hyp!)
        have hx_nstar : ∀ c : Fin 5, x ∉ ctx.sOf c := fun c hxs => by
          have hxv0 : x ≠ ctx.v0 := fun h => hxw0.1 (h ▸ ctx.v0_mem_U5 c0)
          have hxe : x ∈ (ctx.sOf c).erase ctx.v0 := mem_erase.mpr ⟨hxv0, hxs⟩
          by_cases hc : c = c0 ∨ c = c1 ∨ c = c2
          · have hxU : x ∈ U := by
              rcases hc with rfl | rfl | rfl
              · exact hs0_sub hxe
              · exact hs1_sub hxe
              · exact hs2_sub hxe
            exact (mem_sdiff.mp hxV5).2 (mem_erase.mp hxU).2
          · push Not at hc
            by_cases hcl : c = c_lo
            · exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (hcl ▸ hxs) hxb4
            · have hcc4 : c = c4 := by
                have h5 : ({c0, c1, c2, c_lo, c4} : Finset (Fin 5)) = univ :=
                  eq_univ_of_card _ (by
                    rw [card_insert_of_notMem (by simp [hc01, hc02, hc0l, hc40.symm]),
                        card_insert_of_notMem (by simp [hc12, hc1l, hc41.symm]),
                        card_insert_of_notMem (by simp [hc2l, hc42.symm]),
                        card_pair hc4l.symm, Fintype.card_fin])
                have hmem : c ∈ ({c0, c1, c2, c_lo, c4} : Finset (Fin 5)) := h5 ▸ mem_univ c
                simp only [mem_insert, mem_singleton] at hmem
                rcases hmem with rfl | rfl | rfl | rfl | rfl
                · exact (hc.1 rfl).elim
                · exact (hc.2.1 rfl).elim
                · exact (hc.2.2 rfl).elim
                · exact (hcl rfl).elim
                · rfl
              exact hx_ns4 (hcc4 ▸ hxs)
        -- Since M5 hits at most one of {w1, w2}, at least one of {w1, w2} is in N3 x!
        have hN_one : w1 ∈ ctx.N3 x ∨ w2 ∈ ctx.N3 x := by
          rcases hcx w1 hw1_V5 hw1z hw1x with h1 | hM1
          · exact Or.inl h1
          · rcases hcx w2 hw2_V5 hw2z hw2x with h2 | hM2
            · exact Or.inr h2
            · have hne : ({x, w1} : Finset (Fin 13)) ≠ {x, w2} := fun heq => by
                have : w1 ∈ ({x, w2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
                rcases mem_insert.mp this with h' | h'
                · exact hw1x h'
                · exact hw12 (mem_singleton.mp h')
              exact (disjoint_left.mp (hM5.2 _ hM1 _ hM2 hne) (mem_insert_self _ _) (mem_insert_self _ _)).elim
        -- Any triple t ≠ bOf c_lo containing x and w ∈ {w1, w2} lies in V5, hits bOf c_lo ONLY at x, so t = {x, w1, w2}!
        have htriple_from_N : ∀ w ∈ ({w1, w2} : Finset (Fin 13)), w ∈ ctx.N3 x → ({x, w1, w2} : Finset (Fin 13)) ∈ ctx.L3 := by
          intro w hw hNw
          obtain ⟨_, t, htL, hxt, hwt⟩ := (mem_filter.mp hNw).2
          have htnv0 : ctx.v0 ∉ t := fun hv0 => by
            obtain ⟨c, _, hc⟩ := mem_image.mp (ctx.star_filter_eq ▸ mem_filter.mpr ⟨htL, hv0⟩)
            exact hx_nstar c (hc ▸ hxt)
          have ht_sub_V5 : t ⊆ V5 := hweak02_sub_V5 x hxV5 hxw0 hxw2 t htL hxt htnv0
          have ht_neb4 : t ≠ ctx.bOf c_lo := fun h => by
            rcases mem_insert.mp hw with rfl | hw'
            · exact hw1_nb4 (h ▸ hwt)
            · exact hw2_nb4 (mem_singleton.mp hw' ▸ h ▸ hwt)
          have ht_sub : t ⊆ ({x, w1, w2} : Finset (Fin 13)) := fun y hyt => by
            by_cases hyx : y = x
            · exact hyx ▸ mem_insert_self _ _
            · have hy_nb4 : y ∉ ctx.bOf c_lo := fun hyb4 => by
                have h2 : ({x, y} : Finset (Fin 13)) ⊆ t ∩ ctx.bOf c_lo :=
                  insert_subset (mem_inter.mpr ⟨hxt, hxb4⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyt, hyb4⟩))
                have hle := (card_le_card h2).trans (ctx.hlin3 htL (ctx.hbOf_mem c_lo) ht_neb4)
                rw [card_pair (Ne.symm hyx)] at hle; omega
              have hyW : y ∈ ({w1, w2} : Finset (Fin 13)) := hW2_eq ▸ mem_sdiff.mpr ⟨ht_sub_V5 hyt, hy_nb4⟩
              exact mem_insert_of_mem hyW
          have h3 : ({x, w1, w2} : Finset (Fin 13)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hw1x.symm, hw2x.symm]), card_pair hw12]
          have hteq : t = {x, w1, w2} := eq_of_subset_of_card_le ht_sub (by rw [ctx.card3 htL, h3])
          exact hteq ▸ htL
        rcases hN_one with h1 | h2
        · exact htriple_from_N w1 (mem_insert_self _ _) h1
        · exact htriple_from_N w2 (mem_insert_of_mem (mem_singleton_self _)) h2
      -- Now at most ONE of {p, q} can be in sOf c4 (since |sOf c4 ∩ bOf c_lo| ≤ 1)!
      have hnot_both_s4 : ¬ (p ∈ ctx.sOf c4 ∧ q ∈ ctx.sOf c4) := fun ⟨hp4, hq4⟩ => by
        have h2 : ({p, q} : Finset (Fin 13)) ⊆ ctx.sOf c4 ∩ ctx.bOf c_lo :=
          insert_subset (mem_inter.mpr ⟨hp4, hp_b4⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hq4, hq_b4⟩))
        have hle := (card_le_card h2).trans (ctx.hlin3 (ctx.hsOf_mem c4) (ctx.hbOf_mem c_lo)
          (fun h => ctx.hbOf_nv0 c_lo (h ▸ ctx.hsOf_v0 c4)))
        rw [card_pair hpq] at hle; omega
      -- Let x ∈ {p, q} with x ∉ sOf c4 and y the other element of {p, q}!
      have hkill_xy : ∀ x y : Fin 13, x ∈ ({p, q} : Finset (Fin 13)) → y ∈ ({p, q} : Finset (Fin 13)) →
          x ≠ y → x ∉ ctx.sOf c4 → ctx.d3 y ≤ 2 →
          ctx.isWeakM5 tight2 M5 x c0 → ctx.isWeakM5 tight2 M5 x c2 →
          (∀ u ∈ V5, u ≠ z0 → u ≠ x → u ∈ ctx.N3 x ∨ ({x, u} : Finset (Fin 13)) ∈ M5) →
          (∀ u ∈ V5, u ≠ z0 → u ≠ y → u ∈ ctx.N3 y ∨ ({y, u} : Finset (Fin 13)) ∈ M5) → False := by
        intro x y hx hy hxy hx_ns4 hyd2 hxw0 hxw2 hcx hcy
        have htxL : ({x, w1, w2} : Finset (Fin 13)) ∈ ctx.L3 := hout_forces_triple x hx hx_ns4 hxw0 hxw2 hcx
        have ⟨hw1Ul, hw2Ul⟩ := htriple_ulast x hx htxL
        have hyb4 : y ∈ ctx.bOf c_lo := by
          rcases mem_insert.mp hy with rfl | hy'; exact hp_b4; rw [mem_singleton.mp hy']; exact hq_b4
        have hw1z : w1 ≠ z0 := fun h => hw1_nb4 (h ▸ hz_b4)
        have hw2z : w2 ≠ z0 := fun h => hw2_nb4 (h ▸ hz_b4)
        have hw1y : w1 ≠ y := fun h => hw1_nb4 (h ▸ hyb4)
        have hw2y : w2 ≠ y := fun h => hw2_nb4 (h ▸ hyb4)
        -- Neither w1 nor w2 can be in M5 (since both are in Ulast, disjoint from W5)!
        have hw1_nM : ({y, w1} : Finset (Fin 13)) ∉ M5 := fun hM =>
          (mem_sdiff.mp ((mem_filter.mp (hM5.1 hM)).2 (mem_insert_of_mem (mem_singleton_self _)))).2 hw1Ul
        have hw2_nM : ({y, w2} : Finset (Fin 13)) ∉ M5 := fun hM =>
          (mem_sdiff.mp ((mem_filter.mp (hM5.1 hM)).2 (mem_insert_of_mem (mem_singleton_self _)))).2 hw2Ul
        have hyw1N : w1 ∈ ctx.N3 y := (hcy w1 hw1_V5 hw1z hw1y).resolve_right hw1_nM
        have hyw2N : w2 ∈ ctx.N3 y := (hcy w2 hw2_V5 hw2z hw2y).resolve_right hw2_nM
        obtain ⟨_, t1, ht1L, hyt1, hw1t1⟩ := (mem_filter.mp hyw1N).2
        obtain ⟨_, t2, ht2L, hyt2, hw2t2⟩ := (mem_filter.mp hyw2N).2
        have ht1_neb4 : t1 ≠ ctx.bOf c_lo := fun h => hw1_nb4 (h ▸ hw1t1)
        have ht2_neb4 : t2 ≠ ctx.bOf c_lo := fun h => hw2_nb4 (h ▸ hw2t2)
        have ht1_ne_t2 : t1 ≠ t2 := fun h => by
          have ht1_ne_tx : t1 ≠ {x, w1, w2} := fun heq => by
            have hy_in : y ∈ ({x, w1, w2} : Finset (Fin 13)) := heq ▸ hyt1
            simp only [mem_insert, mem_singleton] at hy_in
            rcases hy_in with rfl | rfl | rfl
            · exact hxy rfl
            · exact hw1y rfl
            · exact hw2y rfl
          have h2 : ({w1, w2} : Finset (Fin 13)) ⊆ t1 ∩ {x, w1, w2} :=
            insert_subset (mem_inter.mpr ⟨hw1t1, mem_insert_of_mem (mem_insert_self _ _)⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hw2t2, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩))
          have hle := (card_le_card h2).trans (ctx.hlin3 ht1L htxL ht1_ne_tx)
          rw [card_pair hw12] at hle; omega
        have h3 : ({ctx.bOf c_lo, t1, t2} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun t => y ∈ t := fun t ht => by
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨ctx.hbOf_mem c_lo, hyb4⟩
          · exact mem_filter.mpr ⟨ht1L, hyt1⟩
          · exact mem_filter.mpr ⟨ht2L, hyt2⟩
        have hle := card_le_card h3
        rw [card_insert_of_notMem (by simp [ht1_neb4.symm, ht2_neb4.symm]), card_pair ht1_ne_t2] at hle
        change 3 ≤ ctx.d3 y at hle; omega
      by_cases hp4 : p ∈ ctx.sOf c4
      · exact hkill_xy q p (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _) hpq.symm
          (fun hq4 => hnot_both_s4 ⟨hp4, hq4⟩) hpd2 hqw hqw2 hcq hcp
      · exact hkill_xy p q (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hpq
          hp4 hqd2 hpw hpw2 hcp hcq
    · -- Subcase 1.2: u7 ∉ sOf c_lo!
      -- Then (sOf c_lo).erase v0 ⊆ V5!
      have hslo_sub_V5 : (ctx.sOf c_lo).erase ctx.v0 ⊆ V5 := fun x hx => by
        have hxv0 : x ≠ ctx.v0 := (mem_erase.mp hx).1
        have hxnU : x ∉ U := by
          rw [hU_eq_s012u]; intro h
          rcases mem_insert.mp h with rfl | h012
          · exact hu7_slo (mem_erase.mp hx).2
          · rcases mem_union.mp h012 with h01 | h2
            · rcases mem_union.mp h01 with h0 | h1
              · exact disjoint_left.mp (hs_disj c_lo c0 hc0l.symm) hx h0
              · exact disjoint_left.mp (hs_disj c_lo c1 hc1l.symm) hx h1
            · exact disjoint_left.mp (hs_disj c_lo c2 hc2l.symm) hx h2
        exact mem_sdiff.mpr ⟨mem_univ _, fun h => hxnU (mem_erase.mpr ⟨hxv0, h⟩)⟩
      -- Both {z0, p, q} (size 3) and S (size 3) must hit bOf c_lo (since |(sOf c_lo).erase v0| = 2)!
      have hhits_b4 : ∀ T : Finset (Fin 13), T ⊆ (ctx.U5 c_lo).erase ctx.v0 → T.card = 3 →
          (T ∩ ctx.bOf c_lo).Nonempty := fun T hT hT3 => by
        by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
        have hsub : T ⊆ (ctx.sOf c_lo).erase ctx.v0 := fun x hx => by
          have hxb : x ∉ ctx.bOf c_lo := fun hb => absurd (mem_inter.mpr ⟨hx, hb⟩) (by rw [hempty]; exact notMem_empty x)
          exact mem_erase.mpr ⟨(mem_erase.mp (hT hx)).1, (mem_union.mp (mem_erase.mp (hT hx)).2).resolve_right hxb⟩
        have hle := card_le_card hsub; rw [hT3, hs_card c_lo] at hle; omega
      have hA_3 : ({z0, p, q} : Finset (Fin 13)).card = 3 := by
        rw [card_insert_of_notMem (by simp [hzp, hzq]), card_pair hpq]
      obtain ⟨va, hva⟩ := hhits_b4 {z0, p, q} (insert_subset hz0_U4e (insert_subset hpU4e (singleton_subset_iff.mpr hqU4e))) hA_3
      obtain ⟨vs, hvs⟩ := hhits_b4 S hS_sub hS_card
      have hva_w0 : ctx.isWeakM5 tight2 M5 va c0 := by
        have h1 := (mem_inter.mp hva).1; simp only [mem_insert, mem_singleton] at h1
        rcases h1 with rfl | rfl | rfl; exact hzw0; exact hpw; exact hqw
      have hvs_w2 : ctx.isWeakM5 tight2 M5 vs c2 := hS_w2 vs (mem_inter.mp hvs).1
      -- Hence bOf c_lo is disjoint from U5 c0 ∪ U5 c2 = U (erasing v0), so bOf c_lo ⊆ V5 and (U5 c_lo).erase v0 = V5!
      have hb4_sub_V5 : ctx.bOf c_lo ⊆ V5 := fun x hx => by
        have hxv0 : x ≠ ctx.v0 := fun h => ctx.hbOf_nv0 c_lo (h ▸ hx)
        have hxn0 : x ∉ ctx.U5 c0 := disjoint_left.mp
          (ctx.weak_triple_disj (ctx.hbOf_mem c_lo) (mem_inter.mp hva).2
            (fun h => ctx.hbOf_nv0 c_lo (h ▸ (mem_inter.mp hva).2)) hva_w0) (mem_erase.mpr ⟨hxv0, hx⟩)
        have hxn2 : x ∉ ctx.U5 c2 := disjoint_left.mp
          (ctx.weak_triple_disj (ctx.hbOf_mem c_lo) (mem_inter.mp hvs).2
            (fun h => ctx.hbOf_nv0 c_lo (h ▸ (mem_inter.mp hvs).2)) hvs_w2) (mem_erase.mpr ⟨hxv0, hx⟩)
        have hxnU : x ∉ U := by
          rw [← hU02_eq_U]; intro h; rcases mem_union.mp (mem_erase.mp h).2 with h0 | h2
          · exact hxn0 h0
          · exact hxn2 h2
        exact mem_sdiff.mpr ⟨mem_univ _, fun h => hxnU (mem_erase.mpr ⟨hxv0, h⟩)⟩
      have hU4e_eq_V5 : (ctx.U5 c_lo).erase ctx.v0 = V5 := by
        have hsub : (ctx.U5 c_lo).erase ctx.v0 ⊆ V5 := fun x hx => by
          rcases mem_union.mp (mem_erase.mp hx).2 with hs | hb
          · exact hslo_sub_V5 (mem_erase.mpr ⟨(mem_erase.mp hx).1, hs⟩)
          · exact hb4_sub_V5 hb
        exact eq_of_subset_of_card_le hsub (by rw [hV5_card, hU4e_card])
      -- Now (sOf c4).erase v0 ⊆ bOf c_lo ∪ {u7}, and |sOf c4 ∩ bOf c_lo| ≤ 1 forces u7 ∈ sOf c4 and w4 ∈ sOf c4 ∩ bOf c_lo!
      have hs4_sub : (ctx.sOf c4).erase ctx.v0 ⊆ insert u7 (ctx.bOf c_lo) := fun x hx => by
        have hxv0 : x ≠ ctx.v0 := (mem_erase.mp hx).1
        by_cases hxU : x ∈ U
        · rw [hU_eq_s012u] at hxU
          rcases mem_insert.mp hxU with rfl | h012
          · exact mem_insert_self _ _
          · rcases mem_union.mp h012 with h01 | h2
            · rcases mem_union.mp h01 with h0 | h1
              · exact (disjoint_left.mp (hs_disj c4 c0 hc40) hx h0).elim
              · exact (disjoint_left.mp (hs_disj c4 c1 hc41) hx h1).elim
            · exact (disjoint_left.mp (hs_disj c4 c2 hc42) hx h2).elim
        · have hx4 : x ∈ (ctx.U5 c_lo).erase ctx.v0 := hU4e_eq_V5.symm ▸
            mem_sdiff.mpr ⟨mem_univ _, fun h => hxU (mem_erase.mpr ⟨hxv0, h⟩)⟩
          have hxn_slo : x ∉ ctx.sOf c_lo := fun hs =>
            disjoint_left.mp (hs_disj c4 c_lo hc4l) hx (mem_erase.mpr ⟨hxv0, hs⟩)
          exact mem_insert_of_mem ((mem_union.mp (mem_erase.mp hx4).2).resolve_left hxn_slo)
      have hu7_s4 : u7 ∈ ctx.sOf c4 := by
        by_contra hnu7
        have hsub : (ctx.sOf c4).erase ctx.v0 ⊆ ctx.sOf c4 ∩ ctx.bOf c_lo := fun x hx =>
          mem_inter.mpr ⟨(mem_erase.mp hx).2, (mem_insert.mp (hs4_sub hx)).resolve_left (fun h => hnu7 (h ▸ (mem_erase.mp hx).2))⟩
        have hle := (card_le_card hsub).trans (ctx.hlin3 (ctx.hsOf_mem c4) (ctx.hbOf_mem c_lo)
          (fun h => ctx.hbOf_nv0 c_lo (h ▸ ctx.hsOf_v0 c4)))
        rw [hs_card c4] at hle; omega
      have hs4_er_1 : (((ctx.sOf c4).erase ctx.v0).erase u7).card = 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hu7_nv0, hu7_s4⟩), hs_card c4]
      obtain ⟨w4, hw4_eq⟩ := card_eq_one.mp hs4_er_1
      have hw4_in : w4 ∈ ((ctx.sOf c4).erase ctx.v0).erase u7 := hw4_eq.symm ▸ mem_singleton_self w4
      have hw4_ne_u7 : w4 ≠ u7 := (mem_erase.mp hw4_in).1
      have hw4_s4e : w4 ∈ (ctx.sOf c4).erase ctx.v0 := (mem_erase.mp hw4_in).2
      have hw4_b4 : w4 ∈ ctx.bOf c_lo := (mem_insert.mp (hs4_sub hw4_s4e)).resolve_left hw4_ne_u7
      -- w4 is NEITHER weak at c0 NOR weak at c2 (since it shares sOf c4 with u7 ∈ U5 c0 ∩ U5 c2)!
      have hw4_nw0 : ¬ ctx.isWeakM5 tight2 M5 w4 c0 := fun hw =>
        disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem c4) (mem_erase.mp hw4_s4e).2 (mem_erase.mp hw4_s4e).1 hw)
          (mem_erase.mpr ⟨hu7_nv0, hu7_s4⟩) hu7_U0
      have hw4_nw2 : ¬ ctx.isWeakM5 tight2 M5 w4 c2 := fun hw =>
        disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem c4) (mem_erase.mp hw4_s4e).2 (mem_erase.mp hw4_s4e).1 hw)
          (mem_erase.mpr ⟨hu7_nv0, hu7_s4⟩) hu7_U2
      -- Helper: any u weak at c0 and v weak at c2 on opposite sides of U5 c_lo satisfy v ∉ N3 u!
      have hno_N3_opp : ∀ u v : Fin 13, u ∈ (ctx.U5 c_lo).erase ctx.v0 → v ∈ (ctx.U5 c_lo).erase ctx.v0 →
          ctx.isWeakM5 tight2 M5 u c0 → ctx.isWeakM5 tight2 M5 v c2 →
          ((u ∈ ctx.sOf c_lo ∧ v ∈ ctx.bOf c_lo) ∨ (u ∈ ctx.bOf c_lo ∧ v ∈ ctx.sOf c_lo)) →
          v ∉ ctx.N3 u := fun u v hu4 hv4 huw0 hvw2 hopp hN => by
        obtain ⟨_, t, htL, hut, hvt⟩ := (mem_filter.mp hN).2
        have htnv0 : ctx.v0 ∉ t := fun hv0 => by
          obtain ⟨c, _, hc⟩ := mem_image.mp (ctx.star_filter_eq ▸ mem_filter.mpr ⟨htL, hv0⟩)
          have ht_eq : t = ctx.sOf c := hc.symm
          rcases hopp with ⟨hus, hvb⟩ | ⟨hub, hvs⟩
          · have hce : c = c_lo := by
              by_contra hne
              exact disjoint_left.mp (hs_disj c c_lo hne)
                (mem_erase.mpr ⟨(mem_erase.mp hu4).1, ht_eq ▸ hut⟩) (mem_erase.mpr ⟨(mem_erase.mp hu4).1, hus⟩)
            exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (hce ▸ ht_eq ▸ hvt) hvb
          · have hce : c = c_lo := by
              by_contra hne
              exact disjoint_left.mp (hs_disj c c_lo hne)
                (mem_erase.mpr ⟨(mem_erase.mp hv4).1, ht_eq ▸ hvt⟩) (mem_erase.mpr ⟨(mem_erase.mp hv4).1, hvs⟩)
            exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (hce ▸ ht_eq ▸ hut) hub
        have ht_sub : t ⊆ (ctx.U5 c_lo).erase ctx.v0 := fun y hyt => by
          have hyv0 : y ≠ ctx.v0 := fun h => htnv0 (h ▸ hyt)
          have hyn0 : y ∉ ctx.U5 c0 := disjoint_left.mp (ctx.weak_triple_disj htL hut (mem_erase.mp hu4).1 huw0) (mem_erase.mpr ⟨hyv0, hyt⟩)
          have hyn2 : y ∉ ctx.U5 c2 := disjoint_left.mp (ctx.weak_triple_disj htL hvt (mem_erase.mp hv4).1 hvw2) (mem_erase.mpr ⟨hyv0, hyt⟩)
          have hynU : y ∉ U := by
            rw [← hU02_eq_U]; intro h; rcases mem_union.mp (mem_erase.mp h).2 with h0 | h2
            · exact hyn0 h0
            · exact hyn2 h2
          exact hU4e_eq_V5.symm ▸ mem_sdiff.mpr ⟨mem_univ _, fun h => hynU (mem_erase.mpr ⟨hyv0, h⟩)⟩
        have htb4 : t = ctx.bOf c_lo := ctx.no_extra_triple_in_U5_erase c_lo htL ht_sub
        rcases hopp with ⟨hus, _⟩ | ⟨_, hvs⟩
        · exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) hus (htb4 ▸ hut)
        · exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) hvs (htb4 ▸ hvt)
      -- Also p (weak at c0 AND c2, p ≠ w4) has NO N3-neighbor on the opposite side of U5 c_lo at all!
      have hp_no_opp : ∀ y ∈ (ctx.U5 c_lo).erase ctx.v0,
          ((p ∈ ctx.sOf c_lo ∧ y ∈ ctx.bOf c_lo) ∨ (p ∈ ctx.bOf c_lo ∧ y ∈ ctx.sOf c_lo)) →
          y ∉ ctx.N3 p := fun y hy4 hopp hN => by
        obtain ⟨_, t, htL, hpt, hyt⟩ := (mem_filter.mp hN).2
        have htnv0 : ctx.v0 ∉ t := fun hv0 => by
          obtain ⟨c, _, hc⟩ := mem_image.mp (ctx.star_filter_eq ▸ mem_filter.mpr ⟨htL, hv0⟩)
          have ht_eq : t = ctx.sOf c := hc.symm
          rcases hopp with ⟨hps, hyb⟩ | ⟨hpb, hys⟩
          · have hce : c = c_lo := by
              by_contra hne
              exact disjoint_left.mp (hs_disj c c_lo hne)
                (mem_erase.mpr ⟨(mem_erase.mp hpU4e).1, ht_eq ▸ hpt⟩) (mem_erase.mpr ⟨(mem_erase.mp hpU4e).1, hps⟩)
            exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (hce ▸ ht_eq ▸ hyt) hyb
          · have hce : c = c_lo := by
              by_contra hne
              exact disjoint_left.mp (hs_disj c c_lo hne)
                (mem_erase.mpr ⟨(mem_erase.mp hy4).1, ht_eq ▸ hyt⟩) (mem_erase.mpr ⟨(mem_erase.mp hy4).1, hys⟩)
            exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (hce ▸ ht_eq ▸ hpt) hpb
        have ht_sub : t ⊆ (ctx.U5 c_lo).erase ctx.v0 := hU4e_eq_V5.symm ▸ hweak02_sub_V5 p hpV5 hpw hpw2 t htL hpt htnv0
        have htb4 : t = ctx.bOf c_lo := ctx.no_extra_triple_in_U5_erase c_lo htL ht_sub
        rcases hopp with ⟨hps, _⟩ | ⟨_, hys⟩
        · exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) hps (htb4 ▸ hpt)
        · exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) hys (htb4 ▸ hyt)
      -- Split on p ∈ sOf c_lo vs p ∈ bOf c_lo!
      rcases mem_union.mp (mem_erase.mp hpU4e).2 with hps | hpb
      · -- p ∈ sOf c_lo: bOf c_lo \ {z0} has size ≥ 2, ALL in V5 \ {z0, p}, and none in N3 p -> 2 M5-edges at p!
        have hb_ge2 : 2 ≤ ((ctx.bOf c_lo).erase z0).card := by
          have := card_erase_le (a := z0) (s := ctx.bOf c_lo)
          by_cases hzb : z0 ∈ ctx.bOf c_lo
          · rw [card_erase_of_mem hzb, ctx.card3 (ctx.hbOf_mem c_lo)]
          · rw [erase_eq_of_notMem hzb, ctx.card3 (ctx.hbOf_mem c_lo)]; omega
        obtain ⟨b1, hb1⟩ := card_pos.mp (by omega : 0 < ((ctx.bOf c_lo).erase z0).card)
        obtain ⟨b2, hb2⟩ := card_pos.mp (by rw [card_erase_of_mem hb1]; omega :
          0 < (((ctx.bOf c_lo).erase z0).erase b1).card)
        have hb1z : b1 ≠ z0 := (mem_erase.mp hb1).1
        have hb1b : b1 ∈ ctx.bOf c_lo := (mem_erase.mp hb1).2
        have hb21 : b2 ≠ b1 := (mem_erase.mp hb2).1
        have hb2z : b2 ≠ z0 := (mem_erase.mp (mem_erase.mp hb2).2).1
        have hb2b : b2 ∈ ctx.bOf c_lo := (mem_erase.mp (mem_erase.mp hb2).2).2
        have hb1p : b1 ≠ p := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) hps (h ▸ hb1b)
        have hb2p : b2 ≠ p := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) hps (h ▸ hb2b)
        have hM1 : ({p, b1} : Finset (Fin 13)) ∈ M5 :=
          (hcp b1 (hb4_sub_V5 hb1b) hb1z hb1p).resolve_left
            (hp_no_opp b1 (hU4e_eq_V5.symm ▸ hb4_sub_V5 hb1b) (Or.inl ⟨hps, hb1b⟩))
        have hM2 : ({p, b2} : Finset (Fin 13)) ∈ M5 :=
          (hcp b2 (hb4_sub_V5 hb2b) hb2z hb2p).resolve_left
            (hp_no_opp b2 (hU4e_eq_V5.symm ▸ hb4_sub_V5 hb2b) (Or.inl ⟨hps, hb2b⟩))
        have hne : ({p, b1} : Finset (Fin 13)) ≠ {p, b2} := fun heq => by
          have : b1 ∈ ({p, b2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp this with h' | h'
          · exact hb1p h'
          · exact hb21 (mem_singleton.mp h').symm
        exact disjoint_left.mp (hM5.2 _ hM1 _ hM2 hne) (mem_insert_self _ _) (mem_insert_self _ _)
      · -- p ∈ bOf c_lo! Split on z0 ∈ bOf c_lo vs z0 ∈ sOf c_lo!
        rcases mem_union.mp (mem_erase.mp hz0_U4e).2 with hzs | hzb
        · -- z0 ∈ sOf c_lo: let s' be the other vertex of (sOf c_lo).erase v0!
          have hs'_1 : (((ctx.sOf c_lo).erase ctx.v0).erase z0).card = 1 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hz0_nv0, hzs⟩), hs_card c_lo]
          obtain ⟨s', hs'_eq⟩ := card_eq_one.mp hs'_1
          have hs'_in : s' ∈ ((ctx.sOf c_lo).erase ctx.v0).erase z0 := hs'_eq.symm ▸ mem_singleton_self s'
          have hs'_nez : s' ≠ z0 := (mem_erase.mp hs'_in).1
          have hs'_s4e : s' ∈ (ctx.sOf c_lo).erase ctx.v0 := (mem_erase.mp hs'_in).2
          have hs'_U4e : s' ∈ (ctx.U5 c_lo).erase ctx.v0 := mem_erase.mpr ⟨(mem_erase.mp hs'_s4e).1, mem_union_left _ (mem_erase.mp hs'_s4e).2⟩
          have hs'_V5 : s' ∈ V5 := hU4e_eq_V5 ▸ hs'_U4e
          by_cases hqs' : q = s'
          · -- q = s' ∈ sOf c_lo: q covers ALL 3 of bOf c_lo (since z0, q ∈ sOf c_lo), contradicting sOf_cover_bOf_le_2!
            exact ctx.sOf_cover_bOf_le_2 hM5 c_lo (hqs' ▸ hs'_s4e) hqd2 (fun b hb =>
              hcq b (hb4_sub_V5 hb)
                (fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) hzs (h ▸ hb))
                (fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (hqs' ▸ (mem_erase.mp hs'_s4e).2) (h ▸ hb)))
          · -- q ∈ bOf c_lo (since q ≠ z0 and q ≠ s')!
            have hqb : q ∈ ctx.bOf c_lo := by
              rcases mem_union.mp (mem_erase.mp hqU4e).2 with hqs | hqb
              · have : q ∈ ((ctx.sOf c_lo).erase ctx.v0).erase z0 :=
                  mem_erase.mpr ⟨hzq.symm, mem_erase.mpr ⟨(mem_erase.mp hqU4e).1, hqs⟩⟩
                rw [hs'_eq] at this; exact (hqs' (mem_singleton.mp this)).elim
              · exact hqb
            have hs'_nep : s' ≠ p := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hs'_s4e).2 (h ▸ hpb)
            have hMp : ({p, s'} : Finset (Fin 13)) ∈ M5 :=
              (hcp s' hs'_V5 hs'_nez hs'_nep).resolve_left (hp_no_opp s' hs'_U4e (Or.inr ⟨hpb, (mem_erase.mp hs'_s4e).2⟩))
            -- Now show s' ∉ N3 q! Since w4 ∉ S and S ⊆ {z0, s', p, q} (size 4) has |S| = 3, either q ∈ S or s' ∈ S!
            have hU4_er_w4 : ((ctx.U5 c_lo).erase ctx.v0).erase w4 = {z0, s', p, q} := by
              have hsub : ({z0, s', p, q} : Finset (Fin 13)) ⊆ ((ctx.U5 c_lo).erase ctx.v0).erase w4 := by
                intro x hx; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl
                · exact mem_erase.mpr ⟨fun h => hw4_nw0 (h ▸ hzw0), hz0_U4e⟩
                · exact mem_erase.mpr ⟨fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hs'_s4e).2 (h ▸ hw4_b4), hs'_U4e⟩
                · exact mem_erase.mpr ⟨fun h => hw4_nw0 (h ▸ hpw), hpU4e⟩
                · exact mem_erase.mpr ⟨fun h => hw4_nw0 (h ▸ hqw), hqU4e⟩
              have h4 : ({z0, s', p, q} : Finset (Fin 13)).card = 4 := by
                rw [card_insert_of_notMem (by simp [hs'_nez.symm, hzp, hzq]),
                    card_insert_of_notMem (by simp [hs'_nep, Ne.symm hqs']), card_pair hpq]
              have hcard : (((ctx.U5 c_lo).erase ctx.v0).erase w4).card = 4 := by
                rw [card_erase_of_mem (hU4e_eq_V5.symm ▸ hb4_sub_V5 hw4_b4), hU4e_card]
              exact (eq_of_subset_of_card_le hsub (by rw [hcard, h4])).symm
            have hq_or_s'_in_S : q ∈ S ∨ s' ∈ S := by
              by_contra hneither; push Not at hneither
              have hS_sub2 : S ⊆ {z0, p} := fun x hx => by
                have hx4 : x ∈ ((ctx.U5 c_lo).erase ctx.v0).erase w4 :=
                  mem_erase.mpr ⟨fun h => hw4_nw2 (h ▸ hS_w2 x hx), hS_sub hx⟩
                rw [hU4_er_w4] at hx4; simp only [mem_insert, mem_singleton] at hx4
                rcases hx4 with rfl | rfl | rfl | rfl
                · exact mem_insert_self _ _
                · exact (hneither.2 hx).elim
                · exact mem_insert_of_mem (mem_singleton_self _)
                · exact (hneither.1 hx).elim
              have hle := card_le_card hS_sub2
              rw [hS_card, card_pair hzp] at hle; omega
            have hs'_nNq : s' ∉ ctx.N3 q := by
              rcases hq_or_s'_in_S with hqS | hs'S
              · -- q ∈ S -> q is weak at c0 and c2!
                intro hN
                obtain ⟨_, t, htL, hqt, hs't⟩ := (mem_filter.mp hN).2
                have htnv0 : ctx.v0 ∉ t := fun hv0 => by
                  obtain ⟨c, _, hc⟩ := mem_image.mp (ctx.star_filter_eq ▸ mem_filter.mpr ⟨htL, hv0⟩)
                  have hce : c = c_lo := by
                    by_contra hne
                    exact disjoint_left.mp (hs_disj c c_lo hne)
                      (mem_erase.mpr ⟨(mem_erase.mp hs'_s4e).1, hc.symm ▸ hs't⟩) hs'_s4e
                  exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (hce ▸ hc.symm ▸ hqt) hqb
                have ht_sub := hU4e_eq_V5.symm ▸ hweak02_sub_V5 q hqV5 hqw (hS_w2 q hqS) t htL hqt htnv0
                exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hs'_s4e).2
                  (ctx.no_extra_triple_in_U5_erase c_lo htL ht_sub ▸ hs't)
              · exact hno_N3_opp q s' hqU4e hs'_U4e hqw (hS_w2 s' hs'S) (Or.inr ⟨hqb, (mem_erase.mp hs'_s4e).2⟩)
            have hMq : ({q, s'} : Finset (Fin 13)) ∈ M5 := (hcq s' hs'_V5 hs'_nez (Ne.symm hqs')).resolve_left hs'_nNq
            have hne : ({p, s'} : Finset (Fin 13)) ≠ {q, s'} := fun heq => by
              have : p ∈ ({q, s'} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
              rcases mem_insert.mp this with h' | h'
              · exact hpq h'
              · exact hs'_nep (mem_singleton.mp h').symm
            exact disjoint_left.mp (hM5.2 _ hMp _ hMq hne)
              (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
        · -- z0 ∈ bOf c_lo: BOTH vertices of (sOf c_lo).erase v0 are in V5 \ {z0, p}, none in N3 p -> 2 M5-edges at p!
          obtain ⟨sa, sb, hsab, hs_eq⟩ := card_eq_two.mp (hs_card c_lo)
          have hsa_s4e : sa ∈ (ctx.sOf c_lo).erase ctx.v0 := hs_eq.symm ▸ mem_insert_self _ _
          have hsb_s4e : sb ∈ (ctx.sOf c_lo).erase ctx.v0 := hs_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
          have hsa_U4e : sa ∈ (ctx.U5 c_lo).erase ctx.v0 := mem_erase.mpr ⟨(mem_erase.mp hsa_s4e).1, mem_union_left _ (mem_erase.mp hsa_s4e).2⟩
          have hsb_U4e : sb ∈ (ctx.U5 c_lo).erase ctx.v0 := mem_erase.mpr ⟨(mem_erase.mp hsb_s4e).1, mem_union_left _ (mem_erase.mp hsb_s4e).2⟩
          have hsa_z : sa ≠ z0 := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hsa_s4e).2 (h ▸ hzb)
          have hsb_z : sb ≠ z0 := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hsb_s4e).2 (h ▸ hzb)
          have hsa_p : sa ≠ p := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hsa_s4e).2 (h ▸ hpb)
          have hsb_p : sb ≠ p := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hsb_s4e).2 (h ▸ hpb)
          have hMa : ({p, sa} : Finset (Fin 13)) ∈ M5 :=
            (hcp sa (hU4e_eq_V5 ▸ hsa_U4e) hsa_z hsa_p).resolve_left (hp_no_opp sa hsa_U4e (Or.inr ⟨hpb, (mem_erase.mp hsa_s4e).2⟩))
          have hMb : ({p, sb} : Finset (Fin 13)) ∈ M5 :=
            (hcp sb (hU4e_eq_V5 ▸ hsb_U4e) hsb_z hsb_p).resolve_left (hp_no_opp sb hsb_U4e (Or.inr ⟨hpb, (mem_erase.mp hsb_s4e).2⟩))
          have hne : ({p, sa} : Finset (Fin 13)) ≠ {p, sb} := fun heq => by
            have : sa ∈ ({p, sb} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp this with h' | h'
            · exact hsa_p h'
            · exact hsab (mem_singleton.mp h')
          exact disjoint_left.mp (hM5.2 _ hMa _ hMb hne) (mem_insert_self _ _) (mem_insert_self _ _)
  -- Dispatch Case 1 vs Case 2!
  by_cases hp0S : p0 ∈ S
  · exact hcase1 p0 q0 hz0p0 hz0q0 hp0q0 hp0_d2 hq0_d2 hpw0 hqw0 hp0_V5 hq0_V5 hp0_U4e hq0_U4e hcov_p hcov_q hp0S
  by_cases hq0S : q0 ∈ S
  · exact hcase1 q0 p0 hz0q0 hz0p0 hp0q0.symm hq0_d2 hp0_d2 hqw0 hpw0 hq0_V5 hp0_V5 hq0_U4e hp0_U4e hcov_q hcov_p hq0S
  -- Case 2: S ∩ {p0, q0} = ∅ -> S = (U5 c_lo).erase v0 \ {p0, q0} (so z0 ∈ S!)
  have hS_eq_diff : S = ((ctx.U5 c_lo).erase ctx.v0) \ {p0, q0} := by
    have hsub : S ⊆ ((ctx.U5 c_lo).erase ctx.v0) \ {p0, q0} := fun x hx =>
      mem_sdiff.mpr ⟨hS_sub hx, fun h => by
        rcases mem_insert.mp h with rfl | h'; exact hp0S hx; exact hq0S (mem_singleton.mp h' ▸ hx)⟩
    have hcard : (((ctx.U5 c_lo).erase ctx.v0) \ {p0, q0}).card = 3 := by
      have h := card_sdiff_add_card_eq_card (insert_subset hp0_U4e (singleton_subset_iff.mpr hq0_U4e))
      rw [card_pair hp0q0, hU4e_card] at h; omega
    exact eq_of_subset_of_card_le hsub (by rw [hcard, hS_card])
  have hz0S : z0 ∈ S := hS_eq_diff.symm ▸ mem_sdiff.mpr ⟨hz0_U4e, by simp [hz0p0, hz0q0]⟩
  have hzw2 : ctx.isWeakM5 tight2 M5 z0 c2 := hS_w2 z0 hz0S
  -- Split Case 2 on z0 ∈ bOf c_lo vs z0 ∈ sOf c_lo!
  rcases mem_union.mp (mem_erase.mp hz0_U4e).2 with hzs | hzb
  · -- Subcase 2.2: z0 ∈ sOf c_lo!
    -- All of (U5 c_lo).erase v0 is disjoint from U5 c0 ∪ U5 c2 -> W7 = (U5 c0 ∪ U5 c2).erase v0 = univ.erase v0 \ (U5 c_lo).erase v0!
    have hslo_disj_012 : ∀ x ∈ (ctx.sOf c_lo).erase ctx.v0, x ∉ ctx.U5 c0 ∧ x ∉ ctx.U5 c1 ∧ x ∉ ctx.U5 c2 := fun x hx =>
      ⟨disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem c_lo) hzs hz0_nv0 hzw0) hx,
       disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem c_lo) hzs hz0_nv0 hzw1) hx,
       disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem c_lo) hzs hz0_nv0 hzw2) hx⟩
    -- Let s' be the other vertex of (sOf c_lo).erase v0
    have hs'_1 : (((ctx.sOf c_lo).erase ctx.v0).erase z0).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hz0_nv0, hzs⟩), hs_card c_lo]
    obtain ⟨s', hs'_eq⟩ := card_eq_one.mp hs'_1
    have hs'_in : s' ∈ ((ctx.sOf c_lo).erase ctx.v0).erase z0 := hs'_eq.symm ▸ mem_singleton_self s'
    have hs'_nez : s' ≠ z0 := (mem_erase.mp hs'_in).1
    have hs'_s4e : s' ∈ (ctx.sOf c_lo).erase ctx.v0 := (mem_erase.mp hs'_in).2
    have hs'_U4e : s' ∈ (ctx.U5 c_lo).erase ctx.v0 := mem_erase.mpr ⟨(mem_erase.mp hs'_s4e).1, mem_union_left _ (mem_erase.mp hs'_s4e).2⟩
    have hs'_V5 : s' ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun h =>
      (mem_union.mp h).elim (hslo_disj_012 s' hs'_s4e).1 (hslo_disj_012 s' hs'_s4e).2.1⟩
    -- Both {p0, q0} and S \ {z0} have size 2, so each hits bOf c_lo!
    have hpq_hits_b4 : ∃ u ∈ ({p0, q0} : Finset (Fin 13)), u ∈ ctx.bOf c_lo := by
      by_cases hp : p0 ∈ ctx.bOf c_lo
      · exact ⟨p0, mem_insert_self _ _, hp⟩
      · have hp_s' : p0 = s' := mem_singleton.mp (hs'_eq ▸ mem_erase.mpr ⟨hz0p0.symm,
          mem_erase.mpr ⟨hp0_nv0, (mem_union.mp (mem_erase.mp hp0_U4e).2).resolve_right hp⟩⟩)
        have hq_b : q0 ∈ ctx.bOf c_lo := by
          by_contra hq
          have hq_s' : q0 = s' := mem_singleton.mp (hs'_eq ▸ mem_erase.mpr ⟨hz0q0.symm,
            mem_erase.mpr ⟨hq0_nv0, (mem_union.mp (mem_erase.mp hq0_U4e).2).resolve_right hq⟩⟩)
          exact hp0q0 (hp_s'.trans hq_s'.symm)
        exact ⟨q0, mem_insert_of_mem (mem_singleton_self _), hq_b⟩
    have hS_hits_b4 : ∃ v ∈ S, v ∈ ctx.bOf c_lo := by
      by_contra hnone; push Not at hnone
      have hsub : S ⊆ (ctx.sOf c_lo).erase ctx.v0 := fun x hx =>
        mem_erase.mpr ⟨(mem_erase.mp (hS_sub hx)).1, (mem_union.mp (mem_erase.mp (hS_sub hx)).2).resolve_right (hnone x hx)⟩
      have hle := card_le_card hsub; rw [hS_card, hs_card c_lo] at hle; omega
    obtain ⟨ub0, hub0_pq, hub0_b4⟩ := hpq_hits_b4
    obtain ⟨ub2, hub2_S, hub2_b4⟩ := hS_hits_b4
    have hub0_w0 : ctx.isWeakM5 tight2 M5 ub0 c0 := by
      rcases mem_insert.mp hub0_pq with rfl | h'; exact hpw0; rw [mem_singleton.mp h']; exact hqw0
    have hU4_disj_02 : Disjoint ((ctx.U5 c_lo).erase ctx.v0) ((ctx.U5 c0 ∪ ctx.U5 c2).erase ctx.v0) :=
      disjoint_left.mpr fun x hx4 hx02 => by
        rcases mem_union.mp (mem_erase.mp hx4).2 with hxs | hxb
        · rcases mem_union.mp (mem_erase.mp hx02).2 with h0 | h2
          · exact (hslo_disj_012 x (mem_erase.mpr ⟨(mem_erase.mp hx4).1, hxs⟩)).1 h0
          · exact (hslo_disj_012 x (mem_erase.mpr ⟨(mem_erase.mp hx4).1, hxs⟩)).2.2 h2
        · rcases mem_union.mp (mem_erase.mp hx02).2 with h0 | h2
          · exact disjoint_left.mp (ctx.weak_triple_disj (ctx.hbOf_mem c_lo) hub0_b4
              (fun h => ctx.hbOf_nv0 c_lo (h ▸ hub0_b4)) hub0_w0) (mem_erase.mpr ⟨(mem_erase.mp hx4).1, hxb⟩) h0
          · exact disjoint_left.mp (ctx.weak_triple_disj (ctx.hbOf_mem c_lo) hub2_b4
              (fun h => ctx.hbOf_nv0 c_lo (h ▸ hub2_b4)) (hS_w2 ub2 hub2_S)) (mem_erase.mpr ⟨(mem_erase.mp hx4).1, hxb⟩) h2
    let W7 := (ctx.U5 c0 ∪ ctx.U5 c2).erase ctx.v0
    have hW7_eq : W7 = (univ.erase ctx.v0) \ (ctx.U5 c_lo).erase ctx.v0 := by
      have hsub : W7 ⊆ (univ.erase ctx.v0) \ (ctx.U5 c_lo).erase ctx.v0 := fun x hx =>
        mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩, fun h4 => disjoint_left.mp hU4_disj_02 h4 hx⟩
      have hcard : ((univ.erase ctx.v0) \ (ctx.U5 c_lo).erase ctx.v0).card = 7 := by
        have h := card_sdiff_add_card_eq_card (fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩ :
          (ctx.U5 c_lo).erase ctx.v0 ⊆ univ.erase ctx.v0)
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hU4e_card] at h; omega
      exact eq_of_subset_of_card_le hsub (by rw [hcard]; exact ctx.U5_union_2_ge_7 hc02)
    have hW7_card : W7.card = 7 := by
      rw [hW7_eq]; have h := card_sdiff_add_card_eq_card (fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩ :
        (ctx.U5 c_lo).erase ctx.v0 ⊆ univ.erase ctx.v0)
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hU4e_card] at h; omega
    -- Helper: u weak at c0 and v weak at c2 on opposite sides of U5 c_lo cannot share a triple!
    have hno_N3_opp2 : ∀ u v : Fin 13, u ∈ (ctx.U5 c_lo).erase ctx.v0 → v ∈ (ctx.U5 c_lo).erase ctx.v0 →
        ctx.isWeakM5 tight2 M5 u c0 → ctx.isWeakM5 tight2 M5 v c2 →
        ((u ∈ ctx.sOf c_lo ∧ v ∈ ctx.bOf c_lo) ∨ (u ∈ ctx.bOf c_lo ∧ v ∈ ctx.sOf c_lo)) →
        v ∉ ctx.N3 u := fun u v hu4 hv4 huw0 hvw2 hopp hN => by
      obtain ⟨_, t, htL, hut, hvt⟩ := (mem_filter.mp hN).2
      have htnv0 : ctx.v0 ∉ t := fun hv0 => by
        obtain ⟨c, _, hc⟩ := mem_image.mp (ctx.star_filter_eq ▸ mem_filter.mpr ⟨htL, hv0⟩)
        rcases hopp with ⟨hus, hvb⟩ | ⟨hub, hvs⟩
        · have hce : c = c_lo := by
            by_contra hne
            exact disjoint_left.mp (hs_disj c c_lo hne)
              (mem_erase.mpr ⟨(mem_erase.mp hu4).1, hc.symm ▸ hut⟩) (mem_erase.mpr ⟨(mem_erase.mp hu4).1, hus⟩)
          exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (hce ▸ hc.symm ▸ hvt) hvb
        · have hce : c = c_lo := by
            by_contra hne
            exact disjoint_left.mp (hs_disj c c_lo hne)
              (mem_erase.mpr ⟨(mem_erase.mp hv4).1, hc.symm ▸ hvt⟩) (mem_erase.mpr ⟨(mem_erase.mp hv4).1, hvs⟩)
          exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (hce ▸ hc.symm ▸ hut) hub
      have ht_sub : t ⊆ (ctx.U5 c_lo).erase ctx.v0 := fun y hyt => by
        have hyv0 : y ≠ ctx.v0 := fun h => htnv0 (h ▸ hyt)
        have hyn0 : y ∉ ctx.U5 c0 := disjoint_left.mp (ctx.weak_triple_disj htL hut (mem_erase.mp hu4).1 huw0) (mem_erase.mpr ⟨hyv0, hyt⟩)
        have hyn2 : y ∉ ctx.U5 c2 := disjoint_left.mp (ctx.weak_triple_disj htL hvt (mem_erase.mp hv4).1 hvw2) (mem_erase.mpr ⟨hyv0, hyt⟩)
        have hynW7 : y ∉ W7 := fun h => (mem_union.mp (mem_erase.mp h).2).elim hyn0 hyn2
        by_contra hyn4
        exact hynW7 (hW7_eq.symm ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyv0, mem_univ _⟩, hyn4⟩)
      have htb4 := ctx.no_extra_triple_in_U5_erase c_lo htL ht_sub
      rcases hopp with ⟨hus, _⟩ | ⟨_, hvs⟩
      · exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) hus (htb4 ▸ hut)
      · exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) hvs (htb4 ▸ hvt)
    -- Now split on s' ∈ S vs s' ∈ {p0, q0}!
    by_cases hs'S : s' ∈ S
    · -- s' ∈ S -> p0, q0 ∈ bOf c_lo -> s' ∉ N3 p0 AND s' ∉ N3 q0 -> BOTH {p0, s'} and {q0, s'} in M5!
      have hp0_b4 : p0 ∈ ctx.bOf c_lo := (mem_union.mp (mem_erase.mp hp0_U4e).2).resolve_left (fun h =>
        hp0S (mem_singleton.mp (hs'_eq ▸ mem_erase.mpr ⟨hz0p0.symm, mem_erase.mpr ⟨hp0_nv0, h⟩⟩) ▸ hs'S))
      have hq0_b4 : q0 ∈ ctx.bOf c_lo := (mem_union.mp (mem_erase.mp hq0_U4e).2).resolve_left (fun h =>
        hq0S (mem_singleton.mp (hs'_eq ▸ mem_erase.mpr ⟨hz0q0.symm, mem_erase.mpr ⟨hq0_nv0, h⟩⟩) ▸ hs'S))
      have hs'_nep0 : s' ≠ p0 := fun h => hp0S (h ▸ hs'S)
      have hs'_neq0 : s' ≠ q0 := fun h => hq0S (h ▸ hs'S)
      have hMp : ({p0, s'} : Finset (Fin 13)) ∈ M5 :=
        (hcov_p s' hs'_V5 hs'_nez hs'_nep0).resolve_left
          (hno_N3_opp2 p0 s' hp0_U4e hs'_U4e hpw0 (hS_w2 s' hs'S) (Or.inr ⟨hp0_b4, (mem_erase.mp hs'_s4e).2⟩))
      have hMq : ({q0, s'} : Finset (Fin 13)) ∈ M5 :=
        (hcov_q s' hs'_V5 hs'_nez hs'_neq0).resolve_left
          (hno_N3_opp2 q0 s' hq0_U4e hs'_U4e hqw0 (hS_w2 s' hs'S) (Or.inr ⟨hq0_b4, (mem_erase.mp hs'_s4e).2⟩))
      have hne : ({p0, s'} : Finset (Fin 13)) ≠ {q0, s'} := fun heq => by
        have : p0 ∈ ({q0, s'} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
        rcases mem_insert.mp this with h' | h'
        · exact hp0q0 h'
        · exact hs'_nep0 (mem_singleton.mp h').symm
      exact disjoint_left.mp (hM5.2 _ hMp _ hMq hne)
        (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
    · -- s' ∉ S -> s' ∈ {p0, q0}! WLOG helper for (p, q) with p = s', q ∈ bOf c_lo, bOf c_lo = {q, s1, s2}
      have hkill_ps' : ∀ p q : Fin 13, z0 ≠ p → z0 ≠ q → p ≠ q →
          ctx.d3 p ≤ 2 → ctx.d3 q ≤ 2 →
          ctx.isWeakM5 tight2 M5 p c0 → ctx.isWeakM5 tight2 M5 q c0 →
          q ∉ ctx.U5 c1 → q ∉ S → p ∈ (ctx.U5 c_lo).erase ctx.v0 → q ∈ (ctx.U5 c_lo).erase ctx.v0 →
          p = s' → q ∈ ctx.bOf c_lo →
          (∀ y ∈ V5, y ≠ z0 → y ≠ p → y ∈ ctx.N3 p ∨ ({p, y} : Finset (Fin 13)) ∈ M5) → False := by
        intro p q hzp hzq hpq hpd2 hqd2 hpw hqw hq_nU1 hq_nS hpU4e hqU4e hps' hqb4 hcp
        have hp_s4e : p ∈ (ctx.sOf c_lo).erase ctx.v0 := hps' ▸ hs'_s4e
        have hS_er_z : (S.erase z0).card = 2 := by rw [card_erase_of_mem hz0S, hS_card]
        obtain ⟨s1, s2, hs12, hS2_eq⟩ := card_eq_two.mp hS_er_z
        have hs1_S : s1 ∈ S := (mem_erase.mp (hS2_eq.symm ▸ mem_insert_self _ _)).2
        have hs2_S : s2 ∈ S := (mem_erase.mp (hS2_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2
        have hs1_z : s1 ≠ z0 := (mem_erase.mp (hS2_eq.symm ▸ mem_insert_self _ _)).1
        have hs2_z : s2 ≠ z0 := (mem_erase.mp (hS2_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
        have hs1_p : s1 ≠ p := fun h => hs'S (hps' ▸ h ▸ hs1_S)
        have hs2_p : s2 ≠ p := fun h => hs'S (hps' ▸ h ▸ hs2_S)
        have hs1_b4 : s1 ∈ ctx.bOf c_lo := (mem_union.mp (mem_erase.mp (hS_sub hs1_S)).2).resolve_left (fun hs => by
          have : s1 ∈ ((ctx.sOf c_lo).erase ctx.v0).erase z0 := mem_erase.mpr ⟨hs1_z, mem_erase.mpr ⟨(mem_erase.mp (hS_sub hs1_S)).1, hs⟩⟩
          rw [hs'_eq] at this; exact hs1_p ((mem_singleton.mp this).trans hps'.symm))
        have hs2_b4 : s2 ∈ ctx.bOf c_lo := (mem_union.mp (mem_erase.mp (hS_sub hs2_S)).2).resolve_left (fun hs => by
          have : s2 ∈ ((ctx.sOf c_lo).erase ctx.v0).erase z0 := mem_erase.mpr ⟨hs2_z, mem_erase.mpr ⟨(mem_erase.mp (hS_sub hs2_S)).1, hs⟩⟩
          rw [hs'_eq] at this; exact hs2_p ((mem_singleton.mp this).trans hps'.symm))
        have hs1_q : s1 ≠ q := fun h => hq_nS (h ▸ hs1_S)
        have hs2_q : s2 ≠ q := fun h => hq_nS (h ▸ hs2_S)
        have hb4_eq : ctx.bOf c_lo = {q, s1, s2} := by
          have hsub : ({q, s1, s2} : Finset (Fin 13)) ⊆ ctx.bOf c_lo :=
            insert_subset hqb4 (insert_subset hs1_b4 (singleton_subset_iff.mpr hs2_b4))
          have h3 : ({q, s1, s2} : Finset (Fin 13)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hs1_q.symm, hs2_q.symm]), card_pair hs12]
          exact (eq_of_subset_of_card_le hsub (by rw [ctx.card3 (ctx.hbOf_mem c_lo), h3])).symm
        have hs1_nU0 : s1 ∉ ctx.U5 c0 := fun h => disjoint_left.mp hU4_disj_02 (hS_sub hs1_S)
          (mem_erase.mpr ⟨(mem_erase.mp (hS_sub hs1_S)).1, mem_union_left _ h⟩)
        have hs2_nU0 : s2 ∉ ctx.U5 c0 := fun h => disjoint_left.mp hU4_disj_02 (hS_sub hs2_S)
          (mem_erase.mpr ⟨(mem_erase.mp (hS_sub hs2_S)).1, mem_union_left _ h⟩)
        -- Split on s1 ∈ U5 c1 and s2 ∈ U5 c1!
        by_cases hs1_U1 : s1 ∈ ctx.U5 c1
        · by_cases hs2_U1 : s2 ∈ ctx.U5 c1
          · -- BOTH s1, s2 ∈ U5 c1! So U5 c1 \ U5 c0 = {s1, s2}, and one is in sOf c1, one in bOf c1!
            have hX10_eq : ctx.U5 c1 \ ctx.U5 c0 = {s1, s2} := by
              have hsub : ({s1, s2} : Finset (Fin 13)) ⊆ ctx.U5 c1 \ ctx.U5 c0 :=
                insert_subset (mem_sdiff.mpr ⟨hs1_U1, hs1_nU0⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hs2_U1, hs2_nU0⟩))
              exact (eq_of_subset_of_card_le hsub (by rw [hX01_2, card_pair hs12])).symm
            have hnot_both_s1 : ¬ (s1 ∈ ctx.sOf c1 ∧ s2 ∈ ctx.sOf c1) := fun ⟨h1, h2⟩ => by
              have hsub : ({s1, s2} : Finset (Fin 13)) ⊆ ctx.bOf c_lo ∩ ctx.sOf c1 :=
                insert_subset (mem_inter.mpr ⟨hs1_b4, h1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hs2_b4, h2⟩))
              have hle := (card_le_card hsub).trans (ctx.hlin3 (ctx.hbOf_mem c_lo) (ctx.hsOf_mem c1)
                (fun h => ctx.hbOf_nv0 c_lo (h ▸ ctx.hsOf_v0 c1)))
              rw [card_pair hs12] at hle; omega
            have hnot_both_b1 : ¬ (s1 ∈ ctx.bOf c1 ∧ s2 ∈ ctx.bOf c1) := fun ⟨h1, h2⟩ => by
              have hb_ne : ctx.bOf c_lo ≠ ctx.bOf c1 := fun h => hq_nU1 (mem_union_right _ (h ▸ hqb4))
              have hsub : ({s1, s2} : Finset (Fin 13)) ⊆ ctx.bOf c_lo ∩ ctx.bOf c1 :=
                insert_subset (mem_inter.mpr ⟨hs1_b4, h1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hs2_b4, h2⟩))
              have hle := (card_le_card hsub).trans (ctx.hlin3 (ctx.hbOf_mem c_lo) (ctx.hbOf_mem c1) hb_ne)
              rw [card_pair hs12] at hle; omega
            -- Extract sa ∈ {s1, s2} ∩ sOf c1 and sb ∈ {s1, s2} ∩ bOf c1 with {s1, s2} = {sa, sb}!
            have hab : ∃ sa sb : Fin 13, sa ∈ S ∧ sb ∈ S ∧ sa ∈ ctx.sOf c1 ∧ sb ∈ ctx.bOf c1 ∧
                ({s1, s2} : Finset (Fin 13)) = {sa, sb} := by
              rcases mem_union.mp hs1_U1 with h1s | h1b
              · exact ⟨s1, s2, hs1_S, hs2_S, h1s, (mem_union.mp hs2_U1).resolve_left (fun h2s => hnot_both_s1 ⟨h1s, h2s⟩), rfl⟩
              · exact ⟨s2, s1, hs2_S, hs1_S, (mem_union.mp hs2_U1).resolve_right (fun h2b => hnot_both_b1 ⟨h1b, h2b⟩), h1b, pair_comm s1 s2⟩
            obtain ⟨sa, sb, hsaS, hsbS, hsa_s1, hsb_b1, hs12_eq_ab⟩ := hab
            -- ((sOf c1).erase v0).erase sa (size 1) and (bOf c1).erase sb (size 2) are disjoint subsets of (U5 c0).erase v0 \ U5 c2!
            have hdisj_sb : Disjoint (((ctx.sOf c1).erase ctx.v0).erase sa) ((ctx.bOf c1).erase sb) :=
              disjoint_left.mpr fun x hx1 hx2 =>
                disjoint_left.mp (ctx.disj_sOf_bOf c1) (mem_erase.mp (mem_erase.mp hx1).2).2 (mem_erase.mp hx2).2
            have hsub_0m2 : (((ctx.sOf c1).erase ctx.v0).erase sa) ∪ ((ctx.bOf c1).erase sb) ⊆
                ((ctx.U5 c0).erase ctx.v0) \ (ctx.U5 c2).erase ctx.v0 := fun x hx => by
              have hxnX : x ∉ ({s1, s2} : Finset (Fin 13)) := fun h => by
                rw [hs12_eq_ab] at h
                rcases mem_union.mp hx with hxs | hxb
                · rcases mem_insert.mp h with rfl | h'
                  · exact (mem_erase.mp hxs).1 rfl
                  · exact disjoint_left.mp (ctx.disj_sOf_bOf c1) (mem_erase.mp (mem_erase.mp hxs).2).2 (mem_singleton.mp h' ▸ hsb_b1)
                · rcases mem_insert.mp h with rfl | h'
                  · exact disjoint_left.mp (ctx.disj_sOf_bOf c1) hsa_s1 (mem_erase.mp hxb).2
                  · exact (mem_erase.mp hxb).1 (mem_singleton.mp h')
              rcases mem_union.mp hx with hxs | hxb
              · have hxv0 := (mem_erase.mp (mem_erase.mp hxs).2).1
                have hx_s1 := (mem_erase.mp (mem_erase.mp hxs).2).2
                have hxU0 : x ∈ ctx.U5 c0 := by
                  by_contra hxn0; exact hxnX (hX10_eq ▸ mem_sdiff.mpr ⟨mem_union_left _ hx_s1, hxn0⟩)
                have hxn2 : x ∉ ctx.U5 c2 := disjoint_left.mp
                  (ctx.weak_triple_disj (ctx.hsOf_mem c1) hsa_s1 (mem_erase.mp (hS_sub hsaS)).1 (hS_w2 sa hsaS)) (mem_erase.mpr ⟨hxv0, hx_s1⟩)
                exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxv0, hxU0⟩, fun h => hxn2 (mem_erase.mp h).2⟩
              · have hx_b1 := (mem_erase.mp hxb).2
                have hxv0 : x ≠ ctx.v0 := fun h => ctx.hbOf_nv0 c1 (h ▸ hx_b1)
                have hxU0 : x ∈ ctx.U5 c0 := by
                  by_contra hxn0; exact hxnX (hX10_eq ▸ mem_sdiff.mpr ⟨mem_union_right _ hx_b1, hxn0⟩)
                have hxn2 : x ∉ ctx.U5 c2 := disjoint_left.mp
                  (ctx.weak_triple_disj (ctx.hbOf_mem c1) hsb_b1 (mem_erase.mp (hS_sub hsbS)).1 (hS_w2 sb hsbS)) (mem_erase.mpr ⟨hxv0, hx_b1⟩)
                exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxv0, hxU0⟩, fun h => hxn2 (mem_erase.mp h).2⟩
            have h3 : ((((ctx.sOf c1).erase ctx.v0).erase sa) ∪ ((ctx.bOf c1).erase sb)).card = 3 := by
              rw [card_union_of_disjoint hdisj_sb,
                  card_erase_of_mem (mem_erase.mpr ⟨(mem_erase.mp (hS_sub hsaS)).1, hsa_s1⟩), hs_card c1,
                  card_erase_of_mem hsb_b1, ctx.card3 (ctx.hbOf_mem c1)]
            have h2 : (((ctx.U5 c0).erase ctx.v0) \ (ctx.U5 c2).erase ctx.v0).card = 2 := by
              have hsub2 : (ctx.U5 c2).erase ctx.v0 ⊆ W7 := fun x hx =>
                mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_union_right _ (mem_erase.mp hx).2⟩
              have hW_eq : W7 \ (ctx.U5 c2).erase ctx.v0 = ((ctx.U5 c0).erase ctx.v0) \ (ctx.U5 c2).erase ctx.v0 := by
                ext x; simp only [W7, mem_sdiff, mem_erase, mem_union]; tauto
              have h := card_sdiff_add_card_eq_card hsub2
              rw [hW_eq, card_erase_of_mem (ctx.v0_mem_U5 c2), ctx.card_U5 c2, hW7_card] at h; omega
            have hle := card_le_card hsub_0m2; omega
          · -- EXACTLY ONE of {s1, s2} in U5 c1: s1 ∈ U5 c1, s2 ∈ V5!
            -- Step A: s2 ∉ N3 p -> {p, s2} ∈ M5!
            have hs2_V5 : s2 ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hs2_nU0 hs2_U1⟩
            have hq_V5 : q ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hqw.1 hq_nU1⟩
            have hMps2 : ({p, s2} : Finset (Fin 13)) ∈ M5 :=
              (hcp s2 hs2_V5 hs2_z hs2_p).resolve_left
                (hno_N3_opp2 p s2 hpU4e (hS_sub hs2_S) hpw (hS_w2 s2 hs2_S) (Or.inl ⟨(mem_erase.mp hp_s4e).2, hs2_b4⟩))
            -- Step B: V5 \ {z0, p, q, s2} = {w} (size 1) with w ∈ W7 \ U5 c0 ⊆ U5 c2!
            have h4_sub_V5 : ({z0, p, q, s2} : Finset (Fin 13)) ⊆ V5 :=
              insert_subset hz0_V5 (insert_subset (hps' ▸ hs'_V5) (insert_subset hq_V5 (singleton_subset_iff.mpr hs2_V5)))
            have h4_card : ({z0, p, q, s2} : Finset (Fin 13)).card = 4 := by
              rw [card_insert_of_notMem (by simp [hzp, hzq, hs2_z.symm]),
                  card_insert_of_notMem (by simp [hpq, hs2_p.symm]), card_pair hs2_q.symm]
            have hw_1 : (V5 \ {z0, p, q, s2}).card = 1 := by
              have h := card_sdiff_add_card_eq_card h4_sub_V5; rw [h4_card, hV5_card] at h; omega
            obtain ⟨w, hw_eq⟩ := card_eq_one.mp hw_1
            have hw_in : w ∈ V5 \ {z0, p, q, s2} := hw_eq.symm ▸ mem_singleton_self w
            have hw_V5 : w ∈ V5 := (mem_sdiff.mp hw_in).1
            have hw_n4 : w ∉ ({z0, p, q, s2} : Finset (Fin 13)) := (mem_sdiff.mp hw_in).2
            have hw_z : w ≠ z0 := fun h => hw_n4 (h ▸ mem_insert_self _ _)
            have hw_p : w ≠ p := fun h => hw_n4 (h ▸ mem_insert_of_mem (mem_insert_self _ _))
            have hw_q : w ≠ q := fun h => hw_n4 (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
            have hw_s2 : w ≠ s2 := fun h => hw_n4 (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
            -- Since p already has {p, s2} ∈ M5, p covers BOTH q and w via N3 p -> t_p = {p, q, w} ∈ L3!
            have hq_nMp : ({p, q} : Finset (Fin 13)) ∉ M5 := fun hM => by
              have hne : ({p, q} : Finset (Fin 13)) ≠ {p, s2} := fun heq => by
                have : q ∈ ({p, s2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
                rcases mem_insert.mp this with h' | h'
                · exact hpq h'.symm
                · exact hs2_q (mem_singleton.mp h').symm
              exact disjoint_left.mp (hM5.2 _ hM _ hMps2 hne) (mem_insert_self _ _) (mem_insert_self _ _)
            have hw_nMp : ({p, w} : Finset (Fin 13)) ∉ M5 := fun hM => by
              have hne : ({p, w} : Finset (Fin 13)) ≠ {p, s2} := fun heq => by
                have : w ∈ ({p, s2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
                rcases mem_insert.mp this with h' | h'
                · exact hw_p h'
                · exact hw_s2 (mem_singleton.mp h')
              exact disjoint_left.mp (hM5.2 _ hM _ hMps2 hne) (mem_insert_self _ _) (mem_insert_self _ _)
            have hq_Np : q ∈ ctx.N3 p := (hcp q hq_V5 hzq.symm hpq.symm).resolve_right hq_nMp
            have hw_Np : w ∈ ctx.N3 p := (hcp w hw_V5 hw_z hw_p).resolve_right hw_nMp
            obtain ⟨_, tp, htpL, hptp, hqtp⟩ := (mem_filter.mp hq_Np).2
            have htp_nslo : tp ≠ ctx.sOf c_lo := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (h ▸ hqtp) hqb4
            have htp_neb4 : tp ≠ ctx.bOf c_lo := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hp_s4e).2 (h ▸ hptp)
            have htp_nv0 : ctx.v0 ∉ tp := fun hv0 => by
              obtain ⟨c, _, hc⟩ := mem_image.mp (ctx.star_filter_eq ▸ mem_filter.mpr ⟨htpL, hv0⟩)
              have hce : c = c_lo := by
                by_contra hne
                exact disjoint_left.mp (hs_disj c c_lo hne)
                  (mem_erase.mpr ⟨(mem_erase.mp hp_s4e).1, hc.symm ▸ hptp⟩) hp_s4e
              exact htp_nslo (hc.symm.trans (congrArg ctx.sOf hce))
            -- Step C: Show q ∈ sOf c4 -> then {sOf c4, bOf c_lo, tp} gives d3 q ≥ 3, contradicting hqd2!
            have hq_s4 : q ∈ ctx.sOf c4 := by
              -- Split on s1 ∈ sOf c1 vs s1 ∈ bOf c1!
              rcases mem_union.mp hs1_U1 with hs1_s1 | hs1_b1
              · -- s1 ∈ sOf c1: let u1 be the other vertex of (sOf c1).erase v0!
                have hu1_1 : (((ctx.sOf c1).erase ctx.v0).erase s1).card = 1 := by
                  rw [card_erase_of_mem (mem_erase.mpr ⟨(mem_erase.mp (hS_sub hs1_S)).1, hs1_s1⟩), hs_card c1]
                obtain ⟨u1, hu1_eq⟩ := card_eq_one.mp hu1_1
                have hu1_in : u1 ∈ ((ctx.sOf c1).erase ctx.v0).erase s1 := hu1_eq.symm ▸ mem_singleton_self u1
                have hu1_s1e : u1 ∈ (ctx.sOf c1).erase ctx.v0 := (mem_erase.mp hu1_in).2
                have hu1_nU2 : u1 ∉ ctx.U5 c2 := disjoint_left.mp
                  (ctx.weak_triple_disj (ctx.hsOf_mem c1) hs1_s1 (mem_erase.mp (hS_sub hs1_S)).1 (hS_w2 s1 hs1_S))
                  hu1_s1e
                have hu1_W7 : u1 ∈ W7 := by
                  by_contra hnot
                  have hu1_4 : u1 ∈ (ctx.U5 c_lo).erase ctx.v0 := by
                    by_contra hn4
                    exact hnot (hW7_eq.symm ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hu1_s1e).1, mem_univ _⟩, hn4⟩)
                  have hu1_b4 : u1 ∈ ctx.bOf c_lo := (mem_union.mp (mem_erase.mp hu1_4).2).resolve_left (fun hs =>
                    disjoint_left.mp (hs_disj c1 c_lo hc1l) hu1_s1e (mem_erase.mpr ⟨(mem_erase.mp hu1_s1e).1, hs⟩))
                  have h2 : ({s1, u1} : Finset (Fin 13)) ⊆ ctx.sOf c1 ∩ ctx.bOf c_lo :=
                    insert_subset (mem_inter.mpr ⟨hs1_s1, hs1_b4⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu1_s1e).2, hu1_b4⟩))
                  have hle := (card_le_card h2).trans (ctx.hlin3 (ctx.hsOf_mem c1) (ctx.hbOf_mem c_lo)
                    (fun h => ctx.hbOf_nv0 c_lo (h ▸ ctx.hsOf_v0 c1)))
                  rw [card_pair (mem_erase.mp hu1_in).1.symm] at hle; omega
                -- Inside W7 (size 7), R := W7 \ (s0e ∪ s2e ∪ {u1}) has size 2, and R ⊆ bOf c2!
                let R := W7 \ ((ctx.sOf c0).erase ctx.v0 ∪ (ctx.sOf c2).erase ctx.v0 ∪ {u1})
                have hs0_W7 : (ctx.sOf c0).erase ctx.v0 ⊆ W7 := fun x hx =>
                  mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_union_left _ (mem_union_left _ (mem_erase.mp hx).2)⟩
                have hs2_W7 : (ctx.sOf c2).erase ctx.v0 ⊆ W7 := fun x hx =>
                  mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_union_right _ (mem_union_left _ (mem_erase.mp hx).2)⟩
                have h5_sub : (ctx.sOf c0).erase ctx.v0 ∪ (ctx.sOf c2).erase ctx.v0 ∪ {u1} ⊆ W7 :=
                  union_subset (union_subset hs0_W7 hs2_W7) (singleton_subset_iff.mpr hu1_W7)
                have h5_card : ((ctx.sOf c0).erase ctx.v0 ∪ (ctx.sOf c2).erase ctx.v0 ∪ {u1}).card = 5 := by
                  have hd02 : Disjoint ((ctx.sOf c0).erase ctx.v0) ((ctx.sOf c2).erase ctx.v0) := hs_disj c0 c2 hc02
                  have hu1_n02 : u1 ∉ (ctx.sOf c0).erase ctx.v0 ∪ (ctx.sOf c2).erase ctx.v0 := fun h =>
                    (mem_union.mp h).elim
                      (fun h0 => disjoint_left.mp (hs_disj c1 c0 hc01.symm) hu1_s1e h0)
                      (fun h2 => disjoint_left.mp (hs_disj c1 c2 hc12) hu1_s1e h2)
                  rw [card_union_of_disjoint (disjoint_singleton_right.mpr hu1_n02),
                      card_union_of_disjoint hd02, hs_card c0, hs_card c2, card_singleton]
                have hR_card : R.card = 2 := by
                  have h := card_sdiff_add_card_eq_card h5_sub; dsimp only [R]; rw [h5_card, hW7_card] at h; omega
                have hR_sub_b2 : R ⊆ ctx.bOf c2 := by
                  have hb2_sub : ctx.bOf c2 ⊆ (ctx.bOf c2 ∩ ctx.sOf c0) ∪ (ctx.bOf c2 ∩ R) := fun x hx => by
                    have hxW7 : x ∈ W7 := mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c2 (h ▸ hx), mem_union_right _ (mem_union_right _ hx)⟩
                    by_cases h0 : x ∈ (ctx.sOf c0).erase ctx.v0
                    · exact mem_union_left _ (mem_inter.mpr ⟨hx, (mem_erase.mp h0).2⟩)
                    · have hn2 : x ∉ (ctx.sOf c2).erase ctx.v0 := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c2) (mem_erase.mp h).2 hx
                      have hnu1 : x ≠ u1 := fun h => hu1_nU2 (mem_union_right _ (h ▸ hx))
                      exact mem_union_right _ (mem_inter.mpr ⟨hx, mem_sdiff.mpr ⟨hxW7, by simp [h0, hn2, hnu1]⟩⟩)
                  have hle := (card_le_card hb2_sub).trans (card_union_le _ _)
                  have h1 := ctx.hlin3 (ctx.hbOf_mem c2) (ctx.hsOf_mem c0) (fun h => ctx.hbOf_nv0 c2 (h ▸ ctx.hsOf_v0 c0))
                  rw [ctx.card3 (ctx.hbOf_mem c2)] at hle
                  have hR2 : (ctx.bOf c2 ∩ R).card = 2 := by
                    have := card_le_card (inter_subset_right (s₁ := ctx.bOf c2) (s₂ := R)); omega
                  have heq : ctx.bOf c2 ∩ R = R := eq_of_subset_of_card_le inter_subset_right (by rw [hR2, hR_card])
                  exact heq ▸ inter_subset_left
                -- (sOf c4).erase v0 ⊆ R ∪ {q, s2}!
                have hs4_sub : (ctx.sOf c4).erase ctx.v0 ⊆ R ∪ {q, s2} := fun x hx => by
                  by_cases hxW7 : x ∈ W7
                  · refine mem_union_left _ (mem_sdiff.mpr ⟨hxW7, fun h5 => ?_⟩)
                    rcases mem_union.mp h5 with h02 | hu1'
                    · rcases mem_union.mp h02 with h0 | h2
                      · exact disjoint_left.mp (hs_disj c4 c0 hc40) hx h0
                      · exact disjoint_left.mp (hs_disj c4 c2 hc42) hx h2
                    · exact disjoint_left.mp (hs_disj c4 c1 hc41) hx (mem_singleton.mp hu1' ▸ hu1_s1e)
                  · have hx4 : x ∈ (ctx.U5 c_lo).erase ctx.v0 := by
                      by_contra hn4
                      exact hxW7 (hW7_eq.symm ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩, hn4⟩)
                    have hxb4 : x ∈ ctx.bOf c_lo := (mem_union.mp (mem_erase.mp hx4).2).resolve_left (fun h =>
                      disjoint_left.mp (hs_disj c4 c_lo hc4l) hx (mem_erase.mpr ⟨(mem_erase.mp hx).1, h⟩))
                    rw [hb4_eq] at hxb4; simp only [mem_insert, mem_singleton] at hxb4
                    rcases hxb4 with rfl | rfl | rfl
                    · exact mem_union_right _ (mem_insert_self _ _)
                    · exact (disjoint_left.mp (hs_disj c4 c1 hc41) hx (mem_erase.mpr ⟨(mem_erase.mp hx).1, hs1_s1⟩)).elim
                    · exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
                -- sOf c4 cannot be ⊆ R (else ⊆ bOf c2, contradicting hlin3), so sOf c4 hits {q, s2} AND hits R (since |sOf c4 ∩ bOf c_lo| ≤ 1)!
                have hs4_hits_R : ((ctx.sOf c4).erase ctx.v0 ∩ R).Nonempty := by
                  by_contra he; rw [not_nonempty_iff_eq_empty] at he
                  have hsub : (ctx.sOf c4).erase ctx.v0 ⊆ ctx.sOf c4 ∩ ctx.bOf c_lo := fun x hx =>
                    mem_inter.mpr ⟨(mem_erase.mp hx).2, by
                      have := (mem_union.mp (hs4_sub hx)).resolve_left (fun hR => absurd (mem_inter.mpr ⟨hx, hR⟩) (by rw [he]; exact notMem_empty x))
                      rcases mem_insert.mp this with rfl | h'; exact hqb4; exact mem_singleton.mp h' ▸ hs2_b4⟩
                  have hle := (card_le_card hsub).trans (ctx.hlin3 (ctx.hsOf_mem c4) (ctx.hbOf_mem c_lo)
                    (fun h => ctx.hbOf_nv0 c_lo (h ▸ ctx.hsOf_v0 c4)))
                  rw [hs_card c4] at hle; omega
                obtain ⟨u4, hu4⟩ := hs4_hits_R
                have hu4_U2 : u4 ∈ ctx.U5 c2 := mem_union_right _ (hR_sub_b2 (mem_inter.mp hu4).2)
                have hs2_ns4 : s2 ∉ ctx.sOf c4 := fun hs24 =>
                  disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem c4) hs24 (mem_erase.mp (hS_sub hs2_S)).1 (hS_w2 s2 hs2_S))
                    (mem_inter.mp hu4).1 hu4_U2
                by_contra hq_ns4
                have hsub : (ctx.sOf c4).erase ctx.v0 ⊆ ctx.sOf c4 ∩ ctx.bOf c2 := fun x hx =>
                  mem_inter.mpr ⟨(mem_erase.mp hx).2, hR_sub_b2 ((mem_union.mp (hs4_sub hx)).resolve_right (fun hqs => by
                    rcases mem_insert.mp hqs with rfl | h'
                    · exact hq_ns4 (mem_erase.mp hx).2
                    · exact hs2_ns4 (mem_singleton.mp h' ▸ (mem_erase.mp hx).2)))⟩
                have hle := (card_le_card hsub).trans (ctx.hlin3 (ctx.hsOf_mem c4) (ctx.hbOf_mem c2)
                  (fun h => ctx.hbOf_nv0 c2 (h ▸ ctx.hsOf_v0 c4)))
                rw [hs_card c4] at hle; omega
              · -- s1 ∈ bOf c1: then (sOf c1).erase v0 ⊆ W7!
                have hs1e_W7 : (ctx.sOf c1).erase ctx.v0 ⊆ W7 := fun x hx => by
                  by_contra hnot
                  have hx4 : x ∈ (ctx.U5 c_lo).erase ctx.v0 := by
                    by_contra hn4
                    exact hnot (hW7_eq.symm ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩, hn4⟩)
                  have hxb4 : x ∈ ctx.bOf c_lo := (mem_union.mp (mem_erase.mp hx4).2).resolve_left (fun h =>
                    disjoint_left.mp (hs_disj c1 c_lo hc1l) hx (mem_erase.mpr ⟨(mem_erase.mp hx).1, h⟩))
                  rw [hb4_eq] at hxb4; simp only [mem_insert, mem_singleton] at hxb4
                  rcases hxb4 with rfl | rfl | rfl
                  · exact hq_nU1 (mem_union_left _ (mem_erase.mp hx).2)
                  · exact disjoint_left.mp (ctx.disj_sOf_bOf c1) (mem_erase.mp hx).2 hs1_b1
                  · exact hs2_U1 (mem_union_left _ (mem_erase.mp hx).2)
                have hs0_W7 : (ctx.sOf c0).erase ctx.v0 ⊆ W7 := fun x hx =>
                  mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_union_left _ (mem_union_left _ (mem_erase.mp hx).2)⟩
                have hs2_W7 : (ctx.sOf c2).erase ctx.v0 ⊆ W7 := fun x hx =>
                  mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_union_right _ (mem_union_left _ (mem_erase.mp hx).2)⟩
                have h6_sub : (ctx.sOf c0).erase ctx.v0 ∪ (ctx.sOf c1).erase ctx.v0 ∪ (ctx.sOf c2).erase ctx.v0 ⊆ W7 :=
                  union_subset (union_subset hs0_W7 hs1e_W7) hs2_W7
                have h6_card : ((ctx.sOf c0).erase ctx.v0 ∪ (ctx.sOf c1).erase ctx.v0 ∪ (ctx.sOf c2).erase ctx.v0).card = 6 := by
                  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hs_disj c0 c2 hc02, hs_disj c1 c2 hc12⟩),
                      card_union_of_disjoint (hs_disj c0 c1 hc01), hs_card c0, hs_card c1, hs_card c2]
                have hr7_1 : (W7 \ ((ctx.sOf c0).erase ctx.v0 ∪ (ctx.sOf c1).erase ctx.v0 ∪ (ctx.sOf c2).erase ctx.v0)).card = 1 := by
                  have h := card_sdiff_add_card_eq_card h6_sub; rw [h6_card, hW7_card] at h; omega
                obtain ⟨r7, hr7_eq⟩ := card_eq_one.mp hr7_1
                have hr7_in : r7 ∈ W7 \ ((ctx.sOf c0).erase ctx.v0 ∪ (ctx.sOf c1).erase ctx.v0 ∪ (ctx.sOf c2).erase ctx.v0) :=
                  hr7_eq.symm ▸ mem_singleton_self r7
                -- r7 ∈ bOf c2!
                have hr7_b2 : r7 ∈ ctx.bOf c2 := by
                  by_contra hnr7
                  have hsub : ctx.bOf c2 ⊆ (ctx.bOf c2 ∩ ctx.sOf c0) ∪ (ctx.bOf c2 ∩ ctx.sOf c1) := fun x hx => by
                    have hxW7 : x ∈ W7 := mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c2 (h ▸ hx), mem_union_right _ (mem_union_right _ hx)⟩
                    have hxn2 : x ∉ (ctx.sOf c2).erase ctx.v0 := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c2) (mem_erase.mp h).2 hx
                    have hxin6 : x ∈ (ctx.sOf c0).erase ctx.v0 ∪ (ctx.sOf c1).erase ctx.v0 ∪ (ctx.sOf c2).erase ctx.v0 := by
                      by_contra hnot
                      have hxr : x = r7 := mem_singleton.mp (hr7_eq ▸ mem_sdiff.mpr ⟨hxW7, hnot⟩)
                      exact hnr7 (hxr ▸ hx)
                    rcases (mem_union.mp hxin6).resolve_right hxn2 |> mem_union.mp with h0 | h1
                    · exact mem_union_left _ (mem_inter.mpr ⟨hx, (mem_erase.mp h0).2⟩)
                    · exact mem_union_right _ (mem_inter.mpr ⟨hx, (mem_erase.mp h1).2⟩)
                  have hle := (card_le_card hsub).trans (card_union_le _ _)
                  have h1 := ctx.hlin3 (ctx.hbOf_mem c2) (ctx.hsOf_mem c0) (fun h => ctx.hbOf_nv0 c2 (h ▸ ctx.hsOf_v0 c0))
                  have h2 := ctx.hlin3 (ctx.hbOf_mem c2) (ctx.hsOf_mem c1) (fun h => ctx.hbOf_nv0 c2 (h ▸ ctx.hsOf_v0 c1))
                  rw [ctx.card3 (ctx.hbOf_mem c2)] at hle; omega
                -- (sOf c4).erase v0 ⊆ {r7, q, s2}! Wait: s1 ∈ bOf c_lo could also be in sOf c4, so ⊆ {r7} ∪ bOf c_lo!
                have hs4_sub : (ctx.sOf c4).erase ctx.v0 ⊆ insert r7 (ctx.bOf c_lo) := fun x hx => by
                  by_cases hxW7 : x ∈ W7
                  · have hxn6 : x ∉ (ctx.sOf c0).erase ctx.v0 ∪ (ctx.sOf c1).erase ctx.v0 ∪ (ctx.sOf c2).erase ctx.v0 := fun h6 => by
                      rcases mem_union.mp h6 with h01 | h2
                      · rcases mem_union.mp h01 with h0 | h1
                        · exact disjoint_left.mp (hs_disj c4 c0 hc40) hx h0
                        · exact disjoint_left.mp (hs_disj c4 c1 hc41) hx h1
                      · exact disjoint_left.mp (hs_disj c4 c2 hc42) hx h2
                    exact mem_insert_self _ _ |> fun h => (mem_singleton.mp (hr7_eq ▸ mem_sdiff.mpr ⟨hxW7, hxn6⟩)).symm ▸ h
                  · have hx4 : x ∈ (ctx.U5 c_lo).erase ctx.v0 := by
                      by_contra hn4
                      exact hxW7 (hW7_eq.symm ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩, hn4⟩)
                    exact mem_insert_of_mem ((mem_union.mp (mem_erase.mp hx4).2).resolve_left (fun h =>
                      disjoint_left.mp (hs_disj c4 c_lo hc4l) hx (mem_erase.mpr ⟨(mem_erase.mp hx).1, h⟩)))
                -- Since |sOf c4 ∩ bOf c_lo| ≤ 1, r7 ∈ sOf c4 and the other vertex w4 ∈ bOf c_lo = {q, s1, s2}!
                have hr7_s4 : r7 ∈ ctx.sOf c4 := by
                  by_contra hnr7
                  have hsub : (ctx.sOf c4).erase ctx.v0 ⊆ ctx.sOf c4 ∩ ctx.bOf c_lo := fun x hx =>
                    mem_inter.mpr ⟨(mem_erase.mp hx).2, (mem_insert.mp (hs4_sub hx)).resolve_left (fun h => hnr7 (h ▸ (mem_erase.mp hx).2))⟩
                  have hle := (card_le_card hsub).trans (ctx.hlin3 (ctx.hsOf_mem c4) (ctx.hbOf_mem c_lo)
                    (fun h => ctx.hbOf_nv0 c_lo (h ▸ ctx.hsOf_v0 c4)))
                  rw [hs_card c4] at hle; omega
                have hr7_nv0 : r7 ≠ ctx.v0 := (mem_erase.mp (mem_sdiff.mp hr7_in).1).1
                have hw4_1 : (((ctx.sOf c4).erase ctx.v0).erase r7).card = 1 := by
                  rw [card_erase_of_mem (mem_erase.mpr ⟨hr7_nv0, hr7_s4⟩), hs_card c4]
                obtain ⟨w4, hw4_eq⟩ := card_eq_one.mp hw4_1
                have hw4_in : w4 ∈ ((ctx.sOf c4).erase ctx.v0).erase r7 := hw4_eq.symm ▸ mem_singleton_self w4
                have hw4_s4e : w4 ∈ (ctx.sOf c4).erase ctx.v0 := (mem_erase.mp hw4_in).2
                have hw4_b4 : w4 ∈ ctx.bOf c_lo := (mem_insert.mp (hs4_sub hw4_s4e)).resolve_left (mem_erase.mp hw4_in).1
                rw [hb4_eq] at hw4_b4; simp only [mem_insert, mem_singleton] at hw4_b4
                rcases hw4_b4 with rfl | hs1' | hs2'
                · exact (mem_erase.mp hw4_s4e).2
                · exact (disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem c4) (mem_erase.mp hw4_s4e).2
                    (mem_erase.mp hw4_s4e).1 (hs1' ▸ hS_w2 s1 hs1_S)) (mem_erase.mpr ⟨hr7_nv0, hr7_s4⟩) (mem_union_right _ hr7_b2)).elim
                · exact (disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem c4) (mem_erase.mp hw4_s4e).2
                    (mem_erase.mp hw4_s4e).1 (hs2' ▸ hS_w2 s2 hs2_S)) (mem_erase.mpr ⟨hr7_nv0, hr7_s4⟩) (mem_union_right _ hr7_b2)).elim
            -- Now {sOf c4, bOf c_lo, tp} are 3 distinct triples containing q -> d3 q ≥ 3!
            have h3 : ({ctx.sOf c4, ctx.bOf c_lo, tp} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun t => q ∈ t := fun t ht => by
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · exact mem_filter.mpr ⟨ctx.hsOf_mem c4, hq_s4⟩
              · exact mem_filter.mpr ⟨ctx.hbOf_mem c_lo, hqb4⟩
              · exact mem_filter.mpr ⟨htpL, hqtp⟩
            have hs4_neb4 : ctx.sOf c4 ≠ ctx.bOf c_lo := fun h => ctx.hbOf_nv0 c_lo (h ▸ ctx.hsOf_v0 c4)
            have hs4_netp : ctx.sOf c4 ≠ tp := fun h => htp_nv0 (h ▸ ctx.hsOf_v0 c4)
            have hle := card_le_card h3
            rw [card_insert_of_notMem (by simp [hs4_neb4, hs4_netp]), card_pair htp_neb4.symm] at hle
            change 3 ≤ ctx.d3 q at hle; omega
        · by_cases hs2_U1 : s2 ∈ ctx.U5 c1
          · -- Symmetrically s2 ∈ U5 c1, s1 ∈ V5! Repeat via clean swap? Wait: just prove a 1-arg helper above!
            -- Wait: let's just handle s2 ∈ U5 c1, s1 ∈ V5 symmetrically!
            have hs1_V5 : s1 ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hs1_nU0 hs1_U1⟩
            have hq_V5 : q ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hqw.1 hq_nU1⟩
            have hMps1 : ({p, s1} : Finset (Fin 13)) ∈ M5 :=
              (hcp s1 hs1_V5 hs1_z hs1_p).resolve_left
                (hno_N3_opp2 p s1 hpU4e (hS_sub hs1_S) hpw (hS_w2 s1 hs1_S) (Or.inl ⟨(mem_erase.mp hp_s4e).2, hs1_b4⟩))
            have hq_nMp : ({p, q} : Finset (Fin 13)) ∉ M5 := fun hM => by
              have hne : ({p, q} : Finset (Fin 13)) ≠ {p, s1} := fun heq => by
                have : q ∈ ({p, s1} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
                rcases mem_insert.mp this with h' | h'
                · exact hpq h'.symm
                · exact hs1_q (mem_singleton.mp h').symm
              exact disjoint_left.mp (hM5.2 _ hM _ hMps1 hne) (mem_insert_self _ _) (mem_insert_self _ _)
            have hq_Np : q ∈ ctx.N3 p := (hcp q hq_V5 hzq.symm hpq.symm).resolve_right hq_nMp
            obtain ⟨_, tp, htpL, hptp, hqtp⟩ := (mem_filter.mp hq_Np).2
            have htp_nslo : tp ≠ ctx.sOf c_lo := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (h ▸ hqtp) hqb4
            have htp_neb4 : tp ≠ ctx.bOf c_lo := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hp_s4e).2 (h ▸ hptp)
            have htp_nv0 : ctx.v0 ∉ tp := fun hv0 => by
              obtain ⟨c, _, hc⟩ := mem_image.mp (ctx.star_filter_eq ▸ mem_filter.mpr ⟨htpL, hv0⟩)
              have hce : c = c_lo := by
                by_contra hne
                exact disjoint_left.mp (hs_disj c c_lo hne)
                  (mem_erase.mpr ⟨(mem_erase.mp hp_s4e).1, hc.symm ▸ hptp⟩) hp_s4e
              exact htp_nslo (hc.symm.trans (congrArg ctx.sOf hce))
            have hq_s4 : q ∈ ctx.sOf c4 := by
              rcases mem_union.mp hs2_U1 with hs2_s1 | hs2_b1
              · have hu1_1 : (((ctx.sOf c1).erase ctx.v0).erase s2).card = 1 := by
                  rw [card_erase_of_mem (mem_erase.mpr ⟨(mem_erase.mp (hS_sub hs2_S)).1, hs2_s1⟩), hs_card c1]
                obtain ⟨u1, hu1_eq⟩ := card_eq_one.mp hu1_1
                have hu1_in : u1 ∈ ((ctx.sOf c1).erase ctx.v0).erase s2 := hu1_eq.symm ▸ mem_singleton_self u1
                have hu1_s1e : u1 ∈ (ctx.sOf c1).erase ctx.v0 := (mem_erase.mp hu1_in).2
                have hu1_nU2 : u1 ∉ ctx.U5 c2 := disjoint_left.mp
                  (ctx.weak_triple_disj (ctx.hsOf_mem c1) hs2_s1 (mem_erase.mp (hS_sub hs2_S)).1 (hS_w2 s2 hs2_S))
                  hu1_s1e
                have hu1_W7 : u1 ∈ W7 := by
                  by_contra hnot
                  have hu1_4 : u1 ∈ (ctx.U5 c_lo).erase ctx.v0 := by
                    by_contra hn4
                    exact hnot (hW7_eq.symm ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hu1_s1e).1, mem_univ _⟩, hn4⟩)
                  have hu1_b4 : u1 ∈ ctx.bOf c_lo := (mem_union.mp (mem_erase.mp hu1_4).2).resolve_left (fun hs =>
                    disjoint_left.mp (hs_disj c1 c_lo hc1l) hu1_s1e (mem_erase.mpr ⟨(mem_erase.mp hu1_s1e).1, hs⟩))
                  have h2 : ({s2, u1} : Finset (Fin 13)) ⊆ ctx.sOf c1 ∩ ctx.bOf c_lo :=
                    insert_subset (mem_inter.mpr ⟨hs2_s1, hs2_b4⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu1_s1e).2, hu1_b4⟩))
                  have hle := (card_le_card h2).trans (ctx.hlin3 (ctx.hsOf_mem c1) (ctx.hbOf_mem c_lo)
                    (fun h => ctx.hbOf_nv0 c_lo (h ▸ ctx.hsOf_v0 c1)))
                  rw [card_pair (mem_erase.mp hu1_in).1.symm] at hle; omega
                let R := W7 \ ((ctx.sOf c0).erase ctx.v0 ∪ (ctx.sOf c2).erase ctx.v0 ∪ {u1})
                have hs0_W7 : (ctx.sOf c0).erase ctx.v0 ⊆ W7 := fun x hx =>
                  mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_union_left _ (mem_union_left _ (mem_erase.mp hx).2)⟩
                have hs2_W7 : (ctx.sOf c2).erase ctx.v0 ⊆ W7 := fun x hx =>
                  mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_union_right _ (mem_union_left _ (mem_erase.mp hx).2)⟩
                have h5_sub : (ctx.sOf c0).erase ctx.v0 ∪ (ctx.sOf c2).erase ctx.v0 ∪ {u1} ⊆ W7 :=
                  union_subset (union_subset hs0_W7 hs2_W7) (singleton_subset_iff.mpr hu1_W7)
                have h5_card : ((ctx.sOf c0).erase ctx.v0 ∪ (ctx.sOf c2).erase ctx.v0 ∪ {u1}).card = 5 := by
                  have hd02 := hs_disj c0 c2 hc02
                  have hu1_n02 : u1 ∉ (ctx.sOf c0).erase ctx.v0 ∪ (ctx.sOf c2).erase ctx.v0 := fun h =>
                    (mem_union.mp h).elim
                      (fun h0 => disjoint_left.mp (hs_disj c1 c0 hc01.symm) hu1_s1e h0)
                      (fun h2 => disjoint_left.mp (hs_disj c1 c2 hc12) hu1_s1e h2)
                  rw [card_union_of_disjoint (disjoint_singleton_right.mpr hu1_n02),
                      card_union_of_disjoint hd02, hs_card c0, hs_card c2, card_singleton]
                have hR_card : R.card = 2 := by
                  have h := card_sdiff_add_card_eq_card h5_sub; dsimp only [R]; rw [h5_card, hW7_card] at h; omega
                have hR_sub_b2 : R ⊆ ctx.bOf c2 := by
                  have hb2_sub : ctx.bOf c2 ⊆ (ctx.bOf c2 ∩ ctx.sOf c0) ∪ (ctx.bOf c2 ∩ R) := fun x hx => by
                    have hxW7 : x ∈ W7 := mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c2 (h ▸ hx), mem_union_right _ (mem_union_right _ hx)⟩
                    by_cases h0 : x ∈ (ctx.sOf c0).erase ctx.v0
                    · exact mem_union_left _ (mem_inter.mpr ⟨hx, (mem_erase.mp h0).2⟩)
                    · have hn2 : x ∉ (ctx.sOf c2).erase ctx.v0 := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c2) (mem_erase.mp h).2 hx
                      have hnu1 : x ≠ u1 := fun h => hu1_nU2 (mem_union_right _ (h ▸ hx))
                      exact mem_union_right _ (mem_inter.mpr ⟨hx, mem_sdiff.mpr ⟨hxW7, by simp [h0, hn2, hnu1]⟩⟩)
                  have hle := (card_le_card hb2_sub).trans (card_union_le _ _)
                  have h1 := ctx.hlin3 (ctx.hbOf_mem c2) (ctx.hsOf_mem c0) (fun h => ctx.hbOf_nv0 c2 (h ▸ ctx.hsOf_v0 c0))
                  rw [ctx.card3 (ctx.hbOf_mem c2)] at hle
                  have hR2 : (ctx.bOf c2 ∩ R).card = 2 := by
                    have := card_le_card (inter_subset_right (s₁ := ctx.bOf c2) (s₂ := R)); omega
                  have heq : ctx.bOf c2 ∩ R = R := eq_of_subset_of_card_le inter_subset_right (by rw [hR2, hR_card])
                  exact heq ▸ inter_subset_left
                have hs4_sub : (ctx.sOf c4).erase ctx.v0 ⊆ R ∪ {q, s1} := fun x hx => by
                  by_cases hxW7 : x ∈ W7
                  · refine mem_union_left _ (mem_sdiff.mpr ⟨hxW7, fun h5 => ?_⟩)
                    rcases mem_union.mp h5 with h02 | hu1'
                    · rcases mem_union.mp h02 with h0 | h2
                      · exact disjoint_left.mp (hs_disj c4 c0 hc40) hx h0
                      · exact disjoint_left.mp (hs_disj c4 c2 hc42) hx h2
                    · exact disjoint_left.mp (hs_disj c4 c1 hc41) hx (mem_singleton.mp hu1' ▸ hu1_s1e)
                  · have hx4 : x ∈ (ctx.U5 c_lo).erase ctx.v0 := by
                      by_contra hn4
                      exact hxW7 (hW7_eq.symm ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩, hn4⟩)
                    have hxb4 : x ∈ ctx.bOf c_lo := (mem_union.mp (mem_erase.mp hx4).2).resolve_left (fun h =>
                      disjoint_left.mp (hs_disj c4 c_lo hc4l) hx (mem_erase.mpr ⟨(mem_erase.mp hx).1, h⟩))
                    rw [hb4_eq] at hxb4; simp only [mem_insert, mem_singleton] at hxb4
                    rcases hxb4 with rfl | rfl | rfl
                    · exact mem_union_right _ (mem_insert_self _ _)
                    · exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
                    · exact (disjoint_left.mp (hs_disj c4 c1 hc41) hx (mem_erase.mpr ⟨(mem_erase.mp hx).1, hs2_s1⟩)).elim
                have hs4_hits_R : ((ctx.sOf c4).erase ctx.v0 ∩ R).Nonempty := by
                  by_contra he; rw [not_nonempty_iff_eq_empty] at he
                  have hsub : (ctx.sOf c4).erase ctx.v0 ⊆ ctx.sOf c4 ∩ ctx.bOf c_lo := fun x hx =>
                    mem_inter.mpr ⟨(mem_erase.mp hx).2, by
                      have := (mem_union.mp (hs4_sub hx)).resolve_left (fun hR => absurd (mem_inter.mpr ⟨hx, hR⟩) (by rw [he]; exact notMem_empty x))
                      rcases mem_insert.mp this with rfl | h'; exact hqb4; exact mem_singleton.mp h' ▸ hs1_b4⟩
                  have hle := (card_le_card hsub).trans (ctx.hlin3 (ctx.hsOf_mem c4) (ctx.hbOf_mem c_lo)
                    (fun h => ctx.hbOf_nv0 c_lo (h ▸ ctx.hsOf_v0 c4)))
                  rw [hs_card c4] at hle; omega
                obtain ⟨u4, hu4⟩ := hs4_hits_R
                have hu4_U2 : u4 ∈ ctx.U5 c2 := mem_union_right _ (hR_sub_b2 (mem_inter.mp hu4).2)
                have hs1_ns4 : s1 ∉ ctx.sOf c4 := fun hs14 =>
                  disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem c4) hs14 (mem_erase.mp (hS_sub hs1_S)).1 (hS_w2 s1 hs1_S))
                    (mem_inter.mp hu4).1 hu4_U2
                by_contra hq_ns4
                have hsub : (ctx.sOf c4).erase ctx.v0 ⊆ ctx.sOf c4 ∩ ctx.bOf c2 := fun x hx =>
                  mem_inter.mpr ⟨(mem_erase.mp hx).2, hR_sub_b2 ((mem_union.mp (hs4_sub hx)).resolve_right (fun hqs => by
                    rcases mem_insert.mp hqs with rfl | h'
                    · exact hq_ns4 (mem_erase.mp hx).2
                    · exact hs1_ns4 (mem_singleton.mp h' ▸ (mem_erase.mp hx).2)))⟩
                have hle := (card_le_card hsub).trans (ctx.hlin3 (ctx.hsOf_mem c4) (ctx.hbOf_mem c2)
                  (fun h => ctx.hbOf_nv0 c2 (h ▸ ctx.hsOf_v0 c4)))
                rw [hs_card c4] at hle; omega
              · have hs1e_W7 : (ctx.sOf c1).erase ctx.v0 ⊆ W7 := fun x hx => by
                  by_contra hnot
                  have hx4 : x ∈ (ctx.U5 c_lo).erase ctx.v0 := by
                    by_contra hn4
                    exact hnot (hW7_eq.symm ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩, hn4⟩)
                  have hxb4 : x ∈ ctx.bOf c_lo := (mem_union.mp (mem_erase.mp hx4).2).resolve_left (fun h =>
                    disjoint_left.mp (hs_disj c1 c_lo hc1l) hx (mem_erase.mpr ⟨(mem_erase.mp hx).1, h⟩))
                  rw [hb4_eq] at hxb4; simp only [mem_insert, mem_singleton] at hxb4
                  rcases hxb4 with rfl | rfl | rfl
                  · exact hq_nU1 (mem_union_left _ (mem_erase.mp hx).2)
                  · exact hs1_U1 (mem_union_left _ (mem_erase.mp hx).2)
                  · exact disjoint_left.mp (ctx.disj_sOf_bOf c1) (mem_erase.mp hx).2 hs2_b1
                have hs0_W7 : (ctx.sOf c0).erase ctx.v0 ⊆ W7 := fun x hx =>
                  mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_union_left _ (mem_union_left _ (mem_erase.mp hx).2)⟩
                have hs2_W7 : (ctx.sOf c2).erase ctx.v0 ⊆ W7 := fun x hx =>
                  mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_union_right _ (mem_union_left _ (mem_erase.mp hx).2)⟩
                have h6_sub : (ctx.sOf c0).erase ctx.v0 ∪ (ctx.sOf c1).erase ctx.v0 ∪ (ctx.sOf c2).erase ctx.v0 ⊆ W7 :=
                  union_subset (union_subset hs0_W7 hs1e_W7) hs2_W7
                have h6_card : ((ctx.sOf c0).erase ctx.v0 ∪ (ctx.sOf c1).erase ctx.v0 ∪ (ctx.sOf c2).erase ctx.v0).card = 6 := by
                  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hs_disj c0 c2 hc02, hs_disj c1 c2 hc12⟩),
                      card_union_of_disjoint (hs_disj c0 c1 hc01), hs_card c0, hs_card c1, hs_card c2]
                have hr7_1 : (W7 \ ((ctx.sOf c0).erase ctx.v0 ∪ (ctx.sOf c1).erase ctx.v0 ∪ (ctx.sOf c2).erase ctx.v0)).card = 1 := by
                  have h := card_sdiff_add_card_eq_card h6_sub; rw [h6_card, hW7_card] at h; omega
                obtain ⟨r7, hr7_eq⟩ := card_eq_one.mp hr7_1
                have hr7_in : r7 ∈ W7 \ ((ctx.sOf c0).erase ctx.v0 ∪ (ctx.sOf c1).erase ctx.v0 ∪ (ctx.sOf c2).erase ctx.v0) :=
                  hr7_eq.symm ▸ mem_singleton_self r7
                have hr7_b2 : r7 ∈ ctx.bOf c2 := by
                  by_contra hnr7
                  have hsub : ctx.bOf c2 ⊆ (ctx.bOf c2 ∩ ctx.sOf c0) ∪ (ctx.bOf c2 ∩ ctx.sOf c1) := fun x hx => by
                    have hxW7 : x ∈ W7 := mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c2 (h ▸ hx), mem_union_right _ (mem_union_right _ hx)⟩
                    have hxn2 : x ∉ (ctx.sOf c2).erase ctx.v0 := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c2) (mem_erase.mp h).2 hx
                    have hxin6 : x ∈ (ctx.sOf c0).erase ctx.v0 ∪ (ctx.sOf c1).erase ctx.v0 ∪ (ctx.sOf c2).erase ctx.v0 := by
                      by_contra hnot
                      have hxr : x = r7 := mem_singleton.mp (hr7_eq ▸ mem_sdiff.mpr ⟨hxW7, hnot⟩)
                      exact hnr7 (hxr ▸ hx)
                    rcases (mem_union.mp hxin6).resolve_right hxn2 |> mem_union.mp with h0 | h1
                    · exact mem_union_left _ (mem_inter.mpr ⟨hx, (mem_erase.mp h0).2⟩)
                    · exact mem_union_right _ (mem_inter.mpr ⟨hx, (mem_erase.mp h1).2⟩)
                  have hle := (card_le_card hsub).trans (card_union_le _ _)
                  have h1 := ctx.hlin3 (ctx.hbOf_mem c2) (ctx.hsOf_mem c0) (fun h => ctx.hbOf_nv0 c2 (h ▸ ctx.hsOf_v0 c0))
                  have h2 := ctx.hlin3 (ctx.hbOf_mem c2) (ctx.hsOf_mem c1) (fun h => ctx.hbOf_nv0 c2 (h ▸ ctx.hsOf_v0 c1))
                  rw [ctx.card3 (ctx.hbOf_mem c2)] at hle; omega
                have hs4_sub : (ctx.sOf c4).erase ctx.v0 ⊆ insert r7 (ctx.bOf c_lo) := fun x hx => by
                  by_cases hxW7 : x ∈ W7
                  · have hxn6 : x ∉ (ctx.sOf c0).erase ctx.v0 ∪ (ctx.sOf c1).erase ctx.v0 ∪ (ctx.sOf c2).erase ctx.v0 := fun h6 => by
                      rcases mem_union.mp h6 with h01 | h2
                      · rcases mem_union.mp h01 with h0 | h1
                        · exact disjoint_left.mp (hs_disj c4 c0 hc40) hx h0
                        · exact disjoint_left.mp (hs_disj c4 c1 hc41) hx h1
                      · exact disjoint_left.mp (hs_disj c4 c2 hc42) hx h2
                    exact (mem_singleton.mp (hr7_eq ▸ mem_sdiff.mpr ⟨hxW7, hxn6⟩)).symm ▸ mem_insert_self _ _
                  · have hx4 : x ∈ (ctx.U5 c_lo).erase ctx.v0 := by
                      by_contra hn4
                      exact hxW7 (hW7_eq.symm ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩, hn4⟩)
                    exact mem_insert_of_mem ((mem_union.mp (mem_erase.mp hx4).2).resolve_left (fun h =>
                      disjoint_left.mp (hs_disj c4 c_lo hc4l) hx (mem_erase.mpr ⟨(mem_erase.mp hx).1, h⟩)))
                have hr7_s4 : r7 ∈ ctx.sOf c4 := by
                  by_contra hnr7
                  have hsub : (ctx.sOf c4).erase ctx.v0 ⊆ ctx.sOf c4 ∩ ctx.bOf c_lo := fun x hx =>
                    mem_inter.mpr ⟨(mem_erase.mp hx).2, (mem_insert.mp (hs4_sub hx)).resolve_left (fun h => hnr7 (h ▸ (mem_erase.mp hx).2))⟩
                  have hle := (card_le_card hsub).trans (ctx.hlin3 (ctx.hsOf_mem c4) (ctx.hbOf_mem c_lo)
                    (fun h => ctx.hbOf_nv0 c_lo (h ▸ ctx.hsOf_v0 c4)))
                  rw [hs_card c4] at hle; omega
                have hr7_nv0 : r7 ≠ ctx.v0 := (mem_erase.mp (mem_sdiff.mp hr7_in).1).1
                have hw4_1 : (((ctx.sOf c4).erase ctx.v0).erase r7).card = 1 := by
                  rw [card_erase_of_mem (mem_erase.mpr ⟨hr7_nv0, hr7_s4⟩), hs_card c4]
                obtain ⟨w4, hw4_eq⟩ := card_eq_one.mp hw4_1
                have hw4_in : w4 ∈ ((ctx.sOf c4).erase ctx.v0).erase r7 := hw4_eq.symm ▸ mem_singleton_self w4
                have hw4_s4e : w4 ∈ (ctx.sOf c4).erase ctx.v0 := (mem_erase.mp hw4_in).2
                have hw4_b4 : w4 ∈ ctx.bOf c_lo := (mem_insert.mp (hs4_sub hw4_s4e)).resolve_left (mem_erase.mp hw4_in).1
                rw [hb4_eq] at hw4_b4; simp only [mem_insert, mem_singleton] at hw4_b4
                rcases hw4_b4 with rfl | hs1' | hs2'
                · exact (mem_erase.mp hw4_s4e).2
                · exact (disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem c4) (mem_erase.mp hw4_s4e).2
                    (mem_erase.mp hw4_s4e).1 (hs1' ▸ hS_w2 s1 hs1_S)) (mem_erase.mpr ⟨hr7_nv0, hr7_s4⟩) (mem_union_right _ hr7_b2)).elim
                · exact (disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem c4) (mem_erase.mp hw4_s4e).2
                    (mem_erase.mp hw4_s4e).1 (hs2' ▸ hS_w2 s2 hs2_S)) (mem_erase.mpr ⟨hr7_nv0, hr7_s4⟩) (mem_union_right _ hr7_b2)).elim
            have h3 : ({ctx.sOf c4, ctx.bOf c_lo, tp} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun t => q ∈ t := fun t ht => by
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · exact mem_filter.mpr ⟨ctx.hsOf_mem c4, hq_s4⟩
              · exact mem_filter.mpr ⟨ctx.hbOf_mem c_lo, hqb4⟩
              · exact mem_filter.mpr ⟨htpL, hqtp⟩
            have hs4_neb4 : ctx.sOf c4 ≠ ctx.bOf c_lo := fun h => ctx.hbOf_nv0 c_lo (h ▸ ctx.hsOf_v0 c4)
            have hs4_netp : ctx.sOf c4 ≠ tp := fun h => htp_nv0 (h ▸ ctx.hsOf_v0 c4)
            have hle := card_le_card h3
            rw [card_insert_of_notMem (by simp [hs4_neb4, hs4_netp]), card_pair htp_neb4.symm] at hle
            change 3 ≤ ctx.d3 q at hle; omega
          · -- NEITHER s1 nor s2 in U5 c1 -> BOTH s1, s2 ∈ V5, neither in N3 p -> 2 M5-edges at p!
            have hs1_V5 : s1 ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hs1_nU0 hs1_U1⟩
            have hs2_V5 : s2 ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hs2_nU0 hs2_U1⟩
            have hM1 : ({p, s1} : Finset (Fin 13)) ∈ M5 :=
              (hcp s1 hs1_V5 hs1_z hs1_p).resolve_left
                (hno_N3_opp2 p s1 hpU4e (hS_sub hs1_S) hpw (hS_w2 s1 hs1_S) (Or.inl ⟨(mem_erase.mp hp_s4e).2, hs1_b4⟩))
            have hM2 : ({p, s2} : Finset (Fin 13)) ∈ M5 :=
              (hcp s2 hs2_V5 hs2_z hs2_p).resolve_left
                (hno_N3_opp2 p s2 hpU4e (hS_sub hs2_S) hpw (hS_w2 s2 hs2_S) (Or.inl ⟨(mem_erase.mp hp_s4e).2, hs2_b4⟩))
            have hne : ({p, s1} : Finset (Fin 13)) ≠ {p, s2} := fun heq => by
              have : s1 ∈ ({p, s2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
              rcases mem_insert.mp this with h' | h'
              · exact hs1_p h'
              · exact hs12 (mem_singleton.mp h')
            exact disjoint_left.mp (hM5.2 _ hM1 _ hM2 hne) (mem_insert_self _ _) (mem_insert_self _ _)
      have hs'_pq : s' = p0 ∨ s' = q0 := by
        by_contra hnot; push Not at hnot
        exact hs'S (hS_eq_diff.symm ▸ mem_sdiff.mpr ⟨hs'_U4e, by simp [hnot.1, hnot.2]⟩)
      rcases hs'_pq with hsp | hsq
      · have hq0_b4 : q0 ∈ ctx.bOf c_lo := (mem_union.mp (mem_erase.mp hq0_U4e).2).resolve_left (fun h => by
          have : q0 ∈ ((ctx.sOf c_lo).erase ctx.v0).erase z0 := mem_erase.mpr ⟨hz0q0.symm, mem_erase.mpr ⟨hq0_nv0, h⟩⟩
          rw [hs'_eq] at this; exact hp0q0 (hsp.symm.trans (mem_singleton.mp this).symm))
        exact hkill_ps' p0 q0 hz0p0 hz0q0 hp0q0 hp0_d2 hq0_d2 hpw0 hqw0 hq0_nU1 hq0S hp0_U4e hq0_U4e hsp.symm hq0_b4 hcov_p
      · have hp0_b4 : p0 ∈ ctx.bOf c_lo := (mem_union.mp (mem_erase.mp hp0_U4e).2).resolve_left (fun h => by
          have : p0 ∈ ((ctx.sOf c_lo).erase ctx.v0).erase z0 := mem_erase.mpr ⟨hz0p0.symm, mem_erase.mpr ⟨hp0_nv0, h⟩⟩
          rw [hs'_eq] at this; exact hp0q0 ((mem_singleton.mp this).trans hsq))
        exact hkill_ps' q0 p0 hz0q0 hz0p0 hp0q0.symm hq0_d2 hp0_d2 hqw0 hpw0 hp0_nU1 hp0S hq0_U4e hp0_U4e hsq.symm hp0_b4 hcov_q
  · -- Subcase 2.1: z0 ∈ bOf c_lo!
    -- bOf c_lo is disjoint from U5 c0 ∪ U5 c1 ∪ U5 c2 AND from sOf c_lo!
    -- So s0e, s1e, s2e, sloe, bOf c_lo are 5 pairwise disjoint sets totaling 11 vertices, leaving 1 vertex x12!
    have hb4_disj_012 : ∀ x ∈ ctx.bOf c_lo, x ∉ ctx.U5 c0 ∧ x ∉ ctx.U5 c1 ∧ x ∉ ctx.U5 c2 := fun x hx =>
      ⟨disjoint_left.mp (ctx.weak_triple_disj (ctx.hbOf_mem c_lo) hzb hz0_nv0 hzw0) (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c_lo (h ▸ hx), hx⟩),
       disjoint_left.mp (ctx.weak_triple_disj (ctx.hbOf_mem c_lo) hzb hz0_nv0 hzw1) (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c_lo (h ▸ hx), hx⟩),
       disjoint_left.mp (ctx.weak_triple_disj (ctx.hbOf_mem c_lo) hzb hz0_nv0 hzw2) (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c_lo (h ▸ hx), hx⟩)⟩
    let s0e := (ctx.sOf c0).erase ctx.v0
    let s1e := (ctx.sOf c1).erase ctx.v0
    let s2e := (ctx.sOf c2).erase ctx.v0
    let s3e := (ctx.sOf c_lo).erase ctx.v0
    let B11 := s0e ∪ s1e ∪ s2e ∪ s3e ∪ ctx.bOf c_lo
    have hB11_sub : B11 ⊆ univ.erase ctx.v0 := fun x hx => by
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      simp only [B11, s0e, s1e, s2e, s3e, mem_union, mem_erase] at hx
      rcases hx with ((((h | h) | h) | h) | h)
      · exact h.1
      · exact h.1
      · exact h.1
      · exact h.1
      · exact fun hv => ctx.hbOf_nv0 c_lo (hv ▸ h)
    have hB11_card : B11.card = 11 := by
      have hd01 := hs_disj c0 c1 hc01
      have hd01_2 : Disjoint (s0e ∪ s1e) s2e := disjoint_union_left.mpr ⟨hs_disj c0 c2 hc02, hs_disj c1 c2 hc12⟩
      have hd012_3 : Disjoint (s0e ∪ s1e ∪ s2e) s3e :=
        disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hs_disj c0 c_lo hc0l, hs_disj c1 c_lo hc1l⟩, hs_disj c2 c_lo hc2l⟩
      have hd_b4 : Disjoint (s0e ∪ s1e ∪ s2e ∪ s3e) (ctx.bOf c_lo) := disjoint_left.mpr fun x hx hxb => by
        simp only [s0e, s1e, s2e, s3e, mem_union, mem_erase] at hx
        rcases hx with (((h | h) | h) | h)
        · exact (hb4_disj_012 x hxb).1 (mem_union_left _ h.2)
        · exact (hb4_disj_012 x hxb).2.1 (mem_union_left _ h.2)
        · exact (hb4_disj_012 x hxb).2.2 (mem_union_left _ h.2)
        · exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) h.2 hxb
      dsimp only [B11]
      rw [card_union_of_disjoint hd_b4, card_union_of_disjoint hd012_3, card_union_of_disjoint hd01_2,
          card_union_of_disjoint hd01, hs_card c0, hs_card c1, hs_card c2, hs_card c_lo,
          ctx.card3 (ctx.hbOf_mem c_lo)]
    have hx12_1 : ((univ.erase ctx.v0) \ B11).card = 1 := by
      have h := card_sdiff_add_card_eq_card hB11_sub
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hB11_card] at h; omega
    obtain ⟨x12, hx12_eq⟩ := card_eq_one.mp hx12_1
    have hx12_in : x12 ∈ (univ.erase ctx.v0) \ B11 := hx12_eq.symm ▸ mem_singleton_self x12
    have hx12_nv0 : x12 ≠ ctx.v0 := (mem_erase.mp (mem_sdiff.mp hx12_in).1).1
    have hs4_sub : (ctx.sOf c4).erase ctx.v0 ⊆ insert x12 (ctx.bOf c_lo) := fun x hx => by
      by_cases hxB : x ∈ B11
      · simp only [B11, mem_union] at hxB
        rcases hxB with ((((h0 | h1) | h2) | h3) | hb)
        · exact (disjoint_left.mp (hs_disj c4 c0 hc40) hx h0).elim
        · exact (disjoint_left.mp (hs_disj c4 c1 hc41) hx h1).elim
        · exact (disjoint_left.mp (hs_disj c4 c2 hc42) hx h2).elim
        · exact (disjoint_left.mp (hs_disj c4 c_lo hc4l) hx h3).elim
        · exact mem_insert_of_mem hb
      · exact (mem_singleton.mp (hx12_eq ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩, hxB⟩)).symm ▸ mem_insert_self _ _
    have hx12_s4 : x12 ∈ ctx.sOf c4 := by
      by_contra hnx
      have hsub : (ctx.sOf c4).erase ctx.v0 ⊆ ctx.sOf c4 ∩ ctx.bOf c_lo := fun x hx =>
        mem_inter.mpr ⟨(mem_erase.mp hx).2, (mem_insert.mp (hs4_sub hx)).resolve_left (fun h => hnx (h ▸ (mem_erase.mp hx).2))⟩
      have hle := (card_le_card hsub).trans (ctx.hlin3 (ctx.hsOf_mem c4) (ctx.hbOf_mem c_lo)
        (fun h => ctx.hbOf_nv0 c_lo (h ▸ ctx.hsOf_v0 c4)))
      rw [hs_card c4] at hle; omega
    have hw4_1 : (((ctx.sOf c4).erase ctx.v0).erase x12).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hx12_nv0, hx12_s4⟩), hs_card c4]
    obtain ⟨w4, hw4_eq⟩ := card_eq_one.mp hw4_1
    have hw4_in : w4 ∈ ((ctx.sOf c4).erase ctx.v0).erase x12 := hw4_eq.symm ▸ mem_singleton_self w4
    have hw4_s4e : w4 ∈ (ctx.sOf c4).erase ctx.v0 := (mem_erase.mp hw4_in).2
    have hw4_b4 : w4 ∈ ctx.bOf c_lo := (mem_insert.mp (hs4_sub hw4_s4e)).resolve_left (mem_erase.mp hw4_in).1
    have hw4_U4e : w4 ∈ (ctx.U5 c_lo).erase ctx.v0 := mem_erase.mpr ⟨(mem_erase.mp hw4_s4e).1, mem_union_right _ hw4_b4⟩
    -- Either w4 ∈ {p0, q0} (weak at c0 -> x12 ∉ U5 c0) OR w4 ∈ S (weak at c2 -> x12 ∉ U5 c2)!
    by_cases hw4_S : w4 ∈ S
    · -- w4 ∈ S -> x12 ∉ U5 c2 -> bOf c2 ⊆ s0e ∪ s1e ∪ s3e -> bOf c2 hits EACH of s0e, s1e, s3e in 1!
      have hx12_nU2 : x12 ∉ ctx.U5 c2 := disjoint_left.mp
        (ctx.weak_triple_disj (ctx.hsOf_mem c4) (mem_erase.mp hw4_s4e).2 (mem_erase.mp hw4_s4e).1 (hS_w2 w4 hw4_S)) (mem_erase.mpr ⟨hx12_nv0, hx12_s4⟩)
      have hb2_sub : ctx.bOf c2 ⊆ (ctx.bOf c2 ∩ s0e) ∪ (ctx.bOf c2 ∩ s1e) ∪ (ctx.bOf c2 ∩ s3e) := fun x hx => by
        have hxv0 : x ≠ ctx.v0 := fun h => ctx.hbOf_nv0 c2 (h ▸ hx)
        have hxB : x ∈ B11 := by
          by_contra hnot
          exact hx12_nU2 (mem_singleton.mp (hx12_eq ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxv0, mem_univ _⟩, hnot⟩) ▸ mem_union_right _ hx)
        simp only [B11, mem_union] at hxB
        rcases hxB with ((((h0 | h1) | h2) | h3) | hb)
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx, h0⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx, h1⟩))
        · exact (disjoint_left.mp (ctx.disj_sOf_bOf c2) (mem_erase.mp h2).2 hx).elim
        · exact mem_union_right _ (mem_inter.mpr ⟨hx, h3⟩)
        · exact ((hb4_disj_012 x hb).2.2 (mem_union_right _ hx)).elim
      have h0_le : (ctx.bOf c2 ∩ s0e).card ≤ 1 := (card_le_card (inter_subset_inter_left (erase_subset ctx.v0 _))).trans
        (ctx.hlin3 (ctx.hbOf_mem c2) (ctx.hsOf_mem c0) (fun h => ctx.hbOf_nv0 c2 (h ▸ ctx.hsOf_v0 c0)))
      have h1_le : (ctx.bOf c2 ∩ s1e).card ≤ 1 := (card_le_card (inter_subset_inter_left (erase_subset ctx.v0 _))).trans
        (ctx.hlin3 (ctx.hbOf_mem c2) (ctx.hsOf_mem c1) (fun h => ctx.hbOf_nv0 c2 (h ▸ ctx.hsOf_v0 c1)))
      have h3_le : (ctx.bOf c2 ∩ s3e).card ≤ 1 := (card_le_card (inter_subset_inter_left (erase_subset ctx.v0 _))).trans
        (ctx.hlin3 (ctx.hbOf_mem c2) (ctx.hsOf_mem c_lo) (fun h => ctx.hbOf_nv0 c2 (h ▸ ctx.hsOf_v0 c_lo)))
      have htot := (card_le_card hb2_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      rw [ctx.card3 (ctx.hbOf_mem c2)] at htot
      obtain ⟨u0, hu0⟩ := card_pos.mp (by omega : 0 < (ctx.bOf c2 ∩ s0e).card)
      obtain ⟨u3, hu3⟩ := card_pos.mp (by omega : 0 < (ctx.bOf c2 ∩ s3e).card)
      have hu3_b2 : u3 ∈ ctx.bOf c2 := (mem_inter.mp hu3).1
      have hu3_s3e : u3 ∈ s3e := (mem_inter.mp hu3).2
      have hu3_U4e : u3 ∈ (ctx.U5 c_lo).erase ctx.v0 := mem_erase.mpr ⟨(mem_erase.mp hu3_s3e).1, mem_union_left _ (mem_erase.mp hu3_s3e).2⟩
      -- u3 cannot be in S (since u3 ∈ bOf c2 ⊆ U5 c2!), so u3 ∈ {p0, q0} (weak at c0!), contradicting u0 ∈ bOf c2 ∩ s0e!
      have hu3_pq : u3 = p0 ∨ u3 = q0 := by
        by_contra hnot; push Not at hnot
        have hu3S : u3 ∈ S := hS_eq_diff.symm ▸ mem_sdiff.mpr ⟨hu3_U4e, by simp [hnot.1, hnot.2]⟩
        exact (hS_w2 u3 hu3S).1 (mem_union_right _ hu3_b2)
      have hu3_w0 : ctx.isWeakM5 tight2 M5 u3 c0 := hu3_pq.elim (fun h => h ▸ hpw0) (fun h => h ▸ hqw0)
      exact disjoint_left.mp (ctx.weak_triple_disj (ctx.hbOf_mem c2) hu3_b2 (mem_erase.mp hu3_s3e).1 hu3_w0)
        (mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hu0).2).1, (mem_inter.mp hu0).1⟩) (mem_union_left _ (mem_erase.mp (mem_inter.mp hu0).2).2)
    · -- w4 ∉ S -> w4 ∈ {p0, q0} (weak at c0) -> x12 ∉ U5 c0 -> bOf c0 ⊆ s1e ∪ s2e ∪ s3e -> hits EACH of s1e, s2e, s3e in 1!
      have hw4_pq : w4 = p0 ∨ w4 = q0 := by
        by_contra hnot; push Not at hnot
        exact hw4_S (hS_eq_diff.symm ▸ mem_sdiff.mpr ⟨hw4_U4e, by simp [hnot.1, hnot.2]⟩)
      have hw4_w0 : ctx.isWeakM5 tight2 M5 w4 c0 := hw4_pq.elim (fun h => h ▸ hpw0) (fun h => h ▸ hqw0)
      have hx12_nU0 : x12 ∉ ctx.U5 c0 := disjoint_left.mp
        (ctx.weak_triple_disj (ctx.hsOf_mem c4) (mem_erase.mp hw4_s4e).2 (mem_erase.mp hw4_s4e).1 hw4_w0) (mem_erase.mpr ⟨hx12_nv0, hx12_s4⟩)
      have hb0_sub : ctx.bOf c0 ⊆ (ctx.bOf c0 ∩ s1e) ∪ (ctx.bOf c0 ∩ s2e) ∪ (ctx.bOf c0 ∩ s3e) := fun x hx => by
        have hxv0 : x ≠ ctx.v0 := fun h => ctx.hbOf_nv0 c0 (h ▸ hx)
        have hxB : x ∈ B11 := by
          by_contra hnot
          exact hx12_nU0 (mem_singleton.mp (hx12_eq ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxv0, mem_univ _⟩, hnot⟩) ▸ mem_union_right _ hx)
        simp only [B11, mem_union] at hxB
        rcases hxB with ((((h0 | h1) | h2) | h3) | hb)
        · exact (disjoint_left.mp (ctx.disj_sOf_bOf c0) (mem_erase.mp h0).2 hx).elim
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx, h1⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx, h2⟩))
        · exact mem_union_right _ (mem_inter.mpr ⟨hx, h3⟩)
        · exact ((hb4_disj_012 x hb).1 (mem_union_right _ hx)).elim
      have h1_le : (ctx.bOf c0 ∩ s1e).card ≤ 1 := (card_le_card (inter_subset_inter_left (erase_subset ctx.v0 _))).trans
        (ctx.hlin3 (ctx.hbOf_mem c0) (ctx.hsOf_mem c1) (fun h => ctx.hbOf_nv0 c0 (h ▸ ctx.hsOf_v0 c1)))
      have h2_le : (ctx.bOf c0 ∩ s2e).card ≤ 1 := (card_le_card (inter_subset_inter_left (erase_subset ctx.v0 _))).trans
        (ctx.hlin3 (ctx.hbOf_mem c0) (ctx.hsOf_mem c2) (fun h => ctx.hbOf_nv0 c0 (h ▸ ctx.hsOf_v0 c2)))
      have h3_le : (ctx.bOf c0 ∩ s3e).card ≤ 1 := (card_le_card (inter_subset_inter_left (erase_subset ctx.v0 _))).trans
        (ctx.hlin3 (ctx.hbOf_mem c0) (ctx.hsOf_mem c_lo) (fun h => ctx.hbOf_nv0 c0 (h ▸ ctx.hsOf_v0 c_lo)))
      have htot := (card_le_card hb0_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      rw [ctx.card3 (ctx.hbOf_mem c0)] at htot
      obtain ⟨u2, hu2⟩ := card_pos.mp (by omega : 0 < (ctx.bOf c0 ∩ s2e).card)
      obtain ⟨u3, hu3⟩ := card_pos.mp (by omega : 0 < (ctx.bOf c0 ∩ s3e).card)
      have hu3_b0 : u3 ∈ ctx.bOf c0 := (mem_inter.mp hu3).1
      have hu3_s3e : u3 ∈ s3e := (mem_inter.mp hu3).2
      have hu3_U4e : u3 ∈ (ctx.U5 c_lo).erase ctx.v0 := mem_erase.mpr ⟨(mem_erase.mp hu3_s3e).1, mem_union_left _ (mem_erase.mp hu3_s3e).2⟩
      -- u3 cannot be in {p0, q0} (since u3 ∈ bOf c0 ⊆ U5 c0!), so u3 ∈ S (weak at c2!), contradicting u2 ∈ bOf c0 ∩ s2e!
      have hu3S : u3 ∈ S := hS_eq_diff.symm ▸ mem_sdiff.mpr ⟨hu3_U4e, fun h => by
        rcases mem_insert.mp h with rfl | h'
        · exact hpw0.1 (mem_union_right _ hu3_b0)
        · exact hqw0.1 (mem_singleton.mp h' ▸ mem_union_right _ hu3_b0)⟩
      exact disjoint_left.mp (ctx.weak_triple_disj (ctx.hbOf_mem c0) hu3_b0 (mem_erase.mp hu3_s3e).1 (hS_w2 u3 hu3S))
        (mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hu2).2).1, (mem_inter.mp hu2).1⟩) (mem_union_left _ (mem_erase.mp (mem_inter.mp hu2).2).2)

set_option maxHeartbeats 1200000 in


lemma P3_forces_z_in_U4 (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    (hM5 : ctx.IsK5Matching M5)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M5)
    {c0 c1 c_lo : Fin 5} (hc01 : c0 ≠ c1) (hc0l : c0 ≠ c_lo) (hc1l : c1 ≠ c_lo)
    {z0 p0 q0 : Fin 13} (hz0p0 : z0 ≠ p0) (hz0q0 : z0 ≠ q0) (hp0q0 : p0 ≠ q0)
    (hp0_d2 : ctx.d3 p0 ≤ 2) (hq0_d2 : ctx.d3 q0 ≤ 2)
    (hzw0 : ctx.isWeakM5 tight2 M5 z0 c0) (hpw0 : ctx.isWeakM5 tight2 M5 p0 c0)
    (hqw0 : ctx.isWeakM5 tight2 M5 q0 c0) (hzw1 : ctx.isWeakM5 tight2 M5 z0 c1)
    (hp0_nU1 : p0 ∉ ctx.U5 c1) (hq0_nU1 : q0 ∉ ctx.U5 c1)
    (hp0_U4 : p0 ∈ ctx.U5 c_lo) (hq0_U4 : q0 ∈ ctx.U5 c_lo)
    (hzw_lo : ctx.isWeakM5 tight2 M5 z0 c_lo)
    (hX01_2 : (ctx.U5 c1 \ ctx.U5 c0).card = 2)
    (hp0_nE : ∀ y : Fin 13, y ≠ z0 → y ∉ ctx.U5 c1 \ ctx.U5 c0 → ({p0, y} : Finset (Fin 13)) ∉
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0))
    (hq0_nE : ∀ y : Fin 13, y ≠ z0 → y ∉ ctx.U5 c1 \ ctx.U5 c0 → ({q0, y} : Finset (Fin 13)) ∉
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0)) :
    False := by
  let U := (ctx.U5 c0 ∪ ctx.U5 c1).erase ctx.v0
  let V5 := univ \ (ctx.U5 c0 ∪ ctx.U5 c1)
  have hU_card : U.card = 7 := by
    have h1 := card_sdiff_add_card_inter (ctx.U5 c1) (ctx.U5 c0)
    rw [hX01_2, ctx.card_U5 c1, inter_comm] at h1
    have h2 := card_union_add_card_inter (ctx.U5 c0) (ctx.U5 c1)
    rw [ctx.card_U5 c0, ctx.card_U5 c1] at h2
    have hv0U : ctx.v0 ∈ ctx.U5 c0 ∪ ctx.U5 c1 := mem_union_left _ (ctx.v0_mem_U5 c0)
    dsimp only [U]; rw [card_erase_of_mem hv0U]; omega
  have hV5_card : V5.card = 5 := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ (ctx.U5 c0 ∪ ctx.U5 c1))
    have hv0U : ctx.v0 ∈ ctx.U5 c0 ∪ ctx.U5 c1 := mem_union_left _ (ctx.v0_mem_U5 c0)
    have hU8 : (ctx.U5 c0 ∪ ctx.U5 c1).card = 8 := by
      have := card_erase_of_mem hv0U; dsimp only [U] at hU_card; omega
    dsimp only [V5]; rw [card_univ, Fintype.card_fin, hU8] at h1; omega
  have hz0_nv0 : z0 ≠ ctx.v0 := fun h => hzw0.1 (h ▸ ctx.v0_mem_U5 c0)
  have hp0_nv0 : p0 ≠ ctx.v0 := fun h => hpw0.1 (h ▸ ctx.v0_mem_U5 c0)
  have hq0_nv0 : q0 ≠ ctx.v0 := fun h => hqw0.1 (h ▸ ctx.v0_mem_U5 c0)
  have hz0_V5 : z0 ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hzw0.1 hzw1.1⟩
  have hp0_V5 : p0 ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hpw0.1 hp0_nU1⟩
  have hq0_V5 : q0 ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hqw0.1 hq0_nU1⟩
  have hs_card : ∀ c : Fin 5, ((ctx.sOf c).erase ctx.v0).card = 2 := fun c => by
    rw [card_erase_of_mem (ctx.hsOf_v0 c), ctx.card3 (ctx.hsOf_mem c)]
  have hs_disj : ∀ a b : Fin 5, a ≠ b → Disjoint ((ctx.sOf a).erase ctx.v0) ((ctx.sOf b).erase ctx.v0) :=
    fun a b hab => disjoint_left.mpr fun x hxa hxb => by
      have hsub : ({ctx.v0, x} : Finset (Fin 13)) ⊆ ctx.sOf a ∩ ctx.sOf b :=
        insert_subset (mem_inter.mpr ⟨ctx.hsOf_v0 a, ctx.hsOf_v0 b⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
      have hle := (card_le_card hsub).trans (ctx.hlin3 (ctx.hsOf_mem a) (ctx.hsOf_mem b) (ctx.sOf_inj.ne hab))
      rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
  have hcov_p : ∀ y ∈ V5, y ≠ z0 → y ≠ p0 → y ∈ ctx.N3 p0 ∨ ({p0, y} : Finset (Fin 13)) ∈ M5 :=
    fun y hy hyz hyp => ctx.not_mem_E0_imp_N3_or_M5 hyp.symm hpw0.1
      (fun h => (mem_sdiff.mp hy).2 (mem_union_left _ h))
      (hp0_nE y hyz (fun h => (mem_sdiff.mp hy).2 (mem_union_right _ (mem_sdiff.mp h).1)))
  have hcov_q : ∀ y ∈ V5, y ≠ z0 → y ≠ q0 → y ∈ ctx.N3 q0 ∨ ({q0, y} : Finset (Fin 13)) ∈ M5 :=
    fun y hy hyz hyq => ctx.not_mem_E0_imp_N3_or_M5 hyq.symm hqw0.1
      (fun h => (mem_sdiff.mp hy).2 (mem_union_left _ h))
      (hq0_nE y hyz (fun h => (mem_sdiff.mp hy).2 (mem_union_right _ (mem_sdiff.mp h).1)))
  -- Let W2 = V5 \ {z0, p0, q0} (size 2)!
  have h3_sub : ({z0, p0, q0} : Finset (Fin 13)) ⊆ V5 :=
    insert_subset hz0_V5 (insert_subset hp0_V5 (singleton_subset_iff.mpr hq0_V5))
  have h3_card : ({z0, p0, q0} : Finset (Fin 13)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hz0p0, hz0q0]), card_pair hp0q0]
  have hW2_card : (V5 \ {z0, p0, q0}).card = 2 := by
    have h := card_sdiff_add_card_eq_card h3_sub; rw [h3_card, hV5_card] at h; omega
  obtain ⟨wa, wb, hwab, hW2_eq⟩ := card_eq_two.mp hW2_card
  have hwa_V5 : wa ∈ V5 := (mem_sdiff.mp (hW2_eq.symm ▸ mem_insert_self _ _)).1
  have hwb_V5 : wb ∈ V5 := (mem_sdiff.mp (hW2_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
  have hwa_n3 : wa ∉ ({z0, p0, q0} : Finset (Fin 13)) := (mem_sdiff.mp (hW2_eq.symm ▸ mem_insert_self _ _)).2
  have hwb_n3 : wb ∉ ({z0, p0, q0} : Finset (Fin 13)) := (mem_sdiff.mp (hW2_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2
  -- Every non-v0 N3-neighbor of z0 lies in {wa, wb}!
  have hN3_z0_sub : (ctx.N3 z0).erase ctx.v0 ⊆ {wa, wb} := fun u hu => by
    have huv0 : u ≠ ctx.v0 := (mem_erase.mp hu).1
    have huN : u ∈ ctx.N3 z0 := (mem_erase.mp hu).2
    have huz : u ≠ z0 := (mem_filter.mp huN).2.1
    have hun0 : u ∉ ctx.U5 c0 := fun h => hzw0.2.2.1 ⟨u, mem_inter.mpr ⟨mem_erase.mpr ⟨huv0, h⟩, huN⟩⟩
    have hun1 : u ∉ ctx.U5 c1 := fun h => hzw1.2.2.1 ⟨u, mem_inter.mpr ⟨mem_erase.mpr ⟨huv0, h⟩, huN⟩⟩
    have hunl : u ∉ ctx.U5 c_lo := fun h => hzw_lo.2.2.1 ⟨u, mem_inter.mpr ⟨mem_erase.mpr ⟨huv0, h⟩, huN⟩⟩
    have huV5 : u ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hun0 hun1⟩
    have hun3 : u ∉ ({z0, p0, q0} : Finset (Fin 13)) := fun h => by
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact huz rfl
      · exact hunl hp0_U4
      · exact hunl hq0_U4
    exact hW2_eq ▸ mem_sdiff.mpr ⟨huV5, hun3⟩
  -- Step 1: z0 ∉ Ulast (hence z0 ∈ W5')!
  have hz0_nUl : z0 ∉ ctx.Ulast := fun hzUl => by
    have hb5_ex : ∃ b5 ∈ ctx.L3, z0 ∈ b5 ∧ b5 ⊆ ctx.Ulast ∧ ctx.v0 ∉ b5 := by
      rcases mem_union.mp hzUl with ha | hb
      · exact ⟨ctx.b5a, ctx.hb5a_mem, ha, subset_union_left, ctx.hb5a_nv0⟩
      · exact ⟨ctx.b5b, ctx.hb5b_mem, hb, subset_union_right, ctx.hb5b_nv0⟩
    obtain ⟨b5, hb5L, hzb5, hb5Ul, hb5nv0⟩ := hb5_ex
    have hb5_er_sub : b5.erase z0 ⊆ {wa, wb} := fun x hx =>
      hN3_z0_sub (mem_erase.mpr ⟨fun h => hb5nv0 (h ▸ (mem_erase.mp hx).2),
        mem_filter.mpr ⟨mem_univ _, (mem_erase.mp hx).1, b5, hb5L, hzb5, (mem_erase.mp hx).2⟩⟩)
    have hb5_er_eq : b5.erase z0 = {wa, wb} :=
      eq_of_subset_of_card_le hb5_er_sub (by rw [card_erase_of_mem hzb5, ctx.card3 hb5L, card_pair hwab])
    have hwa_b5 : wa ∈ b5 := (mem_erase.mp (hb5_er_eq.symm ▸ mem_insert_self _ _)).2
    have hwb_b5 : wb ∈ b5 := (mem_erase.mp (hb5_er_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2
    have hwa_nU4 : wa ∉ ctx.U5 c_lo := disjoint_left.mp (ctx.weak_triple_disj hb5L hzb5 hz0_nv0 hzw_lo)
      (mem_erase.mpr ⟨fun h => hb5nv0 (h ▸ hwa_b5), hwa_b5⟩)
    have hwb_nU4 : wb ∉ ctx.U5 c_lo := disjoint_left.mp (ctx.weak_triple_disj hb5L hzb5 hz0_nv0 hzw_lo)
      (mem_erase.mpr ⟨fun h => hb5nv0 (h ▸ hwb_b5), hwb_b5⟩)
    have hwa_nM : ({p0, wa} : Finset (Fin 13)) ∉ M5 := fun hM =>
      (mem_sdiff.mp ((mem_filter.mp (hM5.1 hM)).2 (mem_insert_of_mem (mem_singleton_self _)))).2 (hb5Ul hwa_b5)
    have hwb_nM : ({p0, wb} : Finset (Fin 13)) ∉ M5 := fun hM =>
      (mem_sdiff.mp ((mem_filter.mp (hM5.1 hM)).2 (mem_insert_of_mem (mem_singleton_self _)))).2 (hb5Ul hwb_b5)
    have hwa_Np : wa ∈ ctx.N3 p0 := (hcov_p wa hwa_V5 (fun h => hwa_n3 (h ▸ mem_insert_self _ _))
      (fun h => hwa_n3 (h ▸ mem_insert_of_mem (mem_insert_self _ _)))).resolve_right hwa_nM
    have hwb_Np : wb ∈ ctx.N3 p0 := (hcov_p wb hwb_V5 (fun h => hwb_n3 (h ▸ mem_insert_self _ _))
      (fun h => hwb_n3 (h ▸ mem_insert_of_mem (mem_insert_self _ _)))).resolve_right hwb_nM
    obtain ⟨_, t1, ht1L, hp1, hwa1⟩ := (mem_filter.mp hwa_Np).2
    obtain ⟨_, t2, ht2L, hp2, hwb2⟩ := (mem_filter.mp hwb_Np).2
    have ht1_neb5 : t1 ≠ b5 := fun h =>
      disjoint_left.mp (ctx.weak_triple_disj hb5L hzb5 hz0_nv0 hzw_lo) (mem_erase.mpr ⟨hp0_nv0, h ▸ hp1⟩) hp0_U4
    have ht1_ne_t2 : t1 ≠ t2 := fun h => by
      have h2 : ({wa, wb} : Finset (Fin 13)) ⊆ t1 ∩ b5 :=
        insert_subset (mem_inter.mpr ⟨hwa1, hwa_b5⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hwb2, hwb_b5⟩))
      have hle := (card_le_card h2).trans (ctx.hlin3 ht1L hb5L ht1_neb5)
      rw [card_pair hwab] at hle; omega
    have htlo_ex : ∃ tlo ∈ ctx.L3, p0 ∈ tlo ∧ tlo ⊆ ctx.U5 c_lo := by
      rcases mem_union.mp hp0_U4 with hs | hb
      · exact ⟨ctx.sOf c_lo, ctx.hsOf_mem c_lo, hs, subset_union_left⟩
      · exact ⟨ctx.bOf c_lo, ctx.hbOf_mem c_lo, hb, subset_union_right⟩
    obtain ⟨tlo, htloL, hptlo, htlo_sub⟩ := htlo_ex
    have htlo_ne1 : tlo ≠ t1 := fun h => hwa_nU4 (htlo_sub (h ▸ hwa1))
    have htlo_ne2 : tlo ≠ t2 := fun h => hwb_nU4 (htlo_sub (h ▸ hwb2))
    have h3 : ({tlo, t1, t2} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun t => p0 ∈ t := fun t ht => by
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨htloL, hptlo⟩
      · exact mem_filter.mpr ⟨ht1L, hp1⟩
      · exact mem_filter.mpr ⟨ht2L, hp2⟩
    have hle := card_le_card h3
    rw [card_insert_of_notMem (by simp [htlo_ne1, htlo_ne2]), card_pair ht1_ne_t2] at hle
    change 3 ≤ ctx.d3 p0 at hle; omega
  have hz0_W5' : z0 ∈ ctx.W5' := ctx.mem_W5'_iff.mpr ⟨hz0_nv0, hz0_nUl⟩
  -- Step 2: d3 z0 ≤ 1, hence z0 ∈ Z ⊆ M5.biUnion id!
  have hz0_d1 : ctx.d3 z0 ≤ 1 := by
    by_contra hgt
    change ¬ (ctx.L3.filter fun t => z0 ∈ t).card ≤ 1 at hgt
    obtain ⟨t1, ht1⟩ := card_pos.mp (by omega : 0 < (ctx.L3.filter fun t => z0 ∈ t).card)
    obtain ⟨t2, ht2⟩ := card_pos.mp (by rw [card_erase_of_mem ht1]; omega :
      0 < ((ctx.L3.filter fun t => z0 ∈ t).erase t1).card)
    have ht21 : t2 ≠ t1 := (mem_erase.mp ht2).1
    have ht1L := (mem_filter.mp ht1).1
    have hzt1 := (mem_filter.mp ht1).2
    have ht2L := (mem_filter.mp (mem_erase.mp ht2).2).1
    have hzt2 := (mem_filter.mp (mem_erase.mp ht2).2).2
    have her_sub : ∀ t ∈ ctx.L3, z0 ∈ t → (t.erase ctx.v0).erase z0 ⊆ {wa, wb} := fun t htL hzt x hx =>
      hN3_z0_sub (mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hx).2).1,
        mem_filter.mpr ⟨mem_univ _, (mem_erase.mp hx).1, t, htL, hzt, (mem_erase.mp (mem_erase.mp hx).2).2⟩⟩)
    by_cases hv1 : ctx.v0 ∈ t1
    · by_cases hv2 : ctx.v0 ∈ t2
      · have h2 : ({ctx.v0, z0} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
          insert_subset (mem_inter.mpr ⟨hv1, hv2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzt1, hzt2⟩))
        have hle := (card_le_card h2).trans (ctx.hlin3 ht1L ht2L ht21.symm)
        rw [card_pair hz0_nv0.symm] at hle; omega
      · have h1c : ((t1.erase ctx.v0).erase z0).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hz0_nv0, hzt1⟩), card_erase_of_mem hv1, ctx.card3 ht1L]
        have h2eq : (t2.erase ctx.v0).erase z0 = {wa, wb} :=
          eq_of_subset_of_card_le (her_sub t2 ht2L hzt2) (by
            rw [erase_eq_of_notMem hv2, card_erase_of_mem hzt2, ctx.card3 ht2L, card_pair hwab])
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < ((t1.erase ctx.v0).erase z0).card)
        have hxt2 : x ∈ t2 := (mem_erase.mp (mem_erase.mp (h2eq.symm ▸ her_sub t1 ht1L hzt1 hx)).2).2
        have h2 : ({z0, x} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
          insert_subset (mem_inter.mpr ⟨hzt1, hzt2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp (mem_erase.mp hx).2).2, hxt2⟩))
        have hle := (card_le_card h2).trans (ctx.hlin3 ht1L ht2L ht21.symm)
        rw [card_pair (mem_erase.mp hx).1.symm] at hle; omega
    · by_cases hv2 : ctx.v0 ∈ t2
      · have h2c : ((t2.erase ctx.v0).erase z0).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hz0_nv0, hzt2⟩), card_erase_of_mem hv2, ctx.card3 ht2L]
        have h1eq : (t1.erase ctx.v0).erase z0 = {wa, wb} :=
          eq_of_subset_of_card_le (her_sub t1 ht1L hzt1) (by
            rw [erase_eq_of_notMem hv1, card_erase_of_mem hzt1, ctx.card3 ht1L, card_pair hwab])
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < ((t2.erase ctx.v0).erase z0).card)
        have hxt1 : x ∈ t1 := (mem_erase.mp (mem_erase.mp (h1eq.symm ▸ her_sub t2 ht2L hzt2 hx)).2).2
        have h2 : ({z0, x} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
          insert_subset (mem_inter.mpr ⟨hzt1, hzt2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxt1, (mem_erase.mp (mem_erase.mp hx).2).2⟩))
        have hle := (card_le_card h2).trans (ctx.hlin3 ht1L ht2L ht21.symm)
        rw [card_pair (mem_erase.mp hx).1.symm] at hle; omega
      · have h1eq : t1.erase z0 = {wa, wb} :=
          eq_of_subset_of_card_le (by rw [← erase_eq_of_notMem hv1]; exact her_sub t1 ht1L hzt1)
            (by rw [card_erase_of_mem hzt1, ctx.card3 ht1L, card_pair hwab])
        have h2eq : t2.erase z0 = {wa, wb} :=
          eq_of_subset_of_card_le (by rw [← erase_eq_of_notMem hv2]; exact her_sub t2 ht2L hzt2)
            (by rw [card_erase_of_mem hzt2, ctx.card3 ht2L, card_pair hwab])
        have heq : t1 = t2 := by
          rw [← insert_erase hzt1, ← insert_erase hzt2, h1eq, h2eq]
        exact ht21 heq.symm
  have hz0_VM : z0 ∈ M5.biUnion id := ctx.Z_subset_VM5 hM5 hmax (mem_filter.mpr ⟨hz0_W5', hz0_d1⟩)
  obtain ⟨ez, hezM, hzez⟩ := mem_biUnion.mp hz0_VM
  change z0 ∈ ez at hzez
  have hez_card : ez.card = 2 := (mem_filter.mp (mem_filter.mp (hM5.1 hezM)).1).2
  have hez_er : (ez.erase z0).card = 1 := by rw [card_erase_of_mem hzez, hez_card]
  obtain ⟨w2, hw2_eq⟩ := card_eq_one.mp hez_er
  have hw2_in : w2 ∈ ez.erase z0 := hw2_eq.symm ▸ mem_singleton_self w2
  have hw2_z : w2 ≠ z0 := (mem_erase.mp hw2_in).1
  have hw2_ez : w2 ∈ ez := (mem_erase.mp hw2_in).2
  have hez_pair : ez = {z0, w2} := by rw [← insert_erase hzez, hw2_eq]
  have hMz0w2 : ({z0, w2} : Finset (Fin 13)) ∈ M5 := hez_pair ▸ hezM
  have hw2_nU0 : w2 ∉ ctx.U5 c0 := fun h => hzw0.2.2.2 ⟨{z0, w2}, hMz0w2, mem_insert_self _ _,
    not_disjoint_iff.mpr ⟨w2, mem_insert_of_mem (mem_singleton_self _), h⟩⟩
  have hw2_nU1 : w2 ∉ ctx.U5 c1 := fun h => hzw1.2.2.2 ⟨{z0, w2}, hMz0w2, mem_insert_self _ _,
    not_disjoint_iff.mpr ⟨w2, mem_insert_of_mem (mem_singleton_self _), h⟩⟩
  have hw2_nU4 : w2 ∉ ctx.U5 c_lo := fun h => hzw_lo.2.2.2 ⟨{z0, w2}, hMz0w2, mem_insert_self _ _,
    not_disjoint_iff.mpr ⟨w2, mem_insert_of_mem (mem_singleton_self _), h⟩⟩
  have hw2_V5 : w2 ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hw2_nU0 hw2_nU1⟩
  have hw2_p0 : w2 ≠ p0 := fun h => hw2_nU4 (h ▸ hp0_U4)
  have hw2_q0 : w2 ≠ q0 := fun h => hw2_nU4 (h ▸ hq0_U4)
  have hw2_W5' : w2 ∈ ctx.W5' := ctx.mem_W5'_iff.mpr ⟨fun h => hw2_nU0 (h ▸ ctx.v0_mem_U5 c0),
    (mem_sdiff.mp ((mem_filter.mp (hM5.1 hMz0w2)).2 (mem_insert_of_mem (mem_singleton_self _)))).2⟩
  -- Let w1 be the other vertex of V5 \ {z0, p0, q0}!
  have hw2_in_W2 : w2 ∈ ({wa, wb} : Finset (Fin 13)) := hW2_eq ▸ mem_sdiff.mpr ⟨hw2_V5, by simp [hw2_z, hw2_p0, hw2_q0]⟩
  have hw1_1 : (({wa, wb} : Finset (Fin 13)).erase w2).card = 1 := by rw [card_erase_of_mem hw2_in_W2, card_pair hwab]
  obtain ⟨w1, hw1_eq⟩ := card_eq_one.mp hw1_1
  have hw1_in : w1 ∈ ({wa, wb} : Finset (Fin 13)).erase w2 := hw1_eq.symm ▸ mem_singleton_self w1
  have hw12 : w1 ≠ w2 := (mem_erase.mp hw1_in).1
  have hw1_W2 : w1 ∈ ({wa, wb} : Finset (Fin 13)) := (mem_erase.mp hw1_in).2
  have hW2_eq_12 : ({wa, wb} : Finset (Fin 13)) = {w1, w2} := by rw [← insert_erase hw2_in_W2, hw1_eq, pair_comm]
  have hw1_V5 : w1 ∈ V5 := (mem_sdiff.mp (hW2_eq.symm ▸ hw1_W2)).1
  have hw1_n3 : w1 ∉ ({z0, p0, q0} : Finset (Fin 13)) := (mem_sdiff.mp (hW2_eq.symm ▸ hw1_W2)).2
  have hw1_z : w1 ≠ z0 := fun h => hw1_n3 (h ▸ mem_insert_self _ _)
  have hw1_p0 : w1 ≠ p0 := fun h => hw1_n3 (h ▸ mem_insert_of_mem (mem_insert_self _ _))
  have hw1_q0 : w1 ≠ q0 := fun h => hw1_n3 (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  -- Step 3: Both p0 and q0 cover w2 via N3 (since {z0, w2} ∈ M5), hence BOTH p0, q0 ∈ A5!
  have hA5_of_pq : ∀ x : Fin 13, x ≠ z0 → x ≠ w2 → x ≠ ctx.v0 → x ∈ ctx.U5 c_lo → ctx.d3 x ≤ 2 →
      (∀ y ∈ V5, y ≠ z0 → y ≠ x → y ∈ ctx.N3 x ∨ ({x, y} : Finset (Fin 13)) ∈ M5) →
      x ∈ ctx.A5 ∧ w2 ∈ ctx.N3 x := by
    intro x hxz hxw2 hxv0 hxU4 hxd2 hcx
    have hx_nMw2 : ({x, w2} : Finset (Fin 13)) ∉ M5 := fun hM => by
      have hne : ({x, w2} : Finset (Fin 13)) ≠ {z0, w2} := fun heq => by
        have : x ∈ ({z0, w2} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
        rcases mem_insert.mp this with h' | h'; exact hxz h'; exact hxw2 (mem_singleton.mp h')
      exact disjoint_left.mp (hM5.2 _ hM _ hMz0w2 hne)
        (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
    have hw2N : w2 ∈ ctx.N3 x := (hcx w2 hw2_V5 hw2_z hxw2.symm).resolve_right hx_nMw2
    obtain ⟨_, tx, htxL, hxtx, hw2tx⟩ := (mem_filter.mp hw2N).2
    have htx_nb5a : tx ≠ ctx.b5a := fun h => (ctx.mem_W5'_iff.mp hw2_W5').2 (mem_union_left _ (h ▸ hw2tx))
    have htx_nb5b : tx ≠ ctx.b5b := fun h => (ctx.mem_W5'_iff.mp hw2_W5').2 (mem_union_right _ (h ▸ hw2tx))
    have htlo_ex : ∃ tlo ∈ ctx.L3, x ∈ tlo ∧ tlo ⊆ ctx.U5 c_lo ∧ tlo ≠ ctx.b5a ∧ tlo ≠ ctx.b5b := by
      rcases mem_union.mp hxU4 with hs | hb
      · exact ⟨ctx.sOf c_lo, ctx.hsOf_mem c_lo, hs, subset_union_left,
          fun h => ctx.hb5a_nv0 (h ▸ ctx.hsOf_v0 c_lo), fun h => ctx.hb5b_nv0 (h ▸ ctx.hsOf_v0 c_lo)⟩
      · exact ⟨ctx.bOf c_lo, ctx.hbOf_mem c_lo, hb, subset_union_right,
          fun h => by have hs : (⟨ctx.bOf c_lo, ctx.hbOf_mem c_lo⟩ : ↑ctx.L3) = ⟨ctx.b5a, ctx.hb5a_mem⟩ := Subtype.ext h; have hc := ctx.hbOf_col c_lo; rw [hs, ctx.hb5a_col] at hc; exact Fin.castSucc_ne_last _ hc.symm,
          fun h => by have hs : (⟨ctx.bOf c_lo, ctx.hbOf_mem c_lo⟩ : ↑ctx.L3) = ⟨ctx.b5b, ctx.hb5b_mem⟩ := Subtype.ext h; have hc := ctx.hbOf_col c_lo; rw [hs, ctx.hb5b_col] at hc; exact Fin.castSucc_ne_last _ hc.symm⟩
    obtain ⟨tlo, htloL, hxtlo, htlo_sub, htlo_na, htlo_nb⟩ := htlo_ex
    have htlo_netx : tlo ≠ tx := fun h => hw2_nU4 (htlo_sub (h ▸ hw2tx))
    have hx_nUl : x ∉ ctx.Ulast := fun hxUl => by
      have hb5_ex : ∃ b5 ∈ ctx.L3, x ∈ b5 ∧ b5 ≠ tlo ∧ b5 ≠ tx := by
        rcases mem_union.mp hxUl with ha | hb
        · exact ⟨ctx.b5a, ctx.hb5a_mem, ha, htlo_na.symm, htx_nb5a.symm⟩
        · exact ⟨ctx.b5b, ctx.hb5b_mem, hb, htlo_nb.symm, htx_nb5b.symm⟩
      obtain ⟨b5, hb5L, hxb5, hb5_1, hb5_2⟩ := hb5_ex
      have h3 : ({tlo, tx, b5} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun t => x ∈ t := fun t ht => by
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨htloL, hxtlo⟩
        · exact mem_filter.mpr ⟨htxL, hxtx⟩
        · exact mem_filter.mpr ⟨hb5L, hxb5⟩
      have hle := card_le_card h3
      rw [card_insert_of_notMem (by simp [htlo_netx, hb5_1.symm]), card_pair hb5_2.symm] at hle
      change 3 ≤ ctx.d3 x at hle; omega
    exact ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxd2⟩, ctx.mem_W5'_iff.mpr ⟨hxv0, hx_nUl⟩⟩, hw2N⟩
  have ⟨hp0_A5, _⟩ := hA5_of_pq p0 hz0p0.symm hw2_p0.symm hp0_nv0 hp0_U4 hp0_d2 hcov_p
  have ⟨hq0_A5, _⟩ := hA5_of_pq q0 hz0q0.symm hw2_q0.symm hq0_nv0 hq0_U4 hq0_d2 hcov_q
  -- By A5_sdiff_VM5_le_1, at least one of p0, q0 is in M5.biUnion id!
  have hpq_VM : p0 ∈ M5.biUnion id ∨ q0 ∈ M5.biUnion id := by
    by_contra hnot; push Not at hnot
    have hsub : ({p0, q0} : Finset (Fin 13)) ⊆ ctx.A5 \ M5.biUnion id :=
      insert_subset (mem_sdiff.mpr ⟨hp0_A5, hnot.1⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hq0_A5, hnot.2⟩))
    have hle := (card_le_card hsub).trans (ctx.A5_sdiff_VM5_le_1 hM5 hmax)
    rw [card_pair hp0q0] at hle; omega
  -- Helper: given p, q with {p, q} = {p0, q0} and p ∈ M5.biUnion id, derive False!
  have hkill_matched : ∀ p q : Fin 13, z0 ≠ p → z0 ≠ q → p ≠ q →
      w1 ≠ p → w1 ≠ q → w2 ≠ p → w2 ≠ q →
      ctx.d3 p ≤ 2 → ctx.d3 q ≤ 2 →
      ctx.isWeakM5 tight2 M5 p c0 → ctx.isWeakM5 tight2 M5 q c0 →
      p ∈ V5 → q ∈ V5 → p ∈ ctx.U5 c_lo → q ∈ ctx.U5 c_lo → p ∈ ctx.W5' → q ∈ ctx.W5' →
      (∀ y ∈ V5, y ≠ z0 → y ≠ p → y ∈ ctx.N3 p ∨ ({p, y} : Finset (Fin 13)) ∈ M5) →
      (∀ y ∈ V5, y ≠ z0 → y ≠ q → y ∈ ctx.N3 q ∨ ({q, y} : Finset (Fin 13)) ∈ M5) →
      p ∈ M5.biUnion id → False := by
    intro p q hzp hzq hpq hw1p hw1q hw2p hw2q hpd2 hqd2 hpw hqw hpV5 hqV5 hpU4 hqU4 hpW5 hqW5 hcp hcq hpVM
    obtain ⟨ep, hepM, hpep⟩ := mem_biUnion.mp hpVM
    change p ∈ ep at hpep
    have hep_card : ep.card = 2 := (mem_filter.mp (mem_filter.mp (hM5.1 hepM)).1).2
    have hmp_1 : (ep.erase p).card = 1 := by rw [card_erase_of_mem hpep, hep_card]
    obtain ⟨mp, hmp_eq⟩ := card_eq_one.mp hmp_1
    have hmp_in : mp ∈ ep.erase p := hmp_eq.symm ▸ mem_singleton_self mp
    have hmp_p : mp ≠ p := (mem_erase.mp hmp_in).1
    have hep_pair : ep = {p, mp} := by rw [← insert_erase hpep, hmp_eq]
    have hMpmp : ({p, mp} : Finset (Fin 13)) ∈ M5 := hep_pair ▸ hepM
    have hmp_nU0 : mp ∉ ctx.U5 c0 := fun h => hpw.2.2.2 ⟨{p, mp}, hMpmp, mem_insert_self _ _,
      not_disjoint_iff.mpr ⟨mp, mem_insert_of_mem (mem_singleton_self _), h⟩⟩
    have hmp_W5' : mp ∈ ctx.W5' := ctx.mem_W5'_iff.mpr ⟨fun h => hmp_nU0 (h ▸ ctx.v0_mem_U5 c0),
      (mem_sdiff.mp ((mem_filter.mp (hM5.1 hMpmp)).2 (mem_insert_of_mem (mem_singleton_self _)))).2⟩
    have hmp_z : mp ≠ z0 := fun h => by
      have hne : ({p, mp} : Finset (Fin 13)) ≠ {z0, w2} := fun heq => by
        have : p ∈ ({z0, w2} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
        rcases mem_insert.mp this with h' | h'; exact hzp h'.symm; exact hw2p (mem_singleton.mp h').symm
      exact disjoint_left.mp (hM5.2 _ hMpmp _ hMz0w2 hne) (h ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
    have hmp_w2 : mp ≠ w2 := fun h => by
      have hne : ({p, mp} : Finset (Fin 13)) ≠ {z0, w2} := fun heq => by
        have : p ∈ ({z0, w2} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
        rcases mem_insert.mp this with h' | h'; exact hzp h'.symm; exact hw2p (mem_singleton.mp h').symm
      exact disjoint_left.mp (hM5.2 _ hMpmp _ hMz0w2 hne) (h ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
    by_cases hmpq : mp = q
    · -- Branch B: {p, q} ∈ M5!
      have hMpq : ({p, q} : Finset (Fin 13)) ∈ M5 := hmpq ▸ hMpmp
      -- p and q cannot share a triple (since {p, q} ∈ M5 ⊆ L has no common triple), so one is in sOf c_lo, one in bOf c_lo!
      have hnot_N3_pq : q ∉ ctx.N3 p := fun hN => by
        obtain ⟨_, t, htL, hpt, hqt⟩ := (mem_filter.mp hN).2
        have hM_L : ({p, q} : Finset (Fin 13)) ∈ ctx.L := (mem_filter.mp (mem_filter.mp (hM5.1 hMpq)).1).1
        have h2 : ({p, q} : Finset (Fin 13)) ⊆ ({p, q} : Finset (Fin 13)) ∩ t :=
          insert_subset (mem_inter.mpr ⟨mem_insert_self _ _, hpt⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hqt⟩))
        have hne : ({p, q} : Finset (Fin 13)) ≠ t := fun h => by
          have := ctx.card3 htL; rw [← h, card_pair hpq] at this; omega
        have hle := (card_le_card h2).trans (ctx.hlin _ hM_L t (mem_filter.mp htL).1 hne)
        rw [card_pair hpq] at hle; omega
      -- Symmetric helper: ps ∈ (sOf c_lo).erase v0, qb ∈ bOf c_lo, {ps, qb} ∈ M5!
      have hkill_pqM : ∀ ps qb : Fin 13, z0 ≠ ps → z0 ≠ qb → ps ≠ qb →
          w1 ≠ ps → w1 ≠ qb → w2 ≠ ps → w2 ≠ qb →
          ctx.d3 ps ≤ 2 → ctx.d3 qb ≤ 2 →
          ctx.isWeakM5 tight2 M5 ps c0 → ctx.isWeakM5 tight2 M5 qb c0 →
          ps ∈ V5 → qb ∈ V5 →
          ps ∈ (ctx.sOf c_lo).erase ctx.v0 → qb ∈ ctx.bOf c_lo →
          ({ps, qb} : Finset (Fin 13)) ∈ M5 →
          (∀ y ∈ V5, y ≠ z0 → y ≠ ps → y ∈ ctx.N3 ps ∨ ({ps, y} : Finset (Fin 13)) ∈ M5) →
          (∀ y ∈ V5, y ≠ z0 → y ≠ qb → y ∈ ctx.N3 qb ∨ ({qb, y} : Finset (Fin 13)) ∈ M5) → False := by
        intro ps qb hzps hzqb hpsqb hw1ps hw1qb hw2ps hw2qb hpsd2 hqbd2 hpsw hqbw hpsV5 hqbV5 hps_s4e hqb_b4 hMpsqb hcps hcqb
        have hV5_eq_5 : V5 = {z0, ps, qb, w1, w2} := by
          have hsub : ({z0, ps, qb, w1, w2} : Finset (Fin 13)) ⊆ V5 := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl
            · exact hz0_V5
            · exact hpsV5
            · exact hqbV5
            · exact hw1_V5
            · exact hw2_V5
          have h5 : ({z0, ps, qb, w1, w2} : Finset (Fin 13)).card = 5 := by
            rw [card_insert_of_notMem (by simp [hzps, hzqb, hw1_z.symm, hw2_z.symm]),
                card_insert_of_notMem (by simp [hpsqb, hw1ps.symm, hw2ps.symm]),
                card_insert_of_notMem (by simp [hw1qb.symm, hw2qb.symm]), card_pair hw12]
          exact (eq_of_subset_of_card_le hsub (by rw [hV5_card, h5])).symm
        -- Neither ps nor qb can match w1 or w2 in M5 (since {ps, qb} ∈ M5 and {z0, w2} ∈ M5)!
        have hnoM_ps : ∀ u ∈ ({w1, w2} : Finset (Fin 13)), ({ps, u} : Finset (Fin 13)) ∉ M5 := fun u hu hM => by
          have huqb : u ≠ qb := by rcases mem_insert.mp hu with rfl | hu'; exact hw1qb; exact mem_singleton.mp hu' ▸ hw2qb
          have hups : u ≠ ps := by rcases mem_insert.mp hu with rfl | hu'; exact hw1ps; exact mem_singleton.mp hu' ▸ hw2ps
          have hne : ({ps, u} : Finset (Fin 13)) ≠ {ps, qb} := fun heq => by
            have : u ∈ ({ps, qb} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp this with h' | h'; exact hups h'; exact huqb (mem_singleton.mp h')
          exact disjoint_left.mp (hM5.2 _ hM _ hMpsqb hne) (mem_insert_self _ _) (mem_insert_self _ _)
        have hnoM_qb : ∀ u ∈ ({w1, w2} : Finset (Fin 13)), ({qb, u} : Finset (Fin 13)) ∉ M5 := fun u hu hM => by
          have hups : u ≠ ps := by rcases mem_insert.mp hu with rfl | hu'; exact hw1ps; exact mem_singleton.mp hu' ▸ hw2ps
          have huqb : u ≠ qb := by rcases mem_insert.mp hu with rfl | hu'; exact hw1qb; exact mem_singleton.mp hu' ▸ hw2qb
          have hne : ({qb, u} : Finset (Fin 13)) ≠ {ps, qb} := fun heq => by
            have : u ∈ ({ps, qb} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp this with h' | h'; exact hups h'; exact huqb (mem_singleton.mp h')
          exact disjoint_left.mp (hM5.2 _ hM _ hMpsqb hne) (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
        have hw1_Nps : w1 ∈ ctx.N3 ps := (hcps w1 hw1_V5 hw1_z hw1ps).resolve_right (hnoM_ps w1 (mem_insert_self _ _))
        have hw2_Nps : w2 ∈ ctx.N3 ps := (hcps w2 hw2_V5 hw2_z hw2ps).resolve_right (hnoM_ps w2 (mem_insert_of_mem (mem_singleton_self _)))
        have hw1_Nqb : w1 ∈ ctx.N3 qb := (hcqb w1 hw1_V5 hw1_z hw1qb).resolve_right (hnoM_qb w1 (mem_insert_self _ _))
        have hw2_Nqb : w2 ∈ ctx.N3 qb := (hcqb w2 hw2_V5 hw2_z hw2qb).resolve_right (hnoM_qb w2 (mem_insert_of_mem (mem_singleton_self _)))
        obtain ⟨_, tps, htpsL, hpstps, hw2tps⟩ := (mem_filter.mp hw2_Nps).2
        obtain ⟨_, tqb, htqbL, hqbtqb, hw2tqb⟩ := (mem_filter.mp hw2_Nqb).2
        -- tps ≠ tqb (since {ps, qb} ∈ M5)!
        have htps_netqb : tps ≠ tqb := fun h => by
          have hM_L : ({ps, qb} : Finset (Fin 13)) ∈ ctx.L := (mem_filter.mp (mem_filter.mp (hM5.1 hMpsqb)).1).1
          have h2 : ({ps, qb} : Finset (Fin 13)) ⊆ ({ps, qb} : Finset (Fin 13)) ∩ tps :=
            insert_subset (mem_inter.mpr ⟨mem_insert_self _ _, hpstps⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), h ▸ hqbtqb⟩))
          have hne : ({ps, qb} : Finset (Fin 13)) ≠ tps := fun heq => by
            have := ctx.card3 htpsL; rw [← heq, card_pair hpsqb] at this; omega
          have hle := (card_le_card h2).trans (ctx.hlin _ hM_L tps (mem_filter.mp htpsL).1 hne)
          rw [card_pair hpsqb] at hle; omega
        -- Extract the 2 remaining colors c2, c4 ∉ {c0, c1, c_lo}!
        have hc24_ex : ∃ c2 c4 : Fin 5, c2 ≠ c4 ∧ c2 ≠ c0 ∧ c2 ≠ c1 ∧ c2 ≠ c_lo ∧ c4 ≠ c0 ∧ c4 ≠ c1 ∧ c4 ≠ c_lo ∧
            (∀ c : Fin 5, c = c0 ∨ c = c1 ∨ c = c_lo ∨ c = c2 ∨ c = c4) := by
          have h3c : ({c0, c1, c_lo} : Finset (Fin 5)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hc01, hc0l]), card_pair hc1l]
          have h2c : (univ \ ({c0, c1, c_lo} : Finset (Fin 5))).card = 2 := by
            have h := card_sdiff_add_card_eq_card (subset_univ ({c0, c1, c_lo} : Finset (Fin 5)))
            rw [card_univ, Fintype.card_fin, h3c] at h; omega
          obtain ⟨ca, cb, hcab, heq⟩ := card_eq_two.mp h2c
          have ha := (mem_sdiff.mp (heq.symm ▸ mem_insert_self _ _)).2
          have hb := (mem_sdiff.mp (heq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2
          simp only [mem_insert, mem_singleton, not_or] at ha hb
          refine ⟨ca, cb, hcab, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2, fun c => ?_⟩
          by_cases h3 : c ∈ ({c0, c1, c_lo} : Finset (Fin 5))
          · simp only [mem_insert, mem_singleton] at h3; rcases h3 with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))
          · have h2m : c ∈ ({ca, cb} : Finset (Fin 5)) := heq ▸ mem_sdiff.mpr ⟨mem_univ _, h3⟩
            rcases mem_insert.mp h2m with rfl | h'; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            exact Or.inr (Or.inr (Or.inr (Or.inr (mem_singleton.mp h'))))
        obtain ⟨c2, c4, hc24, hc20, hc21, hc2l, hc40, hc41, hc4l, hall_c⟩ := hc24_ex
        -- Any triple t containing w2 lies in {sOf c2, bOf c2, sOf c4, bOf c4}!
        have hw2_triple_mem : ∀ t ∈ ctx.L3, w2 ∈ t → t = ctx.sOf c2 ∨ t = ctx.bOf c2 ∨ t = ctx.sOf c4 ∨ t = ctx.bOf c4 := by
          intro t htL hw2t
          rcases ctx.hL3_eq _ htL with ⟨c, rfl | rfl⟩ | rfl | rfl
          · rcases hall_c c with rfl | rfl | rfl | rfl | rfl
            · exact (hw2_nU0 (mem_union_left _ hw2t)).elim
            · exact (hw2_nU1 (mem_union_left _ hw2t)).elim
            · exact (hw2_nU4 (mem_union_left _ hw2t)).elim
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
          · rcases hall_c c with rfl | rfl | rfl | rfl | rfl
            · exact (hw2_nU0 (mem_union_right _ hw2t)).elim
            · exact (hw2_nU1 (mem_union_right _ hw2t)).elim
            · exact (hw2_nU4 (mem_union_right _ hw2t)).elim
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr rfl))
          · exact ((ctx.mem_W5'_iff.mp hw2_W5').2 (mem_union_left _ hw2t)).elim
          · exact ((ctx.mem_W5'_iff.mp hw2_W5').2 (mem_union_right _ hw2t)).elim
        -- Show w1 ∈ U5 c_lo!
        have hw1_U4 : w1 ∈ ctx.U5 c_lo := by
          by_contra hw1_nU4
          -- Since w1, w2 ∉ U5 c_lo, ps has {sOf c_lo, tps} with d3 ps ≤ 2 -> w1 ∈ tps! And qb has {bOf c_lo, tqb} with d3 qb ≤ 2 -> w1 ∈ tqb!
          obtain ⟨_, t1p, ht1pL, hpst1p, hw1t1p⟩ := (mem_filter.mp hw1_Nps).2
          have htps_eq_t1p : tps = t1p := by
            by_contra hne
            have h3 : ({ctx.sOf c_lo, tps, t1p} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun t => ps ∈ t := fun t ht => by
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · exact mem_filter.mpr ⟨ctx.hsOf_mem c_lo, (mem_erase.mp hps_s4e).2⟩
              · exact mem_filter.mpr ⟨htpsL, hpstps⟩
              · exact mem_filter.mpr ⟨ht1pL, hpst1p⟩
            have hs_ne1 : ctx.sOf c_lo ≠ tps := fun h => hw2_nU4 (mem_union_left _ (h ▸ hw2tps))
            have hs_ne2 : ctx.sOf c_lo ≠ t1p := fun h => hw1_nU4 (mem_union_left _ (h ▸ hw1t1p))
            have hle := card_le_card h3
            rw [card_insert_of_notMem (by simp [hs_ne1, hs_ne2]), card_pair hne] at hle
            change 3 ≤ ctx.d3 ps at hle; omega
          obtain ⟨_, t1q, ht1qL, hqbt1q, hw1t1q⟩ := (mem_filter.mp hw1_Nqb).2
          have htqb_eq_t1q : tqb = t1q := by
            by_contra hne
            have h3 : ({ctx.bOf c_lo, tqb, t1q} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun t => qb ∈ t := fun t ht => by
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · exact mem_filter.mpr ⟨ctx.hbOf_mem c_lo, hqb_b4⟩
              · exact mem_filter.mpr ⟨htqbL, hqbtqb⟩
              · exact mem_filter.mpr ⟨ht1qL, hqbt1q⟩
            have hb_ne1 : ctx.bOf c_lo ≠ tqb := fun h => hw2_nU4 (mem_union_right _ (h ▸ hw2tqb))
            have hb_ne2 : ctx.bOf c_lo ≠ t1q := fun h => hw1_nU4 (mem_union_right _ (h ▸ hw1t1q))
            have hle := card_le_card h3
            rw [card_insert_of_notMem (by simp [hb_ne1, hb_ne2]), card_pair hne] at hle
            change 3 ≤ ctx.d3 qb at hle; omega
          have h2 : ({w1, w2} : Finset (Fin 13)) ⊆ tps ∩ tqb :=
            insert_subset (mem_inter.mpr ⟨htps_eq_t1p ▸ hw1t1p, htqb_eq_t1q ▸ hw1t1q⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw2tps, hw2tqb⟩))
          have hle := (card_le_card h2).trans (ctx.hlin3 htpsL htqbL htps_netqb)
          rw [card_pair hw12] at hle; omega
        -- Since w1 ∈ U5 c_lo and z0 is weak at c_lo, (N3 z0).erase v0 ⊆ {w2}!
        have hN3_z0_w2 : ∀ u ∈ (ctx.N3 z0).erase ctx.v0, u = w2 := fun u hu => by
          have hu12 : u ∈ ({w1, w2} : Finset (Fin 13)) := hW2_eq_12 ▸ hN3_z0_sub hu
          rcases mem_insert.mp hu12 with hu1 | hu'
          · exact (hzw_lo.2.2.1 ⟨u, mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hu).1, hu1 ▸ hw1_U4⟩, (mem_erase.mp hu).2⟩⟩).elim
          · exact mem_singleton.mp hu'
        -- Also z0 ∉ sOf c whenever w2 ∉ sOf c!
        have hz0_ns_of_w2_ns : ∀ c : Fin 5, w2 ∉ ctx.sOf c → z0 ∉ ctx.sOf c := fun c hw2ns hzs => by
          have h1 : (((ctx.sOf c).erase ctx.v0).erase z0).card = 1 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hz0_nv0, hzs⟩), hs_card c]
          obtain ⟨u, hu_eq⟩ := card_eq_one.mp h1
          have hu_in : u ∈ ((ctx.sOf c).erase ctx.v0).erase z0 := hu_eq.symm ▸ mem_singleton_self u
          have hu_w2 : u = w2 := hN3_z0_w2 u (mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hu_in).2).1,
            mem_filter.mpr ⟨mem_univ _, (mem_erase.mp hu_in).1, ctx.sOf c, ctx.hsOf_mem c, hzs, (mem_erase.mp (mem_erase.mp hu_in).2).2⟩⟩)
          exact hw2ns (hu_w2 ▸ (mem_erase.mp (mem_erase.mp hu_in).2).2)
        -- Split on w1 ∈ sOf c_lo vs w1 ∈ bOf c_lo!
        rcases mem_union.mp hw1_U4 with hw1_s4 | hw1_b4
        · -- Subcase: w1 ∈ sOf c_lo!
          -- qb covers w1, w2 (both ∉ bOf c_lo) with d3 qb ≤ 2 -> w1 ∈ tqb, so tqb = {qb, w1, w2} (non-star)!
          obtain ⟨_, t1q, ht1qL, hqbt1q, hw1t1q⟩ := (mem_filter.mp hw1_Nqb).2
          have htqb_eq_t1q : tqb = t1q := by
            by_contra hne
            have h3 : ({ctx.bOf c_lo, tqb, t1q} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun t => qb ∈ t := fun t ht => by
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · exact mem_filter.mpr ⟨ctx.hbOf_mem c_lo, hqb_b4⟩
              · exact mem_filter.mpr ⟨htqbL, hqbtqb⟩
              · exact mem_filter.mpr ⟨ht1qL, hqbt1q⟩
            have hb_ne1 : ctx.bOf c_lo ≠ tqb := fun h => hw2_nU4 (mem_union_right _ (h ▸ hw2tqb))
            have hb_ne2 : ctx.bOf c_lo ≠ t1q := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) hw1_s4 (h ▸ hw1t1q)
            have hle := card_le_card h3
            rw [card_insert_of_notMem (by simp [hb_ne1, hb_ne2]), card_pair hne] at hle
            change 3 ≤ ctx.d3 qb at hle; omega
          have hw1tqb : w1 ∈ tqb := htqb_eq_t1q ▸ hw1t1q
          have htqb_ns : ∀ c : Fin 5, tqb ≠ ctx.sOf c := fun c h => by
            have hw1v0 : w1 ≠ ctx.v0 := fun hv => (mem_sdiff.mp hw1_V5).2 (mem_union_left _ (hv ▸ ctx.v0_mem_U5 c0))
            have hcl : c = c_lo := by
              by_contra hne
              exact disjoint_left.mp (hs_disj c c_lo hne) (mem_erase.mpr ⟨hw1v0, h ▸ hw1tqb⟩) (mem_erase.mpr ⟨hw1v0, hw1_s4⟩)
            exact hw2_nU4 (mem_union_left _ (hcl ▸ h ▸ hw2tqb))
          have htps_ns : ∀ c : Fin 5, tps ≠ ctx.sOf c := fun c h => by
            have hcl : c = c_lo := by
              by_contra hne
              exact disjoint_left.mp (hs_disj c c_lo hne) (mem_erase.mpr ⟨(mem_erase.mp hps_s4e).1, h ▸ hpstps⟩) hps_s4e
            exact hw2_nU4 (mem_union_left _ (hcl ▸ h ▸ hw2tps))
          -- So {tqb, tps} = {bOf c2, bOf c4}, hence w2 ∈ bOf c2 ∩ bOf c4 and qb ∈ bOf c2 ∨ qb ∈ bOf c4!
          have htqb_b : tqb = ctx.bOf c2 ∨ tqb = ctx.bOf c4 := by
            rcases hw2_triple_mem tqb htqbL hw2tqb with h | h | h | h
            · exact (htqb_ns c2 h).elim
            · exact Or.inl h
            · exact (htqb_ns c4 h).elim
            · exact Or.inr h
          have htps_b : tps = ctx.bOf c2 ∨ tps = ctx.bOf c4 := by
            rcases hw2_triple_mem tps htpsL hw2tps with h | h | h | h
            · exact (htps_ns c2 h).elim
            · exact Or.inl h
            · exact (htps_ns c4 h).elim
            · exact Or.inr h
          have hw2_b2 : w2 ∈ ctx.bOf c2 := by
            rcases htqb_b with h | h; exact h ▸ hw2tqb
            rcases htps_b with h' | h'; exact h' ▸ hw2tps; exact (htps_netqb (h'.trans h.symm)).elim
          have hw2_b4 : w2 ∈ ctx.bOf c4 := by
            rcases htqb_b with h | h
            · rcases htps_b with h' | h'; exact (htps_netqb (h'.trans h.symm)).elim; exact h' ▸ hw2tps
            · exact h ▸ hw2tqb
          -- Both (sOf c2).erase v0 and (sOf c4).erase v0 are subsets of U (disjoint from all 5 of V5 = {z0, ps, qb, w1, w2})!
          have hqb_ns24 : ∀ c : Fin 5, c = c2 ∨ c = c4 → qb ∉ ctx.sOf c := fun c hc hqbs => by
            have h3 : ({ctx.sOf c, ctx.bOf c_lo, tqb} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun t => qb ∈ t := fun t ht => by
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · exact mem_filter.mpr ⟨ctx.hsOf_mem c, hqbs⟩
              · exact mem_filter.mpr ⟨ctx.hbOf_mem c_lo, hqb_b4⟩
              · exact mem_filter.mpr ⟨htqbL, hqbtqb⟩
            have hne1 : ctx.sOf c ≠ ctx.bOf c_lo := fun h => ctx.hbOf_nv0 c_lo (h ▸ ctx.hsOf_v0 c)
            have hne2 : ctx.sOf c ≠ tqb := (htqb_ns c).symm
            have hne3 : ctx.bOf c_lo ≠ tqb := fun h => hw2_nU4 (mem_union_right _ (h ▸ hw2tqb))
            have hle := card_le_card h3
            rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3] at hle
            change 3 ≤ ctx.d3 qb at hle; omega
          have hs_sub_U : ∀ c : Fin 5, (c = c2 ∨ c = c4) → (ctx.sOf c).erase ctx.v0 ⊆ U := fun c hc x hx => by
            by_contra hxnU
            have hxV5 : x ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun h => hxnU (mem_erase.mpr ⟨(mem_erase.mp hx).1, h⟩)⟩
            have hx5 : x ∈ ({z0, ps, qb, w1, w2} : Finset (Fin 13)) := hV5_eq_5 ▸ hxV5
            simp only [mem_insert, mem_singleton] at hx5
            have hcl : c ≠ c_lo := hc.elim (fun h => h ▸ hc2l) (fun h => h ▸ hc4l)
            have hw2_nsc : w2 ∉ ctx.sOf c := hc.elim (fun h => h ▸ fun hs => disjoint_left.mp (ctx.disj_sOf_bOf c2) hs hw2_b2)
              (fun h => h ▸ fun hs => disjoint_left.mp (ctx.disj_sOf_bOf c4) hs hw2_b4)
            rcases hx5 with rfl | rfl | rfl | rfl | rfl
            · exact hz0_ns_of_w2_ns c hw2_nsc (mem_erase.mp hx).2
            · exact disjoint_left.mp (hs_disj c c_lo hcl) hx hps_s4e
            · exact hqb_ns24 c hc (mem_erase.mp hx).2
            · exact disjoint_left.mp (hs_disj c c_lo hcl) hx (mem_erase.mpr ⟨(mem_erase.mp hx).1, hw1_s4⟩)
            · exact hw2_nsc (mem_erase.mp hx).2
          -- 4 pairwise disjoint 2-element star sets inside U (size 7) -> 8 ≤ 7!
          let s0e := (ctx.sOf c0).erase ctx.v0
          let s1e := (ctx.sOf c1).erase ctx.v0
          let s2e := (ctx.sOf c2).erase ctx.v0
          let s4e := (ctx.sOf c4).erase ctx.v0
          have hs0_U : s0e ⊆ U := fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_union_left _ (mem_union_left _ (mem_erase.mp hx).2)⟩
          have hs1_U : s1e ⊆ U := fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_union_right _ (mem_union_left _ (mem_erase.mp hx).2)⟩
          have hsub : s0e ∪ s1e ∪ s2e ∪ s4e ⊆ U :=
            union_subset (union_subset (union_subset hs0_U hs1_U) (hs_sub_U c2 (Or.inl rfl))) (hs_sub_U c4 (Or.inr rfl))
          have hcard8 : (s0e ∪ s1e ∪ s2e ∪ s4e).card = 8 := by
            have hd01 := hs_disj c0 c1 hc01
            have hd01_2 : Disjoint (s0e ∪ s1e) s2e := disjoint_union_left.mpr ⟨hs_disj c0 c2 hc20.symm, hs_disj c1 c2 hc21.symm⟩
            have hd012_4 : Disjoint (s0e ∪ s1e ∪ s2e) s4e :=
              disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hs_disj c0 c4 hc40.symm, hs_disj c1 c4 hc41.symm⟩, hs_disj c2 c4 hc24⟩
            rw [card_union_of_disjoint hd012_4, card_union_of_disjoint hd01_2, card_union_of_disjoint hd01,
                hs_card c0, hs_card c1, hs_card c2, hs_card c4]
          have hle := card_le_card hsub; omega
        · -- Subcase: w1 ∈ bOf c_lo!
          -- ps covers w1, w2 (both ∉ sOf c_lo) with d3 ps ≤ 2 -> w1 ∈ tps, so tps = {ps, w1, w2} (non-star)!
          obtain ⟨_, t1p, ht1pL, hpst1p, hw1t1p⟩ := (mem_filter.mp hw1_Nps).2
          have htps_eq_t1p : tps = t1p := by
            by_contra hne
            have h3 : ({ctx.sOf c_lo, tps, t1p} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun t => ps ∈ t := fun t ht => by
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · exact mem_filter.mpr ⟨ctx.hsOf_mem c_lo, (mem_erase.mp hps_s4e).2⟩
              · exact mem_filter.mpr ⟨htpsL, hpstps⟩
              · exact mem_filter.mpr ⟨ht1pL, hpst1p⟩
            have hs_ne1 : ctx.sOf c_lo ≠ tps := fun h => hw2_nU4 (mem_union_left _ (h ▸ hw2tps))
            have hs_ne2 : ctx.sOf c_lo ≠ t1p := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (h ▸ hw1t1p) hw1_b4
            have hle := card_le_card h3
            rw [card_insert_of_notMem (by simp [hs_ne1, hs_ne2]), card_pair hne] at hle
            change 3 ≤ ctx.d3 ps at hle; omega
          have hw1tps : w1 ∈ tps := htps_eq_t1p ▸ hw1t1p
          have htps_ns : ∀ c : Fin 5, tps ≠ ctx.sOf c := fun c h => by
            have hcl : c = c_lo := by
              by_contra hne
              exact disjoint_left.mp (hs_disj c c_lo hne) (mem_erase.mpr ⟨(mem_erase.mp hps_s4e).1, h ▸ hpstps⟩) hps_s4e
            exact hw2_nU4 (mem_union_left _ (hcl ▸ h ▸ hw2tps))
          -- So tps = bOf ca for some ca ∈ {c2, c4}, and let cb be the other of {c2, c4}!
          have hcab_ex : ∃ ca cb : Fin 5, ca ≠ cb ∧ ca ≠ c0 ∧ ca ≠ c1 ∧ ca ≠ c_lo ∧ cb ≠ c0 ∧ cb ≠ c1 ∧ cb ≠ c_lo ∧
              tps = ctx.bOf ca ∧ (tqb = ctx.sOf cb ∨ tqb = ctx.bOf cb) := by
            rcases hw2_triple_mem tps htpsL hw2tps with h | h | h | h
            · exact (htps_ns c2 h).elim
            · refine ⟨c2, c4, hc24, hc20, hc21, hc2l, hc40, hc41, hc4l, h, ?_⟩
              rcases hw2_triple_mem tqb htqbL hw2tqb with h' | h' | h' | h'
              · exact (disjoint_left.mp (ctx.disj_sOf_bOf c2) (h' ▸ hw2tqb) (h ▸ hw2tps)).elim
              · exact (htps_netqb (h.trans h'.symm)).elim
              · exact Or.inl h'
              · exact Or.inr h'
            · exact (htps_ns c4 h).elim
            · refine ⟨c4, c2, hc24.symm, hc40, hc41, hc4l, hc20, hc21, hc2l, h, ?_⟩
              rcases hw2_triple_mem tqb htqbL hw2tqb with h' | h' | h' | h'
              · exact Or.inl h'
              · exact Or.inr h'
              · exact (disjoint_left.mp (ctx.disj_sOf_bOf c4) (h' ▸ hw2tqb) (h ▸ hw2tps)).elim
              · exact (htps_netqb (h.trans h'.symm)).elim
          obtain ⟨ca, cb, hcab, hca0, hca1, hcal, hcb0, hcb1, hcbl, htps_bca, htqb_cb⟩ := hcab_ex
          -- Show (sOf ca).erase v0 ⊆ U (disjoint from all 5 of V5 = {z0, ps, qb, w1, w2})!
          have hqb_nsca : qb ∉ ctx.sOf ca := fun hqbs => by
            have h3 : ({ctx.sOf ca, ctx.bOf c_lo, tqb} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun t => qb ∈ t := fun t ht => by
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · exact mem_filter.mpr ⟨ctx.hsOf_mem ca, hqbs⟩
              · exact mem_filter.mpr ⟨ctx.hbOf_mem c_lo, hqb_b4⟩
              · exact mem_filter.mpr ⟨htqbL, hqbtqb⟩
            have hne1 : ctx.sOf ca ≠ ctx.bOf c_lo := fun h => ctx.hbOf_nv0 c_lo (h ▸ ctx.hsOf_v0 ca)
            have hne2 : ctx.sOf ca ≠ tqb := fun h => by
              rcases htqb_cb with h' | h'
              · exact hcab (ctx.sOf_inj (h.trans h'))
              · exact ctx.hbOf_nv0 cb (h' ▸ h ▸ ctx.hsOf_v0 ca)
            have hne3 : ctx.bOf c_lo ≠ tqb := fun h => hw2_nU4 (mem_union_right _ (h ▸ hw2tqb))
            have hle := card_le_card h3
            rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3] at hle
            change 3 ≤ ctx.d3 qb at hle; omega
          have hsca_U : (ctx.sOf ca).erase ctx.v0 ⊆ U := fun x hx => by
            by_contra hxnU
            have hxV5 : x ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun h => hxnU (mem_erase.mpr ⟨(mem_erase.mp hx).1, h⟩)⟩
            rw [hV5_eq_5] at hxV5; simp only [mem_insert, mem_singleton] at hxV5
            rcases hxV5 with rfl | rfl | rfl | rfl | rfl
            · exact hz0_ns_of_w2_ns ca (fun hs => disjoint_left.mp (ctx.disj_sOf_bOf ca) hs (htps_bca ▸ hw2tps)) (mem_erase.mp hx).2
            · exact disjoint_left.mp (hs_disj ca c_lo hcal) hx hps_s4e
            · exact hqb_nsca (mem_erase.mp hx).2
            · exact disjoint_left.mp (ctx.disj_sOf_bOf ca) (mem_erase.mp hx).2 (htps_bca ▸ hw1tps)
            · exact disjoint_left.mp (ctx.disj_sOf_bOf ca) (mem_erase.mp hx).2 (htps_bca ▸ hw2tps)
          -- Now U = insert u7 (s0e ∪ s1e ∪ scae), and bOf c0 ⊆ U forces u7 ∈ bOf c0 ⊆ U5 c0!
          let s0e := (ctx.sOf c0).erase ctx.v0
          let s1e := (ctx.sOf c1).erase ctx.v0
          let scae := (ctx.sOf ca).erase ctx.v0
          have hs0_U : s0e ⊆ U := fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_union_left _ (mem_union_left _ (mem_erase.mp hx).2)⟩
          have hs1_U : s1e ⊆ U := fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_union_right _ (mem_union_left _ (mem_erase.mp hx).2)⟩
          have h6_sub : s0e ∪ s1e ∪ scae ⊆ U := union_subset (union_subset hs0_U hs1_U) hsca_U
          have h6_card : (s0e ∪ s1e ∪ scae).card = 6 := by
            rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hs_disj c0 ca hca0.symm, hs_disj c1 ca hca1.symm⟩),
                card_union_of_disjoint (hs_disj c0 c1 hc01), hs_card c0, hs_card c1, hs_card ca]
          have hu7_1 : (U \ (s0e ∪ s1e ∪ scae)).card = 1 := by
            have h := card_sdiff_add_card_eq_card h6_sub; rw [h6_card, hU_card] at h; omega
          obtain ⟨u7, hu7_eq⟩ := card_eq_one.mp hu7_1
          have hu7_b0 : u7 ∈ ctx.bOf c0 := by
            by_contra hnu7
            have hb0_sub : ctx.bOf c0 ⊆ (ctx.bOf c0 ∩ ctx.sOf c1) ∪ (ctx.bOf c0 ∩ ctx.sOf ca) := fun x hx => by
              have hxU : x ∈ U := mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c0 (h ▸ hx), mem_union_left _ (mem_union_right _ hx)⟩
              have hxin6 : x ∈ s0e ∪ s1e ∪ scae := by
                by_contra hnot; exact hnu7 (mem_singleton.mp (hu7_eq ▸ mem_sdiff.mpr ⟨hxU, hnot⟩) ▸ hx)
              have hxn0 : x ∉ s0e := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c0) (mem_erase.mp h).2 hx
              rcases mem_union.mp hxin6 with h01 | hca
              · exact mem_union_left _ (mem_inter.mpr ⟨hx, (mem_erase.mp ((mem_union.mp h01).resolve_left hxn0)).2⟩)
              · exact mem_union_right _ (mem_inter.mpr ⟨hx, (mem_erase.mp hca).2⟩)
            have hle := (card_le_card hb0_sub).trans (card_union_le _ _)
            have h1 := ctx.hlin3 (ctx.hbOf_mem c0) (ctx.hsOf_mem c1) (fun h => ctx.hbOf_nv0 c0 (h ▸ ctx.hsOf_v0 c1))
            have h2 := ctx.hlin3 (ctx.hbOf_mem c0) (ctx.hsOf_mem ca) (fun h => ctx.hbOf_nv0 c0 (h ▸ ctx.hsOf_v0 ca))
            rw [ctx.card3 (ctx.hbOf_mem c0)] at hle; omega
          -- The other vertex s' of (sOf c_lo).erase v0 is ∉ V5, hence ∈ U \ (s0e ∪ s1e ∪ scae) = {u7} ⊆ U5 c0, contradicting hpsw!
          have hs'_1 : (((ctx.sOf c_lo).erase ctx.v0).erase ps).card = 1 := by
            rw [card_erase_of_mem hps_s4e, hs_card c_lo]
          obtain ⟨s', hs'_eq⟩ := card_eq_one.mp hs'_1
          have hs'_in : s' ∈ ((ctx.sOf c_lo).erase ctx.v0).erase ps := hs'_eq.symm ▸ mem_singleton_self s'
          have hs'_s4e : s' ∈ (ctx.sOf c_lo).erase ctx.v0 := (mem_erase.mp hs'_in).2
          have hs'_nV5 : s' ∉ V5 := fun hV => by
            rw [hV5_eq_5] at hV; simp only [mem_insert, mem_singleton] at hV
            rcases hV with rfl | rfl | rfl | rfl | rfl
            · exact hzw_lo.1 (mem_union_left _ (mem_erase.mp hs'_s4e).2)
            · exact (mem_erase.mp hs'_in).1 rfl
            · exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hs'_s4e).2 hqb_b4
            · exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hs'_s4e).2 hw1_b4
            · exact hw2_nU4 (mem_union_left _ (mem_erase.mp hs'_s4e).2)
          have hs'_U : s' ∈ U := by
            have hnot : ¬ s' ∉ ctx.U5 c0 ∪ ctx.U5 c1 := fun h => hs'_nV5 (mem_sdiff.mpr ⟨mem_univ _, h⟩)
            push Not at hnot; exact mem_erase.mpr ⟨(mem_erase.mp hs'_s4e).1, hnot⟩
          have hs'_n6 : s' ∉ s0e ∪ s1e ∪ scae := fun h6 => by
            rcases mem_union.mp h6 with h01 | hca
            · rcases mem_union.mp h01 with h0 | h1
              · exact disjoint_left.mp (hs_disj c_lo c0 hc0l.symm) hs'_s4e h0
              · exact disjoint_left.mp (hs_disj c_lo c1 hc1l.symm) hs'_s4e h1
            · exact disjoint_left.mp (hs_disj c_lo ca hcal.symm) hs'_s4e hca
          have hs'_eq_u7 : s' = u7 := mem_singleton.mp (hu7_eq ▸ mem_sdiff.mpr ⟨hs'_U, hs'_n6⟩)
          exact disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem c_lo) (mem_erase.mp hps_s4e).2 (mem_erase.mp hps_s4e).1 hpsw)
            hs'_s4e (mem_union_right _ (hs'_eq_u7 ▸ hu7_b0))
      rcases mem_union.mp hpU4 with hps | hpb
      · have hqb : q ∈ ctx.bOf c_lo := (mem_union.mp hqU4).resolve_left (fun hqs =>
          hnot_N3_pq (mem_filter.mpr ⟨mem_univ _, hpq.symm, ctx.sOf c_lo, ctx.hsOf_mem c_lo, hps, hqs⟩))
        exact hkill_pqM p q hzp hzq hpq hw1p hw1q hw2p hw2q hpd2 hqd2 hpw hqw hpV5 hqV5
          (mem_erase.mpr ⟨fun h => hpw.1 (h ▸ ctx.v0_mem_U5 c0), hps⟩) hqb hMpq hcp hcq
      · have hqs : q ∈ ctx.sOf c_lo := (mem_union.mp hqU4).resolve_right (fun hqb =>
          hnot_N3_pq (mem_filter.mpr ⟨mem_univ _, hpq.symm, ctx.bOf c_lo, ctx.hbOf_mem c_lo, hpb, hqb⟩))
        exact hkill_pqM q p hzq hzp hpq.symm hw1q hw1p hw2q hw2p hqd2 hpd2 hqw hpw hqV5 hpV5
          (mem_erase.mpr ⟨fun h => hqw.1 (h ▸ ctx.v0_mem_U5 c0), hqs⟩) hpb (pair_comm p q ▸ hMpq) hcq hcp
    · -- Branch A: mp ≠ q -> {z0, w2, p, q, mp} ⊆ W5' (size 5) all outside U5 c0 -> u6 ∉ U5 c0 -> (U5 c0).erase v0 ⊆ Ulast!
      have h5_sub : ({z0, w2, p, q, mp} : Finset (Fin 13)) ⊆ ctx.W5' := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact hz0_W5'
        · exact hw2_W5'
        · exact hpW5
        · exact hqW5
        · exact hmp_W5'
      have h5_card : ({z0, w2, p, q, mp} : Finset (Fin 13)).card = 5 := by
        rw [card_insert_of_notMem (by simp [hw2_z.symm, hzp, hzq, hmp_z.symm]),
            card_insert_of_notMem (by simp [hw2p, hw2q, hmp_w2.symm]),
            card_insert_of_notMem (by simp [hpq, hmp_p.symm]), card_pair (Ne.symm hmpq)]
      have hW5'_6 : ctx.W5'.card = 6 := ctx.card_W5'
      have hu6_1 : (ctx.W5' \ {z0, w2, p, q, mp}).card = 1 := by
        have h := card_sdiff_add_card_eq_card h5_sub; rw [h5_card, hW5'_6] at h; omega
      obtain ⟨u6, hu6_eq⟩ := card_eq_one.mp hu6_1
      have hu6_in : u6 ∈ ctx.W5' \ {z0, w2, p, q, mp} := hu6_eq.symm ▸ mem_singleton_self u6
      have hu6_W5' : u6 ∈ ctx.W5' := (mem_sdiff.mp hu6_in).1
      have hu6_n5 : u6 ∉ ({z0, w2, p, q, mp} : Finset (Fin 13)) := (mem_sdiff.mp hu6_in).2
      have hu6_q : u6 ≠ q := fun h => hu6_n5 (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
      -- Show u6 ∉ U5 c0 (either {q, u6} ∈ M5 or u6 ∈ N3 q by m5_max_unmatched_N3)!
      have hu6_nU0 : u6 ∉ ctx.U5 c0 := by
        by_cases hqVM : q ∈ M5.biUnion id
        · obtain ⟨eq_, heqM, hqeq⟩ := mem_biUnion.mp hqVM
          change q ∈ eq_ at hqeq
          have heq_card : eq_.card = 2 := (mem_filter.mp (mem_filter.mp (hM5.1 heqM)).1).2
          have hmq_1 : (eq_.erase q).card = 1 := by rw [card_erase_of_mem hqeq, heq_card]
          obtain ⟨mq, hmq_eq⟩ := card_eq_one.mp hmq_1
          have hmq_in : mq ∈ eq_.erase q := hmq_eq.symm ▸ mem_singleton_self mq
          have heq_pair : eq_ = {q, mq} := by rw [← insert_erase hqeq, hmq_eq]
          have hMqmq : ({q, mq} : Finset (Fin 13)) ∈ M5 := heq_pair ▸ heqM
          have hmq_W5' : mq ∈ ctx.W5' := ctx.mem_W5'_iff.mpr ⟨
            fun h => hqw.2.2.2 ⟨{q, mq}, hMqmq, mem_insert_self _ _, not_disjoint_iff.mpr ⟨mq, mem_insert_of_mem (mem_singleton_self _), h ▸ ctx.v0_mem_U5 c0⟩⟩,
            (mem_sdiff.mp ((mem_filter.mp (hM5.1 hMqmq)).2 (mem_insert_of_mem (mem_singleton_self _)))).2⟩
          have hmq_n5 : mq ∉ ({z0, w2, p, q, mp} : Finset (Fin 13)) := fun h5 => by
            simp only [mem_insert, mem_singleton] at h5
            have hne_z : ({q, mq} : Finset (Fin 13)) ≠ {z0, w2} := fun heq => by
              have : q ∈ ({z0, w2} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
              rcases mem_insert.mp this with h' | h'; exact hzq h'.symm; exact hw2q (mem_singleton.mp h').symm
            have hne_p : ({q, mq} : Finset (Fin 13)) ≠ {p, mp} := fun heq => by
              have : q ∈ ({p, mp} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
              rcases mem_insert.mp this with h' | h'; exact hpq h'.symm; exact hmpq (mem_singleton.mp h').symm
            rcases h5 with rfl | rfl | rfl | rfl | rfl
            · exact disjoint_left.mp (hM5.2 _ hMqmq _ hMz0w2 hne_z) (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
            · exact disjoint_left.mp (hM5.2 _ hMqmq _ hMz0w2 hne_z) (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
            · exact disjoint_left.mp (hM5.2 _ hMqmq _ hMpmp hne_p) (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
            · exact (mem_erase.mp hmq_in).1 rfl
            · exact disjoint_left.mp (hM5.2 _ hMqmq _ hMpmp hne_p) (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
          have hmq_eq_u6 : mq = u6 := mem_singleton.mp (hu6_eq ▸ mem_sdiff.mpr ⟨hmq_W5', hmq_n5⟩)
          exact fun h0 => hqw.2.2.2 ⟨{q, u6}, hmq_eq_u6 ▸ hMqmq, mem_insert_self _ _,
            not_disjoint_iff.mpr ⟨u6, mem_insert_of_mem (mem_singleton_self _), h0⟩⟩
        · have hu6_Nq : u6 ∈ ctx.N3 q := by
            by_cases hu6VM : u6 ∈ M5.biUnion id
            · obtain ⟨eu, heuM, hu6eu⟩ := mem_biUnion.mp hu6VM
              change u6 ∈ eu at hu6eu
              have heu_card : eu.card = 2 := (mem_filter.mp (mem_filter.mp (hM5.1 heuM)).1).2
              have hmu_1 : (eu.erase u6).card = 1 := by rw [card_erase_of_mem hu6eu, heu_card]
              obtain ⟨mu, hmu_eq⟩ := card_eq_one.mp hmu_1
              have hmu_in : mu ∈ eu.erase u6 := hmu_eq.symm ▸ mem_singleton_self mu
              have heu_pair : eu = {u6, mu} := by rw [← insert_erase hu6eu, hmu_eq]
              have hMumu : ({u6, mu} : Finset (Fin 13)) ∈ M5 := heu_pair ▸ heuM
              by_cases hmuv0 : mu = ctx.v0
              · exact ctx.m5_max_swap_v0 hM5 hmax (mem_filter.mpr ⟨mem_univ _, hqd2⟩)
                  (mem_erase.mp hqW5).2 hqVM (pair_comm u6 ctx.v0 ▸ hmuv0 ▸ hMumu)
              · exfalso
                have hmu_W5' : mu ∈ ctx.W5' := ctx.mem_W5'_iff.mpr ⟨hmuv0,
                  (mem_sdiff.mp ((mem_filter.mp (hM5.1 hMumu)).2 (mem_insert_of_mem (mem_singleton_self _)))).2⟩
                have hmu_5 : mu ∈ ({z0, w2, p, q, mp} : Finset (Fin 13)) := by
                  by_contra hn5
                  exact (mem_erase.mp hmu_in).1 (mem_singleton.mp (hu6_eq ▸ mem_sdiff.mpr ⟨hmu_W5', hn5⟩))
                have hne_z : ({u6, mu} : Finset (Fin 13)) ≠ {z0, w2} := fun heq => by
                  have : u6 ∈ ({z0, w2} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
                  rcases mem_insert.mp this with h' | h'
                  · exact hu6_n5 (h' ▸ mem_insert_self _ _)
                  · exact hu6_n5 (mem_singleton.mp h' ▸ mem_insert_of_mem (mem_insert_self _ _))
                have hne_p : ({u6, mu} : Finset (Fin 13)) ≠ {p, mp} := fun heq => by
                  have : u6 ∈ ({p, mp} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
                  rcases mem_insert.mp this with h' | h'
                  · exact hu6_n5 (h' ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                  · exact hu6_n5 (mem_singleton.mp h' ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
                simp only [mem_insert, mem_singleton] at hmu_5
                rcases hmu_5 with rfl | rfl | rfl | hmuq | rfl
                · exact disjoint_left.mp (hM5.2 _ hMumu _ hMz0w2 hne_z) (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
                · exact disjoint_left.mp (hM5.2 _ hMumu _ hMz0w2 hne_z) (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
                · exact disjoint_left.mp (hM5.2 _ hMumu _ hMpmp hne_p) (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
                · exact hqVM (mem_biUnion.mpr ⟨{u6, mu}, hMumu, hmuq ▸ mem_insert_of_mem (mem_singleton_self _)⟩)
                · exact disjoint_left.mp (hM5.2 _ hMumu _ hMpmp hne_p) (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
            · exact ctx.m5_max_unmatched_N3 hM5 hmax hu6_q.symm (mem_erase.mp hqW5).2 (mem_erase.mp hu6_W5').2 hqVM hu6VM
          exact fun h0 => hqw.2.2.1 ⟨u6, mem_inter.mpr ⟨mem_erase.mpr ⟨(ctx.mem_W5'_iff.mp hu6_W5').1, h0⟩, hu6_Nq⟩⟩
      -- Therefore ALL of W5' is disjoint from U5 c0 -> (U5 c0).erase v0 ⊆ Ulast = b5a ∪ b5b!
      have hU0e_sub_Ul : (ctx.U5 c0).erase ctx.v0 ⊆ ctx.Ulast := fun x hx => by
        by_contra hnUl
        have hxW5' : x ∈ ctx.W5' := ctx.mem_W5'_iff.mpr ⟨(mem_erase.mp hx).1, hnUl⟩
        have hx0 : x ∈ ctx.U5 c0 := (mem_erase.mp hx).2
        by_cases hx5 : x ∈ ({z0, w2, p, q, mp} : Finset (Fin 13))
        · simp only [mem_insert, mem_singleton] at hx5
          rcases hx5 with rfl | rfl | rfl | rfl | rfl
          · exact hzw0.1 hx0
          · exact hw2_nU0 hx0
          · exact hpw.1 hx0
          · exact hqw.1 hx0
          · exact hmp_nU0 hx0
        · exact hu6_nU0 (mem_singleton.mp (hu6_eq ▸ mem_sdiff.mpr ⟨hxW5', hx5⟩) ▸ hx0)
      -- Since |Ulast| = 6 and |(U5 c0).erase v0| = 5, at least one of b5a, b5b is a subset of (U5 c0).erase v0!
      have hb5a_or_b : ctx.b5a ⊆ (ctx.U5 c0).erase ctx.v0 ∨ ctx.b5b ⊆ (ctx.U5 c0).erase ctx.v0 := by
        have hUl_er : (ctx.Ulast \ (ctx.U5 c0).erase ctx.v0).card = 1 := by
          have h := card_sdiff_add_card_eq_card hU0e_sub_Ul
          have hUl6 : ctx.Ulast.card = 6 := by
            rw [Ulast, card_union_of_disjoint ctx.disj_b5, ctx.card3 ctx.hb5a_mem, ctx.card3 ctx.hb5b_mem]
          rw [card_erase_of_mem (ctx.v0_mem_U5 c0), ctx.card_U5 c0, hUl6] at h; omega
        obtain ⟨u, hu_eq⟩ := card_eq_one.mp hUl_er
        have hu_in : u ∈ ctx.Ulast \ (ctx.U5 c0).erase ctx.v0 := hu_eq.symm ▸ mem_singleton_self u
        rcases mem_union.mp (mem_sdiff.mp hu_in).1 with hua | hub
        · refine Or.inr fun x hxb => ?_
          by_contra hnx
          have hxu : x = u := mem_singleton.mp (hu_eq ▸ mem_sdiff.mpr ⟨mem_union_right _ hxb, hnx⟩)
          exact disjoint_left.mp ctx.disj_b5 hua (hxu ▸ hxb)
        · refine Or.inl fun x hxa => ?_
          by_contra hnx
          have hxu : x = u := mem_singleton.mp (hu_eq ▸ mem_sdiff.mpr ⟨mem_union_left _ hxa, hnx⟩)
          exact disjoint_left.mp ctx.disj_b5 (hxu ▸ hxa) hub
      rcases hb5a_or_b with ha | hb
      · have heq := ctx.no_extra_triple_in_U5_erase c0 ctx.hb5a_mem ha
        have hs : (⟨ctx.b5a, ctx.hb5a_mem⟩ : ↑ctx.L3) = ⟨ctx.bOf c0, ctx.hbOf_mem c0⟩ := Subtype.ext heq
        have hc := ctx.hb5a_col; rw [hs, ctx.hbOf_col c0] at hc; exact Fin.castSucc_ne_last _ hc
      · have heq := ctx.no_extra_triple_in_U5_erase c0 ctx.hb5b_mem hb
        have hs : (⟨ctx.b5b, ctx.hb5b_mem⟩ : ↑ctx.L3) = ⟨ctx.bOf c0, ctx.hbOf_mem c0⟩ := Subtype.ext heq
        have hc := ctx.hb5b_col; rw [hs, ctx.hbOf_col c0] at hc; exact Fin.castSucc_ne_last _ hc
  rcases hpq_VM with hpVM | hqVM
  · exact hkill_matched p0 q0 hz0p0 hz0q0 hp0q0 hw1_p0 hw1_q0 hw2_p0 hw2_q0 hp0_d2 hq0_d2 hpw0 hqw0
      hp0_V5 hq0_V5 hp0_U4 hq0_U4 (mem_inter.mp hp0_A5).2 (mem_inter.mp hq0_A5).2 hcov_p hcov_q hpVM
  · exact hkill_matched q0 p0 hz0q0 hz0p0 hp0q0.symm hw1_q0 hw1_p0 hw2_q0 hw2_p0 hq0_d2 hp0_d2 hqw0 hpw0
      hq0_V5 hp0_V5 hq0_U4 hp0_U4 (mem_inter.mp hq0_A5).2 (mem_inter.mp hp0_A5).2 hcov_q hcov_p hqVM


end Bal6Ctx



noncomputable def mkBal6Ctx
    (L : Finset (Finset (Fin 13))) (v0 : Fin 13) (s b : Fin 5 → Finset (Fin 13)) (a5 b5 : Finset (Fin 13))
    (hsz : ∀ e ∈ L, 2 ≤ #e ∧ #e ≤ 3)
    (hlin : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → #(x ∩ y) ≤ 1)
    (hcov : ∀ i j, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hL12 : #(L.filter (3 ≤ #·)) = 12)
    (hd5 : ∀ v, #((L.filter (3 ≤ #·)).filter (v ∈ ·)) ≤ 5)
    (hsb : ∀ c, s c ∈ L.filter (3 ≤ #·) ∧ v0 ∈ s c ∧ b c ∈ L.filter (3 ≤ #·) ∧
      Disjoint (s c) (b c) ∧ b c ≠ a5 ∧ b c ≠ b5)
    (ha5 : a5 ∈ L.filter (3 ≤ #·)) (hb5 : b5 ∈ L.filter (3 ≤ #·))
    (hd5ab : Disjoint a5 b5) (hva5 : v0 ∉ a5) (hvb5 : v0 ∉ b5)
    (hsj : Injective s) (hbj : Injective b) : Bal6Ctx := by
  let T := L.filter (3 ≤ #·)
  have hb_nv0 : ∀ c : Fin 5, v0 ∉ b c := fun c hv =>
    disjoint_left.mp (hsb c).2.2.2.1 (hsb c).2.1 hv
  have hab_ne : a5 ≠ b5 := fun h => by
    have hpos : 0 < #a5 := by have := (mem_filter.mp ha5).2; omega
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    exact disjoint_left.mp hd5ab hx (h ▸ hx)
  have hL3_eq : ∀ e ∈ T, (∃ c : Fin 5, e = s c ∨ e = b c) ∨ e = a5 ∨ e = b5 := by
    let S' := univ.image s ∪ univ.image b ∪ {a5, b5}
    have hS'_sub : S' ⊆ T := by
      intro e he
      rcases mem_union.mp he with he1 | he2
      · rcases mem_union.mp he1 with hes | heb
        · obtain ⟨c, _, rfl⟩ := mem_image.mp hes; exact (hsb c).1
        · obtain ⟨c, _, rfl⟩ := mem_image.mp heb; exact (hsb c).2.2.1
      · rcases mem_insert.mp he2 with rfl | hb'
        · exact ha5
        · rw [mem_singleton.mp hb']; exact hb5
    have hd_sb : Disjoint (univ.image s) (univ.image b) := disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨c1, _, rfl⟩ := mem_image.mp h1
      obtain ⟨c2, _, hEq⟩ := mem_image.mp h2
      exact hb_nv0 c2 (hEq ▸ (hsb c1).2.1)
    have hd_5 : Disjoint (univ.image s ∪ univ.image b) {a5, b5} := disjoint_left.mpr fun e h1 h2 => by
      rcases mem_union.mp h1 with hes | heb
      · obtain ⟨c, _, rfl⟩ := mem_image.mp hes
        rcases mem_insert.mp h2 with h | h
        · exact hva5 (h ▸ (hsb c).2.1)
        · exact hvb5 (mem_singleton.mp h ▸ (hsb c).2.1)
      · obtain ⟨c, _, rfl⟩ := mem_image.mp heb
        rcases mem_insert.mp h2 with h | h
        · exact (hsb c).2.2.2.2.1 h
        · exact (hsb c).2.2.2.2.2 (mem_singleton.mp h)
    have hS'_card : #S' = 12 := by
      dsimp only [S']
      rw [card_union_of_disjoint hd_5, card_union_of_disjoint hd_sb,
        card_image_of_injective _ hsj, card_image_of_injective _ hbj,
        card_pair hab_ne, card_univ, Fintype.card_fin]
    have hEq : S' = T := eq_of_subset_of_card_le hS'_sub (by rw [hL12, hS'_card])
    intro e he
    rw [← hEq] at he
    rcases mem_union.mp he with he1 | he2
    · rcases mem_union.mp he1 with hes | heb
      · obtain ⟨c, _, rfl⟩ := mem_image.mp hes; exact Or.inl ⟨c, Or.inl rfl⟩
      · obtain ⟨c, _, rfl⟩ := mem_image.mp heb; exact Or.inl ⟨c, Or.inr rfl⟩
    · rcases mem_insert.mp he2 with rfl | hb'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (mem_singleton.mp hb'))
  let c3 : ↑T → Fin 6 := fun x =>
    if h : ∃ c : Fin 5, x.1 = s c ∨ x.1 = b c then (Classical.choose h).castSucc else 5
  have hc3_s : ∀ c : Fin 5, c3 ⟨s c, (hsb c).1⟩ = c.castSucc := fun c => by
    have hex : ∃ c' : Fin 5, s c = s c' ∨ s c = b c' := ⟨c, Or.inl rfl⟩
    dsimp only [c3]; rw [dif_pos hex]
    rcases Classical.choose_spec hex with h1 | h2
    · exact congrArg Fin.castSucc (hsj h1).symm
    · exfalso; exact hb_nv0 _ (h2 ▸ (hsb c).2.1)
  have hc3_b : ∀ c : Fin 5, c3 ⟨b c, (hsb c).2.2.1⟩ = c.castSucc := fun c => by
    have hex : ∃ c' : Fin 5, b c = s c' ∨ b c = b c' := ⟨c, Or.inr rfl⟩
    dsimp only [c3]; rw [dif_pos hex]
    rcases Classical.choose_spec hex with h1 | h2
    · exfalso; exact hb_nv0 c (h1 ▸ (hsb _).2.1)
    · exact congrArg Fin.castSucc (hbj h2).symm
  have hc3_a5 : c3 ⟨a5, ha5⟩ = 5 := by
    have hno : ¬ ∃ c : Fin 5, a5 = s c ∨ a5 = b c := fun ⟨c, h⟩ =>
      h.elim (fun h1 => hva5 (h1 ▸ (hsb c).2.1)) (fun h2 => (hsb c).2.2.2.2.1 h2.symm)
    dsimp only [c3]; rw [dif_neg hno]
  have hc3_b5 : c3 ⟨b5, hb5⟩ = 5 := by
    have hno : ¬ ∃ c : Fin 5, b5 = s c ∨ b5 = b c := fun ⟨c, h⟩ =>
      h.elim (fun h1 => hvb5 (h1 ▸ (hsb c).2.1)) (fun h2 => (hsb c).2.2.2.2.2 h2.symm)
    dsimp only [c3]; rw [dif_neg hno]
  have hc3_prop : ∀ x y : ↑T, x ≠ y → (x.1 ∩ y.1).Nonempty → c3 x ≠ c3 y := by
    intro x y hxy hinter hEq
    have hmem_pair : ∀ z : ↑T, ∀ c : Fin 5, c3 z = c.castSucc → z.1 = s c ∨ z.1 = b c := by
      intro z c hzc
      rcases hL3_eq z.1 z.2 with ⟨c', hc'⟩ | h1 | h2
      · have hcc' : c' = c := by
          have hz' : c3 z = c'.castSucc := by
            rcases hc' with h1 | h2
            · have : z = ⟨s c', (hsb c').1⟩ := Subtype.ext h1; rw [this]; exact hc3_s c'
            · have : z = ⟨b c', (hsb c').2.2.1⟩ := Subtype.ext h2; rw [this]; exact hc3_b c'
          exact Fin.castSucc_injective 5 (hz'.symm.trans hzc)
        exact hcc' ▸ hc'
      · exfalso
        have : z = ⟨a5, ha5⟩ := Subtype.ext h1
        rw [this, hc3_a5] at hzc
        have := congrArg Fin.val hzc; simp at this; omega
      · exfalso
        have : z = ⟨b5, hb5⟩ := Subtype.ext h2
        rw [this, hc3_b5] at hzc
        have := congrArg Fin.val hzc; simp at this; omega
    have hmem_5 : ∀ z : ↑T, c3 z = 5 → z.1 = a5 ∨ z.1 = b5 := by
      intro z hz5
      rcases hL3_eq z.1 z.2 with ⟨c', hc'⟩ | h1 | h2
      · exfalso
        have hz' : c3 z = c'.castSucc := by
          rcases hc' with h1 | h2
          · have : z = ⟨s c', (hsb c').1⟩ := Subtype.ext h1; rw [this]; exact hc3_s c'
          · have : z = ⟨b c', (hsb c').2.2.1⟩ := Subtype.ext h2; rw [this]; exact hc3_b c'
        rw [hz'] at hz5
        have := congrArg Fin.val hz5; simp at this; omega
      · exact Or.inl h1
      · exact Or.inr h2
    by_cases hx5 : c3 x = 5
    · have hy5 : c3 y = 5 := hEq.symm.trans hx5
      rcases hmem_5 x hx5 with hx1 | hx2 <;> rcases hmem_5 y hy5 with hy1 | hy2
      · exact hxy (Subtype.ext (hx1.trans hy1.symm))
      · obtain ⟨u, hu⟩ := hinter; exact disjoint_left.mp hd5ab (hx1 ▸ (mem_inter.mp hu).1) (hy2 ▸ (mem_inter.mp hu).2)
      · obtain ⟨u, hu⟩ := hinter; exact disjoint_left.mp hd5ab (hy1 ▸ (mem_inter.mp hu).2) (hx2 ▸ (mem_inter.mp hu).1)
      · exact hxy (Subtype.ext (hx2.trans hy2.symm))
    · have hlt : (c3 x).1 < 5 := by have := (c3 x).2; by_contra h; exact hx5 (Fin.ext (by omega))
      let c : Fin 5 := ⟨(c3 x).1, hlt⟩
      have hxc : c3 x = c.castSucc := Fin.ext rfl
      have hyc : c3 y = c.castSucc := hEq.symm.trans hxc
      rcases hmem_pair x c hxc with hx1 | hx2 <;> rcases hmem_pair y c hyc with hy1 | hy2
      · exact hxy (Subtype.ext (hx1.trans hy1.symm))
      · obtain ⟨u, hu⟩ := hinter; exact disjoint_left.mp (hsb c).2.2.2.1 (hx1 ▸ (mem_inter.mp hu).1) (hy2 ▸ (mem_inter.mp hu).2)
      · obtain ⟨u, hu⟩ := hinter; exact disjoint_left.mp (hsb c).2.2.2.1 (hy1 ▸ (mem_inter.mp hu).2) (hx2 ▸ (mem_inter.mp hu).1)
      · exact hxy (Subtype.ext (hx2.trans hy2.symm))
  exact {
    L := L, hsize := fun e he => (hsz e he).1, hlin := hlin, hcov := hcov, hb3 := fun e he => (hsz e he).2,
    hL12 := hL12, hd5 := hd5, v0 := v0, c3 := c3, hc3_prop := hc3_prop,
    sOf := s, bOf := b, b5a := a5, b5b := b5,
    hsOf_mem := fun c => (hsb c).1, hbOf_mem := fun c => (hsb c).2.2.1,
    hb5a_mem := ha5, hb5b_mem := hb5,
    hsOf_v0 := fun c => (hsb c).2.1, hbOf_nv0 := hb_nv0, hb5a_nv0 := hva5, hb5b_nv0 := hvb5,
    hsOf_col := hc3_s, hbOf_col := hc3_b, hb5a_col := hc3_a5, hb5b_col := hc3_b5,
    hb5_ne := hab_ne, hL3_eq := hL3_eq
  }


lemma isWeakM5_iff_raw (ctx : Bal6Ctx) {t : Finset (Fin 13)} {M : Finset (Finset (Fin 13))} {v : Fin 13} {c : Fin 5} :
    ctx.isWeakM5 t M v c ↔
      v ∉ ctx.U5 c ∧ (v ∈ ctx.Vstar → v ∉ t) ∧
      (∀ w ∈ (ctx.U5 c).erase ctx.v0, w ≠ v → ¬ ∃ e ∈ ctx.L3, v ∈ e ∧ w ∈ e) ∧
      ¬ ∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (ctx.U5 c) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun w hw hne ⟨e, he, hve, hwe⟩ => h3 ⟨w, mem_inter.mpr ⟨hw, mem_filter.mpr ⟨mem_univ _, hne, e, he, hve, hwe⟩⟩⟩, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun ⟨w, hw⟩ => ?_, h4⟩
    have hwU := (mem_inter.mp hw).1
    obtain ⟨hne, e, he, hve, hwe⟩ := (mem_filter.mp (mem_inter.mp hw).2).2
    exact h3 w hwU hne ⟨e, he, hve, hwe⟩

end E19H1BalK6

open Finset Function E19H1BalK6 E19H1BalK6.Bal6Ctx
open scoped Classical

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro L v0 s b a5 b5 _E _P _T _d _U _VS _O _W _A _dis
    hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
    t M S F cl _K _sc _V _nd _wk
    _hOA hMK hMdis hMmax hScard hF3 hcl_nF hFprop hP3
  let ctx := mkBal6Ctx L v0 s b a5 b5 hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
  have hScard : ∀ v, (S v).card = ctx.need5 t M v := hScard
  have hM5 : ctx.IsK5Matching M := ⟨hMK, hMdis⟩
  have hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M :=
    fun M' hM' => hMmax M' hM'.1 hM'.2
  have hv_act : ∀ c ∈ F, ∀ v, c ∈ S v → v ∈ ctx.Act ∧ 1 ≤ ctx.need5 t M v ∧ ctx.d3 v ≤ 2 := fun c _ v hv => by
    have hn1 : 1 ≤ ctx.need5 t M v := by rw [← hScard v]; exact card_pos.mpr ⟨c, hv⟩
    have hvA : v ∈ ctx.Act := by by_contra h; have : ctx.need5 t M v = 0 := (by simp [need5, h]); omega
    exact ⟨hvA, hn1, (mem_filter.mp hvA).2⟩
  have hA_in_U4 : ∀ ca ∈ F, ∀ na ∈ F, ca ≠ na →
      ∃ za pa qa : Fin 13, za ≠ pa ∧ za ≠ qa ∧ pa ≠ qa ∧
        univ.filter (ca ∈ S ·) = {za, pa, qa} ∧ za ∈ univ.filter (na ∈ S ·) ∧
        pa ∉ ctx.U5 na ∧ qa ∉ ctx.U5 na ∧
        za ∈ ctx.U5 cl ∧ pa ∈ ctx.U5 cl ∧ qa ∈ ctx.U5 cl ∧
        (ctx.U5 na \ ctx.U5 ca).card = 2 ∧
        (∀ y : Fin 13, y ≠ za → y ∉ ctx.U5 na \ ctx.U5 ca → ({pa, y} : Finset (Fin 13)) ∉ (((ctx.L \ M).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 ca))) ∧
        (∀ y : Fin 13, y ≠ za → y ∉ ctx.U5 na \ ctx.U5 ca → ({qa, y} : Finset (Fin 13)) ∉ (((ctx.L \ M).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 ca))) := by
    intro ca hca na hna hne
    obtain ⟨za, hza_ca, hza_na, pa, qa, hzp, hzq, hpq, hAeq, hpq_nE, hp_nX, hq_nX, hX2, hy_nE⟩ := hP3 ca hca na hna hne
    have hpa_in : pa ∈ univ.filter (ca ∈ S ·) := hAeq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
    have hqa_in : qa ∈ univ.filter (ca ∈ S ·) := hAeq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    have hpa_ca : ca ∈ S pa := (mem_filter.mp hpa_in).2
    have hqa_ca : ca ∈ S qa := (mem_filter.mp hqa_in).2
    have hzw_ca := (isWeakM5_iff_raw ctx).mpr ((hFprop ca hca).2 za hza_ca).1
    have hpw_ca := (isWeakM5_iff_raw ctx).mpr ((hFprop ca hca).2 pa hpa_ca).1
    have hqw_ca := (isWeakM5_iff_raw ctx).mpr ((hFprop ca hca).2 qa hqa_ca).1
    have hzw_na := (isWeakM5_iff_raw ctx).mpr ((hFprop na hna).2 za hza_na).1
    have hzr1 : za ∈ ctx.U5 cl ∨ ctx.isWeakM5 t M za cl := ((hFprop ca hca).2 za hza_ca).2.2.elim Or.inl (fun h => Or.inr ((isWeakM5_iff_raw ctx).mpr h))
    have hpr1 : pa ∈ ctx.U5 cl ∨ ctx.isWeakM5 t M pa cl := ((hFprop ca hca).2 pa hpa_ca).2.2.elim Or.inl (fun h => Or.inr ((isWeakM5_iff_raw ctx).mpr h))
    have hqr1 : qa ∈ ctx.U5 cl ∨ ctx.isWeakM5 t M qa cl := ((hFprop ca hca).2 qa hqa_ca).2.2.elim Or.inl (fun h => Or.inr ((isWeakM5_iff_raw ctx).mpr h))
    have hca_l : ca ≠ cl := fun h => hcl_nF (h ▸ hca)
    have hna_l : na ≠ cl := fun h => hcl_nF (h ▸ hna)
    have hpq_U4 := ctx.P3_forces_pq_in_U4 hM5 hmax hne hca_l hna_l hzp hzq hpq
      hzw_ca hzw_na hpw_ca hqw_ca hzr1 hpr1 hqr1 hX2 hp_nX hq_nX hpq_nE
      (fun y h1 h2 => (hy_nE y h1 h2).1) (fun y h1 h2 => (hy_nE y h1 h2).2)
    have hp_nUna : pa ∉ ctx.U5 na := fun h => hp_nX (mem_sdiff.mpr ⟨h, hpw_ca.1⟩)
    have hq_nUna : qa ∉ ctx.U5 na := fun h => hq_nX (mem_sdiff.mpr ⟨h, hqw_ca.1⟩)
    have hz_U4 : za ∈ ctx.U5 cl := by
      by_contra hn
      exact ctx.P3_forces_z_in_U4 hM5 hmax hne hca_l hna_l hzp hzq hpq
        (hv_act ca hca pa hpa_ca).2.2 (hv_act ca hca qa hqa_ca).2.2
        hzw_ca hpw_ca hqw_ca hzw_na hp_nUna hq_nUna hpq_U4.1 hpq_U4.2 (hzr1.resolve_left hn) hX2
        (fun y h1 h2 => (hy_nE y h1 h2).1) (fun y h1 h2 => (hy_nE y h1 h2).2)
    exact ⟨za, pa, qa, hzp, hzq, hpq, hAeq, mem_filter.mpr ⟨mem_univ _, hza_na⟩, hp_nUna, hq_nUna,
      hz_U4, hpq_U4.1, hpq_U4.2, hX2, fun y h1 h2 => (hy_nE y h1 h2).1, fun y h1 h2 => (hy_nE y h1 h2).2⟩
  obtain ⟨c0, hc0F⟩ := card_pos.mp (by omega : 0 < F.card)
  obtain ⟨c1, hc1_er⟩ := card_pos.mp (by rw [card_erase_of_mem hc0F]; omega : 0 < (F.erase c0).card)
  have hc01 : c0 ≠ c1 := (mem_erase.mp hc1_er).1.symm
  have hc1F : c1 ∈ F := (mem_erase.mp hc1_er).2
  obtain ⟨c2, hc2_er⟩ := card_pos.mp (by rw [card_erase_of_mem hc1_er, card_erase_of_mem hc0F]; omega : 0 < ((F.erase c0).erase c1).card)
  have hc12 : c1 ≠ c2 := (mem_erase.mp hc2_er).1.symm
  have hc02 : c0 ≠ c2 := (mem_erase.mp (mem_erase.mp hc2_er).2).1.symm
  have hc2F : c2 ∈ F := (mem_erase.mp (mem_erase.mp hc2_er).2).2
  have hc0l : c0 ≠ cl := fun h => hcl_nF (h ▸ hc0F)
  have hc1l : c1 ≠ cl := fun h => hcl_nF (h ▸ hc1F)
  have hc2l : c2 ≠ cl := fun h => hcl_nF (h ▸ hc2F)
  obtain ⟨z0, p0, q0, hz0p0, hz0q0, hp0q0, hA0_eq, hz0_1, hp0_nU1, hq0_nU1,
    hz0_U4, hp0_U4, hq0_U4, hX01_2, hp0_nE, hq0_nE⟩ := hA_in_U4 c0 hc0F c1 hc1F hc01
  obtain ⟨z2, p2, q2, _, _, _, hA2_eq, _, _, _,
    hz2_U4, hp2_U4, hq2_U4, _, _, _⟩ := hA_in_U4 c2 hc2F c1 hc1F hc12.symm
  have hz0_in0 : z0 ∈ univ.filter (c0 ∈ S ·) := hA0_eq.symm ▸ mem_insert_self _ _
  have hp0_in0 : p0 ∈ univ.filter (c0 ∈ S ·) := hA0_eq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
  have hq0_in0 : q0 ∈ univ.filter (c0 ∈ S ·) := hA0_eq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have hA2_sub : univ.filter (c2 ∈ S ·) ⊆ (ctx.U5 cl).erase ctx.v0 := fun v hv => by
    have hv0 : v ≠ ctx.v0 := fun h => ((isWeakM5_iff_raw ctx).mpr ((hFprop c2 hc2F).2 v (mem_filter.mp hv).2).1).1 (h ▸ ctx.v0_mem_U5 c2)
    rw [hA2_eq] at hv
    rcases mem_insert.mp hv with rfl | hv1
    · exact mem_erase.mpr ⟨hv0, hz2_U4⟩
    · rcases mem_insert.mp hv1 with rfl | hv2
      · exact mem_erase.mpr ⟨hv0, hp2_U4⟩
      · have hveq : v = q2 := mem_singleton.mp hv2; subst hveq; exact mem_erase.mpr ⟨hv0, hq2_U4⟩
  exact ctx.P3_no_3_weak_in_U4 hM5 hc01 hc02 hc12 hc0l hc1l hc2l
    hz0p0 hz0q0 hp0q0 (hv_act c0 hc0F p0 (mem_filter.mp hp0_in0).2).2.2 (hv_act c0 hc0F q0 (mem_filter.mp hq0_in0).2).2.2
    ((isWeakM5_iff_raw ctx).mpr ((hFprop c0 hc0F).2 z0 (mem_filter.mp hz0_in0).2).1)
    ((isWeakM5_iff_raw ctx).mpr ((hFprop c0 hc0F).2 p0 (mem_filter.mp hp0_in0).2).1)
    ((isWeakM5_iff_raw ctx).mpr ((hFprop c0 hc0F).2 q0 (mem_filter.mp hq0_in0).2).1)
    ((isWeakM5_iff_raw ctx).mpr ((hFprop c1 hc1F).2 z0 (mem_filter.mp hz0_1).2).1)
    hp0_nU1 hq0_nU1 hz0_U4 hp0_U4 hq0_U4 hX01_2 hp0_nE hq0_nE
    hA2_sub (hFprop c2 hc2F).1 (fun v hv => (isWeakM5_iff_raw ctx).mpr ((hFprop c2 hc2F).2 v (mem_filter.mp hv).2).1)
