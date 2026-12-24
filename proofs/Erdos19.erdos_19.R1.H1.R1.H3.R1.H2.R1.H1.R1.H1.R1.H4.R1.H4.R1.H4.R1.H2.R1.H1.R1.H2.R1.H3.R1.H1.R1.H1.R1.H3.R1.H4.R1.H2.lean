import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
import Mathlib

/-! Proof of Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2. -/

namespace E19H1BalK6

open Finset Function E19BatchAEngine E19H1Infra E19H1Closers1
open scoped Classical

lemma avail_lb_of_N3_inter (L : Finset (Finset (Fin 13)))
   (hsize : ∀ a ∈ L, 2 <= a.card)
   (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b -> (a ∩ b).card <= 1)
   (hcov : ∀ i j : Fin 13, i ≠ j -> ∃ e ∈ L, i ∈ e /\ j ∈ e)
   (hb3 : ∀ b ∈ L, b.card <= 3)
   (Sc : Finset (Fin 13)) (v : Fin 13) (hvnotSc : v ∉ Sc) :
   let L3 := L.filter fun b => 3 <= b.card
   let N3v := univ.filter fun w : Fin 13 => w ≠ v /\ ∃ b ∈ L3, v ∈ b /\ w ∈ b
   12 - 2 * (L3.filter fun b => v ∈ b).card - (Sc \ N3v).card <=
     ((L.filter fun e => e.card = 2 /\ v ∈ e).filter fun e => Disjoint e Sc).card := by
 intro L3 N3v
 let Ev := L.filter fun e => e.card = 2 /\ v ∈ e
 have h12 := deg_eq_12_n4_zero L hsize hlin hcov hb3 v
 have hEv_card : Ev.card + 2 * (L3.filter fun b => v ∈ b).card = 12 := h12
 let Ebad := Ev.filter fun e => ¬ Disjoint e Sc
 have hsplit : (Ev.filter fun e => Disjoint e Sc).card + Ebad.card = Ev.card :=
   card_filter_add_card_filter_not _
 have hbad_le : Ebad.card <= (Sc \ N3v).card := by
   have hmap : ∀ e ∈ Ebad, ∃ w ∈ Sc \ N3v, e = {v, w} := by
     intro e he
     have heEv : e ∈ Ev := (mem_filter.mp he).1
     obtain ⟨w, hwe, hwSc⟩ := not_disjoint_iff.mp (mem_filter.mp he).2
     have hwne_v : w ≠ v := fun h => hvnotSc (h ▸ hwSc)
     have he_eq : e = {v, w} := (eq_of_subset_of_card_le
       (insert_subset (mem_filter.mp heEv).2.2 (singleton_subset_iff.mpr hwe))
       (by rw [card_pair hwne_v.symm, (mem_filter.mp heEv).2.1])).symm
     have hw_nN3 : w ∉ N3v := fun hwN => by
       obtain ⟨_, b, hbL3, hvb, hwb⟩ := (mem_filter.mp hwN).2
       have hene : e ≠ b := fun h => by
         have h2 := (mem_filter.mp heEv).2.1
         have h3 := (mem_filter.mp hbL3).2
         rw [h] at h2; omega
       have hsub : ({v, w} : (Finset (Fin 13))) ⊆ e ∩ b :=
         insert_subset (mem_inter.mpr ⟨(mem_filter.mp heEv).2.2, hvb⟩)
           (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwe, hwb⟩))
       have hle := (card_le_card hsub).trans (hlin e (mem_filter.mp heEv).1 b (mem_filter.mp hbL3).1 hene)
       rw [card_pair hwne_v.symm] at hle; omega
     exact ⟨w, mem_sdiff.mpr ⟨hwSc, hw_nN3⟩, he_eq⟩
   refine card_le_card_of_injOn (fun e => if h : e ∈ Ebad then (hmap e h).choose else v)
     (fun e he => by
       have he' : e ∈ Ebad := mem_coe.mp he
       dsimp only; rw [dif_pos he']; exact mem_coe.mpr (hmap e he').choose_spec.1)
     (fun e1 h1 e2 h2 heq => by
       have h1' : e1 ∈ Ebad := mem_coe.mp h1
       have h2' : e2 ∈ Ebad := mem_coe.mp h2
       dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
       rw [(hmap e1 h1').choose_spec.2, (hmap e2 h2').choose_spec.2, heq])
 change 12 - 2 * (L3.filter fun b => v ∈ b).card - (Sc \ N3v).card <=
   (Ev.filter fun e => Disjoint e Sc).card
 omega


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


lemma avail_M5_bounds (ctx : Bal6Ctx) {tight2 : Finset (Fin 13)} {M : Finset (Finset (Fin 13))}
    (hOA : ctx.Out ∩ ctx.Act ⊆ tight2) (hM : ctx.IsK5Matching M)
    {v : Fin 13} (hvA : v ∈ ctx.Act) {c : Fin 5} (hvnc : v ∉ ctx.U5 c) :
    let avail := (((ctx.L \ M).filter fun e => e.card = 2 ∧ v ∈ e).filter
      fun e => Disjoint e (ctx.U5 c)).card
    ctx.need5 tight2 M v + 1 ≤ avail ∧
    (¬ ctx.isWeakM5 tight2 M v c → ctx.need5 tight2 M v + 2 ≤ avail) := by
  intro avail
  have hv0 : v ≠ ctx.v0 := fun h => hvnc (h ▸ ctx.v0_mem_U5 c)
  have hlb0 := avail_lb_of_N3_inter ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb3 (ctx.U5 c) v hvnc
  dsimp only at hlb0
  let E0 := (ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (ctx.U5 c)
  let EM := E0 ∩ M
  have hav_eq : avail = (E0 \ M).card := by
    dsimp only [avail]; congr 1; ext e; simp [E0, and_assoc, and_left_comm, and_comm]
  have hsplit : (E0 \ M).card + EM.card = E0.card := card_sdiff_add_card_inter E0 M
  -- EM has card ≤ 1 (M is a matching), and = 0 if v ∉ VM or if v's M-edge hits U5 c.
  have hEM_le1 : EM.card ≤ 1 := card_le_one.mpr fun e1 h1 e2 h2 => by
    by_contra hne
    have hdisj := hM.2 e1 (mem_inter.mp h1).2 e2 (mem_inter.mp h2).2 hne
    exact disjoint_left.mp hdisj (mem_filter.mp (mem_filter.mp (mem_inter.mp h1).1).1).2.2
      (mem_filter.mp (mem_filter.mp (mem_inter.mp h2).1).1).2.2
  have hEM_zero_of_nvM : v ∉ M.biUnion id → EM.card = 0 := fun hnvM => by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro e he
    exact hnvM (mem_biUnion.mpr ⟨e, (mem_inter.mp he).2,
      (mem_filter.mp (mem_filter.mp (mem_inter.mp he).1).1).2.2⟩)
  have hEM_zero_of_hit : (∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (ctx.U5 c)) → EM.card = 0 := by
    rintro ⟨e0, he0M, hve0, hhit⟩
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro e he
    have heM : e ∈ M := (mem_inter.mp he).2
    have hve : v ∈ e := (mem_filter.mp (mem_filter.mp (mem_inter.mp he).1).1).2.2
    have he_eq : e = e0 := by
      by_contra hne
      exact disjoint_left.mp (hM.2 e heM e0 he0M hne) hve hve0
    exact hhit (he_eq ▸ (mem_filter.mp (mem_inter.mp he).1).2)
  have hEM_le_m5 : EM.card ≤ if v ∈ M.biUnion id then 1 else 0 := by
    by_cases hvM : v ∈ M.biUnion id
    · rw [if_pos hvM]; exact hEM_le1
    · rw [if_neg hvM, hEM_zero_of_nvM hvM]
  -- Card of U5 c \ N3 v:
  have hU_sd : (ctx.U5 c \ ctx.N3 v).card + (ctx.U5 c ∩ ctx.N3 v).card = 6 := by
    rw [card_sdiff_add_card_inter, ctx.card_U5 c]
  have hv0_mem_U : ctx.v0 ∈ ctx.U5 c := ctx.v0_mem_U5 c
  have hN3_split : (ctx.U5 c ∩ ctx.N3 v).card =
      (((ctx.U5 c).erase ctx.v0) ∩ ctx.N3 v).card + (if ctx.v0 ∈ ctx.N3 v then 1 else 0) := by
    by_cases hv0N : ctx.v0 ∈ ctx.N3 v
    · rw [if_pos hv0N]
      have hmem : ctx.v0 ∈ ctx.U5 c ∩ ctx.N3 v := mem_inter.mpr ⟨hv0_mem_U, hv0N⟩
      have heq : (ctx.U5 c ∩ ctx.N3 v).erase ctx.v0 = (ctx.U5 c).erase ctx.v0 ∩ ctx.N3 v := by
        ext x; simp [and_assoc]
      have h := card_erase_add_one hmem
      rw [heq] at h; omega
    · rw [if_neg hv0N, add_zero]
      congr 1; ext x; simp only [mem_inter, mem_erase]
      constructor
      · rintro ⟨hxU, hxN⟩; exact ⟨⟨fun h => hv0N (h ▸ hxN), hxU⟩, hxN⟩
      · rintro ⟨⟨_, hxU⟩, hxN⟩; exact ⟨hxU, hxN⟩
  have hE0_lb : 12 - 2 * ctx.d3 v - (ctx.U5 c \ ctx.N3 v).card ≤ E0.card := hlb0
  have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
  by_cases hV : v ∈ ctx.Vstar
  · -- v0 ∈ N3 v
    have hv0N : ctx.v0 ∈ ctx.N3 v := by
      obtain ⟨c0, _, hvc0⟩ := mem_biUnion.mp hV
      exact mem_filter.mpr ⟨mem_univ _, hv0.symm, ctx.sOf c0, ctx.hsOf_mem c0,
        (mem_erase.mp hvc0).2, ctx.hsOf_v0 c0⟩
    rw [if_pos hv0N] at hN3_split
    constructor
    · simp only [need5, if_pos hvA]
      split_ifs at hEM_le_m5 ⊢ <;> omega
    · intro hnW
      have hor : v ∈ tight2 ∨ (((ctx.U5 c).erase ctx.v0) ∩ ctx.N3 v).Nonempty ∨
          (∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (ctx.U5 c)) := by
        by_contra h
        exact hnW ⟨hvnc, fun _ hv => h (Or.inl hv), fun hne => h (Or.inr (Or.inl hne)),
          fun hm => h (Or.inr (Or.inr hm))⟩
      rcases hor with hvt | hN3ne | hMhit
      · simp only [need5, if_pos hvA, if_pos hvt]; split_ifs at hEM_le_m5 ⊢ <;> omega
      · have hpos : 1 ≤ (((ctx.U5 c).erase ctx.v0) ∩ ctx.N3 v).card := card_pos.mpr hN3ne
        simp only [need5, if_pos hvA]; split_ifs at hEM_le_m5 ⊢ <;> omega
      · have hEM0 := hEM_zero_of_hit hMhit
        obtain ⟨e, heM, hve, _⟩ := hMhit
        have hvM : v ∈ M.biUnion id := mem_biUnion.mpr ⟨e, heM, hve⟩
        simp only [need5, if_pos hvA, if_pos hvM]; split_ifs <;> omega
  · -- v ∈ Out, so v ∈ tight2!
    have hvO : v ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hV⟩
    have hvt : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
    constructor
    · simp only [need5, if_pos hvA, if_pos hvt]; omega
    · intro hnW
      have hor : (((ctx.U5 c).erase ctx.v0) ∩ ctx.N3 v).Nonempty ∨
          (∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (ctx.U5 c)) := by
        by_contra h
        exact hnW ⟨hvnc, fun hV' => absurd hV' hV, fun hne => h (Or.inl hne),
          fun hm => h (Or.inr hm)⟩
      rcases hor with hN3ne | hMhit
      · have hpos : 1 ≤ (((ctx.U5 c).erase ctx.v0) ∩ ctx.N3 v).card := card_pos.mpr hN3ne
        simp only [need5, if_pos hvA, if_pos hvt]; omega
      · have hEM0 := hEM_zero_of_hit hMhit
        obtain ⟨e, heM, hve, _⟩ := hMhit
        have hvM : v ∈ M.biUnion id := mem_biUnion.mpr ⟨e, heM, hve⟩
        simp only [need5, if_pos hvA, if_pos hvt, if_pos hvM]; omega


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


lemma exists_star_partner (ctx : Bal6Ctx) {c : Fin 5} {v : Fin 13}
    (hv : v ∈ (ctx.sOf c).erase ctx.v0) :
    ∃ u : Fin 13, u ∈ (ctx.sOf c).erase ctx.v0 ∧ u ≠ v ∧ u ∈ ctx.N3 v ∧
      (ctx.sOf c).erase ctx.v0 = {v, u} := by
  have hcard : ((ctx.sOf c).erase ctx.v0).card = 2 := by
    rw [card_erase_of_mem (ctx.hsOf_v0 c), ctx.card3 (ctx.hsOf_mem c)]
  have hcard1 : (((ctx.sOf c).erase ctx.v0).erase v).card = 1 := by
    rw [card_erase_of_mem hv, hcard]
  obtain ⟨u, hu_eq⟩ := card_eq_one.mp hcard1
  have hu_mem : u ∈ ((ctx.sOf c).erase ctx.v0).erase v := hu_eq ▸ mem_singleton_self u
  have huv : u ≠ v := (mem_erase.mp hu_mem).1
  have hus : u ∈ (ctx.sOf c).erase ctx.v0 := mem_of_mem_erase hu_mem
  have huN3 : u ∈ ctx.N3 v :=
    mem_filter.mpr ⟨mem_univ _, huv, ctx.sOf c, ctx.hsOf_mem c, mem_of_mem_erase hv, mem_of_mem_erase hus⟩
  refine ⟨u, hus, huv, huN3, ?_⟩
  ext x; simp only [mem_insert, mem_singleton]
  constructor
  · intro hx
    by_cases hxv : x = v
    · exact Or.inl hxv
    · right; exact mem_singleton.mp (hu_eq ▸ mem_erase.mpr ⟨hxv, hx⟩)
  · rintro (rfl | rfl)
    · exact hv
    · exact hus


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


lemma Vstar_d3_eq_2_triples (ctx : Bal6Ctx) {v : Fin 13} (hvV : v ∈ ctx.Vstar) (hd2 : ctx.d3 v = 2) :
    ∃ (cv : Fin 5) (sv : Fin 13) (tv : Finset (Fin 13)),
      v ∈ (ctx.sOf cv).erase ctx.v0 ∧ sv ∈ (ctx.sOf cv).erase ctx.v0 ∧ sv ≠ v ∧
      (ctx.sOf cv).erase ctx.v0 = {v, sv} ∧
      tv ∈ ctx.L3 ∧ v ∈ tv ∧ ctx.v0 ∉ tv ∧ sv ∉ tv ∧
      (∀ b ∈ ctx.L3, v ∈ b → b = ctx.sOf cv ∨ b = tv) ∧
      (ctx.N3 v).erase ctx.v0 = insert sv (tv.erase v) := by
  obtain ⟨cv, _, hvsc⟩ := mem_biUnion.mp hvV
  obtain ⟨sv, hsv_in, hsv_ne, _, hs_eq⟩ := ctx.exists_star_partner hvsc
  have hsc_in : ctx.sOf cv ∈ ctx.L3.filter (fun b => v ∈ b) :=
    mem_filter.mpr ⟨ctx.hsOf_mem cv, (mem_erase.mp hvsc).2⟩
  have h1 : ((ctx.L3.filter fun b => v ∈ b).erase (ctx.sOf cv)).card = 1 := by
    rw [card_erase_of_mem hsc_in]; change ctx.d3 v - 1 = 1; omega
  obtain ⟨tv, htv_eq⟩ := card_eq_one.mp h1
  have htv_er : tv ∈ (ctx.L3.filter fun b => v ∈ b).erase (ctx.sOf cv) :=
    htv_eq.symm ▸ mem_singleton_self tv
  have htv_ne : tv ≠ ctx.sOf cv := (mem_erase.mp htv_er).1
  have htvL : tv ∈ ctx.L3 := (mem_filter.mp (mem_erase.mp htv_er).2).1
  have hvtv : v ∈ tv := (mem_filter.mp (mem_erase.mp htv_er).2).2
  have htv_nv0 : ctx.v0 ∉ tv := by
    intro hv0t
    rcases ctx.hL3_eq tv htvL with ⟨c', rfl | rfl⟩ | rfl | rfl
    · have hceq : c' = cv := by
        by_contra hne
        exact disjoint_left.mp (ctx.star_disj hne)
          (mem_erase.mpr ⟨(mem_erase.mp hvsc).1, hvtv⟩) hvsc
      exact htv_ne (hceq ▸ rfl)
    · exact ctx.hbOf_nv0 c' hv0t
    · exact ctx.hb5a_nv0 hv0t
    · exact ctx.hb5b_nv0 hv0t
  have hsv_ntv : sv ∉ tv := by
    intro hsvt
    have hsub : ({v, sv} : Finset (Fin 13)) ⊆ ctx.sOf cv ∩ tv := fun u hu => by
      rcases mem_insert.mp hu with rfl | hu
      · exact mem_inter.mpr ⟨(mem_erase.mp hvsc).2, hvtv⟩
      · rw [mem_singleton.mp hu]; exact mem_inter.mpr ⟨(mem_erase.mp hsv_in).2, hsvt⟩
    have hle := (by rw [card_pair hsv_ne.symm] : 2 ≤ ({v, sv} : Finset (Fin 13)).card).trans
      ((card_le_card hsub).trans (ctx.hlin3 (ctx.hsOf_mem cv) htvL htv_ne.symm))
    omega
  have hall : ∀ b ∈ ctx.L3, v ∈ b → b = ctx.sOf cv ∨ b = tv := fun b hbL hvb => by
    by_cases hbs : b = ctx.sOf cv
    · exact Or.inl hbs
    · have : b ∈ (ctx.L3.filter fun b => v ∈ b).erase (ctx.sOf cv) :=
        mem_erase.mpr ⟨hbs, mem_filter.mpr ⟨hbL, hvb⟩⟩
      rw [htv_eq] at this; exact Or.inr (mem_singleton.mp this)
  have hN3_er : (ctx.N3 v).erase ctx.v0 = insert sv (tv.erase v) := by
    ext x; simp only [mem_erase, N3, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨hx0, hxv, b, hbL, hvb, hxb⟩
      rcases hall b (mem_filter.mpr hbL) hvb with rfl | rfl
      · have hx_in : x ∈ (ctx.sOf cv).erase ctx.v0 := mem_erase.mpr ⟨hx0, hxb⟩
        rw [hs_eq] at hx_in
        rcases mem_insert.mp hx_in with rfl | hx_in
        · exact absurd rfl hxv
        · exact Or.inl (mem_singleton.mp hx_in)
      · exact Or.inr ⟨hxv, hxb⟩
    · rintro (rfl | ⟨hxv, hxt⟩)
      · exact ⟨(mem_erase.mp hsv_in).1, hsv_ne, ctx.sOf cv, mem_filter.mp (ctx.hsOf_mem cv), (mem_erase.mp hvsc).2,
          (mem_erase.mp hsv_in).2⟩
      · exact ⟨fun h => htv_nv0 (h ▸ hxt), hxv, tv, mem_filter.mp htvL, hvtv, hxt⟩
  exact ⟨cv, sv, tv, hvsc, hsv_in, hsv_ne, hs_eq, htvL, hvtv, htv_nv0, hsv_ntv, hall, hN3_er⟩

set_option maxHeartbeats 800000 in


lemma bOf_need5_le_2 (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (hM5 : ctx.IsK5Matching M5)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M5)
    (c : Fin 5) {v : Fin 13} (hv : v ∈ ctx.bOf c) :
    ctx.need5 tight2 M5 v ≤ 2 := by
  by_cases hvA : v ∈ ctx.Act
  · have hv0 : v ≠ ctx.v0 := fun h => ctx.hbOf_nv0 c (h ▸ hv)
    have hZM := ctx.Z_subset_VM5 hM5 hmax
    by_cases hvV : v ∈ ctx.Vstar
    · obtain ⟨k, _, hvk⟩ := mem_biUnion.mp hvV
      have hne : ctx.sOf k ≠ ctx.bOf c := fun h => ctx.hbOf_nv0 c (h ▸ ctx.hsOf_v0 k)
      have h2sub : ({ctx.sOf k, ctx.bOf c} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => v ∈ b := by
        intro b hb; rcases mem_insert.mp hb with rfl | hb
        · exact mem_filter.mpr ⟨ctx.hsOf_mem k, (mem_erase.mp hvk).2⟩
        · rw [mem_singleton.mp hb]; exact mem_filter.mpr ⟨ctx.hbOf_mem c, hv⟩
      have hd2 : 2 ≤ ctx.d3 v := by
        have := card_le_card h2sub; rw [card_pair hne] at this; exact this
      simp only [need5, if_pos hvA]; omega
    · have hvO : v ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hvV⟩
      have hvt2 : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
      have hd1 : 1 ≤ ctx.d3 v := card_pos.mpr ⟨ctx.bOf c, mem_filter.mpr ⟨ctx.hbOf_mem c, hv⟩⟩
      by_cases hd2 : 2 ≤ ctx.d3 v
      · simp only [need5, if_pos hvA, if_pos hvt2]; omega
      · have hd1_eq : ctx.d3 v = 1 := by omega
        have hvnUl : v ∉ ctx.Ulast := fun hU => by
          rcases mem_union.mp hU with ha | hb
          · have hne : ctx.bOf c ≠ ctx.b5a := fun h => by
              have h1 := ctx.hbOf_col c; have h2 := ctx.hb5a_col
              have heq : (⟨ctx.bOf c, ctx.hbOf_mem c⟩ : ↑ctx.L3) = ⟨ctx.b5a, ctx.hb5a_mem⟩ := Subtype.ext h
              rw [heq, h2] at h1; exact Fin.castSucc_ne_last c h1.symm
            have h2sub : ({ctx.bOf c, ctx.b5a} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => v ∈ b := by
              intro b hb; rcases mem_insert.mp hb with rfl | hb
              · exact mem_filter.mpr ⟨ctx.hbOf_mem c, hv⟩
              · rw [mem_singleton.mp hb]; exact mem_filter.mpr ⟨ctx.hb5a_mem, ha⟩
            have := card_le_card h2sub; rw [card_pair hne] at this; change 2 ≤ ctx.d3 v at this; omega
          · have hne : ctx.bOf c ≠ ctx.b5b := fun h => by
              have h1 := ctx.hbOf_col c; have h2 := ctx.hb5b_col
              have heq : (⟨ctx.bOf c, ctx.hbOf_mem c⟩ : ↑ctx.L3) = ⟨ctx.b5b, ctx.hb5b_mem⟩ := Subtype.ext h
              rw [heq, h2] at h1; exact Fin.castSucc_ne_last c h1.symm
            have h2sub : ({ctx.bOf c, ctx.b5b} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => v ∈ b := by
              intro b hb'; rcases mem_insert.mp hb' with rfl | hb'
              · exact mem_filter.mpr ⟨ctx.hbOf_mem c, hv⟩
              · rw [mem_singleton.mp hb']; exact mem_filter.mpr ⟨ctx.hb5b_mem, hb⟩
            have := card_le_card h2sub; rw [card_pair hne] at this; change 2 ≤ ctx.d3 v at this; omega
        have hvZ : v ∈ ctx.Z := mem_filter.mpr ⟨ctx.mem_W5'_iff.mpr ⟨hv0, hvnUl⟩, by omega⟩
        have hvM : v ∈ M5.biUnion id := hZM hvZ
        simp only [need5, if_pos hvA, if_pos hvt2, if_pos hvM, hd1_eq]; omega
  · simp [need5, hvA]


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


lemma no_P3_both_need2 (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (hM5 : ctx.IsK5Matching M5)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M5)
    {c0 c1 : Fin 5} (hc01 : c0 ≠ c1)
    {z p q : Fin 13}
    (hzp : z ≠ p) (hzq : z ≠ q) (hpq : p ≠ q)
    (hzA : z ∈ ctx.Act) (hpA : p ∈ ctx.Act) (hqA : q ∈ ctx.Act)
    (hz_n2 : 2 ≤ ctx.need5 tight2 M5 z)
    (hp_n2 : 2 ≤ ctx.need5 tight2 M5 p) (hq_n2 : 2 ≤ ctx.need5 tight2 M5 q)
    (hzw0 : ctx.isWeakM5 tight2 M5 z c0) (hzw1 : ctx.isWeakM5 tight2 M5 z c1)
    (hpw0 : ctx.isWeakM5 tight2 M5 p c0) (hqw0 : ctx.isWeakM5 tight2 M5 q c0)
    (hX2 : (ctx.U5 c1 \ ctx.U5 c0).card = 2)
    (hpX : p ∉ ctx.U5 c1 \ ctx.U5 c0) (hqX : q ∉ ctx.U5 c1 \ ctx.U5 c0)
    (hpq_nE : ({p, q} : Finset (Fin 13)) ∉
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0))
    (hp_nE : ∀ y : Fin 13, y ≠ z → y ∉ ctx.U5 c1 \ ctx.U5 c0 → ({p, y} : Finset (Fin 13)) ∉
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0))
    (hq_nE : ∀ y : Fin 13, y ≠ z → y ∉ ctx.U5 c1 \ ctx.U5 c0 → ({q, y} : Finset (Fin 13)) ∉
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0)) :
    False := by
  let E0 := ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0)
  let X := ctx.U5 c1 \ ctx.U5 c0
  have hZM := ctx.Z_subset_VM5 hM5 hmax
  have hz0 : z ≠ ctx.v0 := fun h => hzw0.1 (h ▸ ctx.v0_mem_U5 c0)
  have hp0 : p ≠ ctx.v0 := fun h => hpw0.1 (h ▸ ctx.v0_mem_U5 c0)
  have hq0 : q ≠ ctx.v0 := fun h => hqw0.1 (h ▸ ctx.v0_mem_U5 c0)
  have hzX : z ∉ X := fun h => hzw1.1 (mem_sdiff.mp h).1
  have hpnU1 : p ∉ ctx.U5 c1 := fun h => hpX (mem_sdiff.mpr ⟨h, hpw0.1⟩)
  have hqnU1 : q ∉ ctx.U5 c1 := fun h => hqX (mem_sdiff.mpr ⟨h, hqw0.1⟩)
  -- avail(p, c0) ≤ 3 and avail(q, c0) ≤ 3 -> need5(p) = 2, need5(q) = 2!
  have hav_le3 : ∀ u : Fin 13, u ∈ ctx.Act → ctx.isWeakM5 tight2 M5 u c0 → 2 ≤ ctx.need5 tight2 M5 u →
      (∀ y : Fin 13, y ≠ z → y ∉ X → ({u, y} : Finset (Fin 13)) ∉ E0) →
      ctx.need5 tight2 M5 u = 2 ∧
      (u ∈ ctx.Vstar → ctx.d3 u = 2 ∧ u ∉ M5.biUnion id) ∧
      (u ∈ ctx.Out → ctx.d3 u = 1 ∧ u ∈ M5.biUnion id) := by
    intro u huA huw hun2 hno
    have hu0 : u ≠ ctx.v0 := fun h => huw.1 (h ▸ ctx.v0_mem_U5 c0)
    have hsub : (((ctx.L \ M5).filter fun e => e.card = 2 ∧ u ∈ e).filter fun e => Disjoint e (ctx.U5 c0)) ⊆
        (insert z X).image (fun y => ({u, y} : Finset (Fin 13))) := by
      intro e he
      have he1 := mem_filter.mp (mem_filter.mp he).1
      have heE0 : e ∈ E0 := mem_filter.mpr ⟨mem_filter.mpr ⟨he1.1, he1.2.1⟩, (mem_filter.mp he).2⟩
      have hue : u ∈ e := he1.2.2
      have h1 : (e.erase u).card = 1 := by rw [card_erase_of_mem hue, he1.2.1]
      obtain ⟨y, hy_eq⟩ := card_eq_one.mp h1
      have hye : y ∈ e.erase u := hy_eq.symm ▸ mem_singleton_self y
      have he_pair : e = {u, y} := by
        ext x; constructor
        · intro hx; by_cases hxu : x = u
          · subst hxu; exact mem_insert_self _ _
          · have : x ∈ e.erase u := mem_erase.mpr ⟨hxu, hx⟩
            rw [hy_eq] at this; rw [mem_singleton.mp this]; exact mem_insert_of_mem (mem_singleton_self _)
        · intro hx; rcases mem_insert.mp hx with rfl | hx
          · exact hue
          · rw [mem_singleton.mp hx]; exact (mem_erase.mp hye).2
      have hy_in : y ∈ insert z X := by
        by_contra hnot
        exact hno y (fun h => hnot (h ▸ mem_insert_self _ _))
          (fun h => hnot (mem_insert_of_mem h)) (he_pair ▸ heE0)
      exact mem_image.mpr ⟨y, hy_in, he_pair.symm⟩
    have hav_le : (((ctx.L \ M5).filter fun e => e.card = 2 ∧ u ∈ e).filter
        fun e => Disjoint e (ctx.U5 c0)).card ≤ 3 := by
      calc _ ≤ ((insert z X).image (fun y => ({u, y} : Finset (Fin 13)))).card := card_le_card hsub
        _ ≤ (insert z X).card := card_image_le
        _ = 3 := by rw [card_insert_of_notMem hzX, hX2]
    have hav_ge := (ctx.avail_M5_bounds hOA hM5 huA huw.1).1
    have hu_eq2 : ctx.need5 tight2 M5 u = 2 := by omega
    refine ⟨hu_eq2, fun huV => ?_, fun huO => ?_⟩
    · have hun_t2 : u ∉ tight2 := huw.2.1 huV
      have hd_ge1 : 1 ≤ ctx.d3 u := by
        obtain ⟨k, _, huk⟩ := mem_biUnion.mp huV
        exact card_pos.mpr ⟨ctx.sOf k, mem_filter.mpr ⟨ctx.hsOf_mem k, (mem_erase.mp huk).2⟩⟩
      have hd_le2 : ctx.d3 u ≤ 2 := (mem_filter.mp huA).2
      by_cases hd1 : ctx.d3 u = 1
      · have hunUl : u ∉ ctx.Ulast := fun hU => by
          obtain ⟨k, _, huk⟩ := mem_biUnion.mp huV
          have hne_s : ∀ b, b ∈ ({ctx.b5a, ctx.b5b} : Finset (Finset (Fin 13))) → ctx.sOf k ≠ b := fun b hb h => by
            rcases mem_insert.mp hb with rfl | hb
            · exact ctx.hb5a_nv0 (h ▸ ctx.hsOf_v0 k)
            · rw [mem_singleton.mp hb] at h; exact ctx.hb5b_nv0 (h ▸ ctx.hsOf_v0 k)
          rcases mem_union.mp hU with ha | hb
          · have h2 : ({ctx.sOf k, ctx.b5a} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => u ∈ b := by
              intro b hb'; rcases mem_insert.mp hb' with rfl | hb'
              · exact mem_filter.mpr ⟨ctx.hsOf_mem k, (mem_erase.mp huk).2⟩
              · rw [mem_singleton.mp hb']; exact mem_filter.mpr ⟨ctx.hb5a_mem, ha⟩
            have := card_le_card h2; rw [card_pair (hne_s _ (mem_insert_self _ _))] at this; change 2 ≤ ctx.d3 u at this; omega
          · have h2 : ({ctx.sOf k, ctx.b5b} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => u ∈ b := by
              intro b hb'; rcases mem_insert.mp hb' with rfl | hb'
              · exact mem_filter.mpr ⟨ctx.hsOf_mem k, (mem_erase.mp huk).2⟩
              · rw [mem_singleton.mp hb']; exact mem_filter.mpr ⟨ctx.hb5b_mem, hb⟩
            have := card_le_card h2; rw [card_pair (hne_s _ (mem_insert_of_mem (mem_singleton_self _)))] at this; change 2 ≤ ctx.d3 u at this; omega
        have huM : u ∈ M5.biUnion id := hZM (mem_filter.mpr ⟨ctx.mem_W5'_iff.mpr ⟨hu0, hunUl⟩, by omega⟩)
        simp only [need5, if_pos huA, if_neg hun_t2, if_pos huM, hd1] at hu_eq2; omega
      · have hd2 : ctx.d3 u = 2 := by omega
        have hunM : u ∉ M5.biUnion id := fun hM => by
          simp only [need5, if_pos huA, if_neg hun_t2, if_pos hM, hd2] at hu_eq2; omega
        exact ⟨hd2, hunM⟩
    · have hut2 : u ∈ tight2 := hOA (mem_inter.mpr ⟨huO, huA⟩)
      have hd_le2 : ctx.d3 u ≤ 2 := (mem_filter.mp huA).2
      simp only [need5, if_pos huA, if_pos hut2] at hu_eq2
      by_cases huM : u ∈ M5.biUnion id
      · simp only [if_pos huM] at hu_eq2; exact ⟨by omega, huM⟩
      · simp only [if_neg huM] at hu_eq2; omega
  obtain ⟨_, hp_V, hp_O⟩ := hav_le3 p hpA hpw0 hp_n2 hp_nE
  obtain ⟨_, hq_V, hq_O⟩ := hav_le3 q hqA hqw0 hq_n2 hq_nE
  -- Partition V \ (U0 ∪ U1) (size 5) into {z, p, q} ∪ R (size 2)!
  let V5 := univ \ (ctx.U5 c0 ∪ ctx.U5 c1)
  have hV5_card : V5.card = 5 := by
    have hcomp := ctx.card_compl_U5_union hc01
    have h1 : (ctx.U5 c1 \ ctx.U5 c0).card + (ctx.U5 c1 ∩ ctx.U5 c0).card = (ctx.U5 c1).card :=
      card_sdiff_add_card_inter _ _
    rw [hX2, ctx.card_U5 c1, inter_comm] at h1
    have hv0_in : ctx.v0 ∈ ctx.U5 c0 ∩ ctx.U5 c1 := mem_inter.mpr ⟨ctx.v0_mem_U5 c0, ctx.v0_mem_U5 c1⟩
    have h2 : ((ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0).card = 3 := by
      rw [card_erase_of_mem hv0_in]; omega
    dsimp only [V5]; omega
  let T3 : Finset (Fin 13) := {z, p, q}
  have hT3_sub : T3 ⊆ V5 := fun u hu => by
    simp only [T3, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hzw0.1 hzw1.1⟩
    · exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hpw0.1 hpnU1⟩
    · exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hqw0.1 hqnU1⟩
  have hT3_card : T3.card = 3 := by
    dsimp only [T3]; rw [card_insert_of_notMem (by simp [hzp, hzq]), card_pair hpq]
  let R := V5 \ T3
  have hR_card : R.card = 2 := by
    have h := card_sdiff_add_card_eq_card hT3_sub
    rw [hV5_card, hT3_card] at h; dsimp only [R]; omega
  obtain ⟨r1, r2, hr12, hReq⟩ := card_eq_two.mp hR_card
  have hr1R : r1 ∈ R := hReq.symm ▸ mem_insert_self _ _
  have hr2R : r2 ∈ R := hReq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hR_rel : ∀ u ∈ ({p, q} : Finset (Fin 13)),
      ∀ r ∈ R, r ∈ ctx.N3 u ∨ ({u, r} : Finset (Fin 13)) ∈ M5 := fun u hu r hr => by
    have hrV5 := (mem_sdiff.mp hr).1
    have hrn3 := (mem_sdiff.mp hr).2
    have hrnU0 : r ∉ ctx.U5 c0 := fun h => (mem_sdiff.mp hrV5).2 (mem_union_left _ h)
    have hrnX : r ∉ X := fun h => (mem_sdiff.mp hrV5).2 (mem_union_right _ (mem_sdiff.mp h).1)
    have hrz : r ≠ z := fun h => hrn3 (by simp [T3, h])
    rcases mem_insert.mp hu with hup | hu
    · rw [hup]
      have hur : p ≠ r := fun h => hrn3 (by simp [T3, h])
      exact ctx.not_mem_E0_imp_N3_or_M5 hur hpw0.1 hrnU0 (hp_nE r hrz hrnX)
    · rw [mem_singleton.mp hu]
      have hur : q ≠ r := fun h => hrn3 (by simp [T3, h])
      exact ctx.not_mem_E0_imp_N3_or_M5 hur hqw0.1 hrnU0 (hq_nE r hrz hrnX)
  have hpq_rel : q ∈ ctx.N3 p ∨ ({p, q} : Finset (Fin 13)) ∈ M5 :=
    ctx.not_mem_E0_imp_N3_or_M5 hpq hpw0.1 hqw0.1 hpq_nE
  have hr1_ne_p : r1 ≠ p := fun h => (mem_sdiff.mp hr1R).2 (by simp [T3, h])
  have hr2_ne_p : r2 ≠ p := fun h => (mem_sdiff.mp hr2R).2 (by simp [T3, h])
  have hr1_ne_q : r1 ≠ q := fun h => (mem_sdiff.mp hr1R).2 (by simp [T3, h])
  have hr2_ne_q : r2 ≠ q := fun h => (mem_sdiff.mp hr2R).2 (by simp [T3, h])
  have hr1_ne_z : r1 ≠ z := fun h => (mem_sdiff.mp hr1R).2 (by simp [T3, h])
  have hr2_ne_z : r2 ≠ z := fun h => (mem_sdiff.mp hr2R).2 (by simp [T3, h])
  -- Helper: if u ∈ Vstar with d3=2, u ∉ VM5, u ∈ {p, q}, then (N3 u).erase v0 = {other, r1, r2}!
  -- Helper for Case B: one in Out (d3=1, in VM5), one in Vstar (d3=2, not in VM5)!
  have close_OV : ∀ (a b : Fin 13),
      a ≠ b → a ≠ z → b ≠ z → a ≠ r1 → a ≠ r2 → b ≠ r1 → b ≠ r2 →
      a ∈ V5 → b ∈ V5 →
      a ∈ ctx.Out → b ∈ ctx.Vstar →
      ctx.d3 a = 1 → a ∈ M5.biUnion id →
      ctx.d3 b = 2 → b ∉ M5.biUnion id →
      ctx.isWeakM5 tight2 M5 a c0 → ctx.isWeakM5 tight2 M5 b c0 →
      (b ∈ ctx.N3 a ∨ ({a, b} : Finset (Fin 13)) ∈ M5) →
      (r1 ∈ ctx.N3 a ∨ ({a, r1} : Finset (Fin 13)) ∈ M5) →
      (r2 ∈ ctx.N3 a ∨ ({a, r2} : Finset (Fin 13)) ∈ M5) →
      (r1 ∈ ctx.N3 b ∨ ({b, r1} : Finset (Fin 13)) ∈ M5) →
      (r2 ∈ ctx.N3 b ∨ ({b, r2} : Finset (Fin 13)) ∈ M5) →
      False := by
    intro a b hab haz hbz har1 har2 hbr1 hbr2 haV5 hbV5 haO hbV ha_d1 haM hb_d2 hb_nM haw hbw
      hab_rel ha_r1 ha_r2 hb_r1 hb_r2
    have ha0 : a ≠ ctx.v0 := (mem_erase.mp (mem_sdiff.mp haO).1).1
    have hb0 : b ≠ ctx.v0 := fun h => hbw.1 (h ▸ ctx.v0_mem_U5 c0)
    have habN : b ∈ ctx.N3 a := hab_rel.resolve_right fun h =>
      hb_nM (mem_biUnion.mpr ⟨({a, b} : Finset (Fin 13)), h, mem_insert_of_mem (mem_singleton_self _)⟩)
    have hbr1N : r1 ∈ ctx.N3 b := hb_r1.resolve_right fun h =>
      hb_nM (mem_biUnion.mpr ⟨({b, r1} : Finset (Fin 13)), h, mem_insert_self _ _⟩)
    have hbr2N : r2 ∈ ctx.N3 b := hb_r2.resolve_right fun h =>
      hb_nM (mem_biUnion.mpr ⟨({b, r2} : Finset (Fin 13)), h, mem_insert_self _ _⟩)
    have hbaN : a ∈ ctx.N3 b := by
      obtain ⟨_, B, hBL, haB, hbB⟩ := (mem_filter.mp habN).2
      exact mem_filter.mpr ⟨mem_univ _, hab, B, hBL, hbB, haB⟩
    -- a has unique triple ta (since d3 a = 1), containing a and b (since b ∈ N3 a)!
    obtain ⟨_, ta, htaL, hata, hbta⟩ := (mem_filter.mp habN).2
    have hNa_eq : ctx.N3 a = ta.erase a := by
      ext x; simp only [N3, mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨hxa, B, hBL, haB, hxB⟩
        have hBeq : B = ta := by
          by_contra hne
          have h2 : ({B, ta} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun t => a ∈ t := by
            intro t ht; rcases mem_insert.mp ht with rfl | ht
            · exact mem_filter.mpr ⟨mem_filter.mpr hBL, haB⟩
            · rw [mem_singleton.mp ht]; exact mem_filter.mpr ⟨htaL, hata⟩
          have := card_le_card h2; rw [card_pair hne] at this
          change 2 ≤ ctx.d3 a at this; omega
        exact ⟨hxa, hBeq ▸ hxB⟩
      · rintro ⟨hxa, hxta⟩; exact ⟨hxa, ta, mem_filter.mp htaL, hata, hxta⟩
    -- a's M5-partner ma must be in {r1, r2} (since ta.erase a has size 2, containing b, so at most 1 of r1, r2)!
    have ha_one_M : ({a, r1} : Finset (Fin 13)) ∈ M5 ∧ r2 ∈ ta ∨
        ({a, r2} : Finset (Fin 13)) ∈ M5 ∧ r1 ∈ ta := by
      by_cases h1 : ({a, r1} : Finset (Fin 13)) ∈ M5
      · left
        have hr2_nM : ({a, r2} : Finset (Fin 13)) ∉ M5 := fun h2 => by
          have hne : ({a, r1} : Finset (Fin 13)) ≠ {a, r2} := fun heq => by
            have : r1 ∈ ({a, r2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp this with h' | h'
            · exact har1.symm h'
            · exact hr12 (mem_singleton.mp h')
          exact disjoint_left.mp (hM5.2 _ h1 _ h2 hne) (mem_insert_self _ _) (mem_insert_self _ _)
        have hr2N := ha_r2.resolve_right hr2_nM
        rw [hNa_eq] at hr2N
        exact ⟨h1, mem_of_mem_erase hr2N⟩
      · right
        have hr1N := ha_r1.resolve_right h1
        rw [hNa_eq] at hr1N
        have hta_eq : ta = {a, b, r1} := eq_of_subset_of_card_le
          (fun x hx => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact hata
            · exact hbta
            · exact mem_of_mem_erase hr1N)
          (by rw [card_insert_of_notMem (by simp [hab, har1]), card_pair hbr1, ctx.card3 htaL]) |>.symm
        have hr2_nN : r2 ∉ ctx.N3 a := fun hN => by
          rw [hNa_eq, hta_eq] at hN
          have := mem_of_mem_erase hN
          simp only [mem_insert, mem_singleton] at this
          rcases this with h' | h' | h'
          · exact har2 h'.symm
          · exact hbr2 h'.symm
          · exact hr12 h'.symm
        exact ⟨ha_r2.resolve_left hr2_nN, mem_of_mem_erase hr1N⟩
    -- Symmetric helper for (rm, rt) = (r1, r2) or (r2, r1):
    have kill_rm : ∀ (rm rt : Fin 13), rm ≠ rt → rm ≠ a → rm ≠ b → rm ≠ z → rt ≠ a → rt ≠ b → rt ≠ z →
        rm ∈ R → rt ∈ R →
        ({a, rm} : Finset (Fin 13)) ∈ M5 → rt ∈ ta → rm ∈ ctx.N3 b → rt ∈ ctx.N3 b → False := by
      intro rm rt hrmt hrma hrmb hrmz hrta hrtb hrtz hrmR hrtR hamM hrtta hrmNb hrtNb
      have hta_eq : ta = {a, b, rt} := (eq_of_subset_of_card_le
        (fun x hx => by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl; exact hata; exact hbta; exact hrtta)
        (by rw [card_insert_of_notMem (by simp [hab, hrta.symm]), card_pair hrtb.symm, ctx.card3 htaL])).symm
      -- b ∈ Vstar has d3 b = 2, with star sOf kb and non-star triple tb = ta = {a, b, rt}!
      obtain ⟨kb, sb, tb, hbsk, hsb_in, hsb_ne, _, htbL, hbtb, _, hsb_ntb, hall_b, hNb_er⟩ :=
        ctx.Vstar_d3_eq_2_triples hbV hb_d2
      have hta_nv0 : ctx.v0 ∉ ta := fun hv0 => by
        rw [hta_eq] at hv0; simp only [mem_insert, mem_singleton] at hv0
        rcases hv0 with h' | h' | h'
        · exact ha0 h'.symm
        · exact hb0 h'.symm
        · exact (mem_sdiff.mp (mem_sdiff.mp hrtR).1).2 (mem_union_left _ (h' ▸ ctx.v0_mem_U5 c0))
      have htb_eq : tb = ta := by
        rcases hall_b ta htaL hbta with heq | heq
        · exact absurd (heq ▸ ctx.hsOf_v0 kb) hta_nv0
        · exact heq.symm
      have hrm0 : rm ≠ ctx.v0 := fun h =>
        (mem_sdiff.mp (mem_sdiff.mp hrmR).1).2 (mem_union_left _ (h ▸ ctx.v0_mem_U5 c0))
      have hrt0 : rt ≠ ctx.v0 := fun h =>
        (mem_sdiff.mp (mem_sdiff.mp hrtR).1).2 (mem_union_left _ (h ▸ ctx.v0_mem_U5 c0))
      have hsb_eq_rm : sb = rm := by
        have h1 : rm ∈ (ctx.N3 b).erase ctx.v0 := mem_erase.mpr ⟨hrm0, hrmNb⟩
        rw [hNb_er, htb_eq, hta_eq] at h1
        rcases mem_insert.mp h1 with h' | h'
        · exact h'.symm
        · have h2 := mem_of_mem_erase h'
          simp only [mem_insert, mem_singleton] at h2
          rcases h2 with h'' | h'' | h''
          · exact absurd h'' hrma
          · exact absurd h'' hrmb
          · exact absurd h'' hrmt
      have hV5_eq : V5 = {z, a, b, rm, rt} := (eq_of_subset_of_card_le
        (fun x hx => by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact hT3_sub (mem_insert_self _ _)
          · exact haV5
          · exact hbV5
          · exact (mem_sdiff.mp hrmR).1
          · exact (mem_sdiff.mp hrtR).1)
        (by
          rw [card_insert_of_notMem (by simp [haz.symm, hbz.symm, hrmz.symm, hrtz.symm]),
              card_insert_of_notMem (by simp [hab, hrma.symm, hrta.symm]),
              card_insert_of_notMem (by simp [hrmb.symm, hrtb.symm]),
              card_pair hrmt, hV5_card])).symm
      -- a, b, rm ∈ W5!
      have haW : a ∈ ctx.W5 := (ctx.mem_M5_props hM5 hamM).2.2 (mem_insert_self _ _)
      have hrmW : rm ∈ ctx.W5 := (ctx.mem_M5_props hM5 hamM).2.2 (mem_insert_of_mem (mem_singleton_self _))
      have hbW : b ∈ ctx.W5 := by
        refine mem_sdiff.mpr ⟨mem_univ _, fun hbUl => ?_⟩
        rcases mem_union.mp hbUl with h1 | h2
        · have hne_s : ctx.b5a ≠ ctx.sOf kb := fun h => ctx.hb5a_nv0 (h ▸ ctx.hsOf_v0 kb)
          have hbe : ctx.b5a = ta := htb_eq ▸ (hall_b ctx.b5a ctx.hb5a_mem h1).resolve_left hne_s
          exact (mem_sdiff.mp haW).2 (mem_union_left _ (hbe.symm ▸ hata))
        · have hne_s : ctx.b5b ≠ ctx.sOf kb := fun h => ctx.hb5b_nv0 (h ▸ ctx.hsOf_v0 kb)
          have hbe : ctx.b5b = ta := htb_eq ▸ (hall_b ctx.b5b ctx.hb5b_mem h2).resolve_left hne_s
          exact (mem_sdiff.mp haW).2 (mem_union_right _ (hbe.symm ▸ hata))
      -- (N3 b).erase v0 = {rm, a, rt}, so z ∉ N3 b!
      have hznNb : z ∉ ctx.N3 b := fun h => by
        have h1 : z ∈ (ctx.N3 b).erase ctx.v0 := mem_erase.mpr ⟨hz0, h⟩
        rw [hNb_er, hsb_eq_rm, htb_eq, hta_eq] at h1
        rcases mem_insert.mp h1 with h' | h'
        · exact hrmz h'.symm
        · have h2 := mem_of_mem_erase h'
          simp only [mem_insert, mem_singleton] at h2
          rcases h2 with h'' | h'' | h''
          · exact haz h''.symm
          · exact hbz h''.symm
          · exact hrtz h''.symm
      -- Step 1: z ∈ W5 (since b5a/b5b cannot fit in V5 \ {a, b, rm} = {z, rt})!
      have hzW : z ∈ ctx.W5 := by
        refine mem_sdiff.mpr ⟨mem_univ _, fun hzUl => ?_⟩
        have kill_b5 : ∀ (B : Finset (Fin 13)), B ∈ ctx.L3 → ctx.v0 ∉ B → B ⊆ ctx.Ulast → z ∈ B → False :=
          fun B hBL hBnv0 hBUl hzB => by
            have hBsub : B ⊆ ({z, rt} : Finset (Fin 13)) := fun x hx => by
              have hx0 : x ≠ ctx.v0 := fun h => hBnv0 (h ▸ hx)
              have hxV5 : x ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun hxU => by
                rcases mem_union.mp hxU with h0 | h1
                · exact disjoint_left.mp (ctx.weak_triple_disj hBL hzB hz0 hzw0) (mem_erase.mpr ⟨hx0, hx⟩) h0
                · exact disjoint_left.mp (ctx.weak_triple_disj hBL hzB hz0 hzw1) (mem_erase.mpr ⟨hx0, hx⟩) h1⟩
              rw [hV5_eq] at hxV5
              simp only [mem_insert, mem_singleton] at hxV5
              rcases hxV5 with rfl | rfl | rfl | rfl | rfl
              · exact mem_insert_self _ _
              · exact absurd (hBUl hx) (mem_sdiff.mp haW).2
              · exact absurd (hBUl hx) (mem_sdiff.mp hbW).2
              · exact absurd (hBUl hx) (mem_sdiff.mp hrmW).2
              · exact mem_insert_of_mem (mem_singleton_self _)
            have := card_le_card hBsub
            rw [ctx.card3 hBL, card_pair hrtz.symm] at this; omega
        rcases mem_union.mp hzUl with ha5 | hb5
        · exact kill_b5 ctx.b5a ctx.hb5a_mem ctx.hb5a_nv0 subset_union_left ha5
        · exact kill_b5 ctx.b5b ctx.hb5b_mem ctx.hb5b_nv0 subset_union_right hb5
      -- Step 2: z ∈ VM5 (by m5_max_unmatched_N3 with b)!
      have hzM : z ∈ M5.biUnion id := by
        by_contra hznM
        exact hznNb (ctx.m5_max_unmatched_N3 hM5 hmax hbz hbW hzW hb_nM hznM)
      -- Step 3: {z, rt} ∈ M5 and rt ∈ W5!
      obtain ⟨mz, hmz_ne, hmzW, hmzM⟩ := ctx.exists_partner_of_mem_matching hM5 hzM
      have hmz_V5 : mz ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun hU => by
        rcases mem_union.mp hU with h0 | h1
        · exact hzw0.2.2.2 ⟨({z, mz} : Finset (Fin 13)), hmzM, mem_insert_self _ _,
            not_disjoint_iff.mpr ⟨mz, mem_insert_of_mem (mem_singleton_self _), h0⟩⟩
        · exact hzw1.2.2.2 ⟨({z, mz} : Finset (Fin 13)), hmzM, mem_insert_self _ _,
            not_disjoint_iff.mpr ⟨mz, mem_insert_of_mem (mem_singleton_self _), h1⟩⟩⟩
      have hmz_eq_rt : mz = rt := by
        rw [hV5_eq] at hmz_V5
        simp only [mem_insert, mem_singleton] at hmz_V5
        rcases hmz_V5 with h' | h' | h' | h' | h'
        · exact absurd h'.symm hmz_ne
        · have hne : ({z, mz} : Finset (Fin 13)) ≠ {a, rm} := fun heq => by
            have : z ∈ ({a, rm} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp this with h1 | h1
            · exact haz h1.symm
            · exact hrmz (mem_singleton.mp h1).symm
          exact absurd (mem_insert_self _ _) (disjoint_left.mp (hM5.2 _ hmzM _ hamM hne)
            (h' ▸ mem_insert_of_mem (mem_singleton_self _)))
        · exact absurd (mem_biUnion.mpr ⟨({z, mz} : Finset (Fin 13)), hmzM,
            h' ▸ mem_insert_of_mem (mem_singleton_self _)⟩) hb_nM
        · have hne : ({z, mz} : Finset (Fin 13)) ≠ {a, rm} := fun heq => by
            have : z ∈ ({a, rm} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp this with h1 | h1
            · exact haz h1.symm
            · exact hrmz (mem_singleton.mp h1).symm
          exact absurd (mem_insert_of_mem (mem_singleton_self _))
            (disjoint_left.mp (hM5.2 _ hmzM _ hamM hne) (h' ▸ mem_insert_of_mem (mem_singleton_self _)))
        · exact h'
      have hzrtM : ({z, rt} : Finset (Fin 13)) ∈ M5 := hmz_eq_rt ▸ hmzM
      have hrtW : rt ∈ ctx.W5 := hmz_eq_rt ▸ hmzW
      -- Step 4: |W5| = 7, so ∃ w ∈ W5 \ {v0, z, a, b, rm, rt}!
      let S6 : Finset (Fin 13) := {ctx.v0, z, a, b, rm, rt}
      have hS6_sub : S6 ⊆ ctx.W5 := fun x hx => by
        simp only [S6, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim ctx.hb5a_nv0 ctx.hb5b_nv0⟩
        · exact hzW
        · exact haW
        · exact hbW
        · exact hrmW
        · exact hrtW
      have hS6_card : S6.card = 6 := by
        dsimp only [S6]
        rw [card_insert_of_notMem (by simp [hz0.symm, ha0.symm, hb0.symm, hrm0.symm, hrt0.symm]),
            card_insert_of_notMem (by simp [haz.symm, hbz.symm, hrmz.symm, hrtz.symm]),
            card_insert_of_notMem (by simp [hab, hrma.symm, hrta.symm]),
            card_insert_of_notMem (by simp [hrmb.symm, hrtb.symm]), card_pair hrmt]
      have hW5_card : ctx.W5.card = 7 := by
        have hUl : ctx.Ulast.card = 6 := by
          rw [Ulast, card_union_of_disjoint ctx.disj_b5, ctx.card3 ctx.hb5a_mem, ctx.card3 ctx.hb5b_mem]
        have h := card_sdiff_add_card_eq_card (subset_univ ctx.Ulast)
        rw [card_univ, Fintype.card_fin, hUl] at h; exact by dsimp only [W5]; omega
      have hW5_sdiff_pos : 0 < (ctx.W5 \ S6).card := by
        have h := card_sdiff_add_card_eq_card hS6_sub; omega
      obtain ⟨w, hw_in⟩ := card_pos.mp hW5_sdiff_pos
      have hwW : w ∈ ctx.W5 := (mem_sdiff.mp hw_in).1
      have hwnS6 : w ∉ S6 := (mem_sdiff.mp hw_in).2
      have hw0 : w ≠ ctx.v0 := fun h => hwnS6 (by simp [S6, h])
      have hwz : w ≠ z := fun h => hwnS6 (by simp [S6, h])
      have hwa : w ≠ a := fun h => hwnS6 (by simp [S6, h])
      have hwb : w ≠ b := fun h => hwnS6 (by simp [S6, h])
      have hwrm : w ≠ rm := fun h => hwnS6 (by simp [S6, h])
      have hwrt : w ≠ rt := fun h => hwnS6 (by simp [S6, h])
      -- Step 5: w ∉ N3 b, so w ∈ VM5 by m5_max_unmatched_N3!
      have hwnNb : w ∉ ctx.N3 b := fun h => by
        have h1 : w ∈ (ctx.N3 b).erase ctx.v0 := mem_erase.mpr ⟨hw0, h⟩
        rw [hNb_er, hsb_eq_rm, htb_eq, hta_eq] at h1
        rcases mem_insert.mp h1 with h' | h'
        · exact hwrm h'
        · have h2 := mem_of_mem_erase h'
          simp only [mem_insert, mem_singleton] at h2
          rcases h2 with h'' | h'' | h''
          · exact hwa h''
          · exact hwb h''
          · exact hwrt h''
      have hwM : w ∈ M5.biUnion id := by
        by_contra hwnM
        exact hwnNb (ctx.m5_max_unmatched_N3 hM5 hmax hwb.symm hbW hwW hb_nM hwnM)
      -- Step 6: w's M5-partner must be v0!
      have hW5_eq : ctx.W5 = insert w S6 := (eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨hwW, hS6_sub⟩)
        (by rw [card_insert_of_notMem hwnS6, hS6_card, hW5_card])).symm
      obtain ⟨mw, hmw_ne, hmwW, hmwM⟩ := ctx.exists_partner_of_mem_matching hM5 hwM
      have hmw_eq_v0 : mw = ctx.v0 := by
        rw [hW5_eq] at hmwW
        simp only [S6, mem_insert, mem_singleton] at hmwW
        rcases hmwW with h' | h' | h' | h' | h' | h' | h'
        · exact absurd h'.symm hmw_ne
        · exact h'
        · have hne : ({w, mw} : Finset (Fin 13)) ≠ {z, rt} := fun heq => by
            have : w ∈ ({z, rt} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp this with h1 | h1; exact hwz h1; exact hwrt (mem_singleton.mp h1)
          exact absurd (mem_insert_self _ _) (disjoint_left.mp (hM5.2 _ hmwM _ hzrtM hne)
            (h' ▸ mem_insert_of_mem (mem_singleton_self _)))
        · have hne : ({w, mw} : Finset (Fin 13)) ≠ {a, rm} := fun heq => by
            have : w ∈ ({a, rm} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp this with h1 | h1; exact hwa h1; exact hwrm (mem_singleton.mp h1)
          exact absurd (mem_insert_self _ _) (disjoint_left.mp (hM5.2 _ hmwM _ hamM hne)
            (h' ▸ mem_insert_of_mem (mem_singleton_self _)))
        · exact absurd (mem_biUnion.mpr ⟨({w, mw} : Finset (Fin 13)), hmwM,
            h' ▸ mem_insert_of_mem (mem_singleton_self _)⟩) hb_nM
        · have hne : ({w, mw} : Finset (Fin 13)) ≠ {a, rm} := fun heq => by
            have : w ∈ ({a, rm} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp this with h1 | h1; exact hwa h1; exact hwrm (mem_singleton.mp h1)
          exact absurd (mem_insert_of_mem (mem_singleton_self _))
            (disjoint_left.mp (hM5.2 _ hmwM _ hamM hne) (h' ▸ mem_insert_of_mem (mem_singleton_self _)))
        · have hne : ({w, mw} : Finset (Fin 13)) ≠ {z, rt} := fun heq => by
            have : w ∈ ({z, rt} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp this with h1 | h1; exact hwz h1; exact hwrt (mem_singleton.mp h1)
          exact absurd (mem_insert_of_mem (mem_singleton_self _))
            (disjoint_left.mp (hM5.2 _ hmwM _ hzrtM hne) (h' ▸ mem_insert_of_mem (mem_singleton_self _)))
      have hwv0M : ({w, ctx.v0} : Finset (Fin 13)) ∈ M5 := hmw_eq_v0 ▸ hmwM
      -- Step 7: w ∈ Out (since {w, v0} ∈ M5), so Out = {a, w}, hence z ∈ Vstar!
      have hwO : w ∈ ctx.Out := by
        refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hw0, mem_univ _⟩, fun hwV => ?_⟩
        obtain ⟨kw, _, hwk⟩ := mem_biUnion.mp hwV
        exact ctx.not_subset_L3_of_mem_M5 hM5 hwv0M (ctx.hsOf_mem kw) hw0
          (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
          (mem_erase.mp hwk).2 (ctx.hsOf_v0 kw)
      have hOut_eq : ctx.Out = {a, w} := (eq_of_subset_of_card_le
        (fun x hx => by rcases mem_insert.mp hx with rfl | hx; exact haO; rw [mem_singleton.mp hx]; exact hwO)
        (by rw [card_pair hwa.symm, ctx.card_Out])).symm
      have hzV : z ∈ ctx.Vstar := by
        by_contra hznV
        have hzO : z ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hz0, mem_univ _⟩, hznV⟩
        rw [hOut_eq] at hzO
        rcases mem_insert.mp hzO with h' | h'
        · exact haz h'.symm
        · exact hwz (mem_singleton.mp h').symm
      -- Step 8: z's star partner sz ∈ V5 \ {z, a, b, rm} = {rt}, contradicting {z, rt} ∈ M5!
      obtain ⟨kz, _, hzk⟩ := mem_biUnion.mp hzV
      have h2 : ((ctx.sOf kz).erase ctx.v0).card = 2 := by
        rw [card_erase_of_mem (ctx.hsOf_v0 kz), ctx.card3 (ctx.hsOf_mem kz)]
      have h1 : (((ctx.sOf kz).erase ctx.v0).erase z).card = 1 := by rw [card_erase_of_mem hzk, h2]
      obtain ⟨sz, hsz_eq⟩ := card_eq_one.mp h1
      have hsz_in : sz ∈ ((ctx.sOf kz).erase ctx.v0).erase z := hsz_eq.symm ▸ mem_singleton_self sz
      have hsz_ne : sz ≠ z := (mem_erase.mp hsz_in).1
      have hsz_sk : sz ∈ (ctx.sOf kz).erase ctx.v0 := (mem_erase.mp hsz_in).2
      have hsz_V5 : sz ∈ V5 := mem_sdiff.mpr ⟨mem_univ _, fun hxU => by
        rcases mem_union.mp hxU with h0 | h1
        · exact disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem kz) (mem_erase.mp hzk).2 hz0 hzw0) hsz_sk h0
        · exact disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem kz) (mem_erase.mp hzk).2 hz0 hzw1) hsz_sk h1⟩
      have hkz_ne_kb : kz ≠ kb := fun h => by
        have hzsk : z ∈ (ctx.sOf kb).erase ctx.v0 := h ▸ hzk
        have : z ∈ ctx.N3 b := mem_filter.mpr ⟨mem_univ _, hbz.symm, ctx.sOf kb, ctx.hsOf_mem kb,
          (mem_erase.mp hbsk).2, (mem_erase.mp hzsk).2⟩
        exact hznNb this
      have hsz_eq_rt : sz = rt := by
        rw [hV5_eq] at hsz_V5
        simp only [mem_insert, mem_singleton] at hsz_V5
        rcases hsz_V5 with h' | h' | h' | h' | h'
        · exact absurd h' hsz_ne
        · exact absurd (mem_biUnion.mpr ⟨kz, mem_univ _, h' ▸ hsz_sk⟩) (mem_sdiff.mp haO).2
        · exact absurd (h' ▸ hsz_sk) (disjoint_left.mp (ctx.star_disj hkz_ne_kb.symm) hbsk)
        · exact absurd (h' ▸ hsz_sk) (disjoint_left.mp (ctx.star_disj hkz_ne_kb.symm) (hsb_eq_rm ▸ hsb_in))
        · exact h'
      exact ctx.not_subset_L3_of_mem_M5 hM5 hzrtM (ctx.hsOf_mem kz) hrtz.symm
        (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
        (mem_erase.mp hzk).2 (hsz_eq_rt ▸ (mem_erase.mp hsz_sk).2)
    rcases ha_one_M with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact kill_rm r1 r2 hr12 har1.symm hbr1.symm hr1_ne_z har2.symm hbr2.symm hr2_ne_z hr1R hr2R h1 h2 hbr1N hbr2N
    · exact kill_rm r2 r1 hr12.symm har2.symm hbr2.symm hr2_ne_z har1.symm hbr1.symm hr1_ne_z hr2R hr1R h1 h2 hbr2N hbr1N
  -- Now dispatch the 4 combinations of (p ∈ Vstar/Out) × (q ∈ Vstar/Out)!
  have hpV5 : p ∈ V5 := hT3_sub (mem_insert_of_mem (mem_insert_self _ _))
  have hqV5 : q ∈ V5 := hT3_sub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have hp_r1 := hR_rel p (mem_insert_self _ _) r1 hr1R
  have hp_r2 := hR_rel p (mem_insert_self _ _) r2 hr2R
  have hq_r1 := hR_rel q (mem_insert_of_mem (mem_singleton_self _)) r1 hr1R
  have hq_r2 := hR_rel q (mem_insert_of_mem (mem_singleton_self _)) r2 hr2R
  have hqp_rel : p ∈ ctx.N3 q ∨ ({q, p} : Finset (Fin 13)) ∈ M5 := by
    rcases hpq_rel with hN | hM
    · obtain ⟨_, B, hBL, hpB, hqB⟩ := (mem_filter.mp hN).2
      exact Or.inl (mem_filter.mpr ⟨mem_univ _, hpq, B, hBL, hqB, hpB⟩)
    · exact Or.inr (pair_comm p q ▸ hM)
  by_cases hpV : p ∈ ctx.Vstar <;> by_cases hqV : q ∈ ctx.Vstar
  · -- Case 1: both p, q ∈ Vstar (d3 = 2, both ∉ VM5)!
    obtain ⟨hp_d2, hp_nM⟩ := hp_V hpV
    obtain ⟨hq_d2, hq_nM⟩ := hq_V hqV
    have hqNp : q ∈ ctx.N3 p := hpq_rel.resolve_right fun h =>
      hp_nM (mem_biUnion.mpr ⟨({p, q} : Finset (Fin 13)), h, mem_insert_self _ _⟩)
    have hr1Np : r1 ∈ ctx.N3 p := hp_r1.resolve_right fun h =>
      hp_nM (mem_biUnion.mpr ⟨({p, r1} : Finset (Fin 13)), h, mem_insert_self _ _⟩)
    have hr2Np : r2 ∈ ctx.N3 p := hp_r2.resolve_right fun h =>
      hp_nM (mem_biUnion.mpr ⟨({p, r2} : Finset (Fin 13)), h, mem_insert_self _ _⟩)
    have hpNq : p ∈ ctx.N3 q := hqp_rel.resolve_right fun h =>
      hq_nM (mem_biUnion.mpr ⟨({q, p} : Finset (Fin 13)), h, mem_insert_self _ _⟩)
    have hr1Nq : r1 ∈ ctx.N3 q := hq_r1.resolve_right fun h =>
      hq_nM (mem_biUnion.mpr ⟨({q, r1} : Finset (Fin 13)), h, mem_insert_self _ _⟩)
    have hr2Nq : r2 ∈ ctx.N3 q := hq_r2.resolve_right fun h =>
      hq_nM (mem_biUnion.mpr ⟨({q, r2} : Finset (Fin 13)), h, mem_insert_self _ _⟩)
    have hr10 : r1 ≠ ctx.v0 := fun h => (mem_sdiff.mp (mem_sdiff.mp hr1R).1).2 (mem_union_left _ (h ▸ ctx.v0_mem_U5 c0))
    have hr20 : r2 ≠ ctx.v0 := fun h => (mem_sdiff.mp (mem_sdiff.mp hr2R).1).2 (mem_union_left _ (h ▸ ctx.v0_mem_U5 c0))
    obtain ⟨kp, sp, tp, hpsk, hsp_in, hsp_ne, _, htpL, hptp, _, hsp_ntp, _, hNp_er⟩ :=
      ctx.Vstar_d3_eq_2_triples hpV hp_d2
    obtain ⟨kq, sq, tq, hqsk, hsq_in, hsq_ne, _, htqL, hqtq, _, hsq_ntq, _, hNq_er⟩ :=
      ctx.Vstar_d3_eq_2_triples hqV hq_d2
    have hNp_card : ((ctx.N3 p).erase ctx.v0).card = 3 := by
      rw [hNp_er, card_insert_of_notMem (fun h => hsp_ntp (mem_of_mem_erase h)),
        card_erase_of_mem hptp, ctx.card3 htpL]
    have hNq_card : ((ctx.N3 q).erase ctx.v0).card = 3 := by
      rw [hNq_er, card_insert_of_notMem (fun h => hsq_ntq (mem_of_mem_erase h)),
        card_erase_of_mem hqtq, ctx.card3 htqL]
    have hNp_eq : (ctx.N3 p).erase ctx.v0 = {q, r1, r2} := (eq_of_subset_of_card_le
      (fun x hx => by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact mem_erase.mpr ⟨hq0, hqNp⟩
        · exact mem_erase.mpr ⟨hr10, hr1Np⟩
        · exact mem_erase.mpr ⟨hr20, hr2Np⟩)
      (by rw [card_insert_of_notMem (by simp [hr1_ne_q.symm, hr2_ne_q.symm]), card_pair hr12, hNp_card])).symm
    have hNq_eq : (ctx.N3 q).erase ctx.v0 = {p, r1, r2} := (eq_of_subset_of_card_le
      (fun x hx => by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact mem_erase.mpr ⟨hp0, hpNq⟩
        · exact mem_erase.mpr ⟨hr10, hr1Nq⟩
        · exact mem_erase.mpr ⟨hr20, hr2Nq⟩)
      (by rw [card_insert_of_notMem (by simp [hr1_ne_p.symm, hr2_ne_p.symm]), card_pair hr12, hNq_card])).symm
    by_cases hspq : sp = q
    · -- Same star sOf kp = {v0, p, q}, so tp = {p, r1, r2} and tq = {q, r1, r2}!
      have hk_eq : kp = kq := by
        by_contra hne
        exact disjoint_left.mp (ctx.star_disj hne) (hspq ▸ hsp_in) hqsk
      have hsqp : sq = p := by
        have h1 : p ∈ (ctx.sOf kq).erase ctx.v0 := hk_eq ▸ hpsk
        have h2 : ((ctx.sOf kq).erase ctx.v0).card = 2 := by
          rw [card_erase_of_mem (ctx.hsOf_v0 kq), ctx.card3 (ctx.hsOf_mem kq)]
        have h3 : (ctx.sOf kq).erase ctx.v0 = {q, sq} := (eq_of_subset_of_card_le
          (fun x hx => by rcases mem_insert.mp hx with rfl | hx; exact hqsk; rw [mem_singleton.mp hx]; exact hsq_in)
          (by rw [card_pair hsq_ne.symm, h2])).symm
        rw [h3] at h1
        rcases mem_insert.mp h1 with h' | h'
        · exact absurd h' hpq
        · exact (mem_singleton.mp h').symm
      have hr1_tp : r1 ∈ tp := by
        have h1 : r1 ∈ insert sp (tp.erase p) := hNp_er ▸ hNp_eq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
        rcases mem_insert.mp h1 with h' | h'
        · exact absurd (h'.trans hspq) hr1_ne_q
        · exact mem_of_mem_erase h'
      have hr2_tp : r2 ∈ tp := by
        have h1 : r2 ∈ insert sp (tp.erase p) := hNp_er ▸ hNp_eq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        rcases mem_insert.mp h1 with h' | h'
        · exact absurd (h'.trans hspq) hr2_ne_q
        · exact mem_of_mem_erase h'
      have hr1_tq : r1 ∈ tq := by
        have h1 : r1 ∈ insert sq (tq.erase q) := hNq_er ▸ hNq_eq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
        rcases mem_insert.mp h1 with h' | h'
        · exact absurd (h'.trans hsqp) hr1_ne_p
        · exact mem_of_mem_erase h'
      have hr2_tq : r2 ∈ tq := by
        have h1 : r2 ∈ insert sq (tq.erase q) := hNq_er ▸ hNq_eq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        rcases mem_insert.mp h1 with h' | h'
        · exact absurd (h'.trans hsqp) hr2_ne_p
        · exact mem_of_mem_erase h'
      have htp_ne_tq : tp ≠ tq := fun h => hsq_ntq (hsqp.symm ▸ h ▸ hptp)
      have h2sub : ({r1, r2} : Finset (Fin 13)) ⊆ tp ∩ tq := fun x hx => by
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_inter.mpr ⟨hr1_tp, hr1_tq⟩
        · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨hr2_tp, hr2_tq⟩
      have := (card_le_card h2sub).trans (ctx.hlin3 htpL htqL htp_ne_tq)
      rw [card_pair hr12] at this; omega
    · -- Different stars kp ≠ kq: q ∈ tp, p ∈ tq, so tp = tq, forcing sp = sq ∈ sOf kp ∩ sOf kq!
      have hq_tp : q ∈ tp := by
        have h1 : q ∈ insert sp (tp.erase p) := hNp_er ▸ hNp_eq.symm ▸ mem_insert_self _ _
        rcases mem_insert.mp h1 with h' | h'
        · exact absurd h'.symm hspq
        · exact mem_of_mem_erase h'
      have hk_ne : kp ≠ kq := fun h => by
        have hq_kp : q ∈ (ctx.sOf kp).erase ctx.v0 := h ▸ hqsk
        have h2 : ((ctx.sOf kp).erase ctx.v0).card = 2 := by
          rw [card_erase_of_mem (ctx.hsOf_v0 kp), ctx.card3 (ctx.hsOf_mem kp)]
        have h3 : (ctx.sOf kp).erase ctx.v0 = {p, sp} := (eq_of_subset_of_card_le
          (fun x hx => by rcases mem_insert.mp hx with rfl | hx; exact hpsk; rw [mem_singleton.mp hx]; exact hsp_in)
          (by rw [card_pair hsp_ne.symm, h2])).symm
        rw [h3] at hq_kp
        rcases mem_insert.mp hq_kp with h' | h'
        · exact hpq h'.symm
        · exact hspq (mem_singleton.mp h').symm
      have hsq_ne_p : sq ≠ p := fun h =>
        disjoint_left.mp (ctx.star_disj hk_ne) hpsk (h ▸ hsq_in)
      have hp_tq : p ∈ tq := by
        have h1 : p ∈ insert sq (tq.erase q) := hNq_er ▸ hNq_eq.symm ▸ mem_insert_self _ _
        rcases mem_insert.mp h1 with h' | h'
        · exact absurd h'.symm hsq_ne_p
        · exact mem_of_mem_erase h'
      have htp_eq_tq : tp = tq := by
        by_contra hne
        have h2sub : ({p, q} : Finset (Fin 13)) ⊆ tp ∩ tq := fun x hx => by
          rcases mem_insert.mp hx with rfl | hx
          · exact mem_inter.mpr ⟨hptp, hp_tq⟩
          · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨hq_tp, hqtq⟩
        have := (card_le_card h2sub).trans (ctx.hlin3 htpL htqL hne)
        rw [card_pair hpq] at this; omega
      have hsp_in_R : sp = r1 ∨ sp = r2 := by
        have h1 : sp ∈ ({q, r1, r2} : Finset (Fin 13)) := hNp_eq ▸ hNp_er.symm ▸ mem_insert_self _ _
        simp only [mem_insert, mem_singleton] at h1
        rcases h1 with h' | h' | h'
        · exact absurd h' hspq
        · exact Or.inl h'
        · exact Or.inr h'
      have hsq_in_R : sq = r1 ∨ sq = r2 := by
        have h1 : sq ∈ ({p, r1, r2} : Finset (Fin 13)) := hNq_eq ▸ hNq_er.symm ▸ mem_insert_self _ _
        simp only [mem_insert, mem_singleton] at h1
        rcases h1 with h' | h' | h'
        · exact absurd h' hsq_ne_p
        · exact Or.inl h'
        · exact Or.inr h'
      have hsp_eq_sq : sp = sq := by
        rcases hsp_in_R with hsp1 | hsp2 <;> rcases hsq_in_R with hsq1 | hsq2
        · exact hsp1.trans hsq1.symm
        · -- sp = r1, sq = r2 -> r1 ∉ tp and r2 ∉ tq = tp -> tp ⊆ {p, q}, impossible!
          have h1 : (tp.erase p).card = 2 := by rw [card_erase_of_mem hptp, ctx.card3 htpL]
          have hsub : tp.erase p ⊆ ({q} : Finset (Fin 13)) := fun x hx => by
            have hxN : x ∈ ({q, r1, r2} : Finset (Fin 13)) := hNp_eq ▸ hNp_er.symm ▸ mem_insert_of_mem hx
            simp only [mem_insert, mem_singleton] at hxN
            rcases hxN with rfl | rfl | rfl
            · exact mem_singleton_self _
            · exact absurd (hsp1 ▸ mem_of_mem_erase hx) hsp_ntp
            · exact absurd (hsq2 ▸ htp_eq_tq ▸ mem_of_mem_erase hx) hsq_ntq
          have := card_le_card hsub; rw [h1, card_singleton] at this; omega
        · have h1 : (tp.erase p).card = 2 := by rw [card_erase_of_mem hptp, ctx.card3 htpL]
          have hsub : tp.erase p ⊆ ({q} : Finset (Fin 13)) := fun x hx => by
            have hxN : x ∈ ({q, r1, r2} : Finset (Fin 13)) := hNp_eq ▸ hNp_er.symm ▸ mem_insert_of_mem hx
            simp only [mem_insert, mem_singleton] at hxN
            rcases hxN with rfl | rfl | rfl
            · exact mem_singleton_self _
            · exact absurd (hsq1 ▸ htp_eq_tq ▸ mem_of_mem_erase hx) hsq_ntq
            · exact absurd (hsp2 ▸ mem_of_mem_erase hx) hsp_ntp
          have := card_le_card hsub; rw [h1, card_singleton] at this; omega
        · exact hsp2.trans hsq2.symm
      exact disjoint_left.mp (ctx.star_disj hk_ne) hsp_in (hsp_eq_sq ▸ hsq_in)
  · -- Case 2: p ∈ Vstar, q ∈ Out -> close_OV q p!
    have hqO : q ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hq0, mem_univ _⟩, hqV⟩
    obtain ⟨hp_d2, hp_nM⟩ := hp_V hpV
    obtain ⟨hq_d1, hqM⟩ := hq_O hqO
    exact close_OV q p hpq.symm hzq.symm hzp.symm hr1_ne_q.symm hr2_ne_q.symm hr1_ne_p.symm hr2_ne_p.symm
      hqV5 hpV5 hqO hpV hq_d1 hqM hp_d2 hp_nM hqw0 hpw0 hqp_rel hq_r1 hq_r2 hp_r1 hp_r2
  · -- Case 3: p ∈ Out, q ∈ Vstar -> close_OV p q!
    have hpO : p ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hp0, mem_univ _⟩, hpV⟩
    obtain ⟨hp_d1, hpM⟩ := hp_O hpO
    obtain ⟨hq_d2, hq_nM⟩ := hq_V hqV
    exact close_OV p q hpq hzp.symm hzq.symm hr1_ne_p.symm hr2_ne_p.symm hr1_ne_q.symm hr2_ne_q.symm
      hpV5 hqV5 hpO hqV hp_d1 hpM hq_d2 hq_nM hpw0 hqw0 hpq_rel hp_r1 hp_r2 hq_r1 hq_r2
  · -- Case 4: both p, q ∈ Out (both d3 = 1, both ∈ VM5)!
    have hpO : p ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hp0, mem_univ _⟩, hpV⟩
    have hqO : q ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hq0, mem_univ _⟩, hqV⟩
    obtain ⟨hp_d1, _⟩ := hp_O hpO
    obtain ⟨hq_d1, _⟩ := hq_O hqO
    have unique_triple : ∀ (u : Fin 13), ctx.d3 u = 1 →
        ∀ (t : Finset (Fin 13)), t ∈ ctx.L3 → u ∈ t → ctx.N3 u = t.erase u := fun u hu1 t htL hut => by
      ext x; simp only [N3, mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨hxu, B, hBL, huB, hxB⟩
        have hBeq : B = t := by
          by_contra hne
          have h2 : ({B, t} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => u ∈ b := by
            intro b hb; rcases mem_insert.mp hb with rfl | hb
            · exact mem_filter.mpr ⟨mem_filter.mpr hBL, huB⟩
            · rw [mem_singleton.mp hb]; exact mem_filter.mpr ⟨htL, hut⟩
          have := card_le_card h2; rw [card_pair hne] at this; change 2 ≤ ctx.d3 u at this; omega
        exact ⟨hxu, hBeq ▸ hxB⟩
      · rintro ⟨hxu, hxt⟩; exact ⟨hxu, t, mem_filter.mp htL, hut, hxt⟩
    by_cases hpqM : ({p, q} : Finset (Fin 13)) ∈ M5
    · -- {p, q} ∈ M5 -> r1, r2 ∈ N3 p and r1, r2 ∈ N3 q -> tp = {p, r1, r2} ≠ {q, r1, r2} = tq, violating hlin3!
      have hr1_npM : ({p, r1} : Finset (Fin 13)) ∉ M5 := fun h => by
        have hne : ({p, q} : Finset (Fin 13)) ≠ {p, r1} := fun heq => by
          have : q ∈ ({p, r1} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp this with h' | h'; exact hpq h'.symm; exact hr1_ne_q (mem_singleton.mp h').symm
        exact disjoint_left.mp (hM5.2 _ hpqM _ h hne) (mem_insert_self _ _) (mem_insert_self _ _)
      have hr2_npM : ({p, r2} : Finset (Fin 13)) ∉ M5 := fun h => by
        have hne : ({p, q} : Finset (Fin 13)) ≠ {p, r2} := fun heq => by
          have : q ∈ ({p, r2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp this with h' | h'; exact hpq h'.symm; exact hr2_ne_q (mem_singleton.mp h').symm
        exact disjoint_left.mp (hM5.2 _ hpqM _ h hne) (mem_insert_self _ _) (mem_insert_self _ _)
      have hr1_nqM : ({q, r1} : Finset (Fin 13)) ∉ M5 := fun h => by
        have hne : ({p, q} : Finset (Fin 13)) ≠ {q, r1} := fun heq => by
          have : p ∈ ({q, r1} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
          rcases mem_insert.mp this with h' | h'; exact hpq h'; exact hr1_ne_p (mem_singleton.mp h').symm
        exact disjoint_left.mp (hM5.2 _ hpqM _ h hne) (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
      have hr2_nqM : ({q, r2} : Finset (Fin 13)) ∉ M5 := fun h => by
        have hne : ({p, q} : Finset (Fin 13)) ≠ {q, r2} := fun heq => by
          have : p ∈ ({q, r2} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
          rcases mem_insert.mp this with h' | h'; exact hpq h'; exact hr2_ne_p (mem_singleton.mp h').symm
        exact disjoint_left.mp (hM5.2 _ hpqM _ h hne) (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
      have hr1Np := hp_r1.resolve_right hr1_npM
      have hr2Np := hp_r2.resolve_right hr2_npM
      have hr1Nq := hq_r1.resolve_right hr1_nqM
      have hr2Nq := hq_r2.resolve_right hr2_nqM
      obtain ⟨_, tp, htpL, hptp, hr1tp⟩ := (mem_filter.mp hr1Np).2
      obtain ⟨_, tq, htqL, hqtq, hr1tq⟩ := (mem_filter.mp hr1Nq).2
      rw [unique_triple p hp_d1 tp htpL hptp] at hr2Np
      rw [unique_triple q hq_d1 tq htqL hqtq] at hr2Nq
      have hne_t : tp ≠ tq := fun h =>
        ctx.not_subset_L3_of_mem_M5 hM5 hpqM htpL hpq
          (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hptp (h ▸ hqtq)
      have h2sub : ({r1, r2} : Finset (Fin 13)) ⊆ tp ∩ tq := fun x hx => by
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_inter.mpr ⟨hr1tp, hr1tq⟩
        · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨mem_of_mem_erase hr2Np, mem_of_mem_erase hr2Nq⟩
      have := (card_le_card h2sub).trans (ctx.hlin3 htpL htqL hne_t)
      rw [card_pair hr12] at this; omega
    · -- {p, q} ∉ M5 -> q ∈ N3 p -> unique triple t contains {p, q}, misses at least one r ∈ {r1, r2} -> {p, r}, {q, r} ∈ M5!
      have hqNp := hpq_rel.resolve_right hpqM
      obtain ⟨_, t, htL, hpt, hqt⟩ := (mem_filter.mp hqNp).2
      have hNp_eq := unique_triple p hp_d1 t htL hpt
      have hNq_eq := unique_triple q hq_d1 t htL hqt
      have hmiss : r1 ∉ t ∨ r2 ∉ t := by
        by_contra hboth; push Not at hboth
        have h4 : ({p, q, r1, r2} : Finset (Fin 13)) ⊆ t := fun x hx => by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl; exact hpt; exact hqt; exact hboth.1; exact hboth.2
        have := card_le_card h4
        rw [card_insert_of_notMem (by simp [hpq, hr1_ne_p.symm, hr2_ne_p.symm]),
            card_insert_of_notMem (by simp [hr1_ne_q.symm, hr2_ne_q.symm]),
            card_pair hr12, ctx.card3 htL] at this; omega
      rcases hmiss with hr1nt | hr2nt
      · have h1M : ({p, r1} : Finset (Fin 13)) ∈ M5 := hp_r1.resolve_left (fun h => hr1nt (mem_of_mem_erase (hNp_eq ▸ h)))
        have h2M : ({q, r1} : Finset (Fin 13)) ∈ M5 := hq_r1.resolve_left (fun h => hr1nt (mem_of_mem_erase (hNq_eq ▸ h)))
        have hne : ({p, r1} : Finset (Fin 13)) ≠ {q, r1} := fun heq => by
          have : p ∈ ({q, r1} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
          rcases mem_insert.mp this with h' | h'; exact hpq h'; exact hr1_ne_p (mem_singleton.mp h').symm
        exact disjoint_left.mp (hM5.2 _ h1M _ h2M hne)
          (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
      · have h1M : ({p, r2} : Finset (Fin 13)) ∈ M5 := hp_r2.resolve_left (fun h => hr2nt (mem_of_mem_erase (hNp_eq ▸ h)))
        have h2M : ({q, r2} : Finset (Fin 13)) ∈ M5 := hq_r2.resolve_left (fun h => hr2nt (mem_of_mem_erase (hNq_eq ▸ h)))
        have hne : ({p, r2} : Finset (Fin 13)) ≠ {q, r2} := fun heq => by
          have : p ∈ ({q, r2} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
          rcases mem_insert.mp this with h' | h'; exact hpq h'; exact hr2_ne_p (mem_singleton.mp h').symm
        exact disjoint_left.mp (hM5.2 _ h1M _ h2M hne)
          (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))

set_option maxHeartbeats 1600000 in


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


lemma Vstar_d3_1_need5_eq_3 (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    (hM5 : ctx.IsK5Matching M5)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M5)
    {c : Fin 5} {v : Fin 13} (hvV : v ∈ ctx.Vstar) (hd1 : ctx.d3 v = 1)
    (hvw : ctx.isWeakM5 tight2 M5 v c) :
    ctx.need5 tight2 M5 v = 3 := by
  have hv0 : v ≠ ctx.v0 := fun h => hvw.1 (h ▸ ctx.v0_mem_U5 c)
  have hvA : v ∈ ctx.Act := mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hvn_t2 : v ∉ tight2 := hvw.2.1 hvV
  obtain ⟨k, _, hvk⟩ := mem_biUnion.mp hvV
  have hvnUl : v ∉ ctx.Ulast := fun hUl => by
    rcases mem_union.mp hUl with ha5 | hb5
    · have hne : ctx.sOf k ≠ ctx.b5a := fun h => ctx.hb5a_nv0 (h ▸ ctx.hsOf_v0 k)
      have h2 : ({ctx.sOf k, ctx.b5a} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun t => v ∈ t := by
        intro t ht; rcases mem_insert.mp ht with rfl | ht
        · exact mem_filter.mpr ⟨ctx.hsOf_mem k, (mem_erase.mp hvk).2⟩
        · rw [mem_singleton.mp ht]; exact mem_filter.mpr ⟨ctx.hb5a_mem, ha5⟩
      have := card_le_card h2; rw [card_pair hne] at this; change 2 ≤ ctx.d3 v at this; omega
    · have hne : ctx.sOf k ≠ ctx.b5b := fun h => ctx.hb5b_nv0 (h ▸ ctx.hsOf_v0 k)
      have h2 : ({ctx.sOf k, ctx.b5b} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun t => v ∈ t := by
        intro t ht; rcases mem_insert.mp ht with rfl | ht
        · exact mem_filter.mpr ⟨ctx.hsOf_mem k, (mem_erase.mp hvk).2⟩
        · rw [mem_singleton.mp ht]; exact mem_filter.mpr ⟨ctx.hb5b_mem, hb5⟩
      have := card_le_card h2; rw [card_pair hne] at this; change 2 ≤ ctx.d3 v at this; omega
  have hvM : v ∈ M5.biUnion id := ctx.Z_subset_VM5 hM5 hmax (mem_filter.mpr ⟨ctx.mem_W5'_iff.mpr ⟨hv0, hvnUl⟩, by omega⟩)
  simp only [need5, if_pos hvA, if_neg hvn_t2, if_pos hvM, hd1]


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


lemma no_double_P3_in_U4 (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (hM5 : ctx.IsK5Matching M5)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M5)
    {c0 c1 c_lo : Fin 5} (hc01 : c0 ≠ c1) (_hc0l : c0 ≠ c_lo) (_hc1l : c1 ≠ c_lo)
    {z0 p0 q0 z1 p1 q1 : Fin 13}
    (hz0p0 : z0 ≠ p0) (hz0q0 : z0 ≠ q0) (hp0q0 : p0 ≠ q0)
    (hz1p1 : z1 ≠ p1) (hz1q1 : z1 ≠ q1) (hp1q1 : p1 ≠ q1)
    (hz0A : z0 ∈ ctx.Act) (hp0A : p0 ∈ ctx.Act) (hq0A : q0 ∈ ctx.Act)
    (hz1A : z1 ∈ ctx.Act) (hp1A : p1 ∈ ctx.Act) (hq1A : q1 ∈ ctx.Act)
    (hz0_n2 : ctx.need5 tight2 M5 z0 = 2) (hz1_n2 : ctx.need5 tight2 M5 z1 = 2)
    (hp0_n1 : 1 ≤ ctx.need5 tight2 M5 p0) (hq0_n1 : 1 ≤ ctx.need5 tight2 M5 q0)
    (hp1_n1 : 1 ≤ ctx.need5 tight2 M5 p1) (hq1_n1 : 1 ≤ ctx.need5 tight2 M5 q1)
    (hinter_n2 : ∀ v ∈ ({z0, p0, q0} : Finset (Fin 13)), v ∈ ({z1, p1, q1} : Finset (Fin 13)) →
      2 ≤ ctx.need5 tight2 M5 v)
    (hz0_in1 : z0 ∈ ({z1, p1, q1} : Finset (Fin 13)))
    (hz1_in0 : z1 ∈ ({z0, p0, q0} : Finset (Fin 13)))
    (hA0_w0 : ∀ v ∈ ({z0, p0, q0} : Finset (Fin 13)), ctx.isWeakM5 tight2 M5 v c0)
    (hA1_w1 : ∀ v ∈ ({z1, p1, q1} : Finset (Fin 13)), ctx.isWeakM5 tight2 M5 v c1)
    (hA0_U4 : ({z0, p0, q0} : Finset (Fin 13)) ⊆ ctx.U5 c_lo)
    (hA1_U4 : ({z1, p1, q1} : Finset (Fin 13)) ⊆ ctx.U5 c_lo)
    (hX01_2 : (ctx.U5 c1 \ ctx.U5 c0).card = 2)
    (hp0X : p0 ∉ ctx.U5 c1 \ ctx.U5 c0) (hq0X : q0 ∉ ctx.U5 c1 \ ctx.U5 c0)
    (hp1X : p1 ∉ ctx.U5 c0 \ ctx.U5 c1) (hq1X : q1 ∉ ctx.U5 c0 \ ctx.U5 c1)
    (hp0q0_nE : ({p0, q0} : Finset (Fin 13)) ∉
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0))
    (hp0_nE : ∀ y : Fin 13, y ≠ z0 → y ∉ ctx.U5 c1 \ ctx.U5 c0 → ({p0, y} : Finset (Fin 13)) ∉
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0))
    (hq0_nE : ∀ y : Fin 13, y ≠ z0 → y ∉ ctx.U5 c1 \ ctx.U5 c0 → ({q0, y} : Finset (Fin 13)) ∉
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0))
    (hp1q1_nE : ({p1, q1} : Finset (Fin 13)) ∉
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c1))
    (hp1_nE : ∀ y : Fin 13, y ≠ z1 → y ∉ ctx.U5 c0 \ ctx.U5 c1 → ({p1, y} : Finset (Fin 13)) ∉
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c1))
    (hq1_nE : ∀ y : Fin 13, y ≠ z1 → y ∉ ctx.U5 c0 \ ctx.U5 c1 → ({q1, y} : Finset (Fin 13)) ∉
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c1)) :
    False := by
  let A0 : Finset (Fin 13) := {z0, p0, q0}
  let A1 : Finset (Fin 13) := {z1, p1, q1}
  let V5 := univ \ (ctx.U5 c0 ∪ ctx.U5 c1)
  have hX10_2 : (ctx.U5 c0 \ ctx.U5 c1).card = 2 := by
    have h1 := card_sdiff_add_card_inter (ctx.U5 c1) (ctx.U5 c0)
    have h2 := card_sdiff_add_card_inter (ctx.U5 c0) (ctx.U5 c1)
    rw [ctx.card_U5 c1] at h1; rw [ctx.card_U5 c0, inter_comm (ctx.U5 c0)] at h2; omega
  have hV5_card : V5.card = 5 := by
    have hcomp := ctx.card_compl_U5_union hc01
    have h1 := card_sdiff_add_card_inter (ctx.U5 c1) (ctx.U5 c0)
    rw [hX01_2, ctx.card_U5 c1, inter_comm] at h1
    have hv0_in : ctx.v0 ∈ ctx.U5 c0 ∩ ctx.U5 c1 := mem_inter.mpr ⟨ctx.v0_mem_U5 c0, ctx.v0_mem_U5 c1⟩
    have h2 : ((ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0).card = 3 := by rw [card_erase_of_mem hv0_in]; omega
    dsimp only [V5]; omega
  have hzw0 : ctx.isWeakM5 tight2 M5 z0 c0 := hA0_w0 z0 (mem_insert_self _ _)
  have hpw0 : ctx.isWeakM5 tight2 M5 p0 c0 := hA0_w0 p0 (mem_insert_of_mem (mem_insert_self _ _))
  have hqw0 : ctx.isWeakM5 tight2 M5 q0 c0 := hA0_w0 q0 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have hzw1 : ctx.isWeakM5 tight2 M5 z0 c1 := hA1_w1 z0 hz0_in1
  have hz1w1 : ctx.isWeakM5 tight2 M5 z1 c1 := hA1_w1 z1 (mem_insert_self _ _)
  have hp1w1 : ctx.isWeakM5 tight2 M5 p1 c1 := hA1_w1 p1 (mem_insert_of_mem (mem_insert_self _ _))
  have hq1w1 : ctx.isWeakM5 tight2 M5 q1 c1 := hA1_w1 q1 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have hz1w0 : ctx.isWeakM5 tight2 M5 z1 c0 := hA0_w0 z1 hz1_in0
  -- By no_P3_both_need2, at least one of p0, q0 has need5 = 1 (hence ∉ A1), and at least one of p1, q1 has need5 = 1 (hence ∉ A0)!
  have hnot_both0 : ¬ (2 ≤ ctx.need5 tight2 M5 p0 ∧ 2 ≤ ctx.need5 tight2 M5 q0) := fun ⟨h1, h2⟩ =>
    ctx.no_P3_both_need2 hOA hM5 hmax hc01 hz0p0 hz0q0 hp0q0 hz0A hp0A hq0A
      (by omega) h1 h2 hzw0 hzw1 hpw0 hqw0 hX01_2 hp0X hq0X hp0q0_nE hp0_nE hq0_nE
  have hnot_both1 : ¬ (2 ≤ ctx.need5 tight2 M5 p1 ∧ 2 ≤ ctx.need5 tight2 M5 q1) := fun ⟨h1, h2⟩ =>
    ctx.no_P3_both_need2 hOA hM5 hmax hc01.symm hz1p1 hz1q1 hp1q1 hz1A hp1A hq1A
      (by omega) h1 h2 hz1w1 hz1w0 hp1w1 hq1w1 hX10_2 hp1X hq1X hp1q1_nE hp1_nE hq1_nE
  have hA0_sub_V5 : A0 ⊆ V5 := fun v hv => by
    simp only [A0, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hzw0.1 hzw1.1⟩
    · exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hpw0.1 (fun h1 => hp0X (mem_sdiff.mpr ⟨h1, hpw0.1⟩))⟩
    · exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hqw0.1 (fun h1 => hq0X (mem_sdiff.mpr ⟨h1, hqw0.1⟩))⟩
  have hA1_sub_V5 : A1 ⊆ V5 := fun v hv => by
    simp only [A1, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hz1w0.1 hz1w1.1⟩
    · exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim (fun h0 => hp1X (mem_sdiff.mpr ⟨h0, hp1w1.1⟩)) hp1w1.1⟩
    · exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim (fun h0 => hq1X (mem_sdiff.mpr ⟨h0, hq1w1.1⟩)) hq1w1.1⟩
  have hA0_sub_U4e : A0 ⊆ (ctx.U5 c_lo).erase ctx.v0 := fun v hv =>
    mem_erase.mpr ⟨fun h => (hA0_w0 v hv).1 (h ▸ ctx.v0_mem_U5 c0), hA0_U4 hv⟩
  have hA1_sub_U4e : A1 ⊆ (ctx.U5 c_lo).erase ctx.v0 := fun v hv =>
    mem_erase.mpr ⟨fun h => (hA1_w1 v hv).1 (h ▸ ctx.v0_mem_U5 c1), hA1_U4 hv⟩
  have hA0_card : A0.card = 3 := by dsimp only [A0]; rw [card_insert_of_notMem (by simp [hz0p0, hz0q0]), card_pair hp0q0]
  have hA1_card : A1.card = 3 := by dsimp only [A1]; rw [card_insert_of_notMem (by simp [hz1p1, hz1q1]), card_pair hp1q1]
  -- |A0 ∩ A1| ≤ 2 (since at least one of p0, q0 is not in A1), so |A0 ∪ A1| ≥ 4!
  have hnot_A0_sub_A1 : ¬ A0 ⊆ A1 := fun hsub => by
    have hp0_in : p0 ∈ A1 := hsub (mem_insert_of_mem (mem_insert_self _ _))
    have hq0_in : q0 ∈ A1 := hsub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    exact hnot_both0 ⟨hinter_n2 p0 (mem_insert_of_mem (mem_insert_self _ _)) hp0_in,
      hinter_n2 q0 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) hq0_in⟩
  have hinter_le2 : (A0 ∩ A1).card ≤ 2 := by
    by_contra hgt
    have heq : A0 ∩ A1 = A0 := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact hnot_A0_sub_A1 (heq ▸ inter_subset_right)
  have hunion_ge4 : 4 ≤ (A0 ∪ A1).card := by
    have := card_union_add_card_inter A0 A1; omega
  have hU4e_card : ((ctx.U5 c_lo).erase ctx.v0).card = 5 := by
    rw [card_erase_of_mem (ctx.v0_mem_U5 c_lo), ctx.card_U5 c_lo]
  -- Helper: given a vertex u ∈ A0 ∩ A1 (weak at both c0 and c1) when V5 = (U5 c_lo).erase v0,
  -- every triple containing u is sOf c_lo (if u ∈ sOf c_lo) or bOf c_lo (if u ∈ bOf c_lo)!
  -- In particular, if u ∈ (sOf c_lo).erase v0, then d3 u = 1 -> need5 u = 3!
  -- And if u ∈ bOf c_lo, then d3 u = 1 (and u ∉ sOf k for all k -> u ∈ Out, u ∉ Ulast -> u ∈ Z ⊆ VM5)!
  have close_when_V5_eq_U4e : V5 = (ctx.U5 c_lo).erase ctx.v0 → False := fun hV5_U4 => by
    -- Helper: if u ∈ A0 ∩ A1, every triple of L3 containing u is sOf c_lo (if u ∈ sOf c_lo) or bOf c_lo (if u ∈ bOf c_lo),
    -- so u cannot be in (sOf c_lo).erase v0 (else d3 u = 1 -> need5 u = 3 > 2, wait: we only know need5 z0 = 2 and need5 z1 = 2;
    -- actually for ANY u ∈ A0 ∩ A1 with need5 u ≤ 2, or just check u ∈ sOf c_lo -> d3 u = 1)!
    have inter_only_U4 : ∀ u : Fin 13, ctx.isWeakM5 tight2 M5 u c0 → ctx.isWeakM5 tight2 M5 u c1 →
        u ∈ (ctx.U5 c_lo).erase ctx.v0 →
        (u ∈ (ctx.sOf c_lo).erase ctx.v0 → ctx.d3 u = 1 ∧ ∀ t ∈ ctx.L3, u ∈ t → t = ctx.sOf c_lo) ∧
        (u ∈ ctx.bOf c_lo → ctx.d3 u = 1 ∧ (∀ t ∈ ctx.L3, u ∈ t → t = ctx.bOf c_lo) ∧ u ∈ M5.biUnion id) := by
      intro u hu0 hu1 huU4
      have hu0' : u ≠ ctx.v0 := (mem_erase.mp huU4).1
      have htri_U4 : ∀ t ∈ ctx.L3, ctx.v0 ∉ t → u ∈ t → t = ctx.bOf c_lo := fun t htL htnv0 hut => by
        apply ctx.no_extra_triple_in_U5_erase c_lo htL
        rw [← hV5_U4]
        intro x hx
        have hx0 : x ≠ ctx.v0 := fun h => htnv0 (h ▸ hx)
        exact mem_sdiff.mpr ⟨mem_univ _, fun hxU =>
          (mem_union.mp hxU).elim
            (fun h0 => disjoint_left.mp (ctx.weak_triple_disj htL hut hu0' hu0) (mem_erase.mpr ⟨hx0, hx⟩) h0)
            (fun h1 => disjoint_left.mp (ctx.weak_triple_disj htL hut hu0' hu1) (mem_erase.mpr ⟨hx0, hx⟩) h1)⟩
      constructor
      · intro hus
        have hall : ∀ t ∈ ctx.L3, u ∈ t → t = ctx.sOf c_lo := fun t htL hut => by
          by_cases hv0t : ctx.v0 ∈ t
          · rcases ctx.hL3_eq t htL with ⟨k, rfl | rfl⟩ | rfl | rfl
            · have hk : k = c_lo := by
                by_contra hne
                exact disjoint_left.mp (ctx.star_disj hne) (mem_erase.mpr ⟨hu0', hut⟩) hus
              exact congrArg ctx.sOf hk
            · exact absurd hv0t (ctx.hbOf_nv0 k)
            · exact absurd hv0t ctx.hb5a_nv0
            · exact absurd hv0t ctx.hb5b_nv0
          · have htb := htri_U4 t htL hv0t hut
            exact absurd (htb ▸ hut) (disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hus).2)
        have hd1 : ctx.d3 u = 1 := by
          have heq : ctx.L3.filter (fun t => u ∈ t) = {ctx.sOf c_lo} := by
            ext t; simp only [mem_filter, mem_singleton]
            exact ⟨fun ⟨htL, hut⟩ => hall t (mem_filter.mpr htL) hut,
              fun h => h ▸ ⟨mem_filter.mp (ctx.hsOf_mem c_lo), (mem_erase.mp hus).2⟩⟩
          rw [d3, heq, card_singleton]
        exact ⟨hd1, hall⟩
      · intro hub
        -- u cannot be in any star sOf k (else its star partner s' ∈ V5 = (U5 c_lo).erase v0 = sOf c_lo' ∪ bOf c_lo ->
        -- k = c_lo contradicts u ∈ bOf c_lo; k ≠ c_lo means s' ∈ bOf c_lo contradicts hlin3 with bOf c_lo!)
        have hunV : u ∉ ctx.Vstar := fun huV => by
          obtain ⟨k, _, huk⟩ := mem_biUnion.mp huV
          have hkne : k ≠ c_lo := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (h ▸ (mem_erase.mp huk).2) hub
          have h1 : (((ctx.sOf k).erase ctx.v0).erase u).card = 1 := by
            rw [card_erase_of_mem huk, card_erase_of_mem (ctx.hsOf_v0 k), ctx.card3 (ctx.hsOf_mem k)]
          obtain ⟨su, hsu_eq⟩ := card_eq_one.mp h1
          have hsu_in : su ∈ ((ctx.sOf k).erase ctx.v0).erase u := hsu_eq.symm ▸ mem_singleton_self su
          have hsu_ne : su ≠ u := (mem_erase.mp hsu_in).1
          have hsu_sk : su ∈ (ctx.sOf k).erase ctx.v0 := (mem_erase.mp hsu_in).2
          have hsu_U4 : su ∈ (ctx.U5 c_lo).erase ctx.v0 := hV5_U4 ▸ mem_sdiff.mpr ⟨mem_univ _, fun hU =>
            (mem_union.mp hU).elim
              (fun h0 => disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem k) (mem_erase.mp huk).2 hu0' hu0) hsu_sk h0)
              (fun h1 => disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem k) (mem_erase.mp huk).2 hu0' hu1) hsu_sk h1)⟩
          rcases mem_union.mp (mem_erase.mp hsu_U4).2 with hss | hsb
          · exact disjoint_left.mp (ctx.star_disj hkne) hsu_sk (mem_erase.mpr ⟨(mem_erase.mp hsu_sk).1, hss⟩)
          · have h2 : ({u, su} : Finset (Fin 13)) ⊆ ctx.sOf k ∩ ctx.bOf c_lo := fun x hx => by
              rcases mem_insert.mp hx with rfl | hx
              · exact mem_inter.mpr ⟨(mem_erase.mp huk).2, hub⟩
              · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨(mem_erase.mp hsu_sk).2, hsb⟩
            have hne : ctx.sOf k ≠ ctx.bOf c_lo := fun h => ctx.hbOf_nv0 c_lo (h ▸ ctx.hsOf_v0 k)
            have := (card_le_card h2).trans (ctx.hlin3 (ctx.hsOf_mem k) (ctx.hbOf_mem c_lo) hne)
            rw [card_pair hsu_ne.symm] at this; omega
        have hall : ∀ t ∈ ctx.L3, u ∈ t → t = ctx.bOf c_lo := fun t htL hut => by
          have htnv0 : ctx.v0 ∉ t := fun hv0t => by
            rcases ctx.hL3_eq t htL with ⟨k, rfl | rfl⟩ | rfl | rfl
            · exact hunV (mem_biUnion.mpr ⟨k, mem_univ _, mem_erase.mpr ⟨hu0', hut⟩⟩)
            · exact ctx.hbOf_nv0 k hv0t
            · exact ctx.hb5a_nv0 hv0t
            · exact ctx.hb5b_nv0 hv0t
          exact htri_U4 t htL htnv0 hut
        have hd1 : ctx.d3 u = 1 := by
          have heq : ctx.L3.filter (fun t => u ∈ t) = {ctx.bOf c_lo} := by
            ext t; simp only [mem_filter, mem_singleton]
            exact ⟨fun ⟨htL, hut⟩ => hall t (mem_filter.mpr htL) hut,
              fun h => h ▸ ⟨mem_filter.mp (ctx.hbOf_mem c_lo), hub⟩⟩
          rw [d3, heq, card_singleton]
        have hunUl : u ∉ ctx.Ulast := fun hUl => by
          rcases mem_union.mp hUl with ha5 | hb5
          · have h1 := ctx.hbOf_col c_lo; have h2 := ctx.hb5a_col
            have hbe : ctx.b5a = ctx.bOf c_lo := hall ctx.b5a ctx.hb5a_mem ha5
            have heq : (⟨ctx.b5a, ctx.hb5a_mem⟩ : ↑ctx.L3) = ⟨ctx.bOf c_lo, ctx.hbOf_mem c_lo⟩ := Subtype.ext hbe
            rw [heq, h1] at h2; exact Fin.castSucc_ne_last c_lo h2
          · have h1 := ctx.hbOf_col c_lo; have h2 := ctx.hb5b_col
            have hbe : ctx.b5b = ctx.bOf c_lo := hall ctx.b5b ctx.hb5b_mem hb5
            have heq : (⟨ctx.b5b, ctx.hb5b_mem⟩ : ↑ctx.L3) = ⟨ctx.bOf c_lo, ctx.hbOf_mem c_lo⟩ := Subtype.ext hbe
            rw [heq, h1] at h2; exact Fin.castSucc_ne_last c_lo h2
        have huM : u ∈ M5.biUnion id :=
          ctx.Z_subset_VM5 hM5 hmax (mem_filter.mpr ⟨ctx.mem_W5'_iff.mpr ⟨hu0', hunUl⟩, by omega⟩)
        exact ⟨hd1, hall, huM⟩
    -- Notice z0 ∈ A0 ∩ A1 has need5 z0 = 2, so z0 ∉ sOf c_lo -> z0 ∈ bOf c_lo (with d3 z0 = 1, z0 ∈ VM5)!
    have hz0_ns4 : z0 ∉ (ctx.sOf c_lo).erase ctx.v0 := fun h => by
      have hd1 := (inter_only_U4 z0 hzw0 hzw1 (hA0_sub_U4e (mem_insert_self _ _))).1 h |>.1
      have h3 := ctx.Vstar_d3_1_need5_eq_3 hM5 hmax (mem_biUnion.mpr ⟨c_lo, mem_univ _, h⟩) hd1 hzw0
      omega
    have hz0_b4 : z0 ∈ ctx.bOf c_lo :=
      (mem_union.mp (mem_erase.mp (hA0_sub_U4e (mem_insert_self _ _))).2).resolve_left
        (fun h => hz0_ns4 (mem_erase.mpr ⟨(mem_erase.mp (hA0_sub_U4e (mem_insert_self _ _))).1, h⟩))
    have hz1_ns4 : z1 ∉ (ctx.sOf c_lo).erase ctx.v0 := fun h => by
      have hd1 := (inter_only_U4 z1 hz1w0 hz1w1 (hA1_sub_U4e (mem_insert_self _ _))).1 h |>.1
      have h3 := ctx.Vstar_d3_1_need5_eq_3 hM5 hmax (mem_biUnion.mpr ⟨c_lo, mem_univ _, h⟩) hd1 hz1w0
      omega
    have hz1_b4 : z1 ∈ ctx.bOf c_lo :=
      (mem_union.mp (mem_erase.mp (hA1_sub_U4e (mem_insert_self _ _))).2).resolve_left
        (fun h => hz1_ns4 (mem_erase.mpr ⟨(mem_erase.mp (hA1_sub_U4e (mem_insert_self _ _))).1, h⟩))
    -- Helper: if u ∈ A0 and v ∈ A1 are in sOf c_lo and bOf c_lo (cross-pair), then u ∉ N3 v (since any triple
    -- containing u and v is disjoint from U0 ∪ U1, hence ⊆ V5 = (U5 c_lo).erase v0, so = bOf c_lo, impossible!).
    have cross_not_N3 : ∀ u v : Fin 13, u ∈ A0 → v ∈ A1 →
        (u ∈ (ctx.sOf c_lo).erase ctx.v0 ∧ v ∈ ctx.bOf c_lo ∨
         v ∈ (ctx.sOf c_lo).erase ctx.v0 ∧ u ∈ ctx.bOf c_lo) → v ∉ ctx.N3 u := fun u v huA hvA hcr hN => by
      obtain ⟨_, t, htL, hut, hvt⟩ := (mem_filter.mp hN).2
      have htnv0 : ctx.v0 ∉ t := fun hv0t => by
        rcases ctx.hL3_eq t htL with ⟨k, rfl | rfl⟩ | rfl | rfl
        · rcases hcr with ⟨hus, hvb⟩ | ⟨hvs, hub⟩
          · have hk : k = c_lo := by
              by_contra hne
              exact disjoint_left.mp (ctx.star_disj hne) (mem_erase.mpr ⟨(mem_erase.mp hus).1, hut⟩) hus
            exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (hk ▸ hvt) hvb
          · have hk : k = c_lo := by
              by_contra hne
              exact disjoint_left.mp (ctx.star_disj hne) (mem_erase.mpr ⟨(mem_erase.mp hvs).1, hvt⟩) hvs
            exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (hk ▸ hut) hub
        · exact ctx.hbOf_nv0 k hv0t
        · exact ctx.hb5a_nv0 hv0t
        · exact ctx.hb5b_nv0 hv0t
      have htsub : t ⊆ (ctx.U5 c_lo).erase ctx.v0 := by
        rw [← hV5_U4]; intro x hx
        have hx0 : x ≠ ctx.v0 := fun h => htnv0 (h ▸ hx)
        exact mem_sdiff.mpr ⟨mem_univ _, fun hxU =>
          (mem_union.mp hxU).elim
            (fun h0 => disjoint_left.mp (ctx.weak_triple_disj htL hut (mem_erase.mp (hA0_sub_U4e huA)).1 (hA0_w0 u huA))
              (mem_erase.mpr ⟨hx0, hx⟩) h0)
            (fun h1 => disjoint_left.mp (ctx.weak_triple_disj htL hvt (mem_erase.mp (hA1_sub_U4e hvA)).1 (hA1_w1 v hvA))
              (mem_erase.mpr ⟨hx0, hx⟩) h1)⟩
      have htb := ctx.no_extra_triple_in_U5_erase c_lo htL htsub
      rcases hcr with ⟨hus, _⟩ | ⟨hvs, _⟩
      · exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hus).2 (htb ▸ hut)
      · exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hvs).2 (htb ▸ hvt)
    -- Helper: for any y ∈ V5 \ {z0}, p0 and q0 cover y via N3 ∪ M5; for any y ∈ V5 \ {z1}, p1 and q1 cover y via N3 ∪ M5!
    have hcov0 : ∀ u ∈ ({p0, q0} : Finset (Fin 13)), ∀ y ∈ V5, y ≠ u → y ≠ z0 →
        y ∈ ctx.N3 u ∨ ({u, y} : Finset (Fin 13)) ∈ M5 := fun u hu y hyV5 hyu hyz => by
      have hynU0 : y ∉ ctx.U5 c0 := fun h => (mem_sdiff.mp hyV5).2 (mem_union_left _ h)
      have hynX01 : y ∉ ctx.U5 c1 \ ctx.U5 c0 := fun h => (mem_sdiff.mp hyV5).2 (mem_union_right _ (mem_sdiff.mp h).1)
      rcases mem_insert.mp hu with hup | huq
      · rw [hup] at hyu ⊢; exact ctx.not_mem_E0_imp_N3_or_M5 hyu.symm hpw0.1 hynU0 (hp0_nE y hyz hynX01)
      · rw [mem_singleton.mp huq] at hyu ⊢; exact ctx.not_mem_E0_imp_N3_or_M5 hyu.symm hqw0.1 hynU0 (hq0_nE y hyz hynX01)
    have hcov1 : ∀ u ∈ ({p1, q1} : Finset (Fin 13)), ∀ y ∈ V5, y ≠ u → y ≠ z1 →
        y ∈ ctx.N3 u ∨ ({u, y} : Finset (Fin 13)) ∈ M5 := fun u hu y hyV5 hyu hyz => by
      have hynU1 : y ∉ ctx.U5 c1 := fun h => (mem_sdiff.mp hyV5).2 (mem_union_right _ h)
      have hynX10 : y ∉ ctx.U5 c0 \ ctx.U5 c1 := fun h => (mem_sdiff.mp hyV5).2 (mem_union_left _ (mem_sdiff.mp h).1)
      rcases mem_insert.mp hu with hup | huq
      · rw [hup] at hyu ⊢; exact ctx.not_mem_E0_imp_N3_or_M5 hyu.symm hp1w1.1 hynU1 (hp1_nE y hyz hynX10)
      · rw [mem_singleton.mp huq] at hyu ⊢; exact ctx.not_mem_E0_imp_N3_or_M5 hyu.symm hq1w1.1 hynU1 (hq1_nE y hyz hynX10)
    -- Also z0 ∈ bOf c_lo has d3 z0 = 1 and z0 ∈ VM5! Its M5-partner mz0 MUST be in (sOf c_lo).erase v0!
    obtain ⟨hz0_d1, hz0_only, hz0_M⟩ := (inter_only_U4 z0 hzw0 hzw1 (hA0_sub_U4e (mem_insert_self _ _))).2 hz0_b4
    obtain ⟨mz0, hmz0_ne, _, hmz0_M⟩ := ctx.exists_partner_of_mem_matching hM5 hz0_M
    have hmz0_U4 : mz0 ∈ (ctx.U5 c_lo).erase ctx.v0 := hV5_U4 ▸ mem_sdiff.mpr ⟨mem_univ _, fun hU =>
      (mem_union.mp hU).elim
        (fun h0 => hzw0.2.2.2 ⟨({z0, mz0} : Finset (Fin 13)), hmz0_M, mem_insert_self _ _,
          not_disjoint_iff.mpr ⟨mz0, mem_insert_of_mem (mem_singleton_self _), h0⟩⟩)
        (fun h1 => hzw1.2.2.2 ⟨({z0, mz0} : Finset (Fin 13)), hmz0_M, mem_insert_self _ _,
          not_disjoint_iff.mpr ⟨mz0, mem_insert_of_mem (mem_singleton_self _), h1⟩⟩)⟩
    have hmz0_s4 : mz0 ∈ (ctx.sOf c_lo).erase ctx.v0 :=
      mem_erase.mpr ⟨(mem_erase.mp hmz0_U4).1, (mem_union.mp (mem_erase.mp hmz0_U4).2).resolve_right fun h =>
        ctx.not_subset_L3_of_mem_M5 hM5 hmz0_M (ctx.hbOf_mem c_lo) hmz0_ne
          (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hz0_b4 h⟩
    -- Let s_other be the other vertex of (sOf c_lo).erase v0!
    have hsoth_1 : (((ctx.sOf c_lo).erase ctx.v0).erase mz0).card = 1 := by
      rw [card_erase_of_mem hmz0_s4, card_erase_of_mem (ctx.hsOf_v0 c_lo), ctx.card3 (ctx.hsOf_mem c_lo)]
    obtain ⟨soth, hsoth_eq⟩ := card_eq_one.mp hsoth_1
    have hsoth_in : soth ∈ ((ctx.sOf c_lo).erase ctx.v0).erase mz0 := hsoth_eq.symm ▸ mem_singleton_self soth
    have hsoth_ne_m : soth ≠ mz0 := (mem_erase.mp hsoth_in).1
    have hsoth_s4 : soth ∈ (ctx.sOf c_lo).erase ctx.v0 := (mem_erase.mp hsoth_in).2
    -- Split on |A0 ∩ A1| = 1 vs |A0 ∩ A1| = 2!
    by_cases h5 : (A0 ∪ A1).card = 5
    · -- |A0 ∩ A1| = 1 -> A0 ∩ A1 = {z0}, so z1 = z0, and {p0, q0, p1, q1} = (U5 c_lo).erase v0 \ {z0} (size 4)!
      have hz1_eq_z0 : z1 = z0 := by
        have h1 : (A0 ∩ A1).card = 1 := by
          have := card_union_add_card_inter A0 A1; rw [hA0_card, hA1_card, h5] at this; omega
        have heq : A0 ∩ A1 = {z0} := (eq_of_subset_of_card_le
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_insert_self _ _, hz0_in1⟩))
          (by rw [card_singleton, h1])).symm
        have hz1_inter : z1 ∈ A0 ∩ A1 := mem_inter.mpr ⟨hz1_in0, mem_insert_self _ _⟩
        rw [heq] at hz1_inter; exact mem_singleton.mp hz1_inter
      have hdisj_pq : Disjoint ({p0, q0} : Finset (Fin 13)) ({p1, q1} : Finset (Fin 13)) :=
        disjoint_left.mpr fun x hx0 hx1 => by
          have h1 : (A0 ∩ A1).card = 1 := by
            have := card_union_add_card_inter A0 A1; rw [hA0_card, hA1_card, h5] at this; omega
          have heq : A0 ∩ A1 = {z0} := (eq_of_subset_of_card_le
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_insert_self _ _, hz0_in1⟩))
            (by rw [card_singleton, h1])).symm
          have hxi : x ∈ A0 ∩ A1 := mem_inter.mpr ⟨mem_insert_of_mem hx0, mem_insert_of_mem hx1⟩
          rw [heq] at hxi
          rcases mem_insert.mp hx0 with rfl | hx0'
          · exact hz0p0 (mem_singleton.mp hxi).symm
          · exact hz0q0 ((mem_singleton.mp hx0').symm.trans (mem_singleton.mp hxi)).symm
      have hU4_eq : A0 ∪ A1 = (ctx.U5 c_lo).erase ctx.v0 :=
        eq_of_subset_of_card_le (union_subset hA0_sub_U4e hA1_sub_U4e) (by omega)
      -- Both mz0 and soth are in {p0, q0, p1, q1} (since z0 ∈ bOf c_lo)!
      -- Wait: z0 ∈ bOf c_lo is matched to mz0 ∈ {p0, q0, p1, q1}!
      -- Let b1, b2 be the 2 vertices of (bOf c_lo).erase z0; both are in {p0, q0, p1, q1}!
      have hb_card : ((ctx.bOf c_lo).erase z0).card = 2 := by
        rw [card_erase_of_mem hz0_b4, ctx.card3 (ctx.hbOf_mem c_lo)]
      obtain ⟨b1, b2, hb12, hb_eq⟩ := card_eq_two.mp hb_card
      have hb1_b4 : b1 ∈ ctx.bOf c_lo := mem_of_mem_erase (hb_eq.symm ▸ mem_insert_self _ _)
      have hb2_b4 : b2 ∈ ctx.bOf c_lo := mem_of_mem_erase (hb_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      have hb1_nez : b1 ≠ z0 := (mem_erase.mp (hb_eq.symm ▸ mem_insert_self _ _)).1
      have hb2_nez : b2 ≠ z0 := (mem_erase.mp (hb_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
      -- Helper: any x ∈ (U5 c_lo).erase v0 \ {z0} is either in {p0, q0} or in {p1, q1}!
      have mem_pq_cases : ∀ x ∈ (ctx.U5 c_lo).erase ctx.v0, x ≠ z0 →
          x ∈ ({p0, q0} : Finset (Fin 13)) ∨ x ∈ ({p1, q1} : Finset (Fin 13)) := fun x hx hxz => by
        have hxU : x ∈ A0 ∪ A1 := hU4_eq.symm ▸ hx
        rcases mem_union.mp hxU with h0 | h1
        · exact Or.inl ((mem_insert.mp h0).resolve_left hxz)
        · exact Or.inr ((mem_insert.mp h1).resolve_left (hz1_eq_z0.symm ▸ hxz))
      -- mz0 is ALREADY matched to z0 ({z0, mz0} ∈ M5), so mz0 CANNOT be matched to b1 or b2!
      have hmz_nbM : ∀ b ∈ ({b1, b2} : Finset (Fin 13)), ({mz0, b} : Finset (Fin 13)) ∉ M5 := fun b hb hM => by
        have hbz : b ≠ z0 := by rcases mem_insert.mp hb with rfl | hb'; exact hb1_nez; rw [mem_singleton.mp hb']; exact hb2_nez
        have hne : ({z0, mz0} : Finset (Fin 13)) ≠ {mz0, b} := fun heq => by
          have : z0 ∈ ({mz0, b} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
          rcases mem_insert.mp this with h' | h'; exact hmz0_ne h'; exact hbz (mem_singleton.mp h').symm
        exact disjoint_left.mp (hM5.2 _ hmz0_M _ hM hne)
          (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
      -- Yet mz0 ∈ {p0, q0} or {p1, q1} MUST cover BOTH b1 and b2 via N3 ∪ M5, hence BOTH b1 ∈ N3 mz0 AND b2 ∈ N3 mz0!
      have hmz_cov_b : b1 ∈ ctx.N3 mz0 ∧ b2 ∈ ctx.N3 mz0 := by
        have hb1V5 : b1 ∈ V5 := hV5_U4.symm ▸ mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c_lo (h ▸ hb1_b4), mem_union_right _ hb1_b4⟩
        have hb2V5 : b2 ∈ V5 := hV5_U4.symm ▸ mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c_lo (h ▸ hb2_b4), mem_union_right _ hb2_b4⟩
        have hne1 : b1 ≠ mz0 := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hmz0_s4).2 (h ▸ hb1_b4)
        have hne2 : b2 ≠ mz0 := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hmz0_s4).2 (h ▸ hb2_b4)
        rcases mem_pq_cases mz0 hmz0_U4 hmz0_ne.symm with hm0 | hm1
        · exact ⟨(hcov0 mz0 hm0 b1 hb1V5 hne1 hb1_nez).resolve_right (hmz_nbM b1 (mem_insert_self _ _)),
                 (hcov0 mz0 hm0 b2 hb2V5 hne2 hb2_nez).resolve_right (hmz_nbM b2 (mem_insert_of_mem (mem_singleton_self _)))⟩
        · exact ⟨(hcov1 mz0 hm1 b1 hb1V5 hne1 (hz1_eq_z0 ▸ hb1_nez)).resolve_right (hmz_nbM b1 (mem_insert_self _ _)),
                 (hcov1 mz0 hm1 b2 hb2V5 hne2 (hz1_eq_z0 ▸ hb2_nez)).resolve_right (hmz_nbM b2 (mem_insert_of_mem (mem_singleton_self _)))⟩
      -- IMPOSSIBLE! mz0 ∈ (sOf c_lo).erase v0 has d3 mz0 ≤ 2 (mz0 ∈ Act), so at most 1 non-star triple, which hits bOf c_lo in ≤ 1 vertex!
      have hmz_d2 : ctx.d3 mz0 ≤ 2 := by
        rcases mem_pq_cases mz0 hmz0_U4 hmz0_ne.symm with hm0 | hm1
        · rcases mem_insert.mp hm0 with rfl | hm0'; exact (mem_filter.mp hp0A).2; rw [mem_singleton.mp hm0']; exact (mem_filter.mp hq0A).2
        · rcases mem_insert.mp hm1 with rfl | hm1'; exact (mem_filter.mp hp1A).2; rw [mem_singleton.mp hm1']; exact (mem_filter.mp hq1A).2
      exact ctx.sOf_cover_bOf_le_2 hM5 c_lo hmz0_s4 hmz_d2 (fun b hb => by
        by_cases hbz : b = z0
        · exact Or.inr (hbz ▸ pair_comm z0 mz0 ▸ hmz0_M)
        · have hb' : b ∈ (ctx.bOf c_lo).erase z0 := mem_erase.mpr ⟨hbz, hb⟩
          rw [hb_eq] at hb'; rcases mem_insert.mp hb' with rfl | hb''
          · exact Or.inl hmz_cov_b.1
          · rw [mem_singleton.mp hb'']; exact Or.inl hmz_cov_b.2)
    · -- |A0 ∪ A1| = 4 -> |A0 ∩ A1| = 2! Let q_* be the other vertex of A0 ∩ A1 = {z0, q_*}!
      have h4 : (A0 ∪ A1).card = 4 := by
        have := card_le_card (union_subset hA0_sub_U4e hA1_sub_U4e); omega
      have hi2 : (A0 ∩ A1).card = 2 := by have := card_union_add_card_inter A0 A1; omega
      have hq_1 : ((A0 ∩ A1).erase z0).card = 1 := by
        rw [card_erase_of_mem (mem_inter.mpr ⟨mem_insert_self _ _, hz0_in1⟩), hi2]
      obtain ⟨qs, hqs_eq⟩ := card_eq_one.mp hq_1
      have hqs_in : qs ∈ (A0 ∩ A1).erase z0 := hqs_eq.symm ▸ mem_singleton_self qs
      have hqs_nez : qs ≠ z0 := (mem_erase.mp hqs_in).1
      have hqs_A0 : qs ∈ A0 := (mem_inter.mp (mem_erase.mp hqs_in).2).1
      have hqs_A1 : qs ∈ A1 := (mem_inter.mp (mem_erase.mp hqs_in).2).2
      have hqs_w0 : ctx.isWeakM5 tight2 M5 qs c0 := hA0_w0 qs hqs_A0
      have hqs_w1 : ctx.isWeakM5 tight2 M5 qs c1 := hA1_w1 qs hqs_A1
      have hqs_n2 : ctx.need5 tight2 M5 qs = 2 := by
        have hge := hinter_n2 qs hqs_A0 hqs_A1
        have hle : ctx.need5 tight2 M5 qs ≤ 2 := by
          by_cases hqsb : qs ∈ ctx.bOf c_lo
          · exact ctx.bOf_need5_le_2 hOA hM5 hmax c_lo hqsb
          · have hqss : qs ∈ (ctx.sOf c_lo).erase ctx.v0 :=
              mem_erase.mpr ⟨(mem_erase.mp (hA0_sub_U4e hqs_A0)).1,
                (mem_union.mp (mem_erase.mp (hA0_sub_U4e hqs_A0)).2).resolve_right hqsb⟩
            -- qs ∈ A0 ∩ A1 -> qs ∈ {p0, q0}, AND if qs ∈ sOf c_lo, d3 qs = 1 -> need5 qs = 3 ->
            -- wait: can qs have need5 qs = 3?! If qs ∈ {p0, q0} has need5 qs = 3, its avail(qs, c0) ≤ 3 (since P3!),
            -- contradicting avail ≥ need5 + 1 = 4!!
            have hqs_pq0 : qs ∈ ({p0, q0} : Finset (Fin 13)) := (mem_insert.mp hqs_A0).resolve_left hqs_nez
            have hqs_A : qs ∈ ctx.Act := by
              rcases mem_insert.mp hqs_pq0 with rfl | hq'; exact hp0A; rw [mem_singleton.mp hq']; exact hq0A
            have hd1 := (inter_only_U4 qs hqs_w0 hqs_w1 (hA0_sub_U4e hqs_A0)).1 hqss |>.1
            have h3 := ctx.Vstar_d3_1_need5_eq_3 hM5 hmax (mem_biUnion.mpr ⟨c_lo, mem_univ _, hqss⟩) hd1 hqs_w0
            have hav_le3 : (((ctx.L \ M5).filter fun e => e.card = 2 ∧ qs ∈ e).filter
                fun e => Disjoint e (ctx.U5 c0)).card ≤ 3 := by
              let X := ctx.U5 c1 \ ctx.U5 c0
              have hzX : z0 ∉ X := fun h => hzw1.1 (mem_sdiff.mp h).1
              have hsub : (((ctx.L \ M5).filter fun e => e.card = 2 ∧ qs ∈ e).filter
                  fun e => Disjoint e (ctx.U5 c0)) ⊆ (insert z0 X).image (fun y => ({qs, y} : Finset (Fin 13))) := by
                intro e he
                have he1 := mem_filter.mp (mem_filter.mp he).1
                have h1 : (e.erase qs).card = 1 := by rw [card_erase_of_mem he1.2.2, he1.2.1]
                obtain ⟨y, hy_eq⟩ := card_eq_one.mp h1
                have hye : y ∈ e.erase qs := hy_eq.symm ▸ mem_singleton_self y
                have he_pair : e = {qs, y} := by
                  ext x; constructor
                  · intro hx; by_cases hxq : x = qs
                    · subst hxq; exact mem_insert_self _ _
                    · have : x ∈ e.erase qs := mem_erase.mpr ⟨hxq, hx⟩
                      rw [hy_eq] at this; rw [mem_singleton.mp this]; exact mem_insert_of_mem (mem_singleton_self _)
                  · intro hx; rcases mem_insert.mp hx with rfl | hx
                    · exact he1.2.2
                    · rw [mem_singleton.mp hx]; exact (mem_erase.mp hye).2
                have hy_in : y ∈ insert z0 X := by
                  by_contra hn
                  have heE0 : ({qs, y} : Finset (Fin 13)) ∈
                      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0) :=
                    he_pair ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨he1.1, he1.2.1⟩, (mem_filter.mp he).2⟩
                  rcases mem_insert.mp hqs_pq0 with hqsp | hqsq
                  · exact hp0_nE y (fun h => hn (h ▸ mem_insert_self _ _)) (fun h => hn (mem_insert_of_mem h)) (hqsp ▸ heE0)
                  · exact hq0_nE y (fun h => hn (h ▸ mem_insert_self _ _)) (fun h => hn (mem_insert_of_mem h)) (mem_singleton.mp hqsq ▸ heE0)
                exact mem_image.mpr ⟨y, hy_in, he_pair.symm⟩
              calc _ ≤ ((insert z0 X).image (fun y => ({qs, y} : Finset (Fin 13)))).card := card_le_card hsub
                _ ≤ (insert z0 X).card := card_image_le
                _ = 3 := by rw [card_insert_of_notMem hzX, hX01_2]
            have hav_ge := (ctx.avail_M5_bounds hOA hM5 hqs_A hqs_w0.1).1
            omega
        omega
      -- Therefore qs ∈ bOf c_lo too (just like z0!), with d3 qs = 1, only triple bOf c_lo, and qs ∈ VM5!
      have hqs_ns4 : qs ∉ (ctx.sOf c_lo).erase ctx.v0 := fun h => by
        have hd1 := (inter_only_U4 qs hqs_w0 hqs_w1 (hA0_sub_U4e hqs_A0)).1 h |>.1
        have h3 := ctx.Vstar_d3_1_need5_eq_3 hM5 hmax (mem_biUnion.mpr ⟨c_lo, mem_univ _, h⟩) hd1 hqs_w0
        omega
      have hqs_b4 : qs ∈ ctx.bOf c_lo :=
        (mem_union.mp (mem_erase.mp (hA0_sub_U4e hqs_A0)).2).resolve_left
          (fun h => hqs_ns4 (mem_erase.mpr ⟨(mem_erase.mp (hA0_sub_U4e hqs_A0)).1, h⟩))
      obtain ⟨_, hqs_only, hqs_M⟩ := (inter_only_U4 qs hqs_w0 hqs_w1 (hA0_sub_U4e hqs_A0)).2 hqs_b4
      -- Both z0 and qs are in bOf c_lo and in VM5, with partners in (sOf c_lo).erase v0 = {mz0, soth}!
      -- So {qs, soth} ∈ M5!
      obtain ⟨mqs, hmqs_ne, _, hmqs_M⟩ := ctx.exists_partner_of_mem_matching hM5 hqs_M
      have hmqs_U4 : mqs ∈ (ctx.U5 c_lo).erase ctx.v0 := hV5_U4 ▸ mem_sdiff.mpr ⟨mem_univ _, fun hU =>
        (mem_union.mp hU).elim
          (fun h0 => hqs_w0.2.2.2 ⟨({qs, mqs} : Finset (Fin 13)), hmqs_M, mem_insert_self _ _,
            not_disjoint_iff.mpr ⟨mqs, mem_insert_of_mem (mem_singleton_self _), h0⟩⟩)
          (fun h1 => hqs_w1.2.2.2 ⟨({qs, mqs} : Finset (Fin 13)), hmqs_M, mem_insert_self _ _,
            not_disjoint_iff.mpr ⟨mqs, mem_insert_of_mem (mem_singleton_self _), h1⟩⟩)⟩
      have hmqs_s4 : mqs ∈ (ctx.sOf c_lo).erase ctx.v0 :=
        mem_erase.mpr ⟨(mem_erase.mp hmqs_U4).1, (mem_union.mp (mem_erase.mp hmqs_U4).2).resolve_right fun h =>
          ctx.not_subset_L3_of_mem_M5 hM5 hmqs_M (ctx.hbOf_mem c_lo) hmqs_ne
            (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hqs_b4 h⟩
      have hmqs_eq_soth : mqs = soth := by
        have hne : mqs ≠ mz0 := fun h => by
          have hne_e : ({z0, mz0} : Finset (Fin 13)) ≠ {qs, mqs} := fun heq => by
            have : z0 ∈ ({qs, mqs} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp this with h1 | h1; exact hqs_nez h1.symm; exact hmz0_ne (h ▸ mem_singleton.mp h1)
          exact disjoint_left.mp (hM5.2 _ hmz0_M _ hmqs_M hne_e)
            (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
        have h1 : mqs ∈ ((ctx.sOf c_lo).erase ctx.v0).erase mz0 := mem_erase.mpr ⟨hne, hmqs_s4⟩
        rw [hsoth_eq] at h1; exact mem_singleton.mp h1
      have hqs_soth_M : ({qs, soth} : Finset (Fin 13)) ∈ M5 := hmqs_eq_soth ▸ hmqs_M
      -- Now look at qs ∈ {p0, q0} (since qs ∈ A0 and qs ≠ z0)!
      -- qs has NO E0-edge to mz0 (since mz0 ∈ V5, mz0 ≠ qs, mz0 ≠ z0)!
      -- Yet mz0 ∉ N3 qs (only triple of qs is bOf c_lo, which does not contain mz0 ∈ sOf c_lo!)
      -- AND {qs, mz0} ∉ M5 (since {qs, soth} ∈ M5 and soth ≠ mz0)! CONTRADICTION!
      have hqs_pq0 : qs ∈ ({p0, q0} : Finset (Fin 13)) := (mem_insert.mp hqs_A0).resolve_left hqs_nez
      have hmz_ne_qs : mz0 ≠ qs := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hmz0_s4).2 (h ▸ hqs_b4)
      have hmz_nNqs : mz0 ∉ ctx.N3 qs := fun hN => by
        obtain ⟨_, t, htL, hqst, hmzt⟩ := (mem_filter.mp hN).2
        have htb := hqs_only t htL hqst
        exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hmz0_s4).2 (htb ▸ hmzt)
      have hmz_nMqs : ({qs, mz0} : Finset (Fin 13)) ∉ M5 := fun hM => by
        have hne : ({qs, soth} : Finset (Fin 13)) ≠ {qs, mz0} := fun heq => by
          have : soth ∈ ({qs, mz0} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp this with h' | h'
          · exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hsoth_s4).2 (h' ▸ hqs_b4)
          · exact hsoth_ne_m (mem_singleton.mp h')
        exact disjoint_left.mp (hM5.2 _ hqs_soth_M _ hM hne) (mem_insert_self _ _) (mem_insert_self _ _)
      exact (hcov0 qs hqs_pq0 mz0 (hV5_U4.symm ▸ hmz0_U4) hmz_ne_qs hmz0_ne.symm).elim hmz_nNqs hmz_nMqs
  -- Now either V5 = (U5 c_lo).erase v0 (closed above!), OR |A0 ∪ A1| = 4 and the 5th vertex r of (U5 c_lo).erase v0
  -- is in (sOf c_lo).erase v0 and NOT in V5 (so r ∈ U5 c0 ∪ U5 c1)!
  by_cases hV5eq : V5 = (ctx.U5 c_lo).erase ctx.v0
  · exact close_when_V5_eq_U4e hV5eq
  · -- Extract the unique vertex r ∈ (U5 c_lo).erase v0 \ (A0 ∪ A1), which must be in (sOf c_lo).erase v0 and in U0 ∪ U1!
    have h4 : (A0 ∪ A1).card = 4 := by
      have hle := card_le_card (union_subset hA0_sub_U4e hA1_sub_U4e)
      by_contra hne4
      have h5 : (A0 ∪ A1).card = 5 := by omega
      have h1 : A0 ∪ A1 = V5 := eq_of_subset_of_card_le (union_subset hA0_sub_V5 hA1_sub_V5) (by omega)
      have h2 : A0 ∪ A1 = (ctx.U5 c_lo).erase ctx.v0 :=
        eq_of_subset_of_card_le (union_subset hA0_sub_U4e hA1_sub_U4e) (by omega)
      exact hV5eq (h1.symm.trans h2)
    have hr_card : ((ctx.U5 c_lo).erase ctx.v0 \ (A0 ∪ A1)).card = 1 := by
      have h := card_sdiff_add_card_eq_card (union_subset hA0_sub_U4e hA1_sub_U4e); omega
    obtain ⟨r, hr_eq⟩ := card_eq_one.mp hr_card
    have hr_in : r ∈ (ctx.U5 c_lo).erase ctx.v0 \ (A0 ∪ A1) := hr_eq.symm ▸ mem_singleton_self r
    have hr_U4 : r ∈ (ctx.U5 c_lo).erase ctx.v0 := (mem_sdiff.mp hr_in).1
    have hr_nU : r ∉ A0 ∪ A1 := (mem_sdiff.mp hr_in).2
    have hr_nV5 : r ∉ V5 := fun hrV5 => by
      apply hV5eq
      refine (eq_of_subset_of_card_le (fun x hx => ?_) (by omega)).symm
      by_cases hxU : x ∈ A0 ∪ A1
      · exact (union_subset hA0_sub_V5 hA1_sub_V5) hxU
      · have : x ∈ (ctx.U5 c_lo).erase ctx.v0 \ (A0 ∪ A1) := mem_sdiff.mpr ⟨hx, hxU⟩
        rw [hr_eq] at this; exact mem_singleton.mp this ▸ hrV5
    have hr0 : r ≠ ctx.v0 := (mem_erase.mp hr_U4).1
    have hr_U01 : r ∈ ctx.U5 c0 ∪ ctx.U5 c1 := by
      by_contra hn; exact hr_nV5 (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
    -- r cannot be in bOf c_lo (both A0 and A1 hit bOf c_lo since |(sOf c_lo).erase v0| = 2 < 3)!
    have hr_s4 : r ∈ (ctx.sOf c_lo).erase ctx.v0 := by
      refine mem_erase.mpr ⟨hr0, (mem_union.mp (mem_erase.mp hr_U4).2).resolve_right fun hrb => ?_⟩
      have hhit0 : ∃ x ∈ A0, x ∈ ctx.bOf c_lo := by
        by_contra hno; push Not at hno
        have hsub0 : A0 ⊆ (ctx.sOf c_lo).erase ctx.v0 := fun x hx =>
          mem_erase.mpr ⟨(mem_erase.mp (hA0_sub_U4e hx)).1,
            (mem_union.mp (mem_erase.mp (hA0_sub_U4e hx)).2).resolve_right (hno x hx)⟩
        have := card_le_card hsub0
        rw [hA0_card, card_erase_of_mem (ctx.hsOf_v0 c_lo), ctx.card3 (ctx.hsOf_mem c_lo)] at this; omega
      have hhit1 : ∃ x ∈ A1, x ∈ ctx.bOf c_lo := by
        by_contra hno; push Not at hno
        have hsub1 : A1 ⊆ (ctx.sOf c_lo).erase ctx.v0 := fun x hx =>
          mem_erase.mpr ⟨(mem_erase.mp (hA1_sub_U4e hx)).1,
            (mem_union.mp (mem_erase.mp (hA1_sub_U4e hx)).2).resolve_right (hno x hx)⟩
        have := card_le_card hsub1
        rw [hA1_card, card_erase_of_mem (ctx.hsOf_v0 c_lo), ctx.card3 (ctx.hsOf_mem c_lo)] at this; omega
      obtain ⟨x0, hx0A, hx0b⟩ := hhit0
      obtain ⟨x1, hx1A, hx1b⟩ := hhit1
      rcases mem_union.mp hr_U01 with h0 | h1
      · exact disjoint_left.mp (ctx.weak_triple_disj (ctx.hbOf_mem c_lo) hx0b
          (fun h => ctx.hbOf_nv0 c_lo (h ▸ hx0b)) (hA0_w0 x0 hx0A)) (mem_erase.mpr ⟨hr0, hrb⟩) h0
      · exact disjoint_left.mp (ctx.weak_triple_disj (ctx.hbOf_mem c_lo) hx1b
          (fun h => ctx.hbOf_nv0 c_lo (h ▸ hx1b)) (hA1_w1 x1 hx1A)) (mem_erase.mpr ⟨hr0, hrb⟩) h1
    -- Let s' be the other vertex of (sOf c_lo).erase v0! Then s' ∈ A0 ∪ A1 and bOf c_lo ⊆ A0 ∪ A1!
    have hs'_1 : (((ctx.sOf c_lo).erase ctx.v0).erase r).card = 1 := by
      rw [card_erase_of_mem hr_s4, card_erase_of_mem (ctx.hsOf_v0 c_lo), ctx.card3 (ctx.hsOf_mem c_lo)]
    obtain ⟨s', hs'_eq⟩ := card_eq_one.mp hs'_1
    have hs'_in : s' ∈ ((ctx.sOf c_lo).erase ctx.v0).erase r := hs'_eq.symm ▸ mem_singleton_self s'
    have hs'_ne_r : s' ≠ r := (mem_erase.mp hs'_in).1
    have hs'_s4 : s' ∈ (ctx.sOf c_lo).erase ctx.v0 := (mem_erase.mp hs'_in).2
    have hs'_U : s' ∈ A0 ∪ A1 := by
      by_contra hn
      have : s' ∈ (ctx.U5 c_lo).erase ctx.v0 \ (A0 ∪ A1) :=
        mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hs'_s4).1, mem_union_left _ (mem_erase.mp hs'_s4).2⟩, hn⟩
      rw [hr_eq] at this; exact hs'_ne_r (mem_singleton.mp this)
    have hb4_sub_U : ctx.bOf c_lo ⊆ A0 ∪ A1 := fun x hx => by
      by_contra hn
      have hxr : x ≠ r := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hr_s4).2 (h ▸ hx)
      have : x ∈ (ctx.U5 c_lo).erase ctx.v0 \ (A0 ∪ A1) :=
        mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h0 => ctx.hbOf_nv0 c_lo (h0 ▸ hx), mem_union_right _ hx⟩, hn⟩
      rw [hr_eq] at this; exact hxr (mem_singleton.mp this)
    -- Symmetric helper: assuming s' ∈ Aa \ Ab (so Ab = bOf c_lo, Aa = {s'} ∪ (Aa ∩ Ab)) for (ca, cb) = (c0, c1) or (c1, c0)!
    have kill_asym : ∀ (ca cb : Fin 5) (za pa qa zb pb qb : Fin 13),
        ca ≠ cb →
        za ≠ pa → za ≠ qa → pa ≠ qa → zb ≠ pb → zb ≠ qb → pb ≠ qb →
        pa ∈ ctx.Act → qa ∈ ctx.Act → pb ∈ ctx.Act → qb ∈ ctx.Act →
        1 ≤ ctx.need5 tight2 M5 pb → 1 ≤ ctx.need5 tight2 M5 qb →
        (∀ v ∈ ({za, pa, qa} : Finset (Fin 13)), v ∈ ({zb, pb, qb} : Finset (Fin 13)) → 2 ≤ ctx.need5 tight2 M5 v) →
        za ∈ ({zb, pb, qb} : Finset (Fin 13)) → zb ∈ ({za, pa, qa} : Finset (Fin 13)) →
        (∀ v ∈ ({za, pa, qa} : Finset (Fin 13)), ctx.isWeakM5 tight2 M5 v ca) →
        (∀ v ∈ ({zb, pb, qb} : Finset (Fin 13)), ctx.isWeakM5 tight2 M5 v cb) →
        ({za, pa, qa} : Finset (Fin 13)) ∪ {zb, pb, qb} = A0 ∪ A1 →
        (∀ y : Fin 13, y ≠ za → y ∉ ctx.U5 cb \ ctx.U5 ca → ({pa, y} : Finset (Fin 13)) ∉
          ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 ca)) →
        (∀ y : Fin 13, y ≠ za → y ∉ ctx.U5 cb \ ctx.U5 ca → ({qa, y} : Finset (Fin 13)) ∉
          ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 ca)) →
        (∀ y : Fin 13, y ≠ zb → y ∉ ctx.U5 ca \ ctx.U5 cb → ({pb, y} : Finset (Fin 13)) ∉
          ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 cb)) →
        (∀ y : Fin 13, y ≠ zb → y ∉ ctx.U5 ca \ ctx.U5 cb → ({qb, y} : Finset (Fin 13)) ∉
          ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 cb)) →
        s' ∈ ({za, pa, qa} : Finset (Fin 13)) → s' ∉ ({zb, pb, qb} : Finset (Fin 13)) →
        (univ \ (ctx.U5 ca ∪ ctx.U5 cb)) = V5 → False := by
      intro ca cb za pa qa zb pb qb _ hzap hzaq hpaq hzbp hzbq hpbq hpaA hqaA hpbA hqbA hpb_n1 hqb_n1
        hinter2 hza_b hzb_a hwa hwb hUeq hpa_nE hqa_nE hpb_nE hqb_nE hs'_a hs'_nb hV5eq'
      let Aa : Finset (Fin 13) := {za, pa, qa}
      let Ab : Finset (Fin 13) := {zb, pb, qb}
      have hAa_card : Aa.card = 3 := by dsimp only [Aa]; rw [card_insert_of_notMem (by simp [hzap, hzaq]), card_pair hpaq]
      have hAb_card : Ab.card = 3 := by dsimp only [Ab]; rw [card_insert_of_notMem (by simp [hzbp, hzbq]), card_pair hpbq]
      -- Since Aa ∪ Ab = A0 ∪ A1 has size 4 and s' ∈ Aa \ Ab, we have bOf c_lo = Ab!
      have hAb_eq_b4 : Ab = ctx.bOf c_lo := by
        have hsub : ctx.bOf c_lo ⊆ Ab := fun x hx => by
          have hxU : x ∈ Aa ∪ Ab := hUeq.symm ▸ hb4_sub_U hx
          by_contra hxnAb
          have hxs' : x = s' := by
            have h1 : (Aa \ Ab).card = 1 := by
              have h := card_sdiff_add_card_eq_card (subset_union_right (s₁ := Aa) (s₂ := Ab))
              have hs : (Aa ∪ Ab) \ Ab = Aa \ Ab := by
                ext y; simp only [mem_sdiff, mem_union]
                exact ⟨fun ⟨hu, hn⟩ => ⟨hu.resolve_right hn, hn⟩, fun ⟨ha, hn⟩ => ⟨Or.inl ha, hn⟩⟩
              rw [hs, hUeq, h4, hAb_card] at h; omega
            have heq : Aa \ Ab = {s'} := (eq_of_subset_of_card_le
              (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hs'_a, hs'_nb⟩)) (by rw [card_singleton, h1])).symm
            have hxin : x ∈ Aa \ Ab := mem_sdiff.mpr ⟨(mem_union.mp hxU).resolve_right hxnAb, hxnAb⟩
            rw [heq] at hxin; exact mem_singleton.mp hxin
          exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hs'_s4).2 (hxs' ▸ hx)
        exact (eq_of_subset_of_card_le hsub (by rw [hAb_card, ctx.card3 (ctx.hbOf_mem c_lo)])).symm
      have hs'_ne_za : s' ≠ za := fun h => hs'_nb (h ▸ hza_b)
      have hs'_pqa : s' ∈ ({pa, qa} : Finset (Fin 13)) := (mem_insert.mp hs'_a).resolve_left hs'_ne_za
      have hs'_d2 : ctx.d3 s' ≤ 2 := by
        rcases mem_insert.mp hs'_pqa with rfl | hs''; exact (mem_filter.mp hpaA).2; rw [mem_singleton.mp hs'']; exact (mem_filter.mp hqaA).2
      -- Helper for covering in ca / cb:
      have hcov_a : ∀ u ∈ ({pa, qa} : Finset (Fin 13)), ∀ y ∈ V5, y ≠ u → y ≠ za →
          y ∈ ctx.N3 u ∨ ({u, y} : Finset (Fin 13)) ∈ M5 := fun u hu y hyV5 hyu hyz => by
        have hyV5' : y ∈ univ \ (ctx.U5 ca ∪ ctx.U5 cb) := hV5eq'.symm ▸ hyV5
        have hynUa : y ∉ ctx.U5 ca := fun h => (mem_sdiff.mp hyV5').2 (mem_union_left _ h)
        have hynX : y ∉ ctx.U5 cb \ ctx.U5 ca := fun h => (mem_sdiff.mp hyV5').2 (mem_union_right _ (mem_sdiff.mp h).1)
        rcases mem_insert.mp hu with hup | huq
        · rw [hup] at hyu ⊢; exact ctx.not_mem_E0_imp_N3_or_M5 hyu.symm (hwa pa (mem_insert_of_mem (mem_insert_self _ _))).1 hynUa (hpa_nE y hyz hynX)
        · rw [mem_singleton.mp huq] at hyu ⊢; exact ctx.not_mem_E0_imp_N3_or_M5 hyu.symm (hwa qa (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))).1 hynUa (hqa_nE y hyz hynX)
      have hcov_b : ∀ u ∈ ({pb, qb} : Finset (Fin 13)), ∀ y ∈ V5, y ≠ u → y ≠ zb →
          y ∈ ctx.N3 u ∨ ({u, y} : Finset (Fin 13)) ∈ M5 := fun u hu y hyV5 hyu hyz => by
        have hyV5' : y ∈ univ \ (ctx.U5 ca ∪ ctx.U5 cb) := hV5eq'.symm ▸ hyV5
        have hynUb : y ∉ ctx.U5 cb := fun h => (mem_sdiff.mp hyV5').2 (mem_union_right _ h)
        have hynX : y ∉ ctx.U5 ca \ ctx.U5 cb := fun h => (mem_sdiff.mp hyV5').2 (mem_union_left _ (mem_sdiff.mp h).1)
        rcases mem_insert.mp hu with hup | huq
        · rw [hup] at hyu ⊢; exact ctx.not_mem_E0_imp_N3_or_M5 hyu.symm (hwb pb (mem_insert_of_mem (mem_insert_self _ _))).1 hynUb (hpb_nE y hyz hynX)
        · rw [mem_singleton.mp huq] at hyu ⊢; exact ctx.not_mem_E0_imp_N3_or_M5 hyu.symm (hwb qb (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))).1 hynUb (hqb_nE y hyz hynX)
      have hU_sub_V5 : Aa ∪ Ab ⊆ V5 := hUeq.symm ▸ union_subset hA0_sub_V5 hA1_sub_V5
      have hs'_V5 : s' ∈ V5 := hU_sub_V5 (mem_union_left _ hs'_a)
      -- If zb ≠ za: then za ∈ {pb, qb}, so {za, s'} ∉ E_b too -> s' covers ALL 3 of bOf c_lo = Ab!
      by_cases hzz : zb = za
      · -- zb = za! Let w5 be the 5th vertex of V5 \ (Aa ∪ Ab)!
        have hw5_1 : (V5 \ (Aa ∪ Ab)).card = 1 := by
          have h := card_sdiff_add_card_eq_card hU_sub_V5
          have h4' : (Aa ∪ Ab).card = 4 := by dsimp only [Aa, Ab]; rw [hUeq, h4]
          rw [h4', hV5_card] at h; omega
        obtain ⟨w5, hw5_eq⟩ := card_eq_one.mp hw5_1
        have hw5_in : w5 ∈ V5 \ (Aa ∪ Ab) := hw5_eq.symm ▸ mem_singleton_self w5
        have hw5_V5 : w5 ∈ V5 := (mem_sdiff.mp hw5_in).1
        have hw5_nU : w5 ∉ Aa ∪ Ab := (mem_sdiff.mp hw5_in).2
        have hw5_nez : w5 ≠ za := fun h => hw5_nU (mem_union_left _ (h ▸ mem_insert_self _ _))
        have hw5_nes' : w5 ≠ s' := fun h => hw5_nU (mem_union_left _ (h ▸ hs'_a))
        have hw5_nb4 : w5 ∉ ctx.bOf c_lo := fun h => hw5_nU (mem_union_right _ (hAb_eq_b4.symm ▸ h))
        -- {pb, qb} = Ab.erase zb = (bOf c_lo).erase za; exactly one of pb, qb is in Aa (call it x), the other is not (call it y1)!
        have hpb_V5 : pb ∈ V5 := hU_sub_V5 (mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _)))
        have hqb_V5 : qb ∈ V5 := hU_sub_V5 (mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
        have hpb_b4 : pb ∈ ctx.bOf c_lo := hAb_eq_b4 ▸ mem_insert_of_mem (mem_insert_self _ _)
        have hqb_b4 : qb ∈ ctx.bOf c_lo := hAb_eq_b4 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        -- s' covers pb, qb, w5 via N3 s' ∪ {ms'}!
        have hs'_pb := hcov_a s' hs'_pqa pb hpb_V5 (fun h => hs'_nb (h ▸ mem_insert_of_mem (mem_insert_self _ _))) (hzz ▸ hzbp.symm)
        have hs'_qb := hcov_a s' hs'_pqa qb hqb_V5 (fun h => hs'_nb (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) (hzz ▸ hzbq.symm)
        have hs'_w5 := hcov_a s' hs'_pqa w5 hw5_V5 hw5_nes' hw5_nez
        -- Since s' ∈ sOf c_lo has d3 s' ≤ 2, at most 1 of {pb, qb} can be in N3 s' (else 2 non-star triples or 1 hitting bOf c_lo in 2)!
        --Wait: if pb, qb ∈ N3 s', then their triples ≠ sOf c_lo, so same triple t (by d3 s' ≤ 2), contradicting hlin3 with bOf c_lo!
        have hnot_both_N : ¬ (pb ∈ ctx.N3 s' ∧ qb ∈ ctx.N3 s') := fun ⟨h1, h2⟩ => by
          obtain ⟨_, t1, ht1L, hs1, hpb1⟩ := (mem_filter.mp h1).2
          obtain ⟨_, t2, ht2L, hs2, hqb2⟩ := (mem_filter.mp h2).2
          have ht1_ns : t1 ≠ ctx.sOf c_lo := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (h ▸ hpb1) hpb_b4
          have ht2_ns : t2 ≠ ctx.sOf c_lo := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (h ▸ hqb2) hqb_b4
          have ht_eq : t1 = t2 := by
            by_contra hne
            have h3 : ({ctx.sOf c_lo, t1, t2} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun t => s' ∈ t := fun t ht => by
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · exact mem_filter.mpr ⟨ctx.hsOf_mem c_lo, (mem_erase.mp hs'_s4).2⟩
              · exact mem_filter.mpr ⟨ht1L, hs1⟩
              · exact mem_filter.mpr ⟨ht2L, hs2⟩
            have := card_le_card h3; rw [card_insert_of_notMem (by simp [ht1_ns.symm, ht2_ns.symm]), card_pair hne] at this
            change 3 ≤ ctx.d3 s' at this; omega
          have ht1_nb4 : t1 ≠ ctx.bOf c_lo := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hs'_s4).2 (h ▸ hs1)
          have h2sub : ({pb, qb} : Finset (Fin 13)) ⊆ t1 ∩ ctx.bOf c_lo := fun x hx => by
            rcases mem_insert.mp hx with rfl | hx
            · exact mem_inter.mpr ⟨hpb1, hpb_b4⟩
            · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨ht_eq ▸ hqb2, hqb_b4⟩
          have := (card_le_card h2sub).trans (ctx.hlin3 ht1L (ctx.hbOf_mem c_lo) ht1_nb4)
          rw [card_pair hpbq] at this; omega
        -- Therefore ONE of {pb, qb} is M5-partner of s', and the OTHER AND w5 are in N3 s' (in the SAME non-star triple tp0 = {s', w5, u})!
        have kill_match_pair : ∀ (x y : Fin 13), x ∈ ({pb, qb} : Finset (Fin 13)) → y ∈ ({pb, qb} : Finset (Fin 13)) → x ≠ y →
            x ∈ Aa →
            (∀ u ∈ ({pb, qb} : Finset (Fin 13)), u ∈ ctx.bOf c_lo) →
            (∀ u ∈ ({pb, qb} : Finset (Fin 13)), u ∈ ctx.Act) →
            (∀ u ∈ ({pb, qb} : Finset (Fin 13)), 1 ≤ ctx.need5 tight2 M5 u) →
            (({s', x} : Finset (Fin 13)) ∈ M5 ∧ y ∈ ctx.N3 s' ∨
             ({s', y} : Finset (Fin 13)) ∈ M5 ∧ x ∈ ctx.N3 s') → False := by
          intro x y hx_pq hy_pq hxy hx_Aa hpq_b4 hpq_Act hpq_n1 hcase
          have hx_b4 := hpq_b4 x hx_pq
          have hy_b4 := hpq_b4 y hy_pq
          have hx_Act := hpq_Act x hx_pq
          have hy_Act := hpq_Act y hy_pq
          have hx_n2 : 2 ≤ ctx.need5 tight2 M5 x := hinter2 x hx_Aa (mem_insert_of_mem hx_pq)
          have hy_n1 : 1 ≤ ctx.need5 tight2 M5 y := hpq_n1 y hy_pq
          have hx_w5 : w5 ∈ ctx.N3 x ∨ ({x, w5} : Finset (Fin 13)) ∈ M5 :=
            hcov_b x hx_pq w5 hw5_V5 (fun h => hw5_nb4 (h ▸ hx_b4)) (hzz ▸ hw5_nez)
          have hy_w5 : w5 ∈ ctx.N3 y ∨ ({y, w5} : Finset (Fin 13)) ∈ M5 :=
            hcov_b y hy_pq w5 hw5_V5 (fun h => hw5_nb4 (h ▸ hy_b4)) (hzz ▸ hw5_nez)
          rcases hcase with ⟨hsxM, hyNs'⟩ | ⟨hsyM, hxNs'⟩
          · -- {s', x} ∈ M5 -> {x, w5} ∉ M5 -> w5 ∈ N3 x -> d3 x = 2, x ∈ VM5 -> need5 x ≤ 1, contradicts need5 x ≥ 2!
            have hxw_nM : ({x, w5} : Finset (Fin 13)) ∉ M5 := fun hM => by
              have hne : ({s', x} : Finset (Fin 13)) ≠ {x, w5} := fun heq => by
                have : s' ∈ ({x, w5} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
                rcases mem_insert.mp this with h' | h'
                · exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hs'_s4).2 (h' ▸ hx_b4)
                · exact hw5_nes' (mem_singleton.mp h').symm
              exact disjoint_left.mp (hM5.2 _ hsxM _ hM hne)
                (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
            have hxwN : w5 ∈ ctx.N3 x := hx_w5.resolve_right hxw_nM
            obtain ⟨_, tx, htxL, hxtx, hw5tx⟩ := (mem_filter.mp hxwN).2
            have htx_nb4 : tx ≠ ctx.bOf c_lo := fun h => hw5_nb4 (h ▸ hw5tx)
            have hxd2 : 2 ≤ ctx.d3 x := by
              have h2 : ({ctx.bOf c_lo, tx} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun t => x ∈ t := fun t ht => by
                rcases mem_insert.mp ht with rfl | ht
                · exact mem_filter.mpr ⟨ctx.hbOf_mem c_lo, hx_b4⟩
                · rw [mem_singleton.mp ht]; exact mem_filter.mpr ⟨htxL, hxtx⟩
              have := card_le_card h2; rw [card_pair htx_nb4.symm] at this; exact this
            have hxM : x ∈ M5.biUnion id :=
              mem_biUnion.mpr ⟨({s', x} : Finset (Fin 13)), hsxM, mem_insert_of_mem (mem_singleton_self _)⟩
            simp only [need5, if_pos hx_Act, if_pos hxM] at hx_n2
            split_ifs at hx_n2 <;> omega
          · -- {s', y} ∈ M5 and x ∈ N3 s' (via triple tx ≠ bOf c_lo, tx ≠ sOf c_lo)!
            -- So x is in TWO non-star triples bOf c_lo and tx -> x ∉ Vstar (else d3 x ≥ 3) -> x ∈ Out -> x ∈ tight2 -> need5 x ≤ 1!
            obtain ⟨_, tx, htxL, hs'tx, hxtx⟩ := (mem_filter.mp hxNs').2
            have htx_nb4 : tx ≠ ctx.bOf c_lo := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hs'_s4).2 (h ▸ hs'tx)
            have htx_nv0 : ctx.v0 ∉ tx := fun hv0 => by
              rcases ctx.hL3_eq tx htxL with ⟨k, rfl | rfl⟩ | rfl | rfl
              · have hk : k = c_lo := by
                  by_contra hne
                  exact disjoint_left.mp (ctx.star_disj hne) (mem_erase.mpr ⟨(mem_erase.mp hs'_s4).1, hs'tx⟩) hs'_s4
                exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (hk ▸ hxtx) hx_b4
              · exact ctx.hbOf_nv0 k hv0
              · exact ctx.hb5a_nv0 hv0
              · exact ctx.hb5b_nv0 hv0
            have hxd2 : 2 ≤ ctx.d3 x := by
              have h2 : ({ctx.bOf c_lo, tx} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun t => x ∈ t := fun t ht => by
                rcases mem_insert.mp ht with rfl | ht
                · exact mem_filter.mpr ⟨ctx.hbOf_mem c_lo, hx_b4⟩
                · rw [mem_singleton.mp ht]; exact mem_filter.mpr ⟨htxL, hxtx⟩
              have := card_le_card h2; rw [card_pair htx_nb4.symm] at this; exact this
            have hxnV : x ∉ ctx.Vstar := fun hxV => by
              obtain ⟨k, _, hxk⟩ := mem_biUnion.mp hxV
              have hne1 : ctx.sOf k ≠ ctx.bOf c_lo := fun h => ctx.hbOf_nv0 c_lo (h ▸ ctx.hsOf_v0 k)
              have hne2 : ctx.sOf k ≠ tx := fun h => htx_nv0 (h ▸ ctx.hsOf_v0 k)
              have h3 : ({ctx.sOf k, ctx.bOf c_lo, tx} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun t => x ∈ t := fun t ht => by
                simp only [mem_insert, mem_singleton] at ht
                rcases ht with rfl | rfl | rfl
                · exact mem_filter.mpr ⟨ctx.hsOf_mem k, (mem_erase.mp hxk).2⟩
                · exact mem_filter.mpr ⟨ctx.hbOf_mem c_lo, hx_b4⟩
                · exact mem_filter.mpr ⟨htxL, hxtx⟩
              have := card_le_card h3
              rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair htx_nb4.symm] at this
              have hle2 := (mem_filter.mp hx_Act).2; change 3 ≤ ctx.d3 x at this; omega
            have hx0 : x ≠ ctx.v0 := fun h => ctx.hbOf_nv0 c_lo (h ▸ hx_b4)
            have hxt2 : x ∈ tight2 := hOA (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hx0, mem_univ _⟩, hxnV⟩, hx_Act⟩)
            simp only [need5, if_pos hx_Act, if_pos hxt2] at hx_n2
            split_ifs at hx_n2 <;> omega
        -- Check which of pb, qb is in Aa (at least one must be since |Aa ∩ Ab| = 2 and zb = za)!
        have hpq_hit_Aa : pb ∈ Aa ∨ qb ∈ Aa := by
          by_contra hno; push Not at hno
          have hsub : Aa ∩ Ab ⊆ {za} := fun v hv => by
            have hvAb := (mem_inter.mp hv).2
            simp only [Ab, mem_insert, mem_singleton] at hvAb
            rcases hvAb with rfl | rfl | rfl
            · exact hzz ▸ mem_singleton_self _
            · exact absurd (mem_inter.mp hv).1 hno.1
            · exact absurd (mem_inter.mp hv).1 hno.2
          have hi2 : (Aa ∩ Ab).card = 2 := by
            have := card_union_add_card_inter Aa Ab; rw [hUeq, h4, hAa_card, hAb_card] at this; omega
          have := card_le_card hsub; rw [hi2, card_singleton] at this; omega
        have hpq_b4 : ∀ u ∈ ({pb, qb} : Finset (Fin 13)), u ∈ ctx.bOf c_lo := fun u hu => by
          rcases mem_insert.mp hu with rfl | hu'; exact hpb_b4; rw [mem_singleton.mp hu']; exact hqb_b4
        have hpq_Act : ∀ u ∈ ({pb, qb} : Finset (Fin 13)), u ∈ ctx.Act := fun u hu => by
          rcases mem_insert.mp hu with rfl | hu'; exact hpbA; rw [mem_singleton.mp hu']; exact hqbA
        have hpq_n1 : ∀ u ∈ ({pb, qb} : Finset (Fin 13)), 1 ≤ ctx.need5 tight2 M5 u := fun u hu => by
          rcases mem_insert.mp hu with rfl | hu'; exact hpb_n1; rw [mem_singleton.mp hu']; exact hqb_n1
        have hcase_pq : ({s', pb} : Finset (Fin 13)) ∈ M5 ∧ qb ∈ ctx.N3 s' ∨
            ({s', qb} : Finset (Fin 13)) ∈ M5 ∧ pb ∈ ctx.N3 s' := by
          rcases hs'_pb with hpN | hpM <;> rcases hs'_qb with hqN | hqM
          · exact absurd ⟨hpN, hqN⟩ hnot_both_N
          · exact Or.inr ⟨hqM, hpN⟩
          · exact Or.inl ⟨hpM, hqN⟩
          · have hne : ({s', pb} : Finset (Fin 13)) ≠ {s', qb} := fun heq => by
              have : pb ∈ ({s', qb} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
              rcases mem_insert.mp this with h' | h'
              · exact disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hs'_s4).2 (h' ▸ hpb_b4)
              · exact hpbq (mem_singleton.mp h')
            exact (disjoint_left.mp (hM5.2 _ hpM _ hqM hne) (mem_insert_self _ _) (mem_insert_self _ _)).elim
        rcases hpq_hit_Aa with hpb_Aa | hqb_Aa
        · exact kill_match_pair pb qb (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hpbq hpb_Aa
            hpq_b4 hpq_Act hpq_n1 hcase_pq
        · exact kill_match_pair qb pb (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _) hpbq.symm hqb_Aa
            hpq_b4 hpq_Act hpq_n1 (hcase_pq.elim Or.inr Or.inl)
      · -- zb ≠ za -> za ∈ {pb, qb} -> s' covers ALL 3 of bOf c_lo = Ab via N3 s' ∪ {ms'}, contradicting sOf_cover_bOf_le_2!
        have hza_pqb : za ∈ ({pb, qb} : Finset (Fin 13)) := (mem_insert.mp hza_b).resolve_left (Ne.symm hzz)
        exact ctx.sOf_cover_bOf_le_2 hM5 c_lo hs'_s4 hs'_d2 (fun b hb => by
          have hbAb : b ∈ Ab := hAb_eq_b4.symm ▸ hb
          have hbV5 : b ∈ V5 := hU_sub_V5 (mem_union_right _ hbAb)
          have hbs' : b ≠ s' := fun h => hs'_nb (h ▸ hbAb)
          by_cases hbz : b = za
          · rcases hcov_b za hza_pqb s' hs'_V5 hs'_ne_za (fun h => hs'_nb (h ▸ mem_insert_self _ _)) with hN | hM
            · obtain ⟨_, t, htL, hzat, hs't⟩ := (mem_filter.mp hN).2
              exact Or.inl (hbz ▸ mem_filter.mpr ⟨mem_univ _, hs'_ne_za.symm, t, htL, hs't, hzat⟩)
            · exact Or.inr (hbz ▸ pair_comm za s' ▸ hM)
          · exact hcov_a s' hs'_pqa b hbV5 hbs' hbz)
    -- s' cannot be in BOTH A0 and A1 (else r ∉ U0 ∪ U1 by weak_triple_disj on sOf c_lo, contradicting hr_U01)!
    by_cases hs'0 : s' ∈ A0
    · have hs'n1 : s' ∉ A1 := fun hs'1 => by
        rcases mem_union.mp hr_U01 with h0 | h1
        · exact disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem c_lo) (mem_erase.mp hs'_s4).2
            (mem_erase.mp hs'_s4).1 (hA0_w0 s' hs'0)) hr_s4 h0
        · exact disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem c_lo) (mem_erase.mp hs'_s4).2
            (mem_erase.mp hs'_s4).1 (hA1_w1 s' hs'1)) hr_s4 h1
      exact kill_asym c0 c1 z0 p0 q0 z1 p1 q1 hc01 hz0p0 hz0q0 hp0q0 hz1p1 hz1q1 hp1q1
        hp0A hq0A hp1A hq1A hp1_n1 hq1_n1 hinter_n2 hz0_in1 hz1_in0 hA0_w0 hA1_w1 rfl
        hp0_nE hq0_nE hp1_nE hq1_nE hs'0 hs'n1 rfl
    · have hs'1 : s' ∈ A1 := (mem_union.mp hs'_U).resolve_left hs'0
      exact kill_asym c1 c0 z1 p1 q1 z0 p0 q0 hc01.symm hz1p1 hz1q1 hp1q1 hz0p0 hz0q0 hp0q0
        hp1A hq1A hp0A hq0A hp0_n1 hq0_n1 (fun v hv1 hv0 => hinter_n2 v hv0 hv1)
        hz1_in0 hz0_in1 hA1_w1 hA0_w0 (union_comm A1 A0)
        hp1_nE hq1_nE hp0_nE hq0_nE hs'1 hs'0 (by dsimp only [V5]; rw [union_comm])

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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro L v0 s b a5 b5 _E _P _T _d _U _VS _O _W _A _dis
    hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
    t M S F cl _K _sc _V _nd _wk
    hOA hMK hMdis hMmax hScard hF2 hcl_nF hFprop hP3
  let ctx := mkBal6Ctx L v0 s b a5 b5 hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
  have hScard : ∀ v, (S v).card = ctx.need5 t M v := hScard
  have hM5 : ctx.IsK5Matching M := ⟨hMK, hMdis⟩
  have hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M :=
    fun M' hM' => hMmax M' hM'.1 hM'.2
  have hv_act : ∀ c ∈ F, ∀ v, c ∈ S v → v ∈ ctx.Act ∧ 1 ≤ ctx.need5 t M v ∧ ctx.d3 v ≤ 2 := fun c _ v hv => by
    have hn1 : 1 ≤ ctx.need5 t M v := by rw [← hScard v]; exact card_pos.mpr ⟨c, hv⟩
    have hvA : v ∈ ctx.Act := by by_contra h; have : ctx.need5 t M v = 0 := (by simp [need5, h]); omega
    exact ⟨hvA, hn1, (mem_filter.mp hvA).2⟩
  obtain ⟨c0, c1, hc01, hFeq⟩ := card_eq_two.mp hF2
  have hc0F : c0 ∈ F := hFeq.symm ▸ mem_insert_self _ _
  have hc1F : c1 ∈ F := hFeq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hc0l : c0 ≠ cl := fun h => hcl_nF (h ▸ hc0F)
  have hc1l : c1 ≠ cl := fun h => hcl_nF (h ▸ hc1F)
  have hA_in_U4 : ∀ ca ∈ F, ∀ na ∈ F, ca ≠ na →
      ∃ za pa qa : Fin 13, za ≠ pa ∧ za ≠ qa ∧ pa ≠ qa ∧
        univ.filter (ca ∈ S ·) = {za, pa, qa} ∧ za ∈ univ.filter (na ∈ S ·) ∧
        pa ∉ ctx.U5 na ∧ qa ∉ ctx.U5 na ∧
        za ∈ ctx.U5 cl ∧ pa ∈ ctx.U5 cl ∧ qa ∈ ctx.U5 cl ∧
        (ctx.U5 na \ ctx.U5 ca).card = 2 ∧
        ({pa, qa} : Finset (Fin 13)) ∉ (((ctx.L \ M).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 ca)) ∧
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
      hz_U4, hpq_U4.1, hpq_U4.2, hX2, hpq_nE, fun y h1 h2 => (hy_nE y h1 h2).1, fun y h1 h2 => (hy_nE y h1 h2).2⟩
  obtain ⟨z0, p0, q0, hz0p0, hz0q0, hp0q0, hA0_eq, hz0_1, hp0_nU1, hq0_nU1,
    hz0_U4, hp0_U4, hq0_U4, hX01_2, hp0q0_nE, hp0_nE, hq0_nE⟩ := hA_in_U4 c0 hc0F c1 hc1F hc01
  obtain ⟨z1, p1, q1, hz1p1, hz1q1, hp1q1, hA1_eq, hz1_0, hp1_nU0, hq1_nU0,
    hz1_U4, hp1_U4, hq1_U4, _, hp1q1_nE, hp1_nE, hq1_nE⟩ := hA_in_U4 c1 hc1F c0 hc0F hc01.symm
  have hz0_in0 : z0 ∈ univ.filter (c0 ∈ S ·) := hA0_eq.symm ▸ mem_insert_self _ _
  have hp0_in0 : p0 ∈ univ.filter (c0 ∈ S ·) := hA0_eq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
  have hq0_in0 : q0 ∈ univ.filter (c0 ∈ S ·) := hA0_eq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have hz1_in1 : z1 ∈ univ.filter (c1 ∈ S ·) := hA1_eq.symm ▸ mem_insert_self _ _
  have hp1_in1 : p1 ∈ univ.filter (c1 ∈ S ·) := hA1_eq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
  have hq1_in1 : q1 ∈ univ.filter (c1 ∈ S ·) := hA1_eq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have hz0_A := hv_act c0 hc0F z0 (mem_filter.mp hz0_in0).2
  have hp0_A := hv_act c0 hc0F p0 (mem_filter.mp hp0_in0).2
  have hq0_A := hv_act c0 hc0F q0 (mem_filter.mp hq0_in0).2
  have hz1_A := hv_act c1 hc1F z1 (mem_filter.mp hz1_in1).2
  have hp1_A := hv_act c1 hc1F p1 (mem_filter.mp hp1_in1).2
  have hq1_A := hv_act c1 hc1F q1 (mem_filter.mp hq1_in1).2
  have hz0_n2 : ctx.need5 t M z0 = 2 := by
    rw [← hScard z0]
    have hsub1 : ({c0, c1} : Finset (Fin 5)) ⊆ S z0 :=
      insert_subset (mem_filter.mp hz0_in0).2 (singleton_subset_iff.mpr (mem_filter.mp hz0_1).2)
    have hsub2 : S z0 ⊆ {c0, c1} := hFeq ▸ ((hFprop c0 hc0F).2 z0 (mem_filter.mp hz0_in0).2).2.1
    rw [Subset.antisymm hsub2 hsub1, card_pair hc01]
  have hz1_n2 : ctx.need5 t M z1 = 2 := by
    rw [← hScard z1]
    have hsub1 : ({c0, c1} : Finset (Fin 5)) ⊆ S z1 :=
      insert_subset (mem_filter.mp hz1_0).2 (singleton_subset_iff.mpr (mem_filter.mp hz1_in1).2)
    have hsub2 : S z1 ⊆ {c0, c1} := hFeq ▸ ((hFprop c1 hc1F).2 z1 (mem_filter.mp hz1_in1).2).2.1
    rw [Subset.antisymm hsub2 hsub1, card_pair hc01]
  exact ctx.no_double_P3_in_U4 hOA hM5 hmax hc01 hc0l hc1l
    hz0p0 hz0q0 hp0q0 hz1p1 hz1q1 hp1q1
    hz0_A.1 hp0_A.1 hq0_A.1 hz1_A.1 hp1_A.1 hq1_A.1
    hz0_n2 hz1_n2 hp0_A.2.1 hq0_A.2.1 hp1_A.2.1 hq1_A.2.1
    (fun v hv0 hv1 => by
      rw [← hScard v]
      have hv0' : v ∈ univ.filter (c0 ∈ S ·) := hA0_eq.symm ▸ hv0
      have hv1' : v ∈ univ.filter (c1 ∈ S ·) := hA1_eq.symm ▸ hv1
      have hle := card_le_card (insert_subset (mem_filter.mp hv0').2 (singleton_subset_iff.mpr (mem_filter.mp hv1').2))
      rwa [card_pair hc01] at hle)
    (hA1_eq ▸ hz0_1) (hA0_eq ▸ hz1_0)
    (fun v hv => by have hv' : v ∈ univ.filter (c0 ∈ S ·) := hA0_eq.symm ▸ hv; exact (isWeakM5_iff_raw ctx).mpr ((hFprop c0 hc0F).2 v (mem_filter.mp hv').2).1)
    (fun v hv => by have hv' : v ∈ univ.filter (c1 ∈ S ·) := hA1_eq.symm ▸ hv; exact (isWeakM5_iff_raw ctx).mpr ((hFprop c1 hc1F).2 v (mem_filter.mp hv').2).1)
    (insert_subset hz0_U4 (insert_subset hp0_U4 (singleton_subset_iff.mpr hq0_U4)))
    (insert_subset hz1_U4 (insert_subset hp1_U4 (singleton_subset_iff.mpr hq1_U4)))
    hX01_2
    (fun h => hp0_nU1 (mem_sdiff.mp h).1) (fun h => hq0_nU1 (mem_sdiff.mp h).1)
    (fun h => hp1_nU0 (mem_sdiff.mp h).1) (fun h => hq1_nU0 (mem_sdiff.mp h).1)
    hp0q0_nE hp0_nE hq0_nE hp1q1_nE hp1_nE hq1_nE
