import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
import Mathlib

/-! Proof of Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1. -/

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


lemma v0_mem_U5 (ctx : Bal6Ctx) (c : Fin 5) : ctx.v0 ∈ ctx.U5 c :=
  mem_union_left _ (ctx.hsOf_v0 c)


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


lemma K5_mem_eq_pair (ctx : Bal6Ctx) {e : Finset (Fin 13)} (he : e ∈ ctx.K5) :
    ∃ x y : Fin 13, x ≠ y ∧ x ∈ ctx.W5 ∧ y ∈ ctx.W5 ∧ e = {x, y} := by
  have he2 : e.card = 2 := (mem_filter.mp (mem_filter.mp he).1).2
  have heW : e ⊆ ctx.W5 := (mem_filter.mp he).2
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he2
  exact ⟨x, y, hxy, heW (mem_insert_self _ _), heW (mem_insert_of_mem (mem_singleton_self _)), rfl⟩


def IsK5Matching (ctx : Bal6Ctx) (M : Finset (Finset (Fin 13))) : Prop :=
  M ⊆ ctx.K5 ∧ ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2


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


def need5 (ctx : Bal6Ctx) (tight2 : Finset (Fin 13)) (M : Finset (Finset (Fin 13)))
    (v : Fin 13) : ℕ :=
  if v ∈ ctx.Act then
    6 - 2 * ctx.d3 v - (if v ∈ tight2 then 1 else 0) - (if v ∈ M.biUnion id then 1 else 0)
  else 0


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


lemma mem_E0_imp_not_N3_and_not_M5 (ctx : Bal6Ctx) {M5 : Finset (Finset (Fin 13))} {c0 : Fin 5}
    {u w : Fin 13} (huw : u ≠ w)
    (hE0 : ({u, w} : Finset (Fin 13)) ∈
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0)) :
    w ∉ ctx.N3 u ∧ ({u, w} : Finset (Fin 13)) ∉ M5 := by
  have h1 := mem_filter.mp (mem_filter.mp hE0).1
  have hL : ({u, w} : Finset (Fin 13)) ∈ ctx.L := (mem_sdiff.mp h1.1).1
  have hnM : ({u, w} : Finset (Fin 13)) ∉ M5 := (mem_sdiff.mp h1.1).2
  refine ⟨fun hN3 => ?_, hnM⟩
  obtain ⟨_, b, hbL3, hub, hwb⟩ := (mem_filter.mp hN3).2
  have hbL := (mem_filter.mp hbL3).1
  have hb3 := ctx.card3 hbL3
  have hne : b ≠ {u, w} := fun h => by rw [h, card_pair huw] at hb3; omega
  have hle1 := ctx.hlin b hbL {u, w} hL hne
  have hsub : ({u, w} : Finset (Fin 13)) ⊆ b ∩ {u, w} := fun x hx =>
    mem_inter.mpr ⟨by rcases mem_insert.mp hx with rfl | h; exact hub; exact mem_singleton.mp h ▸ hwb, hx⟩
  have := (card_pair huw).symm.le.trans ((card_le_card hsub).trans hle1)
  omega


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


lemma matching_cover_3_with_break
    (E0 : Finset (Finset (Fin 13))) (hE0 : ∀ e ∈ E0, e.card = 2)
    (z p q : Fin 13) (hzp : z ≠ p) (hzq : z ≠ q) (hpq : p ≠ q)
    (X : Finset (Fin 13)) (hX2 : 2 ≤ X.card) (hzX : z ∉ X)
    (hz_adj_X : ∀ x ∈ X, ({z, x} : Finset (Fin 13)) ∈ E0)
    (hdeg_p : 2 ≤ (E0.filter fun e => p ∈ e).card)
    (hdeg_q : 2 ≤ (E0.filter fun e => q ∈ e).card) :
    (∃ M0 : Finset (Finset (Fin 13)), M0 ⊆ E0 ∧
      (∀ e₁ ∈ M0, ∀ e₂ ∈ M0, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      ({z, p, q} : Finset (Fin 13)) ⊆ M0.biUnion id ∧
      (∀ e ∈ M0, ¬ Disjoint e ({z, p, q} : Finset (Fin 13))) ∧
      ∃ x ∈ X, ({z, x} : Finset (Fin 13)) ∈ M0) ∨
    -- O1: X = {p, q}, {p, q} ∈ E0, and p, q have no neighbors outside {z, p, q}
    (X = {p, q} ∧ ({p, q} : Finset (Fin 13)) ∈ E0 ∧
      (∀ y : Fin 13, y ≠ z → y ≠ q → ({p, y} : Finset (Fin 13)) ∉ E0) ∧
      (∀ y : Fin 13, y ≠ z → y ≠ p → ({q, y} : Finset (Fin 13)) ∉ E0)) ∨
    -- O2: {p, q} ∉ E0, p, q ∉ X, and ∃ w ∉ {z, p, q} with N(p), N(q) ⊆ {z, w}
    (({p, q} : Finset (Fin 13)) ∉ E0 ∧ p ∉ X ∧ q ∉ X ∧
      ∃ w : Fin 13, w ≠ z ∧ w ≠ p ∧ w ≠ q ∧
        (∀ y : Fin 13, y ≠ z → y ≠ w → ({p, y} : Finset (Fin 13)) ∉ E0) ∧
        (∀ y : Fin 13, y ≠ z → y ≠ w → ({q, y} : Finset (Fin 13)) ∉ E0)) ∨
    -- P3: {p, q} ∉ E0, p, q ∉ X, |X| = 2, and N(p), N(q) ⊆ {z} ∪ X
    (({p, q} : Finset (Fin 13)) ∉ E0 ∧ p ∉ X ∧ q ∉ X ∧ X.card = 2 ∧
      (∀ y : Fin 13, y ≠ z → y ∉ X → ({p, y} : Finset (Fin 13)) ∉ E0) ∧
      (∀ y : Fin 13, y ≠ z → y ∉ X → ({q, y} : Finset (Fin 13)) ∉ E0)) := by
  let Np : Finset (Fin 13) := univ.filter fun y => y ≠ p ∧ ({p, y} : Finset (Fin 13)) ∈ E0
  let Nq : Finset (Fin 13) := univ.filter fun y => y ≠ q ∧ ({q, y} : Finset (Fin 13)) ∈ E0
  have hNp_card : 2 ≤ Np.card := by
    have hinj : (E0.filter fun e => p ∈ e).card ≤ Np.card := by
      have hmap : ∀ e ∈ E0.filter fun e => p ∈ e, ∃ y ∈ Np, e = {p, y} := by
        intro e he
        have heE := (mem_filter.mp he).1
        have hpe := (mem_filter.mp he).2
        have he2 := hE0 e heE
        have h1 : (e.erase p).card = 1 := by rw [card_erase_of_mem hpe, he2]
        obtain ⟨y, hy_eq⟩ := card_eq_one.mp h1
        have hye : y ∈ e.erase p := hy_eq.symm ▸ mem_singleton_self y
        have hyp : y ≠ p := (mem_erase.mp hye).1
        have he_pair : e = {p, y} := by
          ext u; constructor
          · intro hu; by_cases hup : u = p
            · subst hup; exact mem_insert_self _ _
            · have : u ∈ e.erase p := mem_erase.mpr ⟨hup, hu⟩
              rw [hy_eq] at this; rw [mem_singleton.mp this]; exact mem_insert_of_mem (mem_singleton_self _)
          · intro hu; rcases mem_insert.mp hu with rfl | hu
            · exact hpe
            · rw [mem_singleton.mp hu]; exact (mem_erase.mp hye).2
        exact ⟨y, mem_filter.mpr ⟨mem_univ _, hyp, he_pair ▸ heE⟩, he_pair⟩
      have hsub : (E0.filter fun e => p ∈ e) ⊆ Np.image (fun y => ({p, y} : Finset (Fin 13))) := fun e he => by
        obtain ⟨y, hy, rfl⟩ := hmap e he
        exact mem_image.mpr ⟨y, hy, rfl⟩
      exact (card_le_card hsub).trans card_image_le
    omega
  have hNq_card : 2 ≤ Nq.card := by
    have hinj : (E0.filter fun e => q ∈ e).card ≤ Nq.card := by
      have hmap : ∀ e ∈ E0.filter fun e => q ∈ e, ∃ y ∈ Nq, e = {q, y} := by
        intro e he
        have heE := (mem_filter.mp he).1
        have hqe := (mem_filter.mp he).2
        have he2 := hE0 e heE
        have h1 : (e.erase q).card = 1 := by rw [card_erase_of_mem hqe, he2]
        obtain ⟨y, hy_eq⟩ := card_eq_one.mp h1
        have hye : y ∈ e.erase q := hy_eq.symm ▸ mem_singleton_self y
        have hyq : y ≠ q := (mem_erase.mp hye).1
        have he_pair : e = {q, y} := by
          ext u; constructor
          · intro hu; by_cases huq : u = q
            · subst huq; exact mem_insert_self _ _
            · have : u ∈ e.erase q := mem_erase.mpr ⟨huq, hu⟩
              rw [hy_eq] at this; rw [mem_singleton.mp this]; exact mem_insert_of_mem (mem_singleton_self _)
          · intro hu; rcases mem_insert.mp hu with rfl | hu
            · exact hqe
            · rw [mem_singleton.mp hu]; exact (mem_erase.mp hye).2
        exact ⟨y, mem_filter.mpr ⟨mem_univ _, hyq, he_pair ▸ heE⟩, he_pair⟩
      have hsub : (E0.filter fun e => q ∈ e) ⊆ Nq.image (fun y => ({q, y} : Finset (Fin 13))) := fun e he => by
        obtain ⟨y, hy, rfl⟩ := hmap e he
        exact mem_image.mpr ⟨y, hy, rfl⟩
      exact (card_le_card hsub).trans card_image_le
    omega
  -- Helper: build a 2-edge matching {e1, e2}
  have mk2 : ∀ (x : Fin 13) (hxX : x ∈ X) (e2 : Finset (Fin 13)) (he2 : e2 ∈ E0),
      Disjoint ({z, x} : Finset (Fin 13)) e2 →
      p ∈ ({z, x} : Finset (Fin 13)) ∪ e2 → q ∈ ({z, x} : Finset (Fin 13)) ∪ e2 →
      ¬ Disjoint e2 ({z, p, q} : Finset (Fin 13)) →
      ∃ M0 : Finset (Finset (Fin 13)), M0 ⊆ E0 ∧
        (∀ e₁ ∈ M0, ∀ e₂ ∈ M0, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        ({z, p, q} : Finset (Fin 13)) ⊆ M0.biUnion id ∧
        (∀ e ∈ M0, ¬ Disjoint e ({z, p, q} : Finset (Fin 13))) ∧
        ∃ x' ∈ X, ({z, x'} : Finset (Fin 13)) ∈ M0 := by
    intro x hxX e2 he2 hdisj hpM hqM he2hit
    refine ⟨{{z, x}, e2}, ?_, ?_, ?_, ?_, x, hxX, mem_insert_self _ _⟩
    · intro e he; rcases mem_insert.mp he with rfl | he
      · exact hz_adj_X x hxX
      · rw [mem_singleton.mp he]; exact he2
    · intro e₁ h1 e₂ h2 hne
      rcases mem_insert.mp h1 with rfl | h1 <;> rcases mem_insert.mp h2 with rfl | h2
      · exact absurd rfl hne
      · rw [mem_singleton.mp h2]; exact hdisj
      · rw [mem_singleton.mp h1]; exact hdisj.symm
      · rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne; exact absurd rfl hne
    · intro u hu
      have hbi : ({{z, x}, e2} : Finset (Finset (Fin 13))).biUnion id = {z, x} ∪ e2 := by
        simp [biUnion_insert]
      rw [hbi]
      rcases mem_insert.mp hu with rfl | hu
      · exact mem_union_left _ (mem_insert_self _ _)
      · rcases mem_insert.mp hu with rfl | hu
        · exact hpM
        · rw [mem_singleton.mp hu]; exact hqM
    · intro e he; rcases mem_insert.mp he with rfl | he
      · rw [not_disjoint_iff]; exact ⟨z, mem_insert_self _ _, mem_insert_self _ _⟩
      · rw [mem_singleton.mp he]; exact he2hit
  -- Helper: build a 3-edge matching {{z, x}, {p, y1}, {q, y2}}
  have mk3 : ∀ (x : Fin 13) (hxX : x ∈ X) (y1 y2 : Fin 13),
      x ≠ p → x ≠ q → y1 ∈ Np → y2 ∈ Nq →
      y1 ≠ z → y1 ≠ x → y1 ≠ q → y2 ≠ z → y2 ≠ x → y2 ≠ p → y1 ≠ y2 →
      ∃ M0 : Finset (Finset (Fin 13)), M0 ⊆ E0 ∧
        (∀ e₁ ∈ M0, ∀ e₂ ∈ M0, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        ({z, p, q} : Finset (Fin 13)) ⊆ M0.biUnion id ∧
        (∀ e ∈ M0, ¬ Disjoint e ({z, p, q} : Finset (Fin 13))) ∧
        ∃ x' ∈ X, ({z, x'} : Finset (Fin 13)) ∈ M0 := by
    intro x hxX y1 y2 hxp hxq hy1 hy2 hy1z hy1x hy1q hy2z hy2x hy2p hy12
    have hzx : z ≠ x := fun h => hzX (h ▸ hxX)
    have hp1 : ({p, y1} : Finset (Fin 13)) ∈ E0 := (mem_filter.mp hy1).2.2
    have hq2 : ({q, y2} : Finset (Fin 13)) ∈ E0 := (mem_filter.mp hy2).2.2
    have hd12 : Disjoint ({z, x} : Finset (Fin 13)) {p, y1} := by
      rw [disjoint_left]; intro u hu1 hu2
      simp only [mem_insert, mem_singleton] at hu1 hu2; omega
    have hd13 : Disjoint ({z, x} : Finset (Fin 13)) {q, y2} := by
      rw [disjoint_left]; intro u hu1 hu2
      simp only [mem_insert, mem_singleton] at hu1 hu2; omega
    have hd23 : Disjoint ({p, y1} : Finset (Fin 13)) {q, y2} := by
      rw [disjoint_left]; intro u hu1 hu2
      simp only [mem_insert, mem_singleton] at hu1 hu2; omega
    refine ⟨{{z, x}, {p, y1}, {q, y2}}, ?_, ?_, ?_, ?_, x, hxX, mem_insert_self _ _⟩
    · intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact hz_adj_X x hxX
      · exact hp1
      · exact hq2
    · intro e₁ h1 e₂ h2 hne
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hd12
      · exact hd13
      · exact hd12.symm
      · exact absurd rfl hne
      · exact hd23
      · exact hd13.symm
      · exact hd23.symm
      · exact absurd rfl hne
    · intro u hu; simp only [mem_biUnion, id_eq, mem_insert, mem_singleton] at hu ⊢
      rcases hu with hu | hu | hu
      · rw [hu]; exact ⟨({z, x} : Finset (Fin 13)), Or.inl rfl, mem_insert_self _ _⟩
      · rw [hu]; exact ⟨({p, y1} : Finset (Fin 13)), Or.inr (Or.inl rfl), mem_insert_self _ _⟩
      · rw [hu]; exact ⟨({q, y2} : Finset (Fin 13)), Or.inr (Or.inr rfl), mem_insert_self _ _⟩
    · intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · rw [not_disjoint_iff]; exact ⟨z, mem_insert_self _ _, mem_insert_self _ _⟩
      · rw [not_disjoint_iff]; exact ⟨p, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
      · rw [not_disjoint_iff]; exact ⟨q, mem_insert_self _ _, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩
  -- Case 1: ∃ x ∈ X, x ≠ p ∧ x ≠ q
  by_cases hx_out : ∃ x ∈ X, x ≠ p ∧ x ≠ q
  · -- Subcase 1a: {p, q} ∈ E0 -> immediately 2-edge matching {{z, x}, {p, q}}!
    by_cases hpqE : ({p, q} : Finset (Fin 13)) ∈ E0
    · obtain ⟨x, hxX, hxp, hxq⟩ := hx_out
      refine Or.inl (mk2 x hxX {p, q} hpqE ?_ ?_ ?_ ?_)
      · rw [disjoint_left]; intro u hu1 hu2
        simp only [mem_insert, mem_singleton] at hu1 hu2
        rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;> contradiction
      · exact mem_union_right _ (mem_insert_self _ _)
      · exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
      · rw [not_disjoint_iff]; exact ⟨p, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
    · -- Subcase 1b: p ∈ X -> if Nq has a vertex y ∉ {z, p}, 2-edge matching {{z, p}, {q, y}}!
      -- Wait: since {p, q} ∉ E0, p ∉ Nq! And |Nq| ≥ 2, so Nq.erase z is nonempty (contains y ≠ z, p, q)!
      by_cases hpX : p ∈ X
      · have hNq_er : (Nq.erase z).Nonempty := by
          rw [← card_pos]; have := card_erase_le (s := Nq) (a := z)
          by_cases hzN : z ∈ Nq
          · rw [card_erase_of_mem hzN]; omega
          · rw [erase_eq_of_notMem hzN]; omega
        obtain ⟨y, hy⟩ := hNq_er
        have hyz : y ≠ z := (mem_erase.mp hy).1
        have hyNq : y ∈ Nq := (mem_erase.mp hy).2
        have hyq : y ≠ q := (mem_filter.mp hyNq).2.1
        have hqyE : ({q, y} : Finset (Fin 13)) ∈ E0 := (mem_filter.mp hyNq).2.2
        have hyp : y ≠ p := fun h => hpqE (by rw [pair_comm, ← h]; exact hqyE)
        refine Or.inl (mk2 p hpX {q, y} hqyE ?_ ?_ ?_ ?_)
        · rw [disjoint_left]; intro u hu1 hu2
          simp only [mem_insert, mem_singleton] at hu1 hu2
          rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;> contradiction
        · exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
        · exact mem_union_right _ (mem_insert_self _ _)
        · rw [not_disjoint_iff]; exact ⟨q, mem_insert_self _ _, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩
      · by_cases hqX : q ∈ X
        · have hNp_er : (Np.erase z).Nonempty := by
            rw [← card_pos]
            by_cases hzN : z ∈ Np
            · rw [card_erase_of_mem hzN]; omega
            · rw [erase_eq_of_notMem hzN]; omega
          obtain ⟨y, hy⟩ := hNp_er
          have hyz : y ≠ z := (mem_erase.mp hy).1
          have hyNp : y ∈ Np := (mem_erase.mp hy).2
          have hyp : y ≠ p := (mem_filter.mp hyNp).2.1
          have hpyE : ({p, y} : Finset (Fin 13)) ∈ E0 := (mem_filter.mp hyNp).2.2
          have hyq : y ≠ q := fun h => hpqE (h ▸ hpyE)
          refine Or.inl (mk2 q hqX {p, y} hpyE ?_ ?_ ?_ ?_)
          · rw [disjoint_left]; intro u hu1 hu2
            simp only [mem_insert, mem_singleton] at hu1 hu2
            rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;> contradiction
          · exact mem_union_right _ (mem_insert_self _ _)
          · exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
          · rw [not_disjoint_iff]; exact ⟨p, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
        · -- Now {p, q} ∉ E0, p ∉ X, q ∉ X!
          have hp_nq : q ∉ Np := fun h => hpqE (mem_filter.mp h).2.2
          have hq_np : p ∉ Nq := fun h => hpqE (by rw [pair_comm]; exact (mem_filter.mp h).2.2)
          let Ap := Np.erase z
          let Aq := Nq.erase z
          have hAp_pos : 1 ≤ Ap.card := by
            dsimp only [Ap]
            by_cases hz : z ∈ Np
            · rw [card_erase_of_mem hz]; omega
            · rw [erase_eq_of_notMem hz]; omega
          have hAq_pos : 1 ≤ Aq.card := by
            dsimp only [Aq]
            by_cases hz : z ∈ Nq
            · rw [card_erase_of_mem hz]; omega
            · rw [erase_eq_of_notMem hz]; omega
          -- Check if we can find x ∈ X, y1 ∈ Ap, y2 ∈ Aq all pairwise distinct!
          by_cases hgood3 : ∃ x ∈ X, ∃ y1 ∈ Ap, ∃ y2 ∈ Aq, y1 ≠ x ∧ y2 ≠ x ∧ y1 ≠ y2
          · obtain ⟨x, hxX, y1, hy1, y2, hy2, h1x, h2x, h12⟩ := hgood3
            have hxp : x ≠ p := fun h => hpX (h ▸ hxX)
            have hxq : x ≠ q := fun h => hqX (h ▸ hxX)
            have hy1z : y1 ≠ z := (mem_erase.mp hy1).1
            have hy1N : y1 ∈ Np := (mem_erase.mp hy1).2
            have hy1q : y1 ≠ q := fun h => hp_nq (h ▸ hy1N)
            have hy2z : y2 ≠ z := (mem_erase.mp hy2).1
            have hy2N : y2 ∈ Nq := (mem_erase.mp hy2).2
            have hy2p : y2 ≠ p := fun h => hq_np (h ▸ hy2N)
            exact Or.inl (mk3 x hxX y1 y2 hxp hxq hy1N hy2N hy1z h1x hy1q hy2z h2x hy2p h12)
          · push Not at hgood3
            -- Either Ap = Aq = {w} (O2!), or |X| = 2 and Ap ∪ Aq ⊆ X (P3!)!
            by_cases hsame1 : ∃ w : Fin 13, Ap ⊆ {w} ∧ Aq ⊆ {w}
            · obtain ⟨w, hApw, hAqw⟩ := hsame1
              obtain ⟨y1, hy1⟩ := card_pos.mp hAp_pos
              have hw_eq : y1 = w := mem_singleton.mp (hApw hy1)
              subst hw_eq
              have hwz : y1 ≠ z := (mem_erase.mp hy1).1
              have hwp : y1 ≠ p := (mem_filter.mp (mem_erase.mp hy1).2).2.1
              have hwq : y1 ≠ q := fun h => hp_nq (h ▸ (mem_erase.mp hy1).2)
              refine Or.inr (Or.inr (Or.inl ⟨hpqE, hpX, hqX, y1, hwz, hwp, hwq, ?_, ?_⟩))
              · intro y hyz hyw hE
                by_cases hyp : y = p
                · subst hyp; have := hE0 _ hE; simp at this
                · have hyAp : y ∈ Ap := mem_erase.mpr ⟨hyz, mem_filter.mpr ⟨mem_univ _, hyp, hE⟩⟩
                  exact hyw (mem_singleton.mp (hApw hyAp))
              · intro y hyz hyw hE
                by_cases hyq : y = q
                · subst hyq; have := hE0 _ hE; simp at this
                · have hyAq : y ∈ Aq := mem_erase.mpr ⟨hyz, mem_filter.mpr ⟨mem_univ _, hyq, hE⟩⟩
                  exact hyw (mem_singleton.mp (hAqw hyAq))
            · -- Not (Ap ⊆ {w} ∧ Aq ⊆ {w}): so ∃ y1 ∈ Ap, ∃ y2 ∈ Aq, y1 ≠ y2!
              have hpair : ∃ y1 ∈ Ap, ∃ y2 ∈ Aq, y1 ≠ y2 := by
                obtain ⟨y1, hy1⟩ := card_pos.mp hAp_pos
                obtain ⟨y2, hy2⟩ := card_pos.mp hAq_pos
                by_cases h12 : y1 = y2
                · subst h12
                  by_contra hall; push Not at hall
                  apply hsame1; refine ⟨y1, fun u hu => ?_, fun u hu => ?_⟩
                  · exact mem_singleton.mpr (hall u hu y1 hy2)
                  · exact mem_singleton.mpr (hall y1 hy1 u hu).symm
                · exact ⟨y1, hy1, y2, hy2, h12⟩
              obtain ⟨y1, hy1, y2, hy2, h12⟩ := hpair
              -- Every x ∈ X must equal y1 or y2 (by hgood3)! So X ⊆ {y1, y2}!
              have hXsub : X ⊆ {y1, y2} := fun x hx => by
                by_contra hnot
                have h1x : y1 ≠ x := fun h => hnot (by rw [← h]; exact mem_insert_self _ _)
                have h2x : y2 ≠ x := fun h => hnot (by rw [← h]; exact mem_insert_of_mem (mem_singleton_self _))
                exact h12 (hgood3 x hx y1 hy1 y2 hy2 h1x h2x)
              have hXeq : X = {y1, y2} := eq_of_subset_of_card_le hXsub (by rw [card_pair h12]; exact hX2)
              have hXcard2 : X.card = 2 := by rw [hXeq, card_pair h12]
              -- Also Ap ⊆ X and Aq ⊆ X! (If y ∈ Ap \ X, pick x ∈ {y1, y2} \ {y2} = {y1} and match (x, y, y2)!)
              have hAp_sub : Ap ⊆ X := fun y hy => by
                by_contra hynX
                have hy1' : y ≠ y1 := fun h => hynX (hXeq.symm ▸ h ▸ mem_insert_self _ _)
                have hy2' : y ≠ y2 := fun h => hynX (hXeq.symm ▸ h ▸ mem_insert_of_mem (mem_singleton_self _))
                exact hy2' (hgood3 y1 (hXeq.symm ▸ mem_insert_self _ _) y hy y2 hy2 hy1' h12.symm)
              have hAq_sub : Aq ⊆ X := fun y hy => by
                by_contra hynX
                have hy1' : y ≠ y1 := fun h => hynX (hXeq.symm ▸ h ▸ mem_insert_self _ _)
                have hy2' : y ≠ y2 := fun h => hynX (hXeq.symm ▸ h ▸ mem_insert_of_mem (mem_singleton_self _))
                exact hy1'.symm (hgood3 y2 (hXeq.symm ▸ mem_insert_of_mem (mem_singleton_self _)) y1 hy1 y hy h12 hy2')
              refine Or.inr (Or.inr (Or.inr ⟨hpqE, hpX, hqX, hXcard2, ?_, ?_⟩))
              · intro y hyz hynX hE
                by_cases hyp : y = p
                · subst hyp; have := hE0 _ hE; simp at this
                · exact hynX (hAp_sub (mem_erase.mpr ⟨hyz, mem_filter.mpr ⟨mem_univ _, hyp, hE⟩⟩))
              · intro y hyz hynX hE
                by_cases hyq : y = q
                · subst hyq; have := hE0 _ hE; simp at this
                · exact hynX (hAq_sub (mem_erase.mpr ⟨hyz, mem_filter.mpr ⟨mem_univ _, hyq, hE⟩⟩))
  · -- Case 2: X ⊆ {p, q} -> since |X| ≥ 2, X = {p, q}!
    push Not at hx_out
    have hXsub : X ⊆ {p, q} := fun x hx => by
      by_cases hxp : x = p
      · subst hxp; exact mem_insert_self _ _
      · rw [hx_out x hx hxp]; exact mem_insert_of_mem (mem_singleton_self _)
    have hXeq : X = {p, q} := eq_of_subset_of_card_le hXsub (by rw [card_pair hpq]; exact hX2)
    have hpX : p ∈ X := hXeq.symm ▸ mem_insert_self _ _
    have hqX : q ∈ X := hXeq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    by_cases hq_out : ∃ y ∈ Nq, y ≠ z ∧ y ≠ p
    · obtain ⟨y, hyNq, hyz, hyp⟩ := hq_out
      have hyq : y ≠ q := (mem_filter.mp hyNq).2.1
      have hqyE : ({q, y} : Finset (Fin 13)) ∈ E0 := (mem_filter.mp hyNq).2.2
      refine Or.inl (mk2 p hpX {q, y} hqyE ?_ ?_ ?_ ?_)
      · rw [disjoint_left]; intro u hu1 hu2
        simp only [mem_insert, mem_singleton] at hu1 hu2
        rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;> contradiction
      · exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
      · exact mem_union_right _ (mem_insert_self _ _)
      · rw [not_disjoint_iff]; exact ⟨q, mem_insert_self _ _, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩
    · by_cases hp_out : ∃ y ∈ Np, y ≠ z ∧ y ≠ q
      · obtain ⟨y, hyNp, hyz, hyq⟩ := hp_out
        have hyp : y ≠ p := (mem_filter.mp hyNp).2.1
        have hpyE : ({p, y} : Finset (Fin 13)) ∈ E0 := (mem_filter.mp hyNp).2.2
        refine Or.inl (mk2 q hqX {p, y} hpyE ?_ ?_ ?_ ?_)
        · rw [disjoint_left]; intro u hu1 hu2
          simp only [mem_insert, mem_singleton] at hu1 hu2
          rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;> contradiction
        · exact mem_union_right _ (mem_insert_self _ _)
        · exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
        · rw [not_disjoint_iff]; exact ⟨p, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
      · push Not at hq_out hp_out
        have hNp_sub : Np ⊆ {z, q} := fun y hy => by
          by_cases hyz : y = z
          · subst hyz; exact mem_insert_self _ _
          · rw [hp_out y hy hyz]; exact mem_insert_of_mem (mem_singleton_self _)
        have hNp_eq : Np = {z, q} := eq_of_subset_of_card_le hNp_sub (by rw [card_pair hzq]; exact hNp_card)
        have hqNp : q ∈ Np := hNp_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
        have hpqE : ({p, q} : Finset (Fin 13)) ∈ E0 := (mem_filter.mp hqNp).2.2
        refine Or.inr (Or.inl ⟨hXeq, hpqE, ?_, ?_⟩)
        · intro y hyz hyq hE
          by_cases hyp : y = p
          · subst hyp; have := hE0 _ hE; simp at this
          · exact hyq (hp_out y (mem_filter.mpr ⟨mem_univ _, hyp, hE⟩) hyz)
        · intro y hyz hyp hE
          by_cases hyq : y = q
          · subst hyq; have := hE0 _ hE; simp at this
          · exact hyp (hq_out y (mem_filter.mpr ⟨mem_univ _, hyq, hE⟩) hyz)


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


lemma b5_inter_U5_le2 (ctx : Bal6Ctx) (c : Fin 5) {b : Finset (Fin 13)}
    (hb : b = ctx.b5a ∨ b = ctx.b5b) :
    (b ∩ ctx.U5 c).card ≤ 2 := by
  have hbL : b ∈ ctx.L3 := by rcases hb with rfl | rfl; exact ctx.hb5a_mem; exact ctx.hb5b_mem
  have hbnv0 : ctx.v0 ∉ b := by rcases hb with rfl | rfl; exact ctx.hb5a_nv0; exact ctx.hb5b_nv0
  have hb_col : ctx.c3 ⟨b, hbL⟩ = 5 := by rcases hb with rfl | rfl; exact ctx.hb5a_col; exact ctx.hb5b_col
  have hne_s : b ≠ ctx.sOf c := fun h => hbnv0 (h ▸ ctx.hsOf_v0 c)
  have hne_b : b ≠ ctx.bOf c := fun h => by
    have h1 : (⟨b, hbL⟩ : ↑ctx.L3) = ⟨ctx.bOf c, ctx.hbOf_mem c⟩ := Subtype.ext h
    have h2 := congrArg ctx.c3 h1
    rw [hb_col, ctx.hbOf_col c] at h2
    exact absurd (congrArg Fin.val h2) (by have := c.2; dsimp; omega)
  have h1 := ctx.hlin3 hbL (ctx.hsOf_mem c) hne_s
  have h2 := ctx.hlin3 hbL (ctx.hbOf_mem c) hne_b
  have heq : b ∩ ctx.U5 c = (b ∩ ctx.sOf c) ∪ (b ∩ ctx.bOf c) := inter_union_distrib_left _ _ _
  rw [heq]; exact (card_union_le _ _).trans (by omega)


lemma exists_W5_in_U5_erase (ctx : Bal6Ctx) (c : Fin 5) :
    ∃ y ∈ (ctx.U5 c).erase ctx.v0, y ∈ ctx.W5 := by
  have hU5_card : ((ctx.U5 c).erase ctx.v0).card = 5 := by
    rw [card_erase_of_mem (ctx.v0_mem_U5 c), ctx.card_U5 c]
  have hUl_le : (((ctx.U5 c).erase ctx.v0) ∩ ctx.Ulast).card ≤ 4 := by
    have hsub : ((ctx.U5 c).erase ctx.v0) ∩ ctx.Ulast ⊆ (ctx.b5a ∩ ctx.U5 c) ∪ (ctx.b5b ∩ ctx.U5 c) := by
      intro x hx
      have hxU := mem_of_mem_erase (mem_inter.mp hx).1
      rcases mem_union.mp (mem_inter.mp hx).2 with ha | hb
      · exact mem_union_left _ (mem_inter.mpr ⟨ha, hxU⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hb, hxU⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (by have h1 := ctx.b5_inter_U5_le2 c (Or.inl rfl); have h2 := ctx.b5_inter_U5_le2 c (Or.inr rfl); omega))
  have hpos : 0 < (((ctx.U5 c).erase ctx.v0) \ ctx.Ulast).card := by
    have := card_sdiff_add_card_inter ((ctx.U5 c).erase ctx.v0) ctx.Ulast; omega
  obtain ⟨y, hy⟩ := card_pos.mp hpos
  have hyU := (mem_sdiff.mp hy).1
  have hynU := (mem_sdiff.mp hy).2
  exact ⟨y, hyU, mem_sdiff.mpr ⟨mem_univ _, hynU⟩⟩


lemma no_breaker_O1 (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {c0 c1 : Fin 5} (_hc01 : c0 ≠ c1)
    {p q : Fin 13} (hpq : p ≠ q)
    (hpw : ctx.isWeakM5 tight2 M5 p c0)
    (hXeq : ctx.U5 c1 \ ctx.U5 c0 = {p, q})
    (hpqE : ({p, q} : Finset (Fin 13)) ∈
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0)) :
    False := by
  have hpX : p ∈ ctx.U5 c1 \ ctx.U5 c0 := hXeq.symm ▸ mem_insert_self _ _
  have hpU1 : p ∈ ctx.U5 c1 := (mem_sdiff.mp hpX).1
  have hp0 : p ≠ ctx.v0 := fun h => hpw.1 (h ▸ ctx.v0_mem_U5 c0)
  rcases mem_union.mp hpU1 with hps | hpb
  · have hdisj := ctx.weak_triple_disj (ctx.hsOf_mem c1) hps hp0 hpw
    have hsub : (ctx.sOf c1).erase ctx.v0 ⊆ {p, q} := fun x hx => by
      have hxU1 : x ∈ ctx.U5 c1 := mem_union_left _ (mem_of_mem_erase hx)
      have hxnU0 : x ∉ ctx.U5 c0 := disjoint_left.mp hdisj hx
      exact hXeq ▸ mem_sdiff.mpr ⟨hxU1, hxnU0⟩
    have hscard : ((ctx.sOf c1).erase ctx.v0).card = 2 := by
      rw [card_erase_of_mem (ctx.hsOf_v0 c1), ctx.card3 (ctx.hsOf_mem c1)]
    have heq : (ctx.sOf c1).erase ctx.v0 = {p, q} :=
      eq_of_subset_of_card_le hsub (by rw [card_pair hpq, hscard])
    have hqs : q ∈ ctx.sOf c1 := mem_of_mem_erase (heq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    have hqN3 : q ∈ ctx.N3 p := mem_filter.mpr ⟨mem_univ _, hpq.symm, ctx.sOf c1, ctx.hsOf_mem c1, hps, hqs⟩
    exact (ctx.mem_E0_imp_not_N3_and_not_M5 hpq hpqE).1 hqN3
  · have hdisj := ctx.weak_triple_disj (ctx.hbOf_mem c1) hpb hp0 hpw
    have hsub : ctx.bOf c1 ⊆ {p, q} := fun x hx => by
      have hx0 : x ≠ ctx.v0 := fun h => ctx.hbOf_nv0 c1 (h ▸ hx)
      have hxnU0 : x ∉ ctx.U5 c0 := disjoint_left.mp hdisj (mem_erase.mpr ⟨hx0, hx⟩)
      exact hXeq ▸ mem_sdiff.mpr ⟨mem_union_right _ hx, hxnU0⟩
    have hle := card_le_card hsub
    rw [ctx.card3 (ctx.hbOf_mem c1), card_pair hpq] at hle
    omega


lemma weak_avail2_props (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    (hOA : ctx.Out ∩ ctx.Act ⊆ tight2) (hM5 : ctx.IsK5Matching M5)
    {c0 : Fin 5} {v : Fin 13} (hvA : v ∈ ctx.Act) (hneed_pos : 1 ≤ ctx.need5 tight2 M5 v)
    (hvw : ctx.isWeakM5 tight2 M5 v c0)
    (hav_le2 : (((ctx.L \ M5).filter fun e => e.card = 2 ∧ v ∈ e).filter
      fun e => Disjoint e (ctx.U5 c0)).card ≤ 2) :
    ctx.need5 tight2 M5 v = 1 ∧ ctx.d3 v = 2 ∧
      (v ∈ ctx.Vstar → v ∈ M5.biUnion id) ∧ (v ∈ ctx.Out → v ∉ M5.biUnion id) := by
  have ⟨hav1, _⟩ := ctx.avail_M5_bounds hOA hM5 hvA hvw.1
  have hn1 : ctx.need5 tight2 M5 v = 1 := by omega
  have hv0 : v ≠ ctx.v0 := fun h => hvw.1 (h ▸ ctx.v0_mem_U5 c0)
  have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
  by_cases hvV : v ∈ ctx.Vstar
  · have hnt2 : v ∉ tight2 := hvw.2.1 hvV
    have hnvO : v ∉ ctx.Out := fun h => (mem_sdiff.mp h).2 hvV
    simp only [need5, if_pos hvA, if_neg hnt2] at hn1
    have hvM : v ∈ M5.biUnion id := by by_contra h; rw [if_neg h] at hn1; omega
    rw [if_pos hvM] at hn1
    exact ⟨by simp [need5, hvA, hnt2, hvM]; omega, by omega, fun _ => hvM, fun h => absurd h hnvO⟩
  · have hvO : v ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hvV⟩
    have hvt2 : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
    simp only [need5, if_pos hvA, if_pos hvt2] at hn1
    have hnvM : v ∉ M5.biUnion id := by by_contra h; rw [if_pos h] at hn1; omega
    rw [if_neg hnvM] at hn1
    exact ⟨by simp [need5, hvA, hvt2, hnvM]; omega, by omega, fun h => absurd h hvV, fun _ => hnvM⟩


lemma Out_d3_eq_2_triples (ctx : Bal6Ctx) {v : Fin 13} (hvO : v ∈ ctx.Out) (hd2 : ctx.d3 v = 2) :
    ∃ b1 b2 : Finset (Fin 13), b1 ∈ ctx.L3 ∧ b2 ∈ ctx.L3 ∧ b1 ≠ b2 ∧
      v ∈ b1 ∧ v ∈ b2 ∧ ctx.v0 ∉ b1 ∧ ctx.v0 ∉ b2 ∧
      (∀ b ∈ ctx.L3, v ∈ b → b = b1 ∨ b = b2) ∧
      ctx.N3 v = (b1.erase v) ∪ (b2.erase v) ∧ Disjoint (b1.erase v) (b2.erase v) := by
  have hv0 : v ≠ ctx.v0 := (mem_erase.mp (mem_sdiff.mp hvO).1).1
  obtain ⟨b1, b2, h12, hfeq⟩ := card_eq_two.mp hd2
  have hb1 : b1 ∈ ctx.L3 ∧ v ∈ b1 := mem_filter.mp (hfeq.symm ▸ mem_insert_self _ _)
  have hb2 : b2 ∈ ctx.L3 ∧ v ∈ b2 := mem_filter.mp (hfeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have hnv0_of : ∀ b ∈ ctx.L3, v ∈ b → ctx.v0 ∉ b := fun b hbL hvb hv0b => by
    rcases ctx.hL3_eq b hbL with ⟨c, rfl | rfl⟩ | rfl | rfl
    · exact (mem_sdiff.mp hvO).2 (mem_biUnion.mpr ⟨c, mem_univ _, mem_erase.mpr ⟨hv0, hvb⟩⟩)
    · exact ctx.hbOf_nv0 c hv0b
    · exact ctx.hb5a_nv0 hv0b
    · exact ctx.hb5b_nv0 hv0b
  have hN3_eq : ctx.N3 v = (b1.erase v) ∪ (b2.erase v) := by
    ext x; simp only [N3, mem_filter, mem_univ, true_and, mem_union, mem_erase]
    constructor
    · rintro ⟨hxv, b, hbL, hvb, hxb⟩
      have hb_in : b ∈ ({b1, b2} : Finset (Finset (Fin 13))) :=
        hfeq ▸ mem_filter.mpr ⟨mem_filter.mpr hbL, hvb⟩
      rcases mem_insert.mp hb_in with rfl | hb_in
      · exact Or.inl ⟨hxv, hxb⟩
      · exact Or.inr ⟨hxv, (mem_singleton.mp hb_in) ▸ hxb⟩
    · rintro (⟨hxv, hx1⟩ | ⟨hxv, hx2⟩)
      · exact ⟨hxv, b1, mem_filter.mp hb1.1, hb1.2, hx1⟩
      · exact ⟨hxv, b2, mem_filter.mp hb2.1, hb2.2, hx2⟩
  have hdisj : Disjoint (b1.erase v) (b2.erase v) := by
    rw [disjoint_left]; intro x hx1 hx2
    have hxv : x ≠ v := (mem_erase.mp hx1).1
    have hsub : ({v, x} : Finset (Fin 13)) ⊆ b1 ∩ b2 := fun u hu => by
      rcases mem_insert.mp hu with rfl | hu
      · exact mem_inter.mpr ⟨hb1.2, hb2.2⟩
      · rw [mem_singleton.mp hu]; exact mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩
    have hle := (by rw [card_pair hxv.symm] : 2 ≤ ({v, x} : Finset (Fin 13)).card).trans
      ((card_le_card hsub).trans (ctx.hlin3 hb1.1 hb2.1 h12))
    omega
  refine ⟨b1, b2, hb1.1, hb2.1, h12, hb1.2, hb2.2, hnv0_of b1 hb1.1 hb1.2, hnv0_of b2 hb2.1 hb2.2,
    fun b hbL hvb => ?_, hN3_eq, hdisj⟩
  have hb_in : b ∈ ({b1, b2} : Finset (Finset (Fin 13))) := hfeq ▸ mem_filter.mpr ⟨hbL, hvb⟩
  rcases mem_insert.mp hb_in with rfl | hb_in
  · exact Or.inl rfl
  · exact Or.inr (mem_singleton.mp hb_in)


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


lemma no_breaker_O2 (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (hM5 : ctx.IsK5Matching M5)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M5)
    {c0 : Fin 5} {z p q w : Fin 13}
    (hzp : z ≠ p) (hzq : z ≠ q) (hpq : p ≠ q)
    (hwz : w ≠ z) (hwp : w ≠ p) (hwq : w ≠ q)
    (hzA : z ∈ ctx.Act) (hpA : p ∈ ctx.Act) (hqA : q ∈ ctx.Act)
    (hz_n2 : 2 ≤ ctx.need5 tight2 M5 z)
    (hp_n1 : 1 ≤ ctx.need5 tight2 M5 p) (hq_n1 : 1 ≤ ctx.need5 tight2 M5 q)
    (hzw : ctx.isWeakM5 tight2 M5 z c0)
    (hpw : ctx.isWeakM5 tight2 M5 p c0)
    (hqw : ctx.isWeakM5 tight2 M5 q c0)
    (hpq_nE : ({p, q} : Finset (Fin 13)) ∉
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0))
    (hp_nE : ∀ y : Fin 13, y ≠ z → y ≠ w → ({p, y} : Finset (Fin 13)) ∉
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0))
    (hq_nE : ∀ y : Fin 13, y ≠ z → y ≠ w → ({q, y} : Finset (Fin 13)) ∉
      ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0)) :
    False := by
  let E0 := ((ctx.L \ M5).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 c0)
  have hE0_2 : ∀ e ∈ E0, e.card = 2 := fun e he => (mem_filter.mp (mem_filter.mp he).1).2
  have hz0 : z ≠ ctx.v0 := fun h => hzw.1 (h ▸ ctx.v0_mem_U5 c0)
  have hp0 : p ≠ ctx.v0 := fun h => hpw.1 (h ▸ ctx.v0_mem_U5 c0)
  have hq0 : q ≠ ctx.v0 := fun h => hqw.1 (h ▸ ctx.v0_mem_U5 c0)
  -- avail(p, c0) ≤ 2 and avail(q, c0) ≤ 2, so actually = 2 and {p, z}, {p, w}, {q, z}, {q, w} ∈ E0!
  have hav_sub : ∀ u : Fin 13,
      (∀ y : Fin 13, y ≠ z → y ≠ w → ({u, y} : Finset (Fin 13)) ∉ E0) →
      (((ctx.L \ M5).filter fun e => e.card = 2 ∧ u ∈ e).filter fun e => Disjoint e (ctx.U5 c0)) ⊆
        {{u, z}, {u, w}} := by
    intro u hno e he
    have he1 := mem_filter.mp (mem_filter.mp he).1
    have heE0 : e ∈ E0 := mem_filter.mpr ⟨mem_filter.mpr ⟨he1.1, he1.2.1⟩, (mem_filter.mp he).2⟩
    have hue : u ∈ e := he1.2.2
    have h1 : (e.erase u).card = 1 := by rw [card_erase_of_mem hue, he1.2.1]
    obtain ⟨y, hy_eq⟩ := card_eq_one.mp h1
    have hye : y ∈ e.erase u := hy_eq.symm ▸ mem_singleton_self y
    have he_pair : e = {u, y} := by
      ext a; constructor
      · intro ha; by_cases hau : a = u
        · subst hau; exact mem_insert_self _ _
        · have : a ∈ e.erase u := mem_erase.mpr ⟨hau, ha⟩
          rw [hy_eq] at this; rw [mem_singleton.mp this]; exact mem_insert_of_mem (mem_singleton_self _)
      · intro ha; rcases mem_insert.mp ha with rfl | ha
        · exact hue
        · rw [mem_singleton.mp ha]; exact (mem_erase.mp hye).2
    rw [he_pair] at heE0 ⊢
    by_cases hyz : y = z
    · subst hyz; exact mem_insert_self _ _
    · by_cases hyw : y = w
      · subst hyw; exact mem_insert_of_mem (mem_singleton_self _)
      · exact absurd heE0 (hno y hyz hyw)
  have hp_av_le2 : (((ctx.L \ M5).filter fun e => e.card = 2 ∧ p ∈ e).filter
      fun e => Disjoint e (ctx.U5 c0)).card ≤ 2 :=
    (card_le_card (hav_sub p hp_nE)).trans (card_le_two)
  have hq_av_le2 : (((ctx.L \ M5).filter fun e => e.card = 2 ∧ q ∈ e).filter
      fun e => Disjoint e (ctx.U5 c0)).card ≤ 2 :=
    (card_le_card (hav_sub q hq_nE)).trans (card_le_two)
  have ⟨hp_eq1, hp_d2, hp_VM, hp_OM⟩ := ctx.weak_avail2_props hOA hM5 hpA hp_n1 hpw hp_av_le2
  have ⟨hq_eq1, hq_d2, hq_VM, hq_OM⟩ := ctx.weak_avail2_props hOA hM5 hqA hq_n1 hqw hq_av_le2
  have hp_av_ge2 : 2 ≤ (((ctx.L \ M5).filter fun e => e.card = 2 ∧ p ∈ e).filter
      fun e => Disjoint e (ctx.U5 c0)).card := by
    have := (ctx.avail_M5_bounds hOA hM5 hpA hpw.1).1; omega
  have hq_av_ge2 : 2 ≤ (((ctx.L \ M5).filter fun e => e.card = 2 ∧ q ∈ e).filter
      fun e => Disjoint e (ctx.U5 c0)).card := by
    have := (ctx.avail_M5_bounds hOA hM5 hqA hqw.1).1; omega
  have hpz_ne_pw : ({p, z} : Finset (Fin 13)) ≠ {p, w} := by
    intro h
    have hz_in : z ∈ ({p, w} : Finset (Fin 13)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
    rcases mem_insert.mp hz_in with h1 | h1
    · exact hzp h1
    · exact hwz (mem_singleton.mp h1).symm
  have hqz_ne_qw : ({q, z} : Finset (Fin 13)) ≠ {q, w} := by
    intro h
    have hz_in : z ∈ ({q, w} : Finset (Fin 13)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
    rcases mem_insert.mp hz_in with h1 | h1
    · exact hzq h1
    · exact hwz (mem_singleton.mp h1).symm
  have hp_av_eq : (((ctx.L \ M5).filter fun e => e.card = 2 ∧ p ∈ e).filter
      fun e => Disjoint e (ctx.U5 c0)) = {{p, z}, {p, w}} :=
    eq_of_subset_of_card_le (hav_sub p hp_nE) (by rw [card_pair hpz_ne_pw]; exact hp_av_ge2)
  have hq_av_eq : (((ctx.L \ M5).filter fun e => e.card = 2 ∧ q ∈ e).filter
      fun e => Disjoint e (ctx.U5 c0)) = {{q, z}, {q, w}} :=
    eq_of_subset_of_card_le (hav_sub q hq_nE) (by rw [card_pair hqz_ne_qw]; exact hq_av_ge2)
  have hpzE : ({p, z} : Finset (Fin 13)) ∈ E0 := by
    have h := hp_av_eq.symm ▸ mem_insert_self ({p, z} : Finset (Fin 13)) {{p, w}}
    have h1 := mem_filter.mp (mem_filter.mp h).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h1.1, h1.2.1⟩, (mem_filter.mp h).2⟩
  have hpwE : ({p, w} : Finset (Fin 13)) ∈ E0 := by
    have h := hp_av_eq.symm ▸ mem_insert_of_mem (mem_singleton_self ({p, w} : Finset (Fin 13)))
    have h1 := mem_filter.mp (mem_filter.mp h).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h1.1, h1.2.1⟩, (mem_filter.mp h).2⟩
  have hqzE : ({q, z} : Finset (Fin 13)) ∈ E0 := by
    have h := hq_av_eq.symm ▸ mem_insert_self ({q, z} : Finset (Fin 13)) {{q, w}}
    have h1 := mem_filter.mp (mem_filter.mp h).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h1.1, h1.2.1⟩, (mem_filter.mp h).2⟩
  have hqwE : ({q, w} : Finset (Fin 13)) ∈ E0 := by
    have h := hq_av_eq.symm ▸ mem_insert_of_mem (mem_singleton_self ({q, w} : Finset (Fin 13)))
    have h1 := mem_filter.mp (mem_filter.mp h).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h1.1, h1.2.1⟩, (mem_filter.mp h).2⟩
  have hwnU : w ∉ ctx.U5 c0 := disjoint_left.mp (mem_filter.mp hpwE).2 (mem_insert_of_mem (mem_singleton_self _))
  have hw0 : w ≠ ctx.v0 := fun h => hwnU (h ▸ ctx.v0_mem_U5 c0)
  have hznN3p : z ∉ ctx.N3 p := (ctx.mem_E0_imp_not_N3_and_not_M5 hzp.symm hpzE).1
  have hznM5p : ({p, z} : Finset (Fin 13)) ∉ M5 := (ctx.mem_E0_imp_not_N3_and_not_M5 hzp.symm hpzE).2
  have hwnN3p : w ∉ ctx.N3 p := (ctx.mem_E0_imp_not_N3_and_not_M5 hwp.symm hpwE).1
  have hwnM5p : ({p, w} : Finset (Fin 13)) ∉ M5 := (ctx.mem_E0_imp_not_N3_and_not_M5 hwp.symm hpwE).2
  have hznN3q : z ∉ ctx.N3 q := (ctx.mem_E0_imp_not_N3_and_not_M5 hzq.symm hqzE).1
  have hznM5q : ({q, z} : Finset (Fin 13)) ∉ M5 := (ctx.mem_E0_imp_not_N3_and_not_M5 hzq.symm hqzE).2
  have hwnN3q : w ∉ ctx.N3 q := (ctx.mem_E0_imp_not_N3_and_not_M5 hwq.symm hqwE).1
  have hwnM5q : ({q, w} : Finset (Fin 13)) ∉ M5 := (ctx.mem_E0_imp_not_N3_and_not_M5 hwq.symm hqwE).2
  -- Define Vrem = univ \ U5 c0 (size 7) and R = Vrem \ {z, p, q, w} (size 3)
  let Vrem := univ \ ctx.U5 c0
  have hVrem_card : Vrem.card = 7 := by
    have h := card_sdiff_add_card_eq_card (subset_univ (ctx.U5 c0))
    rw [card_univ, Fintype.card_fin, ctx.card_U5 c0] at h; dsimp only [Vrem]; omega
  let S4 : Finset (Fin 13) := {z, p, q, w}
  have hS4_sub : S4 ⊆ Vrem := fun u hu => by
    simp only [S4, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact mem_sdiff.mpr ⟨mem_univ _, hzw.1⟩
    · exact mem_sdiff.mpr ⟨mem_univ _, hpw.1⟩
    · exact mem_sdiff.mpr ⟨mem_univ _, hqw.1⟩
    · exact mem_sdiff.mpr ⟨mem_univ _, hwnU⟩
  have hS4_card : S4.card = 4 := by
    dsimp only [S4]
    rw [card_insert_of_notMem (by simp [hzp, hzq, hwz.symm]),
        card_insert_of_notMem (by simp [hpq, hwp.symm]),
        card_pair hwq.symm]
  let R := Vrem \ S4
  have hR_card : R.card = 3 := by
    have h := card_sdiff_add_card_eq_card hS4_sub
    rw [hVrem_card, hS4_card] at h; dsimp only [R]; omega
  -- For every r ∈ R: r ∈ N3 p ∨ {p, r} ∈ M5, and r ∈ N3 q ∨ {q, r} ∈ M5
  have hR_p : ∀ r ∈ R, r ∈ ctx.N3 p ∨ ({p, r} : Finset (Fin 13)) ∈ M5 := fun r hr => by
    have hrV := (mem_sdiff.mp hr).1
    have hrn4 := (mem_sdiff.mp hr).2
    have hrnU : r ∉ ctx.U5 c0 := (mem_sdiff.mp hrV).2
    have hrp : p ≠ r := fun h => hrn4 (by simp [S4, h])
    have hrz : r ≠ z := fun h => hrn4 (by simp [S4, h])
    have hrw : r ≠ w := fun h => hrn4 (by simp [S4, h])
    exact ctx.not_mem_E0_imp_N3_or_M5 hrp hpw.1 hrnU (hp_nE r hrz hrw)
  have hR_q : ∀ r ∈ R, r ∈ ctx.N3 q ∨ ({q, r} : Finset (Fin 13)) ∈ M5 := fun r hr => by
    have hrV := (mem_sdiff.mp hr).1
    have hrn4 := (mem_sdiff.mp hr).2
    have hrnU : r ∉ ctx.U5 c0 := (mem_sdiff.mp hrV).2
    have hrq : q ≠ r := fun h => hrn4 (by simp [S4, h])
    have hrz : r ≠ z := fun h => hrn4 (by simp [S4, h])
    have hrw : r ≠ w := fun h => hrn4 (by simp [S4, h])
    exact ctx.not_mem_E0_imp_N3_or_M5 hrq hqw.1 hrnU (hq_nE r hrz hrw)
  have hW5_card : ctx.W5.card = 7 := by
    have hUl6 : ctx.Ulast.card = 6 := by
      dsimp only [Ulast]
      rw [card_union_of_disjoint ctx.disj_b5, ctx.card3 ctx.hb5a_mem, ctx.card3 ctx.hb5b_mem]
    have h := card_sdiff_add_card_eq_card (subset_univ ctx.Ulast)
    rw [card_univ, Fintype.card_fin, hUl6] at h; exact by dsimp only [W5]; omega
  have hv0_W5 : ctx.v0 ∈ ctx.W5 :=
    mem_sdiff.mpr ⟨mem_univ _, fun h => by
      rcases mem_union.mp h with h1 | h2
      · exact ctx.hb5a_nv0 h1
      · exact ctx.hb5b_nv0 h2⟩
  have hW5'_card : ctx.W5'.card = 6 := by
    dsimp only [W5']; rw [card_erase_of_mem hv0_W5, hW5_card]
  -- Helper: CaseB (one in Out, one in Vstar) — symmetric in (p, q)!
  have close_CaseB : ∀ (a b : Fin 13),
      a ≠ b → a ≠ z → b ≠ z → a ≠ w → b ≠ w →
      a ∈ ctx.Act → a ∈ ctx.Out → b ∈ ctx.Vstar →
      ctx.d3 a = 2 → ctx.d3 b = 2 →
      a ∉ M5.biUnion id → b ∈ M5.biUnion id →
      ctx.isWeakM5 tight2 M5 a c0 → ctx.isWeakM5 tight2 M5 b c0 →
      z ∉ ctx.N3 a → z ∉ ctx.N3 b → ({b, z} : Finset (Fin 13)) ∉ M5 →
      w ∉ ctx.N3 a → w ∉ ctx.N3 b →
      (b ∈ ctx.N3 a ∨ ({a, b} : Finset (Fin 13)) ∈ M5) →
      (∀ r ∈ R, r ∈ ctx.N3 a ∨ ({a, r} : Finset (Fin 13)) ∈ M5) →
      (∀ r ∈ R, r ∈ ctx.N3 b ∨ ({b, r} : Finset (Fin 13)) ∈ M5) →
      False := by
    intro a b hab haz hbz haw hbw haA haO hbV ha_d2 hb_d2 ha_nM hb_M haw_c hbw_c
      hznNa hznNb hznMb hwnNa hwnNb hab_rel hRa hRb
    have habN : b ∈ ctx.N3 a := by
      rcases hab_rel with h | h
      · exact h
      · exact (ha_nM (mem_biUnion.mpr ⟨({a, b} : Finset (Fin 13)), h, mem_insert_self _ _⟩)).elim
    have hRaN : ∀ r ∈ R, r ∈ ctx.N3 a := fun r hr => by
      rcases hRa r hr with h | h
      · exact h
      · exact (ha_nM (mem_biUnion.mpr ⟨({a, r} : Finset (Fin 13)), h, mem_insert_self _ _⟩)).elim
    obtain ⟨t1, t2, ht1L, ht2L, ht12, hat1, hat2, ht1nv0, ht2nv0, hall_a, hNa_eq, hdisj_t⟩ :=
      ctx.Out_d3_eq_2_triples haO ha_d2
    obtain ⟨mb, hmb_ne, hmbW, hmb_M⟩ := ctx.exists_partner_of_mem_matching hM5 hb_M
    have hmb_nU : mb ∉ ctx.U5 c0 := fun h => hbw_c.2.2.2
      ⟨{b, mb}, hmb_M, mem_insert_self _ _, not_disjoint_iff.mpr ⟨mb, mem_insert_of_mem (mem_singleton_self _), h⟩⟩
    have hmb_ne_a : mb ≠ a := fun h => ha_nM (h ▸ mem_biUnion.mpr ⟨{b, mb}, hmb_M, mem_insert_of_mem (mem_singleton_self _)⟩)
    have hmb_ne_z : mb ≠ z := fun h => hznMb (h ▸ hmb_M)
    have hmb_ne_w : mb ≠ w := fun h => by
      -- Wait: if mb = w, then {b, w} ∈ M5, impossible since {b, w} ∈ E0? Check: we didn't pass hwnMb, check directly via a!
      -- Actually mb ∈ N3 a? Let's show mb ∈ R or mb = w! Wait: we only need mb ∈ t1 ∪ t2!
      -- Wait: w ∉ N3 a, whereas every vertex of t1 ∪ t2 is in N3 a! Let's check mb ≠ w directly:
      -- we know b ∈ {p, q} and {p, w}, {q, w} ∉ M5! Pass {b, w} ∉ M5 or check via R:
      -- Better: prove mb ∈ R! Wait: b ∈ Vstar has d3 b = 2, so b has 1 star + 1 non-star triple (which is t1 or t2!),
      -- covering at most 3 of {a} ∪ R (size 4), so at least 1 vertex of R is NOT in N3 b, hence MUST be matched to b in M5!
      -- Since M5 is a matching, THAT vertex in R IS mb, so mb ∈ R, hence mb ≠ w automatically!
      have hmb_R : ∃ r ∈ R, ({b, r} : Finset (Fin 13)) ∈ M5 := by
        obtain ⟨cb, sb, tb, hbc, hsb_in, hsb_ne, _, htbL, hbtb, _, hsb_ntb, _, hNb_er⟩ :=
          ctx.Vstar_d3_eq_2_triples hbV hb_d2
        have hNb_card : ((ctx.N3 b).erase ctx.v0).card ≤ 3 := by
          rw [hNb_er]
          have htb2 : (tb.erase b).card = 2 := by rw [card_erase_of_mem hbtb, ctx.card3 htbL]
          exact (card_insert_le _ _).trans (by omega)
        have haNb : a ∈ (ctx.N3 b).erase ctx.v0 := by
          have ha0 : a ≠ ctx.v0 := (mem_erase.mp (mem_sdiff.mp haO).1).1
          refine mem_erase.mpr ⟨ha0, ?_⟩
          obtain ⟨_, B, hBL, haB, hbB⟩ := (mem_filter.mp habN).2
          exact mem_filter.mpr ⟨mem_univ _, hab, B, hBL, hbB, haB⟩
        have hsub_R : R ∩ (ctx.N3 b).erase ctx.v0 ⊆ ((ctx.N3 b).erase ctx.v0).erase a := fun x hx =>
          mem_erase.mpr ⟨fun h => by
            have := (mem_sdiff.mp (mem_inter.mp hx).1).2
            -- a ∈ {p, q} ⊆ S4! Wait: pass haS4 or just note a ∉ R since R ⊆ Vrem \ S4!
            -- Wait: ha ∈ S4 isn't in close_CaseB params, let's check via card!
            exact False.elim (by
              -- simpler: if a ∈ R then impossible because a ∉ N3 a while hRaN says a ∈ N3 a!
              have := hRaN a (h ▸ (mem_inter.mp hx).1)
              exact (mem_filter.mp this).2.1 rfl),
            (mem_inter.mp hx).2⟩
        have hle2 : (R ∩ (ctx.N3 b).erase ctx.v0).card ≤ 2 :=
          (card_le_card hsub_R).trans (by rw [card_erase_of_mem haNb]; omega)
        have hpos : 0 < (R \ (ctx.N3 b).erase ctx.v0).card := by
          have := card_sdiff_add_card_inter R ((ctx.N3 b).erase ctx.v0); omega
        obtain ⟨r, hr⟩ := card_pos.mp hpos
        have hrR := (mem_sdiff.mp hr).1
        have hrnN := (mem_sdiff.mp hr).2
        have hr0 : r ≠ ctx.v0 := fun h0 => (mem_sdiff.mp (mem_sdiff.mp hrR).1).2 (h0 ▸ ctx.v0_mem_U5 c0)
        rcases hRb r hrR with hN | hM
        · exact absurd (mem_erase.mpr ⟨hr0, hN⟩) hrnN
        · exact ⟨r, hrR, hM⟩
      obtain ⟨r, hrR, hbrM⟩ := hmb_R
      have hreq : ({b, mb} : Finset (Fin 13)) = {b, r} := by
        by_contra hne
        exact disjoint_left.mp (hM5.2 _ hmb_M _ hbrM hne) (mem_insert_self _ _) (mem_insert_self _ _)
      have hmb_eq_r : mb = r := by
        have h1 : mb ∈ ({b, r} : Finset (Fin 13)) := hreq ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.mp h1 with h2 | h2
        · exact absurd h2.symm hmb_ne
        · exact mem_singleton.mp h2
      exact (mem_sdiff.mp hrR).2 (by simp [S4, ← hmb_eq_r, h])
    -- Now show mb ∈ R, hence mb ∈ N3 a = (t1.erase a) ∪ (t2.erase a)!
    have hmb_in_Na : mb ∈ ctx.N3 a := by
      have hmbR : mb ∈ R := by
        obtain ⟨cb, sb, tb, hbc, hsb_in, hsb_ne, _, htbL, hbtb, _, hsb_ntb, _, hNb_er⟩ :=
          ctx.Vstar_d3_eq_2_triples hbV hb_d2
        have hNb_card : ((ctx.N3 b).erase ctx.v0).card ≤ 3 := by
          rw [hNb_er]
          have htb2 : (tb.erase b).card = 2 := by rw [card_erase_of_mem hbtb, ctx.card3 htbL]
          exact (card_insert_le _ _).trans (by omega)
        have haNb : a ∈ (ctx.N3 b).erase ctx.v0 := by
          have ha0 : a ≠ ctx.v0 := (mem_erase.mp (mem_sdiff.mp haO).1).1
          refine mem_erase.mpr ⟨ha0, ?_⟩
          obtain ⟨_, B, hBL, haB, hbB⟩ := (mem_filter.mp habN).2
          exact mem_filter.mpr ⟨mem_univ _, hab, B, hBL, hbB, haB⟩
        have hsub_R : R ∩ (ctx.N3 b).erase ctx.v0 ⊆ ((ctx.N3 b).erase ctx.v0).erase a := fun x hx =>
          mem_erase.mpr ⟨fun h => (mem_filter.mp (hRaN a (h ▸ (mem_inter.mp hx).1))).2.1 rfl,
            (mem_inter.mp hx).2⟩
        have hle2 : (R ∩ (ctx.N3 b).erase ctx.v0).card ≤ 2 :=
          (card_le_card hsub_R).trans (by rw [card_erase_of_mem haNb]; omega)
        have hpos : 0 < (R \ (ctx.N3 b).erase ctx.v0).card := by
          have := card_sdiff_add_card_inter R ((ctx.N3 b).erase ctx.v0); omega
        obtain ⟨r, hr⟩ := card_pos.mp hpos
        have hrR := (mem_sdiff.mp hr).1
        have hr0 : r ≠ ctx.v0 := fun h0 => (mem_sdiff.mp (mem_sdiff.mp hrR).1).2 (h0 ▸ ctx.v0_mem_U5 c0)
        rcases hRb r hrR with hN | hM
        · exact absurd (mem_erase.mpr ⟨hr0, hN⟩) (mem_sdiff.mp hr).2
        · have hreq : ({b, mb} : Finset (Fin 13)) = {b, r} := by
            by_contra hne
            exact disjoint_left.mp (hM5.2 _ hmb_M _ hM hne) (mem_insert_self _ _) (mem_insert_self _ _)
          have h1 : mb ∈ ({b, r} : Finset (Fin 13)) := hreq ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp h1 with h2 | h2
          · exact absurd h2.symm hmb_ne
          · rw [mem_singleton.mp h2]; exact hrR
      exact hRaN mb hmbR
    -- Neither t1 nor t2 can be b5a or b5b! Because b ∈ t1 ∪ t2 and mb ∈ t1 ∪ t2, and b, mb ∈ W5 (∉ Ulast),
    -- and {b, mb} ∈ M5 cannot lie in the SAME triple of L3 (by not_subset_L3_of_mem_M5)!
    have ht1_notUl : t1 ≠ ctx.b5a ∧ t1 ≠ ctx.b5b := by
      have hhit : b ∈ t1 ∨ mb ∈ t1 := by
        rw [hNa_eq] at habN hmb_in_Na
        rcases mem_union.mp habN with hb1 | hb2
        · exact Or.inl (mem_of_mem_erase hb1)
        · rcases mem_union.mp hmb_in_Na with hm1 | hm2
          · exact Or.inr (mem_of_mem_erase hm1)
          · exact absurd (ctx.not_subset_L3_of_mem_M5 hM5 hmb_M ht2L hmb_ne
              (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
              (mem_of_mem_erase hb2) (mem_of_mem_erase hm2)) id
      have hbW : b ∈ ctx.W5 := (ctx.mem_M5_props hM5 hmb_M).2.2 (mem_insert_self _ _)
      constructor <;> intro heq <;> rcases hhit with h | h
      · exact (mem_sdiff.mp hbW).2 (mem_union_left _ (heq ▸ h))
      · exact (mem_sdiff.mp hmbW).2 (mem_union_left _ (heq ▸ h))
      · exact (mem_sdiff.mp hbW).2 (mem_union_right _ (heq ▸ h))
      · exact (mem_sdiff.mp hmbW).2 (mem_union_right _ (heq ▸ h))
    have ht2_notUl : t2 ≠ ctx.b5a ∧ t2 ≠ ctx.b5b := by
      have hhit : b ∈ t2 ∨ mb ∈ t2 := by
        rw [hNa_eq] at habN hmb_in_Na
        rcases mem_union.mp habN with hb1 | hb2
        · rcases mem_union.mp hmb_in_Na with hm1 | hm2
          · exact absurd (ctx.not_subset_L3_of_mem_M5 hM5 hmb_M ht1L hmb_ne
              (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
              (mem_of_mem_erase hb1) (mem_of_mem_erase hm1)) id
          · exact Or.inr (mem_of_mem_erase hm2)
        · exact Or.inl (mem_of_mem_erase hb2)
      have hbW : b ∈ ctx.W5 := (ctx.mem_M5_props hM5 hmb_M).2.2 (mem_insert_self _ _)
      constructor <;> intro heq <;> rcases hhit with h | h
      · exact (mem_sdiff.mp hbW).2 (mem_union_left _ (heq ▸ h))
      · exact (mem_sdiff.mp hmbW).2 (mem_union_left _ (heq ▸ h))
      · exact (mem_sdiff.mp hbW).2 (mem_union_right _ (heq ▸ h))
      · exact (mem_sdiff.mp hmbW).2 (mem_union_right _ (heq ▸ h))
    -- Therefore a ∉ Ulast, so a ∈ W5 \ VM5!
    have ha0 : a ≠ ctx.v0 := (mem_erase.mp (mem_sdiff.mp haO).1).1
    have haW : a ∈ ctx.W5 := by
      refine mem_sdiff.mpr ⟨mem_univ _, fun hUl => ?_⟩
      rcases mem_union.mp hUl with ha5a | ha5b
      · rcases hall_a ctx.b5a ctx.hb5a_mem ha5a with h1 | h2
        · exact ht1_notUl.1 h1.symm
        · exact ht2_notUl.1 h2.symm
      · rcases hall_a ctx.b5b ctx.hb5b_mem ha5b with h1 | h2
        · exact ht1_notUl.2 h1.symm
        · exact ht2_notUl.2 h2.symm
    -- Since a ∈ Out, v0 ∉ N3 a! So by M5 maximality, v0 ∈ VM5! Let {v0, u} ∈ M5!
    have hv0_nNa : ctx.v0 ∉ ctx.N3 a := fun hN => by
      obtain ⟨_, B, hBL, haB, hv0B⟩ := (mem_filter.mp hN).2
      rcases hall_a B hBL haB with rfl | rfl
      · exact ht1nv0 hv0B
      · exact ht2nv0 hv0B
    have hv0_M : ctx.v0 ∈ M5.biUnion id := by
      by_contra hv0nM
      exact hv0_nNa (ctx.m5_max_unmatched_N3 hM5 hmax ha0 haW hv0_W5 ha_nM hv0nM)
    obtain ⟨u, huv0_ne, huW, huM⟩ := ctx.exists_partner_of_mem_matching hM5 hv0_M
    have hu_Na : u ∈ ctx.N3 a := ctx.m5_max_swap_v0 hM5 hmax haA haW ha_nM huM
    have hua : u ≠ a := fun h => ha_nM (h ▸ mem_biUnion.mpr ⟨{ctx.v0, u}, huM, mem_insert_of_mem (mem_singleton_self _)⟩)
    have hu_nU : u ∉ ctx.U5 c0 := fun huU =>
      haw_c.2.2.1 ⟨u, mem_inter.mpr ⟨mem_erase.mpr ⟨huv0_ne.symm, huU⟩, hu_Na⟩⟩
    have hu_ne_z : u ≠ z := fun h => hznNa (h ▸ hu_Na)
    -- Pick y0 ∈ (U5 c0).erase v0 ∩ W5: since a is weak at c0, y0 ∉ N3 a, so y0 ∈ VM5 and y0 ≠ u!
    obtain ⟨y0, hy0U, hy0W⟩ := ctx.exists_W5_in_U5_erase c0
    have hy0_nNa : y0 ∉ ctx.N3 a := fun hN => haw_c.2.2.1 ⟨y0, mem_inter.mpr ⟨hy0U, hN⟩⟩
    have hy0_ne_a : y0 ≠ a := fun h => haw_c.1 (h ▸ mem_of_mem_erase hy0U)
    have hy0_M : y0 ∈ M5.biUnion id := by
      by_contra hynM
      exact hy0_nNa (ctx.m5_max_unmatched_N3 hM5 hmax hy0_ne_a.symm haW hy0W ha_nM hynM)
    obtain ⟨m0, hm0_ne, hm0W, hm0M⟩ := ctx.exists_partner_of_mem_matching hM5 hy0_M
    -- Show {a, u, b, mb, y0, m0} are 6 distinct vertices of W5', all ≠ z!
    have hbW : b ∈ ctx.W5 := (ctx.mem_M5_props hM5 hmb_M).2.2 (mem_insert_self _ _)
    have hb0 : b ≠ ctx.v0 := fun h => hbw_c.1 (h ▸ ctx.v0_mem_U5 c0)
    have hmb0 : mb ≠ ctx.v0 := fun h => hmb_nU (h ▸ ctx.v0_mem_U5 c0)
    have hy0_ne_u : y0 ≠ u := fun h => hu_nU (h ▸ mem_of_mem_erase hy0U)
    have hm0_ne_v0 : m0 ≠ ctx.v0 := fun h => by
      have heq : ({y0, m0} : Finset (Fin 13)) = {ctx.v0, u} := by
        by_contra hne
        exact disjoint_left.mp (hM5.2 _ hm0M _ huM hne)
          (h ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
      have hy_in : y0 ∈ ({ctx.v0, u} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
      rcases mem_insert.mp hy_in with h1 | h1
      · exact (mem_erase.mp hy0U).1 h1
      · exact hy0_ne_u (mem_singleton.mp h1)
    have hm0_ne_u : m0 ≠ u := fun h => by
      have heq : ({y0, m0} : Finset (Fin 13)) = {ctx.v0, u} := by
        by_contra hne
        exact disjoint_left.mp (hM5.2 _ hm0M _ huM hne)
          (h ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
      have hy_in : y0 ∈ ({ctx.v0, u} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
      rcases mem_insert.mp hy_in with h1 | h1
      · exact (mem_erase.mp hy0U).1 h1
      · exact hy0_ne_u (mem_singleton.mp h1)
    have hm0_ne_b : m0 ≠ b := fun h =>
      hbw_c.2.2.2 ⟨{y0, m0}, hm0M, h ▸ mem_insert_of_mem (mem_singleton_self _),
        not_disjoint_iff.mpr ⟨y0, mem_insert_self _ _, mem_of_mem_erase hy0U⟩⟩
    have hm0_ne_mb : m0 ≠ mb := fun h => by
      have heq : ({y0, m0} : Finset (Fin 13)) = {b, mb} := by
        by_contra hne
        exact disjoint_left.mp (hM5.2 _ hm0M _ hmb_M hne)
          (h ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
      have hy_in : y0 ∈ ({b, mb} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
      rcases mem_insert.mp hy_in with hyb | hymb
      · exact hbw_c.1 (hyb ▸ mem_of_mem_erase hy0U)
      · exact hmb_nU (mem_singleton.mp hymb ▸ mem_of_mem_erase hy0U)
    have hm0_ne_z : m0 ≠ z := fun h => hzw.2.2.2
      ⟨{y0, m0}, hm0M, h ▸ mem_insert_of_mem (mem_singleton_self _),
        not_disjoint_iff.mpr ⟨y0, mem_insert_self _ _, mem_of_mem_erase hy0U⟩⟩
    have hm0_ne_a : m0 ≠ a := fun h => ha_nM (h ▸ mem_biUnion.mpr ⟨{y0, m0}, hm0M, mem_insert_of_mem (mem_singleton_self _)⟩)
    have hy0_ne_b : y0 ≠ b := fun h => hbw_c.1 (h ▸ mem_of_mem_erase hy0U)
    have hy0_ne_mb : y0 ≠ mb := fun h => hmb_nU (h ▸ mem_of_mem_erase hy0U)
    have hy0_ne_z : y0 ≠ z := fun h => hzw.1 (h ▸ mem_of_mem_erase hy0U)
    have hu_ne_b : u ≠ b := fun h => hbw_c.2.2.2
      ⟨{ctx.v0, u}, huM, h ▸ mem_insert_of_mem (mem_singleton_self _),
        not_disjoint_iff.mpr ⟨ctx.v0, mem_insert_self _ _, ctx.v0_mem_U5 c0⟩⟩
    have hu_ne_mb : u ≠ mb := fun h => by
      have heq : ({ctx.v0, u} : Finset (Fin 13)) = {b, mb} := by
        by_contra hne
        exact disjoint_left.mp (hM5.2 _ huM _ hmb_M hne)
          (h ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
      have hv_in : ctx.v0 ∈ ({b, mb} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
      rcases mem_insert.mp hv_in with h1 | h1
      · exact hb0 h1.symm
      · exact hmb0 (mem_singleton.mp h1).symm
    let W6 : Finset (Fin 13) := {a, u, b, mb, y0, m0}
    have hW6_sub' : W6 ⊆ ctx.W5' := fun x hx => by
      simp only [W6, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact mem_erase.mpr ⟨ha0, haW⟩
      · exact mem_erase.mpr ⟨huv0_ne.symm, huW⟩
      · exact mem_erase.mpr ⟨hb0, hbW⟩
      · exact mem_erase.mpr ⟨hmb0, hmbW⟩
      · exact mem_erase.mpr ⟨(mem_erase.mp hy0U).1, hy0W⟩
      · exact mem_erase.mpr ⟨hm0_ne_v0, hm0W⟩
    have hW6_sub : W6 ⊆ ctx.W5 := hW6_sub'.trans (erase_subset _ _)
    have hW6_card : W6.card = 6 := by
      dsimp only [W6]
      rw [card_insert_of_notMem (by simp [hua.symm, hab, hmb_ne_a.symm, hy0_ne_a.symm, hm0_ne_a.symm]),
          card_insert_of_notMem (by simp [hu_ne_b, hu_ne_mb, hy0_ne_u.symm, hm0_ne_u.symm]),
          card_insert_of_notMem (by simp [hmb_ne, hy0_ne_b.symm, hm0_ne_b.symm]),
          card_insert_of_notMem (by simp [hy0_ne_mb.symm, hm0_ne_mb.symm]),
          card_pair hm0_ne]
    have hW5'_eq : ctx.W5' = W6 := (eq_of_subset_of_card_le hW6_sub' (by rw [hW6_card, hW5'_card])).symm
    -- So z ∉ W5', hence z ∈ Ulast = b5a ∪ b5b!
    have hznW5' : z ∉ ctx.W5' := by
      rw [hW5'_eq]; simp [W6, haz.symm, hu_ne_z.symm, hbz.symm, hmb_ne_z.symm, hy0_ne_z.symm, hm0_ne_z.symm]
    have hzUl : z ∈ ctx.Ulast := by
      by_contra h
      exact hznW5' (mem_erase.mpr ⟨hz0, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩)
    -- Let bz ∈ {b5a, b5b} contain z, and bother be the other!
    have h4_Vrem : ({a, u, b, mb} : Finset (Fin 13)) ⊆ Vrem := fun x hx => by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_sdiff.mpr ⟨mem_univ _, haw_c.1⟩
      · exact mem_sdiff.mpr ⟨mem_univ _, hu_nU⟩
      · exact mem_sdiff.mpr ⟨mem_univ _, hbw_c.1⟩
      · exact mem_sdiff.mpr ⟨mem_univ _, hmb_nU⟩
    have h4_card : ({a, u, b, mb} : Finset (Fin 13)).card = 4 := by
      rw [card_insert_of_notMem (by simp [hua.symm, hab, hmb_ne_a.symm]),
          card_insert_of_notMem (by simp [hu_ne_b, hu_ne_mb]),
          card_pair hmb_ne]
    have finish_b5 : ∀ (bz bo : Finset (Fin 13)),
        (bz = ctx.b5a ∧ bo = ctx.b5b) ∨ (bz = ctx.b5b ∧ bo = ctx.b5a) → z ∈ bz → False := by
      intro bz bo hpair hzbz
      have hbzL : bz ∈ ctx.L3 := by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact ctx.hb5a_mem; exact ctx.hb5b_mem
      have hboL : bo ∈ ctx.L3 := by rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact ctx.hb5b_mem; exact ctx.hb5a_mem
      have hbz_nv0 : ctx.v0 ∉ bz := by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact ctx.hb5a_nv0; exact ctx.hb5b_nv0
      have hdisj_bo : Disjoint bz bo := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ctx.disj_b5
        · exact ctx.disj_b5.symm
      have hbz_sub_Vrem : bz ⊆ Vrem := fun x hx => by
        have hdisj := ctx.weak_triple_disj hbzL hzbz hz0 hzw
        have hx0 : x ≠ ctx.v0 := fun h => hbz_nv0 (h ▸ hx)
        exact mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hdisj (mem_erase.mpr ⟨hx0, hx⟩)⟩
      have hbz_disj_4 : Disjoint bz ({a, u, b, mb} : Finset (Fin 13)) := by
        rw [disjoint_left]; intro x hxb hx4
        have hxW : x ∈ ctx.W5 := hW6_sub (by
          simp only [mem_insert, mem_singleton] at hx4
          rcases hx4 with rfl | rfl | rfl | rfl <;> simp [W6])
        have hxUl : x ∈ ctx.Ulast := by
          rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact mem_union_left _ hxb
          · exact mem_union_right _ hxb
        exact (mem_sdiff.mp hxW).2 hxUl
      have hVrem_eq : Vrem = bz ∪ {a, u, b, mb} :=
        (eq_of_subset_of_card_le (union_subset hbz_sub_Vrem h4_Vrem)
          (by rw [card_union_of_disjoint hbz_disj_4, ctx.card3 hbzL, h4_card, hVrem_card])).symm
      -- Now bo ⊆ U5 c0 (since bo is disjoint from bz and from W5 ⊇ {a, u, b, mb})!
      have hbo_sub_U5 : bo ⊆ ctx.U5 c0 := fun x hx => by
        by_contra hxnU
        have hxV : x ∈ Vrem := mem_sdiff.mpr ⟨mem_univ _, hxnU⟩
        rw [hVrem_eq] at hxV
        rcases mem_union.mp hxV with hxz | hx4
        · exact disjoint_left.mp hdisj_bo hxz hx
        · have hxW : x ∈ ctx.W5 := hW6_sub (by
            simp only [mem_insert, mem_singleton] at hx4
            rcases hx4 with rfl | rfl | rfl | rfl <;> simp [W6])
          have hxUl : x ∈ ctx.Ulast := by
            rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact mem_union_right _ hx
            · exact mem_union_left _ hx
          exact (mem_sdiff.mp hxW).2 hxUl
      have hle2 : (bo ∩ ctx.U5 c0).card ≤ 2 := ctx.b5_inter_U5_le2 c0 (by
        rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact Or.inr rfl; exact Or.inl rfl)
      have heq3 : (bo ∩ ctx.U5 c0).card = 3 := by
        rw [inter_eq_left.mpr hbo_sub_U5, ctx.card3 hboL]
      omega
    rcases mem_union.mp hzUl with hza | hzb
    · exact finish_b5 ctx.b5a ctx.b5b (Or.inl ⟨rfl, rfl⟩) hza
    · exact finish_b5 ctx.b5b ctx.b5a (Or.inr ⟨rfl, rfl⟩) hzb
  -- Now split on p, q ∈ Out vs Vstar!
  by_cases hpV : p ∈ ctx.Vstar <;> by_cases hqV : q ∈ ctx.Vstar
  · -- Case C: BOTH p, q ∈ Vstar, so p, q ∈ VM5!
    have hpM : p ∈ M5.biUnion id := hp_VM hpV
    have hqM : q ∈ M5.biUnion id := hq_VM hqV
    obtain ⟨mp, hmp_ne, hmpW, hmp_M⟩ := ctx.exists_partner_of_mem_matching hM5 hpM
    obtain ⟨mq, hmq_ne, hmqW, hmq_M⟩ := ctx.exists_partner_of_mem_matching hM5 hqM
    have hpW : p ∈ ctx.W5 := (ctx.mem_M5_props hM5 hmp_M).2.2 (mem_insert_self _ _)
    have hqW : q ∈ ctx.W5 := (ctx.mem_M5_props hM5 hmq_M).2.2 (mem_insert_self _ _)
    have hmp_nU : mp ∉ ctx.U5 c0 := fun h => hpw.2.2.2
      ⟨{p, mp}, hmp_M, mem_insert_self _ _, not_disjoint_iff.mpr ⟨mp, mem_insert_of_mem (mem_singleton_self _), h⟩⟩
    have hmq_nU : mq ∉ ctx.U5 c0 := fun h => hqw.2.2.2
      ⟨{q, mq}, hmq_M, mem_insert_self _ _, not_disjoint_iff.mpr ⟨mq, mem_insert_of_mem (mem_singleton_self _), h⟩⟩
    by_cases hpqM : ({p, q} : Finset (Fin 13)) ∈ M5
    · -- Case C2: {p, q} ∈ M5!
      obtain ⟨cp, sp, tp, hpc, hsp_in, hsp_ne, hsp_eq, htpL, hptp, htp_nv0, hsp_ntp, hall_p, hNp_er⟩ :=
        ctx.Vstar_d3_eq_2_triples hpV hp_d2
      obtain ⟨cq, sq, tq, hqc, hsq_in, hsq_ne, hsq_eq, htqL, hqtq, htq_nv0, hsq_ntq, hall_q, hNq_er⟩ :=
        ctx.Vstar_d3_eq_2_triples hqV hq_d2
      have hcp_ne_0 : cp ≠ c0 := fun h => hpw.1 (mem_union_left _ (h ▸ (mem_erase.mp hpc).2))
      have hcq_ne_0 : cq ≠ c0 := fun h => hqw.1 (mem_union_left _ (h ▸ (mem_erase.mp hqc).2))
      have hcp_ne_cq : cp ≠ cq := fun h =>
        ctx.not_subset_L3_of_mem_M5 hM5 hpqM (ctx.hsOf_mem cp) hpq
          (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
          (mem_erase.mp hpc).2 (h ▸ (mem_erase.mp hqc).2)
      -- Every r ∈ R has {p, r} ∉ M5 (since {p, q} ∈ M5 and r ≠ q), so r ∈ N3 p; similarly r ∈ N3 q!
      have hR_sub_Np : R ⊆ insert sp (tp.erase p) := fun r hr => by
        have hrq : r ≠ q := fun h => (mem_sdiff.mp hr).2 (by simp [S4, h])
        have hrnM : ({p, r} : Finset (Fin 13)) ∉ M5 := fun hM => by
          have heq : ({p, r} : Finset (Fin 13)) = {p, q} := by
            by_contra hne
            exact disjoint_left.mp (hM5.2 _ hM _ hpqM hne) (mem_insert_self _ _) (mem_insert_self _ _)
          have h1 : r ∈ ({p, q} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp h1 with h2 | h2
          · exact (mem_sdiff.mp hr).2 (by simp [S4, h2])
          · exact hrq (mem_singleton.mp h2)
        have hrN : r ∈ ctx.N3 p := (hR_p r hr).resolve_right hrnM
        have hr0 : r ≠ ctx.v0 := fun h0 => (mem_sdiff.mp (mem_sdiff.mp hr).1).2 (h0 ▸ ctx.v0_mem_U5 c0)
        rw [← hNp_er]; exact mem_erase.mpr ⟨hr0, hrN⟩
      have hR_sub_Nq : R ⊆ insert sq (tq.erase q) := fun r hr => by
        have hrp : r ≠ p := fun h => (mem_sdiff.mp hr).2 (by simp [S4, h])
        have hrnM : ({q, r} : Finset (Fin 13)) ∉ M5 := fun hM => by
          have heq : ({q, r} : Finset (Fin 13)) = {p, q} := by
            by_contra hne
            exact disjoint_left.mp (hM5.2 _ hM _ hpqM hne) (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
          have h1 : r ∈ ({p, q} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp h1 with h2 | h2
          · exact hrp h2
          · exact (mem_sdiff.mp hr).2 (by simp [S4, mem_singleton.mp h2])
        have hrN : r ∈ ctx.N3 q := (hR_q r hr).resolve_right hrnM
        have hr0 : r ≠ ctx.v0 := fun h0 => (mem_sdiff.mp (mem_sdiff.mp hr).1).2 (h0 ▸ ctx.v0_mem_U5 c0)
        rw [← hNq_er]; exact mem_erase.mpr ⟨hr0, hrN⟩
      have hcard_Np : (insert sp (tp.erase p)).card = 3 := by
        rw [card_insert_of_notMem (fun h => hsp_ntp (mem_of_mem_erase h)), card_erase_of_mem hptp, ctx.card3 htpL]
      have hcard_Nq : (insert sq (tq.erase q)).card = 3 := by
        rw [card_insert_of_notMem (fun h => hsq_ntq (mem_of_mem_erase h)), card_erase_of_mem hqtq, ctx.card3 htqL]
      have hR_eq_Np : R = insert sp (tp.erase p) := eq_of_subset_of_card_le hR_sub_Np (by rw [hcard_Np, hR_card])
      have hR_eq_Nq : R = insert sq (tq.erase q) := eq_of_subset_of_card_le hR_sub_Nq (by rw [hcard_Nq, hR_card])
      -- sp ≠ sq (since cp ≠ cq and stars are disjoint), so sp ∈ tq.erase q and sq ∈ tp.erase p!
      have hsp_ne_sq : sp ≠ sq := fun h =>
        disjoint_left.mp (ctx.star_disj hcp_ne_cq) hsp_in (h ▸ hsq_in)
      have hsp_tq : sp ∈ tq := by
        have h1 : sp ∈ insert sq (tq.erase q) := hR_eq_Nq ▸ hR_eq_Np.symm ▸ mem_insert_self _ _
        rcases mem_insert.mp h1 with h2 | h2
        · exact absurd h2 hsp_ne_sq
        · exact mem_of_mem_erase h2
      have hsq_tp : sq ∈ tp := by
        have h1 : sq ∈ insert sp (tp.erase p) := hR_eq_Np ▸ hR_eq_Nq.symm ▸ mem_insert_self _ _
        rcases mem_insert.mp h1 with h2 | h2
        · exact absurd h2.symm hsp_ne_sq
        · exact mem_of_mem_erase h2
      -- Find r3 = the third vertex of R \ {sp, sq}: r3 ∈ tp ∩ tq!
      have hR_er2 : ((R.erase sp).erase sq).card = 1 := by
        have hspR : sp ∈ R := hR_eq_Np.symm ▸ mem_insert_self _ _
        have hsqR : sq ∈ R.erase sp := mem_erase.mpr ⟨hsp_ne_sq.symm, hR_eq_Nq.symm ▸ mem_insert_self _ _⟩
        rw [card_erase_of_mem hsqR, card_erase_of_mem hspR, hR_card]
      obtain ⟨r3, hr3_eq⟩ := card_eq_one.mp hR_er2
      have hr3_in : r3 ∈ (R.erase sp).erase sq := hr3_eq.symm ▸ mem_singleton_self r3
      have hr3_ne_sq : r3 ≠ sq := (mem_erase.mp hr3_in).1
      have hr3_ne_sp : r3 ≠ sp := (mem_erase.mp (mem_erase.mp hr3_in).2).1
      have hr3R : r3 ∈ R := (mem_erase.mp (mem_erase.mp hr3_in).2).2
      have hr3_tp : r3 ∈ tp := by
        have h1 : r3 ∈ insert sp (tp.erase p) := hR_eq_Np ▸ hr3R
        rcases mem_insert.mp h1 with h2 | h2
        · exact absurd h2 hr3_ne_sp
        · exact mem_of_mem_erase h2
      have hr3_tq : r3 ∈ tq := by
        have h1 : r3 ∈ insert sq (tq.erase q) := hR_eq_Nq ▸ hr3R
        rcases mem_insert.mp h1 with h2 | h2
        · exact absurd h2 hr3_ne_sq
        · exact mem_of_mem_erase h2
      -- Identify tp = bOf c3 and tq = bOf c4 for the remaining two colors {c3, c4} = Fin 5 \ {c0, cp, cq}!
      have htp_bOf : ∃ c3 : Fin 5, tp = ctx.bOf c3 ∧ c3 ≠ c0 ∧ c3 ≠ cp ∧ c3 ≠ cq := by
        rcases ctx.hL3_eq tp htpL with ⟨c, rfl | rfl⟩ | rfl | rfl
        · exact absurd (ctx.hsOf_v0 c) htp_nv0
        · refine ⟨c, rfl, ?_, ?_, ?_⟩
          · intro h; subst h; exact hpw.1 (mem_union_right _ hptp)
          · intro h; subst h; exact disjoint_left.mp (ctx.disj_sOf_bOf c) (mem_erase.mp hpc).2 hptp
          · intro h; subst h; exact disjoint_left.mp (ctx.disj_sOf_bOf c) (mem_erase.mp hsq_in).2 hsq_tp
        · exact absurd (mem_union_left _ hptp) (mem_sdiff.mp hpW).2
        · exact absurd (mem_union_right _ hptp) (mem_sdiff.mp hpW).2
      have htq_bOf : ∃ c4 : Fin 5, tq = ctx.bOf c4 ∧ c4 ≠ c0 ∧ c4 ≠ cp ∧ c4 ≠ cq := by
        rcases ctx.hL3_eq tq htqL with ⟨c, rfl | rfl⟩ | rfl | rfl
        · exact absurd (ctx.hsOf_v0 c) htq_nv0
        · refine ⟨c, rfl, ?_, ?_, ?_⟩
          · intro h; subst h; exact hqw.1 (mem_union_right _ hqtq)
          · intro h; subst h; exact disjoint_left.mp (ctx.disj_sOf_bOf c) (mem_erase.mp hsp_in).2 hsp_tq
          · intro h; subst h; exact disjoint_left.mp (ctx.disj_sOf_bOf c) (mem_erase.mp hqc).2 hqtq
        · exact absurd (mem_union_left _ hqtq) (mem_sdiff.mp hqW).2
        · exact absurd (mem_union_right _ hqtq) (mem_sdiff.mp hqW).2
      obtain ⟨c3, htp_eq, hc3_0, hc3_p, hc3_q⟩ := htp_bOf
      obtain ⟨c4, htq_eq, hc4_0, hc4_p, hc4_q⟩ := htq_bOf
      have hc34 : c3 ≠ c4 := fun h => by
        have htpq : tp = tq := by rw [htp_eq, htq_eq, h]
        exact ctx.not_subset_L3_of_mem_M5 hM5 hpqM htpL hpq
          (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hptp (htpq ▸ hqtq)
      -- Now ((sOf c3).erase v0) ∪ ((sOf c4).erase v0) has 4 vertices, all inside bOf c0 ∪ {z, w}!
      let S34 := ((ctx.sOf c3).erase ctx.v0) ∪ ((ctx.sOf c4).erase ctx.v0)
      have hS34_card : S34.card = 4 := by
        rw [card_union_of_disjoint (ctx.star_disj hc34),
            card_erase_of_mem (ctx.hsOf_v0 c3), card_erase_of_mem (ctx.hsOf_v0 c4),
            ctx.card3 (ctx.hsOf_mem c3), ctx.card3 (ctx.hsOf_mem c4)]
      have hS34_sub : S34 ⊆ ctx.bOf c0 ∪ {z, w} := fun x hx => by
        have hx0 : x ≠ ctx.v0 := by
          rcases mem_union.mp hx with h | h <;> exact (mem_erase.mp h).1
        have hxn_s0 : x ∉ (ctx.sOf c0).erase ctx.v0 := fun h => by
          rcases mem_union.mp hx with h3 | h4
          · exact disjoint_left.mp (ctx.star_disj hc3_0) h3 h
          · exact disjoint_left.mp (ctx.star_disj hc4_0) h4 h
        have hxn_sp : x ∉ (ctx.sOf cp).erase ctx.v0 := fun h => by
          rcases mem_union.mp hx with h3 | h4
          · exact disjoint_left.mp (ctx.star_disj hc3_p) h3 h
          · exact disjoint_left.mp (ctx.star_disj hc4_p) h4 h
        have hxn_sq : x ∉ (ctx.sOf cq).erase ctx.v0 := fun h => by
          rcases mem_union.mp hx with h3 | h4
          · exact disjoint_left.mp (ctx.star_disj hc3_q) h3 h
          · exact disjoint_left.mp (ctx.star_disj hc4_q) h4 h
        have hxn_r3 : x ≠ r3 := fun h => by
          subst h; rcases mem_union.mp hx with h3 | h4
          · exact disjoint_left.mp (ctx.disj_sOf_bOf c3) (mem_erase.mp h3).2 (htp_eq ▸ hr3_tp)
          · exact disjoint_left.mp (ctx.disj_sOf_bOf c4) (mem_erase.mp h4).2 (htq_eq ▸ hr3_tq)
        by_cases hxb0 : x ∈ ctx.bOf c0
        · exact mem_union_left _ hxb0
        · refine mem_union_right _ ?_
          have hxnU0 : x ∉ ctx.U5 c0 := fun h => by
            rcases mem_union.mp h with hs0 | hb0
            · exact hxn_s0 (mem_erase.mpr ⟨hx0, hs0⟩)
            · exact hxb0 hb0
          have hxV : x ∈ Vrem := mem_sdiff.mpr ⟨mem_univ _, hxnU0⟩
          by_cases hx4 : x ∈ S4
          · simp only [S4, mem_insert, mem_singleton] at hx4
            rcases hx4 with rfl | rfl | rfl | rfl
            · exact mem_insert_self _ _
            · exact absurd hpc hxn_sp
            · exact absurd hqc hxn_sq
            · exact mem_insert_of_mem (mem_singleton_self _)
          · exfalso
            have hxR : x ∈ R := mem_sdiff.mpr ⟨hxV, hx4⟩
            have h1 : x = sp ∨ x = sq ∨ x = r3 := by
              by_cases h1 : x = sp
              · exact Or.inl h1
              · by_cases h2 : x = sq
                · exact Or.inr (Or.inl h2)
                · have : x ∈ (R.erase sp).erase sq := mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hxR⟩⟩
                  rw [hr3_eq] at this; exact Or.inr (Or.inr (mem_singleton.mp this))
            rcases h1 with rfl | rfl | rfl
            · exact hxn_sp hsp_in
            · exact hxn_sq hsq_in
            · exact hxn_r3 rfl
      -- By linearity, |sOf c3 ∩ bOf c0| ≤ 1 and |sOf c4 ∩ bOf c0| ≤ 1, so |S34 ∩ bOf c0| ≤ 2!
      have h3b0 : (((ctx.sOf c3).erase ctx.v0) ∩ ctx.bOf c0).card ≤ 1 :=
        (card_le_card (subset_inter (inter_subset_left.trans (erase_subset _ _)) inter_subset_right)).trans
          (ctx.hlin3 (ctx.hsOf_mem c3) (ctx.hbOf_mem c0) (fun h => ctx.hbOf_nv0 c0 (h ▸ ctx.hsOf_v0 c3)))
      have h4b0 : (((ctx.sOf c4).erase ctx.v0) ∩ ctx.bOf c0).card ≤ 1 :=
        (card_le_card (subset_inter (inter_subset_left.trans (erase_subset _ _)) inter_subset_right)).trans
          (ctx.hlin3 (ctx.hsOf_mem c4) (ctx.hbOf_mem c0) (fun h => ctx.hbOf_nv0 c0 (h ▸ ctx.hsOf_v0 c4)))
      have hS34_b0 : (S34 ∩ ctx.bOf c0).card ≤ 2 := by
        have : S34 ∩ ctx.bOf c0 = (((ctx.sOf c3).erase ctx.v0) ∩ ctx.bOf c0) ∪
            (((ctx.sOf c4).erase ctx.v0) ∩ ctx.bOf c0) := union_inter_distrib_right _ _ _
        rw [this]; exact (card_union_le _ _).trans (by omega)
      -- Therefore S34 \ bOf c0 has card ≥ 2 and ⊆ {z, w}, so z ∈ S34!
      have hS34_sdiff : S34 \ ctx.bOf c0 ⊆ {z, w} := fun x hx => by
        rcases mem_union.mp (hS34_sub (mem_sdiff.mp hx).1) with hb | hzw'
        · exact absurd hb (mem_sdiff.mp hx).2
        · exact hzw'
      have hge2 : 2 ≤ (S34 \ ctx.bOf c0).card := by
        have := card_sdiff_add_card_inter S34 (ctx.bOf c0); omega
      have hzw_eq : S34 \ ctx.bOf c0 = {z, w} :=
        eq_of_subset_of_card_le hS34_sdiff (by rw [card_pair hwz.symm]; exact hge2)
      have hzS34 : z ∈ S34 := (mem_sdiff.mp (hzw_eq.symm ▸ mem_insert_self _ _)).1
      -- Moreover EACH of (sOf c3).erase v0 and (sOf c4).erase v0 has card 2, ≤ 1 in bOf c0, so ≥ 1 in {z, w}!
      -- Since they are disjoint and {z, w} has card 2, EACH has EXACTLY 1 in {z, w} and 1 in bOf c0!
      have h1in : ∀ c' ∈ ({c3, c4} : Finset (Fin 5)), (((ctx.sOf c').erase ctx.v0) ∩ ctx.bOf c0).card = 1 := by
        have hsum_eq : (S34 ∩ ctx.bOf c0).card = 2 := by
          have := card_sdiff_add_card_inter S34 (ctx.bOf c0); rw [hzw_eq, card_pair hwz.symm] at this; omega
        have hunion : (S34 ∩ ctx.bOf c0).card =
            (((ctx.sOf c3).erase ctx.v0) ∩ ctx.bOf c0).card +
            (((ctx.sOf c4).erase ctx.v0) ∩ ctx.bOf c0).card := by
          have : S34 ∩ ctx.bOf c0 = (((ctx.sOf c3).erase ctx.v0) ∩ ctx.bOf c0) ∪
              (((ctx.sOf c4).erase ctx.v0) ∩ ctx.bOf c0) := union_inter_distrib_right _ _ _
          rw [this, card_union_of_disjoint ((ctx.star_disj hc34).mono inter_subset_left inter_subset_left)]
        intro c' hc'
        rcases mem_insert.mp hc' with rfl | hc'
        · omega
        · rw [mem_singleton.mp hc']; omega
      rcases mem_union.mp hzS34 with hz3 | hz4
      · obtain ⟨y, hy⟩ := card_pos.mp (by rw [h1in c3 (mem_insert_self _ _)]; omega)
        have hys3 := (mem_inter.mp hy).1
        have hyb0 := (mem_inter.mp hy).2
        have hyz : y ≠ z := fun h => hzw.1 (mem_union_right _ (h ▸ hyb0))
        exact hzw.2.2.1 ⟨y, mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hys3).1, mem_union_right _ hyb0⟩,
          mem_filter.mpr ⟨mem_univ _, hyz, ctx.sOf c3, ctx.hsOf_mem c3, (mem_erase.mp hz3).2, (mem_erase.mp hys3).2⟩⟩⟩
      · obtain ⟨y, hy⟩ := card_pos.mp (by rw [h1in c4 (mem_insert_of_mem (mem_singleton_self _))]; omega)
        have hys4 := (mem_inter.mp hy).1
        have hyb0 := (mem_inter.mp hy).2
        have hyz : y ≠ z := fun h => hzw.1 (mem_union_right _ (h ▸ hyb0))
        exact hzw.2.2.1 ⟨y, mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hys4).1, mem_union_right _ hyb0⟩,
          mem_filter.mpr ⟨mem_univ _, hyz, ctx.sOf c4, ctx.hsOf_mem c4, (mem_erase.mp hz4).2, (mem_erase.mp hys4).2⟩⟩⟩
    · -- Case C1: {p, q} ∉ M5! Then p, q, mp, mq are 4 distinct vertices of VM5 ∩ Vrem, all ≠ z!
      have hmp_ne_q : mp ≠ q := fun h => hpqM (h ▸ hmp_M)
      have hmq_ne_p : mq ≠ p := fun h => hpqM (by rw [pair_comm, ← h]; exact hmq_M)
      have hmp_ne_mq : mp ≠ mq := fun h => by
        have heq : ({p, mp} : Finset (Fin 13)) = {q, mq} := by
          by_contra hne
          exact disjoint_left.mp (hM5.2 _ hmp_M _ hmq_M hne)
            (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
        have hp_in : p ∈ ({q, mq} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
        rcases mem_insert.mp hp_in with h1 | h1
        · exact hpq h1
        · exact hmq_ne_p (mem_singleton.mp h1).symm
      have hmp_ne_z : mp ≠ z := fun h => hznM5p (h ▸ hmp_M)
      have hmq_ne_z : mq ≠ z := fun h => hznM5q (h ▸ hmq_M)
      let P4 : Finset (Fin 13) := {p, q, mp, mq}
      have hP4_card : P4.card = 4 := by
        dsimp only [P4]
        rw [card_insert_of_notMem (by simp [hpq, hmp_ne, hmq_ne_p.symm]),
            card_insert_of_notMem (by simp [hmp_ne_q.symm, hmq_ne]),
            card_pair hmp_ne_mq]
      have hP4_sub_Vrem : P4 ⊆ Vrem := fun x hx => by
        simp only [P4, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact mem_sdiff.mpr ⟨mem_univ _, hpw.1⟩
        · exact mem_sdiff.mpr ⟨mem_univ _, hqw.1⟩
        · exact mem_sdiff.mpr ⟨mem_univ _, hmp_nU⟩
        · exact mem_sdiff.mpr ⟨mem_univ _, hmq_nU⟩
      have hP4_sub_W5 : P4 ⊆ ctx.W5 := fun x hx => by
        simp only [P4, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      -- z cannot be in Ulast (else bz ⊆ Vrem \ P4 forces Vrem = bz ∪ P4, so bother ⊆ U5 c0!)
      have hzW5 : z ∈ ctx.W5 := by
        by_contra hznW
        have hzUl : z ∈ ctx.Ulast := by
          by_contra h; exact hznW (mem_sdiff.mpr ⟨mem_univ _, h⟩)
        have kill_b5 : ∀ (bz bo : Finset (Fin 13)),
            (bz = ctx.b5a ∧ bo = ctx.b5b) ∨ (bz = ctx.b5b ∧ bo = ctx.b5a) → z ∈ bz → False := by
          intro bz bo hpair hzbz
          have hbzL : bz ∈ ctx.L3 := by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact ctx.hb5a_mem; exact ctx.hb5b_mem
          have hboL : bo ∈ ctx.L3 := by rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact ctx.hb5b_mem; exact ctx.hb5a_mem
          have hbz_nv0 : ctx.v0 ∉ bz := by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact ctx.hb5a_nv0; exact ctx.hb5b_nv0
          have hdisj_bo : Disjoint bz bo := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ctx.disj_b5
            · exact ctx.disj_b5.symm
          have hbz_sub : bz ⊆ Vrem := fun x hx => by
            have hdisj := ctx.weak_triple_disj hbzL hzbz hz0 hzw
            exact mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hdisj (mem_erase.mpr ⟨fun h => hbz_nv0 (h ▸ hx), hx⟩)⟩
          have hbz_disj : Disjoint bz P4 := disjoint_left.mpr fun x hxb hx4 => by
            have hxUl : x ∈ ctx.Ulast := by
              rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact mem_union_left _ hxb; exact mem_union_right _ hxb
            exact (mem_sdiff.mp (hP4_sub_W5 hx4)).2 hxUl
          have hVrem_eq : Vrem = bz ∪ P4 :=
            (eq_of_subset_of_card_le (union_subset hbz_sub hP4_sub_Vrem)
              (by rw [card_union_of_disjoint hbz_disj, ctx.card3 hbzL, hP4_card, hVrem_card])).symm
          have hbo_sub : bo ⊆ ctx.U5 c0 := fun x hx => by
            by_contra hxnU
            have hxV : x ∈ Vrem := mem_sdiff.mpr ⟨mem_univ _, hxnU⟩
            rw [hVrem_eq] at hxV
            rcases mem_union.mp hxV with hxz | hx4
            · exact disjoint_left.mp hdisj_bo hxz hx
            · have hxUl : x ∈ ctx.Ulast := by
                rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact mem_union_right _ hx; exact mem_union_left _ hx
              exact (mem_sdiff.mp (hP4_sub_W5 hx4)).2 hxUl
          have hbo_eq : bo = ctx.b5a ∨ bo = ctx.b5b := by
            rcases hpair with ⟨_, h⟩ | ⟨_, h⟩
            · exact Or.inr h
            · exact Or.inl h
          have hle2 := ctx.b5_inter_U5_le2 c0 hbo_eq
          rw [inter_eq_left.mpr hbo_sub, ctx.card3 hboL] at hle2; omega
        rcases mem_union.mp hzUl with hza | hzb
        · exact kill_b5 ctx.b5a ctx.b5b (Or.inl ⟨rfl, rfl⟩) hza
        · exact kill_b5 ctx.b5b ctx.b5a (Or.inr ⟨rfl, rfl⟩) hzb
      -- Now {p, q, mp, mq, z} ⊆ W5' ∩ Vrem (5 vertices) AND ∃ y0 ∈ (U5 c0).erase v0 ∩ W5' -> W5' = {p, q, mp, mq, z, y0}!
      obtain ⟨y0, hy0U, hy0W⟩ := ctx.exists_W5_in_U5_erase c0
      have hy0_nP4 : y0 ∉ P4 := fun h => (mem_sdiff.mp (hP4_sub_Vrem h)).2 (mem_of_mem_erase hy0U)
      have hy0_ne_z : y0 ≠ z := fun h => hzw.1 (h ▸ mem_of_mem_erase hy0U)
      have hz_nP4 : z ∉ P4 := by simp [P4, hzp, hzq, hmp_ne_z.symm, hmq_ne_z.symm]
      have hmp0 : mp ≠ ctx.v0 := fun h => hmp_nU (h ▸ ctx.v0_mem_U5 c0)
      have hmq0 : mq ≠ ctx.v0 := fun h => hmq_nU (h ▸ ctx.v0_mem_U5 c0)
      have hP4_sub_W5' : P4 ⊆ ctx.W5' := fun x hx => by
        simp only [P4, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact mem_erase.mpr ⟨hp0, hpW⟩
        · exact mem_erase.mpr ⟨hq0, hqW⟩
        · exact mem_erase.mpr ⟨hmp0, hmpW⟩
        · exact mem_erase.mpr ⟨hmq0, hmqW⟩
      let W6 := insert y0 (insert z P4)
      have hW6_card : W6.card = 6 := by
        dsimp only [W6]
        rw [card_insert_of_notMem (by simp [hy0_ne_z, hy0_nP4]),
            card_insert_of_notMem hz_nP4, hP4_card]
      have hW6_sub' : W6 ⊆ ctx.W5' :=
        insert_subset (mem_erase.mpr ⟨(mem_erase.mp hy0U).1, hy0W⟩)
          (insert_subset (mem_erase.mpr ⟨hz0, hzW5⟩) hP4_sub_W5')
      have hW5'_eq : ctx.W5' = W6 := (eq_of_subset_of_card_le hW6_sub' (by rw [hW6_card, hW5'_card])).symm
      -- z cannot be in VM5 (cannot match v0 or y0 since z weak at c0, nor p,q,mp,mq)!
      have hz_nM : z ∉ M5.biUnion id := fun hzM => by
        obtain ⟨mz, hmz_ne, hmzW, hmzM⟩ := ctx.exists_partner_of_mem_matching hM5 hzM
        by_cases hmz0 : mz = ctx.v0
        · exact hzw.2.2.2 ⟨{z, mz}, hmzM, mem_insert_self _ _,
            not_disjoint_iff.mpr ⟨ctx.v0, hmz0 ▸ mem_insert_of_mem (mem_singleton_self _), ctx.v0_mem_U5 c0⟩⟩
        · have hmzW' : mz ∈ W6 := hW5'_eq ▸ mem_erase.mpr ⟨hmz0, hmzW⟩
          simp only [W6, P4, mem_insert, mem_singleton] at hmzW'
          rcases hmzW' with hmz | hmz | hmz | hmz | hmz | hmz <;> rw [hmz] at hmzM hmz_ne
          · exact hzw.2.2.2 ⟨({z, y0} : Finset (Fin 13)), hmzM, mem_insert_self _ _,
              not_disjoint_iff.mpr ⟨y0, mem_insert_of_mem (mem_singleton_self _), mem_of_mem_erase hy0U⟩⟩
          · exact hmz_ne rfl
          · exact hznM5p (by rw [pair_comm]; exact hmzM)
          · exact hznM5q (by rw [pair_comm]; exact hmzM)
          · have heq : ({z, mp} : Finset (Fin 13)) = {p, mp} := by
              by_contra hne
              exact disjoint_left.mp (hM5.2 _ hmzM _ hmp_M hne)
                (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
            have hz_in : z ∈ ({p, mp} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp hz_in with h1 | h1
            · exact hzp h1
            · exact hmp_ne_z (mem_singleton.mp h1).symm
          · have heq : ({z, mq} : Finset (Fin 13)) = {q, mq} := by
              by_contra hne
              exact disjoint_left.mp (hM5.2 _ hmzM _ hmq_M hne)
                (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
            have hz_in : z ∈ ({q, mq} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp hz_in with h1 | h1
            · exact hzq h1
            · exact hmq_ne_z (mem_singleton.mp h1).symm
      have hy0_nM : y0 ∉ M5.biUnion id := fun hyM => by
        obtain ⟨my, hmy_ne, hmyW, hmyM⟩ := ctx.exists_partner_of_mem_matching hM5 hyM
        by_cases hmy0 : my = ctx.v0
        · have hyN3z := ctx.m5_max_swap_v0 hM5 hmax hzA hzW5 hz_nM (by rw [pair_comm, ← hmy0]; exact hmyM)
          exact hzw.2.2.1 ⟨y0, mem_inter.mpr ⟨hy0U, hyN3z⟩⟩
        · have hmyW' : my ∈ W6 := hW5'_eq ▸ mem_erase.mpr ⟨hmy0, hmyW⟩
          simp only [W6, P4, mem_insert, mem_singleton] at hmyW'
          rcases hmyW' with hmy | hmy | hmy | hmy | hmy | hmy <;> rw [hmy] at hmyM hmy_ne
          · exact hmy_ne rfl
          · exact hz_nM (mem_biUnion.mpr ⟨({y0, z} : Finset (Fin 13)), hmyM, mem_insert_of_mem (mem_singleton_self _)⟩)
          · exact hpw.2.2.2 ⟨({y0, p} : Finset (Fin 13)), hmyM, mem_insert_of_mem (mem_singleton_self _),
              not_disjoint_iff.mpr ⟨y0, mem_insert_self _ _, mem_of_mem_erase hy0U⟩⟩
          · exact hqw.2.2.2 ⟨({y0, q} : Finset (Fin 13)), hmyM, mem_insert_of_mem (mem_singleton_self _),
              not_disjoint_iff.mpr ⟨y0, mem_insert_self _ _, mem_of_mem_erase hy0U⟩⟩
          · have heq : ({y0, mp} : Finset (Fin 13)) = {p, mp} := by
              by_contra hne
              exact disjoint_left.mp (hM5.2 _ hmyM _ hmp_M hne)
                (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
            have hy_in : y0 ∈ ({p, mp} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp hy_in with h1 | h1
            · exact hpw.1 (h1 ▸ mem_of_mem_erase hy0U)
            · exact hmp_nU (mem_singleton.mp h1 ▸ mem_of_mem_erase hy0U)
          · have heq : ({y0, mq} : Finset (Fin 13)) = {q, mq} := by
              by_contra hne
              exact disjoint_left.mp (hM5.2 _ hmyM _ hmq_M hne)
                (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
            have hy_in : y0 ∈ ({q, mq} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp hy_in with h1 | h1
            · exact hqw.1 (h1 ▸ mem_of_mem_erase hy0U)
            · exact hmq_nU (mem_singleton.mp h1 ▸ mem_of_mem_erase hy0U)
      have hyN3z := ctx.m5_max_unmatched_N3 hM5 hmax hy0_ne_z.symm hzW5 hy0W hz_nM hy0_nM
      exact hzw.2.2.1 ⟨y0, mem_inter.mpr ⟨hy0U, hyN3z⟩⟩
  · -- Case B (p ∈ Vstar, q ∈ Out): swap (q, p)!
    have hqO : q ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hq0, mem_univ _⟩, hqV⟩
    have hpq_rel := ctx.not_mem_E0_imp_N3_or_M5 hpq.symm hqw.1 hpw.1 (by rwa [pair_comm])
    exact close_CaseB q p hpq.symm hzq.symm hzp.symm hwq.symm hwp.symm hqA hqO hpV hq_d2 hp_d2
      (hq_OM hqO) (hp_VM hpV) hqw hpw hznN3q hznN3p hznM5p hwnN3q hwnN3p hpq_rel hR_q hR_p
  · -- Case B (p ∈ Out, q ∈ Vstar)
    have hpO : p ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hp0, mem_univ _⟩, hpV⟩
    have hpq_rel := ctx.not_mem_E0_imp_N3_or_M5 hpq hpw.1 hqw.1 hpq_nE
    exact close_CaseB p q hpq hzp.symm hzq.symm hwp.symm hwq.symm hpA hpO hqV hp_d2 hq_d2
      (hp_OM hpO) (hq_VM hqV) hpw hqw hznN3p hznN3q hznM5q hwnN3p hwnN3q hpq_rel hR_p hR_q
  · -- Case A: BOTH p, q ∈ Out! (5-line linearity contradiction!)
    have hpO : p ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hp0, mem_univ _⟩, hpV⟩
    have hqO : q ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hq0, mem_univ _⟩, hqV⟩
    have hp_nM : p ∉ M5.biUnion id := hp_OM hpO
    have hq_nM : q ∉ M5.biUnion id := hq_OM hqO
    have hpqN : q ∈ ctx.N3 p := (ctx.not_mem_E0_imp_N3_or_M5 hpq hpw.1 hqw.1 hpq_nE).resolve_right
      (fun h => hp_nM (mem_biUnion.mpr ⟨{p, q}, h, mem_insert_self _ _⟩))
    obtain ⟨tp1, tp2, htp1L, htp2L, htp12, hptp1, hptp2, _, _, hall_p, hNp_eq, hdisj_p⟩ :=
      ctx.Out_d3_eq_2_triples hpO hp_d2
    obtain ⟨tq1, tq2, htq1L, htq2L, htq12, hqtq1, hqtq2, _, _, hall_q, hNq_eq, hdisj_q⟩ :=
      ctx.Out_d3_eq_2_triples hqO hq_d2
    have hR_sub_Np : R ⊆ ctx.N3 p := fun r hr =>
      (hR_p r hr).resolve_right (fun h => hp_nM (mem_biUnion.mpr ⟨{p, r}, h, mem_insert_self _ _⟩))
    have hR_sub_Nq : R ⊆ ctx.N3 q := fun r hr =>
      (hR_q r hr).resolve_right (fun h => hq_nM (mem_biUnion.mpr ⟨{q, r}, h, mem_insert_self _ _⟩))
    -- The common triple containing {p, q} covers 1 vertex of R, leaving 2 vertices of R in BOTH
    -- p's second triple AND q's second triple -> contradicts hlin3!
    have kill_common : ∀ (tC tp' tq' : Finset (Fin 13)),
        tC ∈ ctx.L3 → tp' ∈ ctx.L3 → tq' ∈ ctx.L3 →
        p ∈ tC → q ∈ tC → p ∈ tp' → q ∈ tq' → tC ≠ tp' → tC ≠ tq' →
        ctx.N3 p = (tC.erase p) ∪ (tp'.erase p) →
        ctx.N3 q = (tC.erase q) ∪ (tq'.erase q) → False := by
      intro tC tp' tq' htCL htp'L htq'L hptC hqtC hptp' hqtq' hne_p hne_q hNp' hNq'
      have hsub_p : R \ tC ⊆ tp' := fun r hr => by
        have hrNp : r ∈ ctx.N3 p := hR_sub_Np (mem_sdiff.mp hr).1
        rw [hNp'] at hrNp
        rcases mem_union.mp hrNp with h1 | h1
        · exact absurd (mem_of_mem_erase h1) (mem_sdiff.mp hr).2
        · exact mem_of_mem_erase h1
      have hsub_q : R \ tC ⊆ tq' := fun r hr => by
        have hrNq : r ∈ ctx.N3 q := hR_sub_Nq (mem_sdiff.mp hr).1
        rw [hNq'] at hrNq
        rcases mem_union.mp hrNq with h1 | h1
        · exact absurd (mem_of_mem_erase h1) (mem_sdiff.mp hr).2
        · exact mem_of_mem_erase h1
      have hR_inter_le1 : (R ∩ tC).card ≤ 1 := by
        have hsub : R ∩ tC ⊆ (tC.erase p).erase q := fun x hx =>
          mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_inter.mp hx).1).2 (by simp [S4, h]),
            mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_inter.mp hx).1).2 (by simp [S4, h]),
              (mem_inter.mp hx).2⟩⟩
        have h1 : ((tC.erase p).erase q).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hpq.symm, hqtC⟩), card_erase_of_mem hptC, ctx.card3 htCL]
        exact (card_le_card hsub).trans (by omega)
      have hR_diff_ge2 : 2 ≤ (R \ tC).card := by
        have := card_sdiff_add_card_inter R tC; omega
      have htp'_ne_tq' : tp' ≠ tq' := fun h => by
        have hsub : ({p, q} : Finset (Fin 13)) ⊆ tC ∩ tp' := fun x hx => by
          rcases mem_insert.mp hx with rfl | hx
          · exact mem_inter.mpr ⟨hptC, hptp'⟩
          · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨hqtC, h ▸ hqtq'⟩
        have hle := (by rw [card_pair hpq] : 2 ≤ ({p, q} : Finset (Fin 13)).card).trans
          ((card_le_card hsub).trans (ctx.hlin3 htCL htp'L hne_p))
        omega
      have hle := hR_diff_ge2.trans ((card_le_card (subset_inter hsub_p hsub_q)).trans
        (ctx.hlin3 htp'L htq'L htp'_ne_tq'))
      omega
    rw [hNp_eq] at hpqN
    rcases mem_union.mp hpqN with hq1 | hq2
    · have hq_in1 := mem_of_mem_erase hq1
      rcases hall_q tp1 htp1L hq_in1 with heq1 | heq2
      · exact kill_common tp1 tp2 tq2 htp1L htp2L htq2L hptp1 hq_in1 hptp2 hqtq2 htp12 (heq1 ▸ htq12)
          hNp_eq (heq1 ▸ hNq_eq)
      · exact kill_common tp1 tp2 tq1 htp1L htp2L htq1L hptp1 hq_in1 hptp2 hqtq1 htp12 (heq2 ▸ htq12.symm)
          hNp_eq (by rw [heq2, union_comm]; exact hNq_eq)
    · have hq_in2 := mem_of_mem_erase hq2
      rcases hall_q tp2 htp2L hq_in2 with heq1 | heq2
      · exact kill_common tp2 tp1 tq2 htp2L htp1L htq2L hptp2 hq_in2 hptp1 hqtq2 htp12.symm (heq1 ▸ htq12)
          (by rw [union_comm]; exact hNp_eq) (heq1 ▸ hNq_eq)
      · exact kill_common tp2 tp1 tq1 htp2L htp1L htq1L hptp2 hq_in2 hptp1 hqtq1 htp12.symm (heq2 ▸ htq12.symm)
          (by rw [union_comm]; exact hNp_eq) (by rw [heq2, union_comm]; exact hNq_eq)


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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro L v0 s b a5 b5 _E _P _T _d _U _VS _O _W _A _dis
    hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
    t M S F _K _sc _V _nd _wk
    hOA hMK hMdis hMmax hScard hFprop ca hca na hna hne za hza_ca hza_na
  let ctx := mkBal6Ctx L v0 s b a5 b5 hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
  have hScard : ∀ v, (S v).card = ctx.need5 t M v := hScard
  have hM5 : ctx.IsK5Matching M := ⟨hMK, hMdis⟩
  have hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M :=
    fun M' hM' => hMmax M' hM'.1 hM'.2
  have hFfrag : ∀ c ∈ F, (univ.filter fun v => c ∈ S v).card = 3 ∧ ∀ v, c ∈ S v → ctx.isWeakM5 t M v c :=
    fun c hc => ⟨(hFprop c hc).1, fun v hvc => (isWeakM5_iff_raw ctx).mpr ((hFprop c hc).2 v hvc)⟩
  let A : Fin 5 → Finset (Fin 13) := fun c => univ.filter fun v => c ∈ S v
  have hza_in : za ∈ A ca := mem_filter.mpr ⟨mem_univ _, hza_ca⟩
  have her2 : ((A ca).erase za).card = 2 := by rw [card_erase_of_mem hza_in, (hFfrag ca hca).1]
  obtain ⟨pa, qa, hpq, hpaqa_eq⟩ := card_eq_two.mp her2
  have hpa_er : pa ∈ (A ca).erase za := hpaqa_eq.symm ▸ mem_insert_self _ _
  have hqa_er : qa ∈ (A ca).erase za := hpaqa_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hzp : za ≠ pa := (mem_erase.mp hpa_er).1.symm
  have hzq : za ≠ qa := (mem_erase.mp hqa_er).1.symm
  have hpa_ca : pa ∈ A ca := (mem_erase.mp hpa_er).2
  have hqa_ca : qa ∈ A ca := (mem_erase.mp hqa_er).2
  have hAca_eq : A ca = {za, pa, qa} := by
    ext v; constructor
    · intro hv; by_cases hvz : v = za
      · exact hvz ▸ mem_insert_self _ _
      · have : v ∈ (A ca).erase za := mem_erase.mpr ⟨hvz, hv⟩
        rw [hpaqa_eq] at this; exact mem_insert_of_mem this
    · intro hv; rcases mem_insert.mp hv with rfl | hv1
      · exact hza_in
      · rcases mem_insert.mp hv1 with rfl | hv2
        · exact hpa_ca
        · rw [mem_singleton.mp hv2]; exact hqa_ca
  let E0 := ((ctx.L \ M).filter fun e => e.card = 2).filter fun e => Disjoint e (ctx.U5 ca)
  let X := ctx.U5 na \ ctx.U5 ca
  have hE0_2 : ∀ e ∈ E0, e.card = 2 := fun e he => (mem_filter.mp (mem_filter.mp he).1).2
  have hX2 : 2 ≤ X.card := by
    have hge7 := ctx.U5_union_2_ge_7 hne
    have hv0U : ctx.v0 ∈ ctx.U5 ca ∪ ctx.U5 na := mem_union_left _ (ctx.v0_mem_U5 ca)
    have hge8 : 8 ≤ (ctx.U5 ca ∪ ctx.U5 na).card := by have := card_erase_of_mem hv0U; omega
    have hsp1 := card_union_add_card_inter (ctx.U5 ca) (ctx.U5 na)
    have hsp2 := card_sdiff_add_card_inter (ctx.U5 na) (ctx.U5 ca)
    rw [ctx.card_U5 ca, ctx.card_U5 na] at hsp1; rw [ctx.card_U5 na, inter_comm] at hsp2
    dsimp only [X]; omega
  have hzw_ca := (hFfrag ca hca).2 za hza_ca
  have hpw_ca := (hFfrag ca hca).2 pa (mem_filter.mp hpa_ca).2
  have hqw_ca := (hFfrag ca hca).2 qa (mem_filter.mp hqa_ca).2
  have hzw_na := (hFfrag na hna).2 za hza_na
  have hza_nX : za ∉ X := fun h => hzw_na.1 (mem_sdiff.mp h).1
  have hza_adj_X : ∀ x ∈ X, ({za, x} : Finset (Fin 13)) ∈ E0 := by
    intro x hx
    have hxUna := (mem_sdiff.mp hx).1; have hxnUca := (mem_sdiff.mp hx).2
    have hzx : za ≠ x := fun h => hza_nX (h ▸ hx)
    have hx0 : x ≠ ctx.v0 := fun h => hxnUca (h ▸ ctx.v0_mem_U5 ca)
    by_contra hnE0
    rcases ctx.not_mem_E0_imp_N3_or_M5 hzx hzw_ca.1 hxnUca hnE0 with hxN3 | hzxM
    · exact hzw_na.2.2.1 ⟨x, mem_inter.mpr ⟨mem_erase.mpr ⟨hx0, hxUna⟩, hxN3⟩⟩
    · exact hzw_na.2.2.2 ⟨{za, x}, hzxM, mem_insert_self _ _,
        Finset.not_disjoint_iff.mpr ⟨x, mem_insert_of_mem (mem_singleton_self _), hxUna⟩⟩
  have hv_act : ∀ v, ca ∈ S v → v ∈ ctx.Act ∧ 1 ≤ ctx.need5 t M v := fun v hv => by
    have hn1 : 1 ≤ ctx.need5 t M v := by rw [← hScard v]; exact card_pos.mpr ⟨ca, hv⟩
    exact ⟨by by_contra h; have : ctx.need5 t M v = 0 := (by simp [need5, h]); omega, hn1⟩
  have hdeg_p : 2 ≤ (E0.filter fun e => pa ∈ e).card := by
    have hpA := hv_act pa (mem_filter.mp hpa_ca).2
    have hav := (ctx.avail_M5_bounds hOA hM5 hpA.1 hpw_ca.1).1
    have heq : E0.filter (fun e => pa ∈ e) =
        ((ctx.L \ M).filter fun e => e.card = 2 ∧ pa ∈ e).filter fun e => Disjoint e (ctx.U5 ca) := by
      ext e; simp only [E0, mem_filter]; tauto
    rw [heq]; omega
  have hdeg_q : 2 ≤ (E0.filter fun e => qa ∈ e).card := by
    have hqA := hv_act qa (mem_filter.mp hqa_ca).2
    have hav := (ctx.avail_M5_bounds hOA hM5 hqA.1 hqw_ca.1).1
    have heq : E0.filter (fun e => qa ∈ e) =
        ((ctx.L \ M).filter fun e => e.card = 2 ∧ qa ∈ e).filter fun e => Disjoint e (ctx.U5 ca) := by
      ext e; simp only [E0, mem_filter]; tauto
    rw [heq]; omega
  rcases matching_cover_3_with_break E0 hE0_2 za pa qa hzp hzq hpq X hX2 hza_nX hza_adj_X hdeg_p hdeg_q with
    ⟨M0, hM0_sub, hM0_match, hM0_cov, _, x_brk, hx_brk_X, hzx_M0⟩ |
    ⟨hXeq, hpqE, _, _⟩ |
    ⟨hpq_nE, _, _, w, hwz, hwp, hwq, hp_nE, hq_nE⟩ |
    ⟨hpq_nE, hp_nX, hq_nX, hX_eq2, hp_nE, hq_nE⟩
  · exact Or.inl ⟨M0, hM0_sub, hM0_match, fun v hv => hM0_cov (hAca_eq ▸ mem_filter.mpr ⟨mem_univ _, hv⟩), x_brk, hx_brk_X, hzx_M0⟩
  · exact False.elim (ctx.no_breaker_O1 hne hpq hpw_ca hXeq hpqE)
  · exfalso
    have hzA := hv_act za hza_ca; have hpA := hv_act pa (mem_filter.mp hpa_ca).2; have hqA := hv_act qa (mem_filter.mp hqa_ca).2
    have hz_n2 : 2 ≤ ctx.need5 t M za := by
      rw [← hScard za]
      have hle := card_le_card (insert_subset hza_ca (singleton_subset_iff.mpr hza_na))
      rwa [card_pair hne] at hle
    exact ctx.no_breaker_O2 hOA hM5 hmax hzp hzq hpq hwz hwp hwq
      hzA.1 hpA.1 hqA.1 hz_n2 hpA.2 hqA.2 hzw_ca hpw_ca hqw_ca hpq_nE hp_nE hq_nE
  · exact Or.inr ⟨pa, qa, hzp, hzq, hpq, hAca_eq, hpq_nE, hp_nX, hq_nX, hX_eq2, fun y hyz hyX => ⟨hp_nE y hyz hyX, hq_nE y hyz hyX⟩⟩
