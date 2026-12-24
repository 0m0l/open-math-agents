import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Proof of Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H3.R1.H2. -/

namespace E19H1BalK6

open Finset Function E19BatchAEngine E19H1Infra E19H1Closers1
open scoped Classical

lemma move1_props {rem : Fin 13 -> ℕ} {forb : Fin 13 -> Finset (Fin 5)}
   {Sch : Fin 13 -> Finset (Fin 5)}
   (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb v))
   {v : Fin 13} {a b : Fin 5} (hva : a ∈ Sch v) (hvb : b ∉ Sch v) (hnfb : b ∉ forb v) :
   let Sch' := update Sch v (insert b ((Sch v).erase a))
   (∀ u, (Sch' u).card = rem u) /\
   (∀ u, Disjoint (Sch' u) (forb u)) /\
   (∀ c : Fin 5, univ.filter (fun u => c ∈ Sch' u) =
     if c = a then (univ.filter fun u => a ∈ Sch u).erase v
     else if c = b then insert v (univ.filter fun u => b ∈ Sch u)
     else univ.filter fun u => c ∈ Sch u) /\
   (∀ c : Fin 5, (univ.filter fun u => c ∈ Sch' u).card =
     if c = a then (univ.filter fun u => a ∈ Sch u).card - 1
     else if c = b then (univ.filter fun u => b ∈ Sch u).card + 1
     else (univ.filter fun u => c ∈ Sch u).card) /\
   (((univ.filter fun u => b ∈ Sch u).card + 1 = (univ.filter fun u => a ∈ Sch u).card ->
     (∑ c : Fin 5, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 5, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2))) /\
   (((univ.filter fun u => b ∈ Sch u).card + 2 <= (univ.filter fun u => a ∈ Sch u).card ->
     (∑ c : Fin 5, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) < (∑ c : Fin 5, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2))) := by
 intro Sch'
 have hab : a ≠ b := fun h => hvb (h ▸ hva)
 have hSc' : ∀ u, (Sch' u).card = rem u := fun u => by
   by_cases huv : u = v
   . subst huv; dsimp only [Sch']; rw [update_self, card_insert_of_notMem (by simp [hvb]), card_erase_of_mem hva, hSc u]
     have := card_pos.mpr ⟨a, hva⟩; rw [hSc u] at this; omega
   . dsimp only [Sch']; rw [update_of_ne huv]; exact hSc u
 have hSd' : ∀ u, Disjoint (Sch' u) (forb u) := fun u => by
   by_cases huv : u = v
   . subst huv; dsimp only [Sch']; rw [update_self, disjoint_insert_left]
     exact ⟨hnfb, (hSd u).mono_left (erase_subset _ _)⟩
   . dsimp only [Sch']; rw [update_of_ne huv]; exact hSd u
 have hf' : ∀ c : Fin 5, univ.filter (fun u => c ∈ Sch' u) =
     if c = a then (univ.filter fun u => a ∈ Sch u).erase v
     else if c = b then insert v (univ.filter fun u => b ∈ Sch u)
     else univ.filter fun u => c ∈ Sch u := fun c => by
   by_cases hca : c = a
   . subst hca; rw [if_pos rfl]; ext u; simp only [mem_filter, mem_univ, true_and, mem_erase, Sch']
     by_cases huv : u = v
     . subst huv; rw [update_self]; simp [hab]
     . rw [update_of_ne huv]; simp [huv]
   . rw [if_neg hca]
     by_cases hcb : c = b
     . subst hcb; rw [if_pos rfl]; ext u; simp only [mem_filter, mem_univ, true_and, mem_insert, Sch']
       by_cases huv : u = v
       . subst huv; rw [update_self]; simp
       . rw [update_of_ne huv]; simp [huv]
     . rw [if_neg hcb]; ext u; simp only [mem_filter, mem_univ, true_and, Sch']
       by_cases huv : u = v
       . subst huv; rw [update_self]; simp [hca, hcb]
       . rw [update_of_ne huv]
 have hld' : ∀ c : Fin 5, (univ.filter fun u => c ∈ Sch' u).card =
     if c = a then (univ.filter fun u => a ∈ Sch u).card - 1
     else if c = b then (univ.filter fun u => b ∈ Sch u).card + 1
     else (univ.filter fun u => c ∈ Sch u).card := fun c => by
   rw [hf' c]
   by_cases hca : c = a
   . rw [if_pos hca, if_pos hca, card_erase_of_mem (mem_filter.mpr ⟨mem_univ v, hva⟩)]
   . rw [if_neg hca, if_neg hca]
     by_cases hcb : c = b
     . rw [if_pos hcb, if_pos hcb, card_insert_of_notMem (by simp [hvb])]
     . rw [if_neg hcb, if_neg hcb]
 let ld := fun c : Fin 5 => (univ.filter fun u => c ∈ Sch u).card
 have hsp : ∀ g : Fin 5 -> ℕ, ∑ c : Fin 5, g c = g a + g b + ∑ c ∈ (univ.erase a).erase b, g c := fun g => by
   rw [← add_sum_erase univ g (mem_univ a),
     ← add_sum_erase (univ.erase a) g (mem_erase.mpr ⟨hab.symm, mem_univ b⟩), add_assoc]
 have hsame : ∑ c ∈ (univ.erase a).erase b, (univ.filter fun u => c ∈ Sch' u).card ^ 2 =
     ∑ c ∈ (univ.erase a).erase b, ld c ^ 2 := sum_congr rfl fun c hc => by
   have hcb := (mem_erase.mp hc).1; have hca := (mem_erase.mp (mem_erase.mp hc).2).1
   rw [hld' c, if_neg hca, if_neg hcb]
 have ha' := hld' a; rw [if_pos rfl] at ha'
 have hb' := hld' b; rw [if_neg hab.symm, if_pos rfl] at hb'
 have hE_rel : (∑ c : Fin 5, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) + ld a ^ 2 + ld b ^ 2 = (∑ c : Fin 5, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) + (ld a - 1) ^ 2 + (ld b + 1) ^ 2 := by
   
   rw [hsp (fun c => (univ.filter fun u => c ∈ Sch' u).card ^ 2), hsp (fun c => ld c ^ 2), hsame, ha', hb']
   ring
 have hposa : 1 <= ld a := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hva⟩⟩
 refine ⟨hSc', hSd', hf', hld', fun heq => ?_, fun hle => ?_⟩
 . change ld b + 1 = ld a at heq
   have h1 : ld a - 1 = ld b := by omega
   have h2 : ld b + 1 = ld a := by omega
   rw [h1, h2] at hE_rel; omega
 . change ld b + 2 <= ld a at hle
   have hsub1 : ld a = (ld a - 1) + 1 := by omega
   have hsq : (ld a - 1) ^ 2 + (ld b + 1) ^ 2 < ld a ^ 2 + ld b ^ 2 := by nlinarith
   omega


lemma swap2_props {rem : Fin 13 -> ℕ} {forb : Fin 13 -> Finset (Fin 5)}
   {Sch : Fin 13 -> Finset (Fin 5)}
   (hSc : ∀ v, (Sch v).card = rem v) (hSd : ∀ v, Disjoint (Sch v) (forb v))
   {v1 v2 : Fin 13} (hv12 : v1 ≠ v2) {a b : Fin 5} (hab : a ≠ b)
   (h1a : a ∈ Sch v1) (h1nb : b ∉ Sch v1) (h1nfb : b ∉ forb v1)
   (h2b : b ∈ Sch v2) (h2na : a ∉ Sch v2) (h2nfa : a ∉ forb v2) :
   let Sch1 := update Sch v1 (insert b ((Sch v1).erase a))
   let Sch' := update Sch1 v2 (insert a ((Sch1 v2).erase b))
   (∀ u, (Sch' u).card = rem u) /\
   (∀ u, Disjoint (Sch' u) (forb u)) /\
   (∀ c : Fin 5, univ.filter (fun u => c ∈ Sch' u) =
     if c = a then insert v2 ((univ.filter fun u => a ∈ Sch u).erase v1)
     else if c = b then insert v1 ((univ.filter fun u => b ∈ Sch u).erase v2)
     else univ.filter fun u => c ∈ Sch u) /\
   (∀ c : Fin 5, (univ.filter fun u => c ∈ Sch' u).card =
     (univ.filter fun u => c ∈ Sch u).card) /\
   (∑ c : Fin 5, (univ.filter fun v : Fin 13 => c ∈ Sch' v).card ^ 2) = (∑ c : Fin 5, (univ.filter fun v : Fin 13 => c ∈ Sch v).card ^ 2) := by
 intro Sch1 Sch'
 have hm1 := move1_props hSc hSd h1a h1nb h1nfb
 have h2b1 : b ∈ Sch1 v2 := by dsimp only [Sch1]; rw [update_of_ne hv12.symm]; exact h2b
 have h2na1 : a ∉ Sch1 v2 := by dsimp only [Sch1]; rw [update_of_ne hv12.symm]; exact h2na
 have hm2 := move1_props hm1.1 hm1.2.1 h2b1 h2na1 h2nfa
 have hf' : ∀ c : Fin 5, univ.filter (fun u => c ∈ Sch' u) =
     if c = a then insert v2 ((univ.filter fun u => a ∈ Sch u).erase v1)
     else if c = b then insert v1 ((univ.filter fun u => b ∈ Sch u).erase v2)
     else univ.filter fun u => c ∈ Sch u := fun c => by
   rw [hm2.2.2.1 c]
   by_cases hca : c = a
   . subst hca; rw [if_neg hab, if_pos rfl, if_pos rfl, hm1.2.2.1 c, if_pos rfl]
   . rw [if_neg hca]
     by_cases hcb : c = b
     . subst hcb; rw [if_pos rfl, if_neg hab.symm, if_pos rfl, hm1.2.2.1 c, if_neg hab.symm, if_pos rfl]
       ext u; simp only [mem_erase, mem_insert]
       constructor
       . rintro ⟨hne2, rfl | hm⟩; exact Or.inl rfl; exact Or.inr ⟨hne2, hm⟩
       . rintro (rfl | ⟨hne2, hm⟩); exact ⟨hv12, Or.inl rfl⟩; exact ⟨hne2, Or.inr hm⟩
     . rw [if_neg hcb, if_neg hca, if_neg hcb, hm1.2.2.1 c, if_neg hca, if_neg hcb]
 have hld' : ∀ c : Fin 5, (univ.filter fun u => c ∈ Sch' u).card =
     (univ.filter fun u => c ∈ Sch u).card := fun c => by
   rw [hf' c]
   by_cases hca : c = a
   . subst hca; rw [if_pos rfl, card_insert_of_notMem (by simp [h2na]),
       card_erase_of_mem (mem_filter.mpr ⟨mem_univ v1, h1a⟩)]
     have hpos : 1 <= (univ.filter fun u => c ∈ Sch u).card := card_pos.mpr ⟨v1, mem_filter.mpr ⟨mem_univ v1, h1a⟩⟩
     omega
   . rw [if_neg hca]
     by_cases hcb : c = b
     . subst hcb; rw [if_pos rfl, card_insert_of_notMem (by simp [h1nb]),
         card_erase_of_mem (mem_filter.mpr ⟨mem_univ v2, h2b⟩)]
       have hpos : 1 <= (univ.filter fun u => c ∈ Sch u).card := card_pos.mpr ⟨v2, mem_filter.mpr ⟨mem_univ v2, h2b⟩⟩
       omega
     . rw [if_neg hcb]
 refine ⟨hm2.1, hm2.2.1, hf', hld', ?_⟩
 exact sum_congr rfl fun c _ => by rw [hld' c]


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


lemma card_Ulast (ctx : Bal6Ctx) : ctx.Ulast.card = 6 := by
  rw [Ulast, card_union_of_disjoint ctx.disj_b5,
    ctx.card3 ctx.hb5a_mem, ctx.card3 ctx.hb5b_mem]


lemma v0_notMem_Ulast (ctx : Bal6Ctx) : ctx.v0 ∉ ctx.Ulast := by
  simp [Ulast, ctx.hb5a_nv0, ctx.hb5b_nv0]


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


lemma v0_notMem_Z (ctx : Bal6Ctx) : ctx.v0 ∉ ctx.Z := by
  simp [Z, W5']


lemma d3_ge_1_of_Vstar (ctx : Bal6Ctx) {v : Fin 13} (hv : v ∈ ctx.Vstar) : 1 ≤ ctx.d3 v := by
  obtain ⟨c, _, hvc⟩ := mem_biUnion.mp hv
  exact card_pos.mpr ⟨ctx.sOf c, mem_filter.mpr ⟨ctx.hsOf_mem c, (mem_erase.mp hvc).2⟩⟩


lemma d3_ge_2_of_Vstar_Ulast (ctx : Bal6Ctx) {v : Fin 13}
    (hv : v ∈ ctx.Vstar) (hvu : v ∈ ctx.Ulast) : 2 ≤ ctx.d3 v := by
  obtain ⟨c, _, hvc⟩ := mem_biUnion.mp hv
  have h1 : ctx.sOf c ∈ ctx.L3.filter fun b => v ∈ b :=
    mem_filter.mpr ⟨ctx.hsOf_mem c, (mem_erase.mp hvc).2⟩
  rcases mem_union.mp hvu with hba | hbb
  · have h2 : ctx.b5a ∈ ctx.L3.filter fun b => v ∈ b :=
      mem_filter.mpr ⟨ctx.hb5a_mem, hba⟩
    have hne : ctx.sOf c ≠ ctx.b5a := fun h => ctx.hb5a_nv0 (h ▸ ctx.hsOf_v0 c)
    have hsub : ({ctx.sOf c, ctx.b5a} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => v ∈ b :=
      insert_subset h1 (singleton_subset_iff.mpr h2)
    have hle := card_le_card hsub
    rw [card_pair hne] at hle; exact hle
  · have h2 : ctx.b5b ∈ ctx.L3.filter fun b => v ∈ b :=
      mem_filter.mpr ⟨ctx.hb5b_mem, hbb⟩
    have hne : ctx.sOf c ≠ ctx.b5b := fun h => ctx.hb5b_nv0 (h ▸ ctx.hsOf_v0 c)
    have hsub : ({ctx.sOf c, ctx.b5b} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => v ∈ b :=
      insert_subset h1 (singleton_subset_iff.mpr h2)
    have hle := card_le_card hsub
    rw [card_pair hne] at hle; exact hle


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


def need5 (ctx : Bal6Ctx) (tight2 : Finset (Fin 13)) (M : Finset (Finset (Fin 13)))
    (v : Fin 13) : ℕ :=
  if v ∈ ctx.Act then
    6 - 2 * ctx.d3 v - (if v ∈ tight2 then 1 else 0) - (if v ∈ M.biUnion id then 1 else 0)
  else 0


def forb5 (ctx : Bal6Ctx) (v : Fin 13) : Finset (Fin 5) :=
  univ.filter fun c : Fin 5 => v ∈ ctx.U5 c


lemma d3_ge_1_of_Ulast (ctx : Bal6Ctx) {v : Fin 13} (hv : v ∈ ctx.Ulast) : 1 ≤ ctx.d3 v := by
  rcases mem_union.mp hv with ha | hb
  · exact card_pos.mpr ⟨ctx.b5a, mem_filter.mpr ⟨ctx.hb5a_mem, ha⟩⟩
  · exact card_pos.mpr ⟨ctx.b5b, mem_filter.mpr ⟨ctx.hb5b_mem, hb⟩⟩


lemma mem_W5'_iff (ctx : Bal6Ctx) {v : Fin 13} :
    v ∈ ctx.W5' ↔ v ≠ ctx.v0 ∧ v ∉ ctx.Ulast := by
  simp [W5', W5]


def isWeakM5 (ctx : Bal6Ctx) (tight2 : Finset (Fin 13)) (M : Finset (Finset (Fin 13)))
    (v : Fin 13) (c : Fin 5) : Prop :=
  v ∉ ctx.U5 c ∧
  (v ∈ ctx.Vstar → v ∉ tight2) ∧
  ¬ (((ctx.U5 c).erase ctx.v0) ∩ ctx.N3 v).Nonempty ∧
  ¬ (∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (ctx.U5 c))


noncomputable def schedAux (ctx : Bal6Ctx) (tight2 : Finset (Fin 13)) (M5 : Finset (Finset (Fin 13)))
    (S : Fin 13 → Finset (Fin 5)) : ℕ :=
  100 * (univ.filter fun c : Fin 5 =>
      (univ.filter fun v => c ∈ S v).card = 3 ∧
      ∀ v, c ∈ S v → ctx.isWeakM5 tight2 M5 v c).card +
  ∑ c : Fin 5, (univ.filter fun v => c ∈ S v ∧ ctx.isWeakM5 tight2 M5 v c).card


def schedEnergy (S : Fin 13 → Finset (Fin 5)) : ℕ :=
  ∑ c : Fin 5, (univ.filter fun v => c ∈ S v).card ^ 2


lemma rule1_move_props (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {S : Fin 13 → Finset (Fin 5)}
    (hScard : ∀ v, (S v).card = ctx.need5 tight2 M5 v)
    (hSdisj : ∀ v, Disjoint (S v) (ctx.forb5 v))
    (hEmin : ∀ S' : Fin 13 → Finset (Fin 5),
      (∀ v, (S' v).card = ctx.need5 tight2 M5 v) →
      (∀ v, Disjoint (S' v) (ctx.forb5 v)) →
      schedEnergy S ≤ schedEnergy S')
    (hGmin : ∀ S' : Fin 13 → Finset (Fin 5),
      (∀ v, (S' v).card = ctx.need5 tight2 M5 v) →
      (∀ v, Disjoint (S' v) (ctx.forb5 v)) →
      schedEnergy S' = schedEnergy S →
      ctx.schedAux tight2 M5 S ≤ ctx.schedAux tight2 M5 S')
    {c c' : Fin 5} (hcc' : c ≠ c')
    (hc3 : (univ.filter fun u => c ∈ S u).card = 3)
    (hcw : ∀ u, c ∈ S u → ctx.isWeakM5 tight2 M5 u c)
    {v : Fin 13} (hvc : c ∈ S v) (hvc' : c' ∉ S v) (hvnf : c' ∉ ctx.forb5 v) :
    2 ≤ (univ.filter fun u => c' ∈ S u).card ∧
    ((univ.filter fun u => c' ∈ S u).card = 2 →
      ctx.isWeakM5 tight2 M5 v c' ∧
      ∀ w, c' ∈ S w → ctx.isWeakM5 tight2 M5 w c') := by
  have hm := move1_props hScard hSdisj hvc hvc' hvnf
  set S' := update S v (insert c' ((S v).erase c))
  have hSc' := hm.1
  have hSd' := hm.2.1
  have hf' := hm.2.2.1
  have hld' := hm.2.2.2.1
  have hEeq := hm.2.2.2.2.1
  have hElt := hm.2.2.2.2.2
  have hge2 : 2 ≤ (univ.filter fun u => c' ∈ S u).card := by
    by_contra hlt
    have hE1 := hEmin S' hSc' hSd'
    have hE2 := hElt (by omega)
    dsimp only [schedEnergy] at hE1; omega
  refine ⟨hge2, fun h2 => ?_⟩
  have hEeq' : schedEnergy S' = schedEnergy S := hEeq (by omega)
  have hGle := hGmin S' hSc' hSd' hEeq'
  by_contra hnot
  let isF : (Fin 13 → Finset (Fin 5)) → Fin 5 → Prop := fun Sch k =>
    (univ.filter fun u => k ∈ Sch u).card = 3 ∧ ∀ u, k ∈ Sch u → ctx.isWeakM5 tight2 M5 u k
  have hc_inF : isF S c := ⟨hc3, hcw⟩
  have hc'_ninF : ¬ isF S c' := fun h => by omega
  have hc_ninF' : ¬ isF S' c := fun h => by
    have h1 := h.1; rw [hld' c, if_pos rfl, hc3] at h1; omega
  have hc'_ninF' : ¬ isF S' c' := fun h => by
    apply hnot
    refine ⟨?_, ?_⟩
    · apply h.2 v
      have : v ∈ univ.filter fun u => c' ∈ S' u := by rw [hf' c', if_neg hcc'.symm, if_pos rfl]; simp
      exact (mem_filter.mp this).2
    · intro w hwc'
      apply h.2 w
      have : w ∈ univ.filter fun u => c' ∈ S' u := by
        rw [hf' c', if_neg hcc'.symm, if_pos rfl]
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hwc'⟩)
      exact (mem_filter.mp this).2
  have hF_same : ∀ k ∈ (univ.erase c).erase c', (if isF S' k then 1 else 0) = (if isF S k then 1 else 0) := by
    intro k hk
    have hkc' := (mem_erase.mp hk).1
    have hkc := (mem_erase.mp (mem_erase.mp hk).2).1
    have hfk : univ.filter (fun u => k ∈ S' u) = univ.filter (fun u => k ∈ S u) := by
      rw [hf' k, if_neg hkc, if_neg hkc']
    have hiff : isF S' k ↔ isF S k := by
      simp only [isF, hfk]
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨h1, fun u hu => h2 u ?_⟩
        have : u ∈ univ.filter fun w => k ∈ S' w := hfk.symm ▸ mem_filter.mpr ⟨mem_univ _, hu⟩
        exact (mem_filter.mp this).2
      · rintro ⟨h1, h2⟩; refine ⟨h1, fun u hu => h2 u ?_⟩
        have : u ∈ univ.filter fun w => k ∈ S w := hfk ▸ mem_filter.mpr ⟨mem_univ _, hu⟩
        exact (mem_filter.mp this).2
    by_cases h : isF S k
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  have hsp : ∀ g : Fin 5 → ℕ, ∑ k : Fin 5, g k = g c + g c' + ∑ k ∈ (univ.erase c).erase c', g k := fun g => by
    rw [← add_sum_erase univ g (mem_univ c),
      ← add_sum_erase (univ.erase c) g (mem_erase.mpr ⟨hcc'.symm, mem_univ c'⟩), add_assoc]
  have hFcard_eq : (univ.filter (isF S')).card + 1 = (univ.filter (isF S)).card := by
    have h1 : (univ.filter (isF S')).card = ∑ k : Fin 5, if isF S' k then 1 else 0 := card_filter _ _
    have h2 : (univ.filter (isF S)).card = ∑ k : Fin 5, if isF S k then 1 else 0 := card_filter _ _
    rw [h1, h2, hsp, hsp, sum_congr rfl hF_same]
    simp only [if_pos hc_inF, if_neg hc'_ninF, if_neg hc_ninF', if_neg hc'_ninF']
    omega
  have hW_le : ∑ k : Fin 5, (univ.filter fun u => k ∈ S' u ∧ ctx.isWeakM5 tight2 M5 u k).card ≤ 65 := by
    calc ∑ k : Fin 5, (univ.filter fun u => k ∈ S' u ∧ ctx.isWeakM5 tight2 M5 u k).card
        ≤ ∑ _k : Fin 5, 13 := sum_le_sum fun _ _ => (card_filter_le _ _).trans (by simp)
      _ = 65 := by simp
  dsimp only [schedAux] at hGle
  change 100 * (univ.filter (isF S)).card + _ ≤ 100 * (univ.filter (isF S')).card + _ at hGle
  omega


lemma rule2_swap_props (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {S : Fin 13 → Finset (Fin 5)}
    (hScard : ∀ v, (S v).card = ctx.need5 tight2 M5 v)
    (hSdisj : ∀ v, Disjoint (S v) (ctx.forb5 v))
    (hGmin : ∀ S' : Fin 13 → Finset (Fin 5),
      (∀ v, (S' v).card = ctx.need5 tight2 M5 v) →
      (∀ v, Disjoint (S' v) (ctx.forb5 v)) →
      schedEnergy S' = schedEnergy S →
      ctx.schedAux tight2 M5 S ≤ ctx.schedAux tight2 M5 S')
    {c c' : Fin 5} (hcc' : c ≠ c')
    (hc3 : (univ.filter fun u => c ∈ S u).card = 3)
    (hcw : ∀ u, c ∈ S u → ctx.isWeakM5 tight2 M5 u c)
    (hc'3 : (univ.filter fun u => c' ∈ S u).card = 3)
    {v w : Fin 13} (hvw : v ≠ w)
    (hvc : c ∈ S v) (hvc' : c' ∉ S v) (hvnf : c' ∉ ctx.forb5 v) (hvstr : ¬ ctx.isWeakM5 tight2 M5 v c')
    (hwc' : c' ∈ S w) (hwc : c ∉ S w) (hwnf : c ∉ ctx.forb5 w) :
    (¬ ∀ u, c' ∈ S u → ctx.isWeakM5 tight2 M5 u c') ∧
    ctx.isWeakM5 tight2 M5 w c ∧
    ¬ ctx.isWeakM5 tight2 M5 w c' := by
  have hs := swap2_props hScard hSdisj hvw hcc' hvc hvc' hvnf hwc' hwc hwnf
  set S1 := update S v (insert c' ((S v).erase c))
  set S' := update S1 w (insert c ((S1 w).erase c'))
  have hSc' := hs.1
  have hSd' := hs.2.1
  have hf' := hs.2.2.1
  have hEeq' : schedEnergy S' = schedEnergy S := hs.2.2.2.2
  have hGle := hGmin S' hSc' hSd' hEeq'
  let isF : (Fin 13 → Finset (Fin 5)) → Fin 5 → Prop := fun Sch k =>
    (univ.filter fun u => k ∈ Sch u).card = 3 ∧ ∀ u, k ∈ Sch u → ctx.isWeakM5 tight2 M5 u k
  have hc_inF : isF S c := ⟨hc3, hcw⟩
  have hc'_ninF' : ¬ isF S' c' := fun h => by
    apply hvstr
    apply h.2 v
    have : v ∈ univ.filter fun u => c' ∈ S' u := by
      rw [hf' c', if_neg hcc'.symm, if_pos rfl]; simp
    exact (mem_filter.mp this).2
  have hsp : ∀ g : Fin 5 → ℕ, ∑ k : Fin 5, g k = g c + g c' + ∑ k ∈ (univ.erase c).erase c', g k := fun g => by
    rw [← add_sum_erase univ g (mem_univ c),
      ← add_sum_erase (univ.erase c) g (mem_erase.mpr ⟨hcc'.symm, mem_univ c'⟩), add_assoc]
  have hF_same : ∀ k ∈ (univ.erase c).erase c', (if isF S' k then 1 else 0) = (if isF S k then 1 else 0) := by
    intro k hk
    have hkc' := (mem_erase.mp hk).1
    have hkc := (mem_erase.mp (mem_erase.mp hk).2).1
    have hfk : univ.filter (fun u => k ∈ S' u) = univ.filter (fun u => k ∈ S u) := by
      rw [hf' k, if_neg hkc, if_neg hkc']
    have hiff : isF S' k ↔ isF S k := by
      simp only [isF, hfk]
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨h1, fun u hu => h2 u ?_⟩
        have : u ∈ univ.filter fun z => k ∈ S' z := hfk.symm ▸ mem_filter.mpr ⟨mem_univ _, hu⟩
        exact (mem_filter.mp this).2
      · rintro ⟨h1, h2⟩; refine ⟨h1, fun u hu => h2 u ?_⟩
        have : u ∈ univ.filter fun z => k ∈ S z := hfk ▸ mem_filter.mpr ⟨mem_univ _, hu⟩
        exact (mem_filter.mp this).2
    by_cases h : isF S k
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  have hW_same : ∀ k ∈ (univ.erase c).erase c',
      (univ.filter fun u => k ∈ S' u ∧ ctx.isWeakM5 tight2 M5 u k).card =
      (univ.filter fun u => k ∈ S u ∧ ctx.isWeakM5 tight2 M5 u k).card := by
    intro k hk
    have hkc' := (mem_erase.mp hk).1
    have hkc := (mem_erase.mp (mem_erase.mp hk).2).1
    have hfk : univ.filter (fun u => k ∈ S' u) = univ.filter (fun u => k ∈ S u) := by
      rw [hf' k, if_neg hkc, if_neg hkc']
    congr 1; ext u
    have hmem : k ∈ S' u ↔ k ∈ S u := by
      have := Finset.ext_iff.mp hfk u; simpa using this
    simp [hmem]
  have hWc' : (univ.filter fun u => c ∈ S' u ∧ ctx.isWeakM5 tight2 M5 u c).card + 1 =
      (univ.filter fun u => c ∈ S u ∧ ctx.isWeakM5 tight2 M5 u c).card +
        (if ctx.isWeakM5 tight2 M5 w c then 1 else 0) := by
    have hA : univ.filter (fun u => c ∈ S' u ∧ ctx.isWeakM5 tight2 M5 u c) =
        (univ.filter fun u => c ∈ S' u).filter (fun u => ctx.isWeakM5 tight2 M5 u c) := by
      ext u; simp
    have hB : univ.filter (fun u => c ∈ S u ∧ ctx.isWeakM5 tight2 M5 u c) =
        (univ.filter fun u => c ∈ S u).filter (fun u => ctx.isWeakM5 tight2 M5 u c) := by
      ext u; simp
    rw [hA, hB, hf' c, if_pos rfl]
    have hv_in : v ∈ (univ.filter fun u => c ∈ S u).filter (fun u => ctx.isWeakM5 tight2 M5 u c) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvc⟩, hcw v hvc⟩
    have hw_nin : w ∉ ((univ.filter fun u => c ∈ S u).filter (fun u => ctx.isWeakM5 tight2 M5 u c)).erase v :=
      fun h => hwc (mem_filter.mp (mem_filter.mp (mem_of_mem_erase h)).1).2
    rw [filter_insert, filter_erase]
    split_ifs with hww
    · rw [card_insert_of_notMem hw_nin, card_erase_of_mem hv_in]
      have hpos := card_pos.mpr ⟨v, hv_in⟩; omega
    · rw [card_erase_of_mem hv_in]
      have hpos := card_pos.mpr ⟨v, hv_in⟩; omega
  have hWc'_2 : (univ.filter fun u => c' ∈ S' u ∧ ctx.isWeakM5 tight2 M5 u c').card +
      (if ctx.isWeakM5 tight2 M5 w c' then 1 else 0) =
      (univ.filter fun u => c' ∈ S u ∧ ctx.isWeakM5 tight2 M5 u c').card := by
    have hA : univ.filter (fun u => c' ∈ S' u ∧ ctx.isWeakM5 tight2 M5 u c') =
        (univ.filter fun u => c' ∈ S' u).filter (fun u => ctx.isWeakM5 tight2 M5 u c') := by
      ext u; simp
    have hB : univ.filter (fun u => c' ∈ S u ∧ ctx.isWeakM5 tight2 M5 u c') =
        (univ.filter fun u => c' ∈ S u).filter (fun u => ctx.isWeakM5 tight2 M5 u c') := by
      ext u; simp
    rw [hA, hB, hf' c', if_neg hcc'.symm, if_pos rfl, filter_insert, if_neg hvstr, filter_erase]
    split_ifs with hww
    · have hw_in : w ∈ (univ.filter fun u => c' ∈ S u).filter (fun u => ctx.isWeakM5 tight2 M5 u c') :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hwc'⟩, hww⟩
      rw [card_erase_of_mem hw_in]
      have hpos := card_pos.mpr ⟨w, hw_in⟩; omega
    · have hw_nin : w ∉ (univ.filter fun u => c' ∈ S u).filter (fun u => ctx.isWeakM5 tight2 M5 u c') :=
        fun h => hww (mem_filter.mp h).2
      rw [erase_eq_of_notMem hw_nin]; omega
  have hF_diff : (univ.filter (isF S)).card + (if isF S' c then 1 else 0) =
      (univ.filter (isF S')).card + 1 + (if isF S c' then 1 else 0) := by
    have h1 : (univ.filter (isF S)).card = ∑ k : Fin 5, if isF S k then 1 else 0 := card_filter _ _
    have h2 : (univ.filter (isF S')).card = ∑ k : Fin 5, if isF S' k then 1 else 0 := card_filter _ _
    rw [h1, h2, hsp, hsp, sum_congr rfl hF_same]
    simp only [if_pos hc_inF, if_neg hc'_ninF']
    omega
  have hW_diff : (∑ k : Fin 5, (univ.filter fun u => k ∈ S' u ∧ ctx.isWeakM5 tight2 M5 u k).card) + 1 +
      (if ctx.isWeakM5 tight2 M5 w c' then 1 else 0) =
      (∑ k : Fin 5, (univ.filter fun u => k ∈ S u ∧ ctx.isWeakM5 tight2 M5 u k).card) +
      (if ctx.isWeakM5 tight2 M5 w c then 1 else 0) := by
    rw [hsp (fun k => (univ.filter fun u => k ∈ S' u ∧ ctx.isWeakM5 tight2 M5 u k).card),
      hsp (fun k => (univ.filter fun u => k ∈ S u ∧ ctx.isWeakM5 tight2 M5 u k).card),
      sum_congr rfl hW_same]
    omega
  dsimp only [schedAux] at hGle
  change 100 * (univ.filter (isF S)).card + _ ≤ 100 * (univ.filter (isF S')).card + _ at hGle
  have h1 : ¬ isF S c' := by
    intro h
    rw [if_pos h] at hF_diff
    split_ifs at hF_diff hW_diff <;> omega
  have h2 : isF S' c := by
    by_contra h
    rw [if_neg h, if_neg h1] at hF_diff
    split_ifs at hW_diff <;> omega
  have hwc_weak : ctx.isWeakM5 tight2 M5 w c := by
    apply h2.2 w
    have : w ∈ univ.filter fun u => c ∈ S' u := by rw [hf' c, if_pos rfl]; simp
    exact (mem_filter.mp this).2
  have hwc'_str : ¬ ctx.isWeakM5 tight2 M5 w c' := by
    intro h
    rw [if_pos h2, if_neg h1] at hF_diff
    rw [if_pos h, if_pos hwc_weak] at hW_diff
    omega
  exact ⟨fun hall => h1 ⟨hc'3, hall⟩, hwc_weak, hwc'_str⟩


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


lemma bOf_starWeak_bound (ctx : Bal6Ctx) (c : Fin 5) :
    let StarWeak := univ.filter fun k : Fin 5 => Disjoint ((ctx.sOf k).erase ctx.v0) (ctx.bOf c)
    c ∈ StarWeak ∧ StarWeak.card ≤ 2 + (ctx.bOf c ∩ ctx.Out).card := by
  intro StarWeak
  refine ⟨mem_filter.mpr ⟨mem_univ _, (ctx.disj_sOf_bOf c).mono_left (erase_subset _ _)⟩, ?_⟩
  -- Each w ∈ bOf c ∩ Vstar belongs to a unique star k ∉ StarWeak.
  have hhit_le : (ctx.bOf c ∩ ctx.Vstar).card ≤ (univ \ StarWeak).card := by
    have hmap : ∀ w ∈ ctx.bOf c ∩ ctx.Vstar, ∃ k : Fin 5, w ∈ (ctx.sOf k).erase ctx.v0 := by
      intro w hw
      have := mem_biUnion.mp (mem_inter.mp hw).2
      obtain ⟨k, _, hwk⟩ := this
      exact ⟨k, hwk⟩
    choose f hf using hmap
    let g : Fin 13 → Fin 5 := fun w => if h : w ∈ ctx.bOf c ∩ ctx.Vstar then f w h else 0
    have hsub : (ctx.bOf c ∩ ctx.Vstar).image g ⊆ univ \ StarWeak := by
      intro k hk
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hk
      simp only [g, dif_pos hw]
      refine mem_sdiff.mpr ⟨mem_univ _, fun hsw => ?_⟩
      have hdisj := (mem_filter.mp hsw).2
      exact disjoint_left.mp hdisj (hf w hw) (mem_inter.mp hw).1
    have hinj : Set.InjOn g (↑(ctx.bOf c ∩ ctx.Vstar) : Set (Fin 13)) := by
      intro w1 hw1 w2 hw2 hEq
      have hw1' : w1 ∈ ctx.bOf c ∩ ctx.Vstar := mem_coe.mp hw1
      have hw2' : w2 ∈ ctx.bOf c ∩ ctx.Vstar := mem_coe.mp hw2
      simp only [g, dif_pos hw1', dif_pos hw2'] at hEq
      have h1s : w1 ∈ ctx.sOf (f w1 hw1') := (mem_erase.mp (hf w1 hw1')).2
      have h2s : w2 ∈ ctx.sOf (f w1 hw1') := hEq ▸ (mem_erase.mp (hf w2 hw2')).2
      have hne : ctx.bOf c ≠ ctx.sOf (f w1 hw1') := fun heq =>
        ctx.hbOf_nv0 c (heq ▸ ctx.hsOf_v0 (f w1 hw1'))
      have hle1 := ctx.hlin3 (ctx.hbOf_mem c) (ctx.hsOf_mem (f w1 hw1')) hne
      by_contra hne12
      have h2 : ({w1, w2} : Finset (Fin 13)) ⊆ ctx.bOf c ∩ ctx.sOf (f w1 hw1') := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx
        · exact mem_inter.mpr ⟨(mem_inter.mp hw1').1, h1s⟩
        · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨(mem_inter.mp hw2').1, h2s⟩
      have := card_le_card h2; rw [card_pair hne12] at this; omega
    calc (ctx.bOf c ∩ ctx.Vstar).card
        = ((ctx.bOf c ∩ ctx.Vstar).image g).card := (card_image_of_injOn hinj).symm
      _ ≤ (univ \ StarWeak).card := card_le_card hsub
  have hpart : (ctx.bOf c ∩ ctx.Vstar).card + (ctx.bOf c ∩ ctx.Out).card = 3 := by
    have hsp : ctx.bOf c = (ctx.bOf c ∩ ctx.Vstar) ∪ (ctx.bOf c ∩ ctx.Out) := by
      ext w; simp only [mem_union, mem_inter]
      constructor
      · intro hw
        have hw0 : w ≠ ctx.v0 := fun h => ctx.hbOf_nv0 c (h ▸ hw)
        by_cases hV : w ∈ ctx.Vstar
        · exact Or.inl ⟨hw, hV⟩
        · exact Or.inr ⟨hw, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hw0, mem_univ _⟩, hV⟩⟩
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    have hdisj : Disjoint (ctx.bOf c ∩ ctx.Vstar) (ctx.bOf c ∩ ctx.Out) :=
      disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    rw [← card_union_of_disjoint hdisj, ← hsp]; exact ctx.card3 (ctx.hbOf_mem c)
  have hcomp : (univ \ StarWeak).card + StarWeak.card = 5 := by
    have h := card_sdiff_add_card_eq_card (subset_univ StarWeak)
    rw [card_univ, Fintype.card_fin] at h; exact h
  omega


lemma weak_star_disj_bOf (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {k c : Fin 5} {v : Fin 13}
    (hvk : v ∈ (ctx.sOf k).erase ctx.v0) (hw : ctx.isWeakM5 tight2 M5 v c) :
    Disjoint ((ctx.sOf k).erase ctx.v0) (ctx.bOf c) := by
  have hdisj := ctx.weak_triple_disj (ctx.hsOf_mem k) (mem_erase.mp hvk).2 (mem_erase.mp hvk).1 hw
  exact hdisj.mono_right subset_union_right


lemma zeroStrong_card_le_2 (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    (hM5 : ctx.IsK5Matching M5)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M5) :
    (ctx.Act.filter fun v => ∀ c : Fin 5, v ∉ ctx.U5 c → ctx.isWeakM5 tight2 M5 v c).card ≤ 2 := by
  let Z0 := ctx.Act.filter fun v => ∀ c : Fin 5, v ∉ ctx.U5 c → ctx.isWeakM5 tight2 M5 v c
  have hZM := ctx.Z_subset_VM5 hM5 hmax
  -- Type 1: v ∈ Z0 ∩ Out has d3 v = 0 and M5-partner in {v0} ∪ Out.
  have hT1_d3 : ∀ v ∈ Z0 ∩ ctx.Out, ctx.d3 v = 0 := by
    intro v hv
    have hvZ0 := (mem_inter.mp hv).1
    have hvOut := (mem_inter.mp hv).2
    have hvAct := (mem_filter.mp hvZ0).1
    have hvAll := (mem_filter.mp hvZ0).2
    have hv0 : v ≠ ctx.v0 := (mem_erase.mp (mem_sdiff.mp hvOut).1).1
    have hvnV : v ∉ ctx.Vstar := (mem_sdiff.mp hvOut).2
    have hvd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvAct).2
    -- Any non-star triple b through v can only hit stars k where v ∈ bOf k.
    let Bv := univ.filter fun k : Fin 5 => v ∈ ctx.bOf k
    have hstar_in_Bv : ∀ b ∈ ctx.L3, v ∈ b → ∀ k : Fin 5, ∀ w ∈ b, w ∈ (ctx.sOf k).erase ctx.v0 → k ∈ Bv := by
      intro b hb hvb k w hwb hwk
      by_contra hnk
      have hvnb : v ∉ ctx.bOf k := fun h => hnk (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hvns : v ∉ ctx.sOf k := fun h => hvnV (mem_biUnion.mpr ⟨k, mem_univ _, mem_erase.mpr ⟨hv0, h⟩⟩)
      have hvnU : v ∉ ctx.U5 k := fun h => (mem_union.mp h).elim hvns hvnb
      have hdisj := ctx.weak_triple_disj hb hvb hv0 (hvAll k hvnU)
      exact disjoint_left.mp hdisj (mem_erase.mpr ⟨(mem_erase.mp hwk).1, hwb⟩)
        (mem_union_left _ (mem_erase.mp hwk).2)
    have hBv_le : Bv.card ≤ ctx.d3 v := by
      have hsub : Bv.image ctx.bOf ⊆ ctx.L3.filter fun b => v ∈ b := by
        intro b hb; obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
        exact mem_filter.mpr ⟨ctx.hbOf_mem k, (mem_filter.mp hk).2⟩
      calc Bv.card = (Bv.image ctx.bOf).card := (card_image_of_injective _ ctx.bOf_inj).symm
        _ ≤ (ctx.L3.filter fun b => v ∈ b).card := card_le_card hsub
    -- Every triple b ∈ L3 through v contains ≥ 1 vertex of Vstar (since |Out \ {v}| = 1 and |b \ {v}| = 2).
    have hex_Vstar_in_b : ∀ b ∈ ctx.L3, v ∈ b → ∃ k : Fin 5, ∃ w ∈ b, w ∈ (ctx.sOf k).erase ctx.v0 := by
      intro b hb hvb
      have hbv0 : ctx.v0 ∉ b := fun h => by
        have hmem : b ∈ ctx.L3.filter fun x => ctx.v0 ∈ x := mem_filter.mpr ⟨hb, h⟩
        rw [ctx.star_filter_eq] at hmem
        obtain ⟨k, _, rfl⟩ := mem_image.mp hmem
        exact hvnV (mem_biUnion.mpr ⟨k, mem_univ _, mem_erase.mpr ⟨hv0, hvb⟩⟩)
      have h2 : (b.erase v).card = 2 := by rw [card_erase_of_mem hvb, ctx.card3 hb]
      have hOut_er : (ctx.Out.erase v).card = 1 := by rw [card_erase_of_mem hvOut, ctx.card_Out]
      have hne : ((b.erase v) \ (ctx.Out.erase v)).Nonempty := by
        rw [← card_pos]; have := card_sdiff_add_card_inter (b.erase v) (ctx.Out.erase v)
        have := card_le_card (inter_subset_right (s₁ := b.erase v) (s₂ := ctx.Out.erase v))
        omega
      obtain ⟨w, hw⟩ := hne
      have hwb := (mem_erase.mp (mem_sdiff.mp hw).1).2
      have hwnv := (mem_erase.mp (mem_sdiff.mp hw).1).1
      have hwnO : w ∉ ctx.Out := fun h => (mem_sdiff.mp hw).2 (mem_erase.mpr ⟨hwnv, h⟩)
      have hw0 : w ≠ ctx.v0 := fun h => hbv0 (h ▸ hwb)
      have hwV : w ∈ ctx.Vstar := by
        by_contra h; exact hwnO (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hw0, mem_univ _⟩, h⟩)
      obtain ⟨k, _, hwk⟩ := mem_biUnion.mp hwV
      exact ⟨k, w, hwb, hwk⟩
    by_contra hpos
    have hne : (ctx.L3.filter fun b => v ∈ b).Nonempty := card_pos.mp (by change 0 < ctx.d3 v; omega)
    obtain ⟨b0, hb0f⟩ := hne
    have hb0 := (mem_filter.mp hb0f).1
    have hvb0 := (mem_filter.mp hb0f).2
    obtain ⟨k0, w0, hw0b, hw0s⟩ := hex_Vstar_in_b b0 hb0 hvb0
    have hk0Bv : k0 ∈ Bv := hstar_in_Bv b0 hb0 hvb0 k0 w0 hw0b hw0s
    have hBv_pos : 1 ≤ Bv.card := card_pos.mpr ⟨k0, hk0Bv⟩
    have hBv_cases : Bv.card = 1 ∨ Bv.card = 2 := by omega
    rcases hBv_cases with hBv1 | hBv2
    · have hBv_eq : Bv = {k0} := eq_singleton_iff_unique_mem.mpr ⟨hk0Bv, fun k hk => by
        have h := card_eq_one.mp hBv1; obtain ⟨a, ha⟩ := h
        rw [ha] at hk0Bv hk; exact (mem_singleton.mp hk).trans (mem_singleton.mp hk0Bv).symm⟩
      have hvbk0 : v ∈ ctx.bOf k0 := (mem_filter.mp hk0Bv).2
      obtain ⟨k1, w1, hw1b, hw1s⟩ := hex_Vstar_in_b (ctx.bOf k0) (ctx.hbOf_mem k0) hvbk0
      have hk1Bv : k1 ∈ Bv := hstar_in_Bv (ctx.bOf k0) (ctx.hbOf_mem k0) hvbk0 k1 w1 hw1b hw1s
      have hk1eq : k1 = k0 := mem_singleton.mp (hBv_eq ▸ hk1Bv)
      exact disjoint_left.mp (ctx.disj_sOf_bOf k0) (hk1eq ▸ (mem_erase.mp hw1s).2) hw1b
    · obtain ⟨k1, k2, hk12, hBv_eq⟩ := card_eq_two.mp hBv2
      have hk1Bv : k1 ∈ Bv := hBv_eq.symm ▸ mem_insert_self _ _
      have hk2Bv : k2 ∈ Bv := hBv_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      have hvk1 : v ∈ ctx.bOf k1 := (mem_filter.mp hk1Bv).2
      have hvk2 : v ∈ ctx.bOf k2 := (mem_filter.mp hk2Bv).2
      -- Both bOf k1 and bOf k2 must contain the other Out vertex o2!
      obtain ⟨o2, ho2eq⟩ := card_eq_one.mp (show (ctx.Out.erase v).card = 1 by rw [card_erase_of_mem hvOut, ctx.card_Out])
      have ho2_mem : o2 ∈ ctx.Out.erase v := ho2eq ▸ mem_singleton_self o2
      have ho2_ne : o2 ≠ v := (mem_erase.mp ho2_mem).1
      have hmust_o2 : ∀ c1 c2 : Fin 5, c1 ≠ c2 → Bv = {c1, c2} → v ∈ ctx.bOf c1 → o2 ∈ ctx.bOf c1 := by
        intro c1 c2 hc12 hB hvc1
        by_contra hno2
        -- Both vertices of (bOf c1).erase v are in Vstar, so both hit sOf c2 (since c1 ∉ S_stars(bOf c1)).
        have h2 : ((ctx.bOf c1).erase v).card = 2 := by rw [card_erase_of_mem hvc1, ctx.card3 (ctx.hbOf_mem c1)]
        obtain ⟨x, y, hxy, hxy_eq⟩ := card_eq_two.mp h2
        have hx_in : x ∈ (ctx.bOf c1).erase v := hxy_eq.symm ▸ mem_insert_self _ _
        have hy_in : y ∈ (ctx.bOf c1).erase v := hxy_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
        have h_in_s2 : ∀ z ∈ (ctx.bOf c1).erase v, z ∈ ctx.sOf c2 := by
          intro z hz
          have hzb := (mem_erase.mp hz).2
          have hznv := (mem_erase.mp hz).1
          have hz0 : z ≠ ctx.v0 := fun h => ctx.hbOf_nv0 c1 (h ▸ hzb)
          have hznO : z ∉ ctx.Out := fun h => by
            have : z ∈ ctx.Out.erase v := mem_erase.mpr ⟨hznv, h⟩
            rw [ho2eq, mem_singleton] at this; exact hno2 (this ▸ hzb)
          have hzV : z ∈ ctx.Vstar := by
            by_contra h; exact hznO (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hz0, mem_univ _⟩, h⟩)
          obtain ⟨kz, _, hzkz⟩ := mem_biUnion.mp hzV
          have hkzBv : kz ∈ Bv := hstar_in_Bv (ctx.bOf c1) (ctx.hbOf_mem c1) hvc1 kz z hzb hzkz
          rw [hB, mem_insert, mem_singleton] at hkzBv
          rcases hkzBv with rfl | rfl
          · exact absurd (mem_erase.mp hzkz).2 (disjoint_left.mp (ctx.disj_sOf_bOf kz).symm hzb)
          · exact (mem_erase.mp hzkz).2
        have hsub : ({x, y} : Finset (Fin 13)) ⊆ ctx.bOf c1 ∩ ctx.sOf c2 := by
          intro z hz; rcases mem_insert.mp hz with hzx | hz
          · rw [hzx]; exact mem_inter.mpr ⟨(mem_erase.mp hx_in).2, h_in_s2 x hx_in⟩
          · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨(mem_erase.mp hy_in).2, h_in_s2 y hy_in⟩
        have hne_bs : ctx.bOf c1 ≠ ctx.sOf c2 := fun h => ctx.hbOf_nv0 c1 (h ▸ ctx.hsOf_v0 c2)
        have hle := (card_le_card hsub).trans (ctx.hlin3 (ctx.hbOf_mem c1) (ctx.hsOf_mem c2) hne_bs)
        rw [card_pair hxy] at hle; omega
      have ho2_k1 := hmust_o2 k1 k2 hk12 hBv_eq hvk1
      have ho2_k2 := hmust_o2 k2 k1 hk12.symm (by rw [hBv_eq, pair_comm]) hvk2
      have hsub : ({v, o2} : Finset (Fin 13)) ⊆ ctx.bOf k1 ∩ ctx.bOf k2 := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨hvk1, hvk2⟩
        · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨ho2_k1, ho2_k2⟩
      have hne_bb : ctx.bOf k1 ≠ ctx.bOf k2 := fun h => hk12 (ctx.bOf_inj h)
      have hle := (card_le_card hsub).trans (ctx.hlin3 (ctx.hbOf_mem k1) (ctx.hbOf_mem k2) hne_bb)
      rw [card_pair ho2_ne.symm] at hle; omega
  -- Helper: Type 1 partner is in {v0} ∪ Out; Type 2 (Vstar, d3 = 1) partner is in Out.
  have hT1_M5 : ∀ v ∈ Z0 ∩ ctx.Out, ∃ u : Fin 13, ({v, u} : Finset (Fin 13)) ∈ M5 ∧ (u = ctx.v0 ∨ u ∈ ctx.Out) := by
    intro v hv
    have hvZ0 := (mem_inter.mp hv).1
    have hvOut := (mem_inter.mp hv).2
    have hd0 := hT1_d3 v hv
    have hv0 : v ≠ ctx.v0 := (mem_erase.mp (mem_sdiff.mp hvOut).1).1
    have hvnU : v ∉ ctx.Ulast := fun h => by have := ctx.d3_ge_1_of_Ulast h; omega
    have hvZ : v ∈ ctx.Z := mem_filter.mpr ⟨ctx.mem_W5'_iff.mpr ⟨hv0, hvnU⟩, by omega⟩
    obtain ⟨u, huv, _, heM⟩ := ctx.exists_partner_of_mem_matching hM5 (hZM hvZ)
    refine ⟨u, heM, ?_⟩
    by_contra hnot
    push Not at hnot
    have huV : u ∈ ctx.Vstar := by
      by_contra h; exact hnot.2 (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hnot.1, mem_univ _⟩, h⟩)
    obtain ⟨k, _, huk⟩ := mem_biUnion.mp huV
    have hvnUk : v ∉ ctx.U5 k := by
      intro h; rcases mem_union.mp h with hs | hb
      · exact (mem_sdiff.mp hvOut).2 (mem_biUnion.mpr ⟨k, mem_univ _, mem_erase.mpr ⟨hv0, hs⟩⟩)
      · have : 1 ≤ ctx.d3 v := card_pos.mpr ⟨ctx.bOf k, mem_filter.mpr ⟨ctx.hbOf_mem k, hb⟩⟩
        omega
    have hw := (mem_filter.mp hvZ0).2 k hvnUk
    apply hw.2.2.2
    refine ⟨{v, u}, heM, mem_insert_self _ _, ?_⟩
    rw [not_disjoint_iff]
    exact ⟨u, mem_insert_of_mem (mem_singleton_self _), mem_union_left _ (mem_erase.mp huk).2⟩
  let Z1 := Z0 ∩ ctx.Out
  let Z2 := (Z0 ∩ ctx.Vstar).filter fun v => ctx.d3 v = 1
  let Z3 := (Z0 ∩ ctx.Vstar).filter fun v => ctx.d3 v = 2
  have hT2_M5 : ∀ v ∈ Z2, ∃ u ∈ ctx.Out, ({v, u} : Finset (Fin 13)) ∈ M5 := by
    intro v hv
    have hvZV := (mem_filter.mp hv).1
    have hd1 := (mem_filter.mp hv).2
    have hvZ0 := (mem_inter.mp hvZV).1
    have hvV := (mem_inter.mp hvZV).2
    obtain ⟨kv, _, hvkv⟩ := mem_biUnion.mp hvV
    have hv0 : v ≠ ctx.v0 := (mem_erase.mp hvkv).1
    have hvnU : v ∉ ctx.Ulast := fun h => by have := ctx.d3_ge_2_of_Vstar_Ulast hvV h; omega
    have hvZ : v ∈ ctx.Z := mem_filter.mpr ⟨ctx.mem_W5'_iff.mpr ⟨hv0, hvnU⟩, by omega⟩
    obtain ⟨u, huv, _, heM⟩ := ctx.exists_partner_of_mem_matching hM5 (hZM hvZ)
    have hu0 : u ≠ ctx.v0 := by
      intro h; subst h
      have hmem : ({ctx.v0, v} : Finset (Fin 13)) ∈ ctx.K5 := by rw [pair_comm]; exact hM5.1 heM
      have hiff := (ctx.v0_pair_mem_K5_iff (ctx.mem_W5'_iff.mpr ⟨hv0, hvnU⟩)).mp hmem
      exact (mem_sdiff.mp hiff).2 hvV
    have huOut : u ∈ ctx.Out := by
      by_contra hno
      have huV : u ∈ ctx.Vstar := by
        by_contra h; exact hno (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hu0, mem_univ _⟩, h⟩)
      obtain ⟨ku, _, huku⟩ := mem_biUnion.mp huV
      have hne_k : ku ≠ kv := by
        intro h; subst h
        exact ctx.not_subset_L3_of_mem_M5 hM5 heM (ctx.hsOf_mem ku) huv
          (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
          (mem_erase.mp hvkv).2 (mem_erase.mp huku).2
      have hvnUku : v ∉ ctx.U5 ku := by
        intro h; rcases mem_union.mp h with hs | hb
        · exact disjoint_left.mp (ctx.star_disj hne_k) (mem_erase.mpr ⟨hv0, hs⟩) hvkv
        · have hsub : ({ctx.sOf kv, ctx.bOf ku} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => v ∈ b := by
            intro b hb'; rcases mem_insert.mp hb' with rfl | hb'
            · exact mem_filter.mpr ⟨ctx.hsOf_mem kv, (mem_erase.mp hvkv).2⟩
            · rw [mem_singleton.mp hb']; exact mem_filter.mpr ⟨ctx.hbOf_mem ku, hb⟩
          have hne_sb : ctx.sOf kv ≠ ctx.bOf ku := fun h => ctx.hbOf_nv0 ku (h ▸ ctx.hsOf_v0 kv)
          have := card_le_card hsub; rw [card_pair hne_sb] at this; change 2 ≤ ctx.d3 v at this; omega
      have hw := (mem_filter.mp hvZ0).2 ku hvnUku
      apply hw.2.2.2
      refine ⟨{v, u}, heM, mem_insert_self _ _, ?_⟩
      rw [not_disjoint_iff]
      exact ⟨u, mem_insert_of_mem (mem_singleton_self _), mem_union_left _ (mem_erase.mp huku).2⟩
    exact ⟨u, huOut, heM⟩
  -- Type 3 (Vstar, d3 = 2): unique non-star triple through v must be insert v Out!
  have hT3_triple : ∀ v ∈ Z3, ∃ b ∈ ctx.L3, b = insert v ctx.Out := by
    intro v hv
    have hvZV := (mem_filter.mp hv).1
    have hd2 := (mem_filter.mp hv).2
    have hvZ0 := (mem_inter.mp hvZV).1
    have hvV := (mem_inter.mp hvZV).2
    obtain ⟨kv, _, hvkv⟩ := mem_biUnion.mp hvV
    have hv0 : v ≠ ctx.v0 := (mem_erase.mp hvkv).1
    have hs_mem : ctx.sOf kv ∈ ctx.L3.filter fun b => v ∈ b :=
      mem_filter.mpr ⟨ctx.hsOf_mem kv, (mem_erase.mp hvkv).2⟩
    have hrem : ((ctx.L3.filter fun b => v ∈ b).erase (ctx.sOf kv)).card = 1 := by
      rw [card_erase_of_mem hs_mem]; change ctx.d3 v - 1 = 1; omega
    obtain ⟨b, hbeq⟩ := card_eq_one.mp hrem
    have hbm : b ∈ (ctx.L3.filter fun x => v ∈ x).erase (ctx.sOf kv) := hbeq ▸ mem_singleton_self b
    have hbns : b ≠ ctx.sOf kv := (mem_erase.mp hbm).1
    have hbL3 : b ∈ ctx.L3 := (mem_filter.mp (mem_erase.mp hbm).2).1
    have hvb : v ∈ b := (mem_filter.mp (mem_erase.mp hbm).2).2
    have hbv0 : ctx.v0 ∉ b := fun h => by
      have hm : b ∈ ctx.L3.filter fun x => ctx.v0 ∈ x := mem_filter.mpr ⟨hbL3, h⟩
      rw [ctx.star_filter_eq] at hm
      obtain ⟨k', _, rfl⟩ := mem_image.mp hm
      by_cases hkk : k' = kv
      · exact hbns (hkk ▸ rfl)
      · exact disjoint_left.mp (ctx.star_disj hkk) (mem_erase.mpr ⟨hv0, hvb⟩) hvkv
    have hsub_Out : b.erase v ⊆ ctx.Out := by
      intro w hw
      have hwnv := (mem_erase.mp hw).1
      have hwb := (mem_erase.mp hw).2
      have hw0 : w ≠ ctx.v0 := fun h => hbv0 (h ▸ hwb)
      by_contra hno
      have hwV : w ∈ ctx.Vstar := by
        by_contra h; exact hno (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hw0, mem_univ _⟩, h⟩)
      obtain ⟨kw, _, hwkw⟩ := mem_biUnion.mp hwV
      have hne_k : kw ≠ kv := by
        intro h; subst h
        have h2 : ({v, w} : Finset (Fin 13)) ⊆ b ∩ ctx.sOf kw := by
          intro x hx; rcases mem_insert.mp hx with rfl | hx
          · exact mem_inter.mpr ⟨hvb, (mem_erase.mp hvkv).2⟩
          · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨hwb, (mem_erase.mp hwkw).2⟩
        have := (card_le_card h2).trans (ctx.hlin3 hbL3 (ctx.hsOf_mem kw) hbns)
        rw [card_pair hwnv.symm] at this; omega
      have hvnUkw : v ∉ ctx.U5 kw := by
        intro h; rcases mem_union.mp h with hs | hb'
        · exact disjoint_left.mp (ctx.star_disj hne_k) (mem_erase.mpr ⟨hv0, hs⟩) hvkv
        · have hb_eq : ctx.bOf kw = b := by
            have hm : ctx.bOf kw ∈ (ctx.L3.filter fun x => v ∈ x).erase (ctx.sOf kv) :=
              mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 kw (h ▸ ctx.hsOf_v0 kv),
                mem_filter.mpr ⟨ctx.hbOf_mem kw, hb'⟩⟩
            rw [hbeq, mem_singleton] at hm; exact hm
          exact disjoint_left.mp (ctx.disj_sOf_bOf kw) (mem_erase.mp hwkw).2 (hb_eq.symm ▸ hwb)
      have hw_wk := (mem_filter.mp hvZ0).2 kw hvnUkw
      have hdisj := ctx.weak_triple_disj hbL3 hvb hv0 hw_wk
      exact disjoint_left.mp hdisj (mem_erase.mpr ⟨hw0, hwb⟩) (mem_union_left _ (mem_erase.mp hwkw).2)
    have hber_eq : b.erase v = ctx.Out := eq_of_subset_of_card_le hsub_Out (by
      rw [ctx.card_Out, card_erase_of_mem hvb, ctx.card3 hbL3])
    refine ⟨b, hbL3, ?_⟩
    rw [← hber_eq, insert_erase hvb]
  -- Partition Z0 = Z1 ∪ Z2 ∪ Z3
  have hZ0_part : Z0.card = Z1.card + Z2.card + Z3.card := by
    have hsp : Z0 = Z1 ∪ (Z2 ∪ Z3) := by
      ext v; simp only [mem_union, Z1, Z2, Z3, mem_inter, mem_filter]
      constructor
      · intro hv
        have hvA := (mem_filter.mp hv).1
        have hd2 := (mem_filter.mp hvA).2
        have hv0 : v ≠ ctx.v0 := fun h => ctx.v0_notMem_Act (h ▸ hvA)
        by_cases hV : v ∈ ctx.Vstar
        · have hd1 := ctx.d3_ge_1_of_Vstar hV
          have h12 : ctx.d3 v = 1 ∨ ctx.d3 v = 2 := by omega
          rcases h12 with h1 | h2
          · exact Or.inr (Or.inl ⟨⟨hv, hV⟩, h1⟩)
          · exact Or.inr (Or.inr ⟨⟨hv, hV⟩, h2⟩)
        · exact Or.inl ⟨hv, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hV⟩⟩
      · rintro (⟨h, _⟩ | ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩) <;> exact h
    have hd123 : Disjoint Z1 (Z2 ∪ Z3) := disjoint_left.mpr fun v h1 h2 => by
      have hno := (mem_sdiff.mp (mem_inter.mp h1).2).2
      rcases mem_union.mp h2 with h2 | h3
      · exact hno (mem_inter.mp (mem_filter.mp h2).1).2
      · exact hno (mem_inter.mp (mem_filter.mp h3).1).2
    have hd23 : Disjoint Z2 Z3 := disjoint_left.mpr fun v h2 h3 => by
      have := (mem_filter.mp h2).2; have := (mem_filter.mp h3).2; omega
    rw [hsp, card_union_of_disjoint hd123, card_union_of_disjoint hd23, add_assoc]
  -- Inject Z1 ∪ Z2 into Out (so Z1.card + Z2.card ≤ 2).
  have hZ12_le2 : Z1.card + Z2.card ≤ 2 := by
    choose u2 hu2O hu2M using hT2_M5
    let g : Fin 13 → Fin 13 := fun v => if hv : v ∈ Z2 then u2 v hv else v
    have hdisj12 : Disjoint Z1 Z2 := disjoint_left.mpr fun v h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp (mem_filter.mp h2).1).2
    have hsub : (Z1 ∪ Z2).image g ⊆ ctx.Out := by
      intro w hw; obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      by_cases hv2 : v ∈ Z2
      · simp only [g, dif_pos hv2]; exact hu2O v hv2
      · simp only [g, dif_neg hv2]
        have hv1 : v ∈ Z1 := (mem_union.mp hv).elim id (fun h => absurd h hv2)
        exact (mem_inter.mp hv1).2
    have hinj : Set.InjOn g (↑(Z1 ∪ Z2) : Set (Fin 13)) := by
      intro x hx y hy hEq
      have hx' : x ∈ Z1 ∪ Z2 := mem_coe.mp hx; have hy' : y ∈ Z1 ∪ Z2 := mem_coe.mp hy
      by_cases hx2 : x ∈ Z2 <;> by_cases hy2 : y ∈ Z2
      · simp only [g, dif_pos hx2, dif_pos hy2] at hEq
        have he1 := hu2M x hx2; have he2 := hu2M y hy2
        rw [hEq] at he1
        have hsame : ({x, u2 y hy2} : Finset (Fin 13)) = {y, u2 y hy2} := by
          by_contra hne
          exact disjoint_left.mp (hM5.2 _ he1 _ he2 hne)
            (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
        have hxmem : x ∈ ({y, u2 y hy2} : Finset (Fin 13)) := hsame ▸ mem_insert_self _ _
        rcases mem_insert.mp hxmem with rfl | hx_u
        · rfl
        · exfalso
          have hxV := (mem_inter.mp (mem_filter.mp hx2).1).2
          exact (mem_sdiff.mp (hu2O y hy2)).2 ((mem_singleton.mp hx_u) ▸ hxV)
      · simp only [g, dif_pos hx2, dif_neg hy2] at hEq
        exfalso
        have hy1 : y ∈ Z1 := (mem_union.mp hy').elim id (fun h => absurd h hy2)
        obtain ⟨w, hwM, hwO⟩ := hT1_M5 y hy1
        have hxM := hu2M x hx2; rw [hEq] at hxM
        have hsame : ({x, y} : Finset (Fin 13)) = {y, w} := by
          by_contra hne
          exact disjoint_left.mp (hM5.2 _ hxM _ hwM hne)
            (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
        have hxmem : x ∈ ({y, w} : Finset (Fin 13)) := hsame ▸ mem_insert_self _ _
        have hxV := (mem_inter.mp (mem_filter.mp hx2).1).2
        rcases mem_insert.mp hxmem with rfl | hxw
        · exact (mem_sdiff.mp (mem_inter.mp hy1).2).2 hxV
        · rw [mem_singleton.mp hxw] at hxV
          rcases hwO with rfl | hwOut
          · exact ctx.v0_notMem_Vstar hxV
          · exact (mem_sdiff.mp hwOut).2 hxV
      · simp only [g, dif_neg hx2, dif_pos hy2] at hEq
        exfalso
        have hx1 : x ∈ Z1 := (mem_union.mp hx').elim id (fun h => absurd h hx2)
        obtain ⟨w, hwM, hwO⟩ := hT1_M5 x hx1
        have hyM := hu2M y hy2; rw [← hEq] at hyM
        have hsame : ({y, x} : Finset (Fin 13)) = {x, w} := by
          by_contra hne
          exact disjoint_left.mp (hM5.2 _ hyM _ hwM hne)
            (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
        have hymem : y ∈ ({x, w} : Finset (Fin 13)) := hsame ▸ mem_insert_self _ _
        have hyV := (mem_inter.mp (mem_filter.mp hy2).1).2
        rcases mem_insert.mp hymem with rfl | hyw
        · exact (mem_sdiff.mp (mem_inter.mp hx1).2).2 hyV
        · rw [mem_singleton.mp hyw] at hyV
          rcases hwO with rfl | hwOut
          · exact ctx.v0_notMem_Vstar hyV
          · exact (mem_sdiff.mp hwOut).2 hyV
      · simp only [g, dif_neg hx2, dif_neg hy2] at hEq; exact hEq
    calc Z1.card + Z2.card = (Z1 ∪ Z2).card := (card_union_of_disjoint hdisj12).symm
      _ = ((Z1 ∪ Z2).image g).card := (card_image_of_injOn hinj).symm
      _ ≤ ctx.Out.card := card_le_card hsub
      _ = 2 := ctx.card_Out
  -- Z3.card ≤ 1 by linearity on Out.
  have hZ3_le1 : Z3.card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    obtain ⟨bx, hbxL, hbx_eq⟩ := hT3_triple x hx
    obtain ⟨by_, hbyL, hby_eq⟩ := hT3_triple y hy
    have hOut_sub : ctx.Out ⊆ bx ∩ by_ := by
      intro o ho; exact mem_inter.mpr ⟨hbx_eq.symm ▸ mem_insert_of_mem ho, hby_eq.symm ▸ mem_insert_of_mem ho⟩
    have hbeq : bx = by_ := by
      by_contra hne
      have := (card_le_card hOut_sub).trans (ctx.hlin3 hbxL hbyL hne)
      rw [ctx.card_Out] at this; omega
    have hx_mem : x ∈ insert y ctx.Out := hby_eq ▸ hbeq ▸ hbx_eq.symm ▸ mem_insert_self _ _
    rcases mem_insert.mp hx_mem with rfl | hxO
    · rfl
    · exfalso; exact (mem_sdiff.mp hxO).2 (mem_inter.mp (mem_filter.mp hx).1).2
  -- Eliminate Z0.card = 3 (Z1 + Z2 = 2, Z3 = 1).
  by_contra hgt
  change ¬ Z0.card ≤ 2 at hgt
  have hZ12_eq2 : Z1.card + Z2.card = 2 := by omega
  have hZ3_eq1 : Z3.card = 1 := by omega
  obtain ⟨v3, hv3eq⟩ := card_eq_one.mp hZ3_eq1
  have hv3Z3 : v3 ∈ Z3 := hv3eq ▸ mem_singleton_self v3
  obtain ⟨b3, hb3L, hb3_eq⟩ := hT3_triple v3 hv3Z3
  -- Every o ∈ Out has d3 o ≥ 1 (since o ∈ b3), so Z1 = ∅ and Z2.card = 2.
  have hZ1_eq0 : Z1.card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro o ho
    have hd0 := hT1_d3 o ho
    have ho3 : o ∈ b3 := hb3_eq.symm ▸ mem_insert_of_mem (mem_inter.mp ho).2
    have h1 : 1 ≤ ctx.d3 o := card_pos.mpr ⟨b3, mem_filter.mpr ⟨hb3L, ho3⟩⟩
    omega
  have hZ2_eq2 : Z2.card = 2 := by omega
  obtain ⟨v1, v2, hv12, hZ2_eq⟩ := card_eq_two.mp hZ2_eq2
  have hv1Z2 : v1 ∈ Z2 := hZ2_eq.symm ▸ mem_insert_self _ _
  have hv2Z2 : v2 ∈ Z2 := hZ2_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨o1, ho1O, he1M⟩ := hT2_M5 v1 hv1Z2
  obtain ⟨o2, ho2O, he2M⟩ := hT2_M5 v2 hv2Z2
  have ho12 : o1 ≠ o2 := by
    intro h; subst h
    have hsame : ({v1, o1} : Finset (Fin 13)) = {v2, o1} := by
      by_contra hne
      exact disjoint_left.mp (hM5.2 _ he1M _ he2M hne)
        (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
    have hmem : v1 ∈ ({v2, o1} : Finset (Fin 13)) := hsame ▸ mem_insert_self _ _
    rcases mem_insert.mp hmem with h1 | h2
    · exact hv12 h1
    · exact (mem_sdiff.mp ho1O).2 ((mem_singleton.mp h2) ▸ (mem_inter.mp (mem_filter.mp hv1Z2).1).2)
  have hOut_eq : ctx.Out = {o1, o2} := eq_of_subset_of_card_le
    (fun o ho => by
      rcases mem_insert.mp ho with rfl | ho
      · exact ho1O
      · rw [mem_singleton.mp ho]; exact ho2O)
    (by rw [card_pair ho12, ctx.card_Out]) |>.symm
  -- o1, o2 ∈ W5' (since they are in M5 ⊆ K5), so b3 ≠ b5a, b5b, sOf c; thus b3 = bOf c1.
  have ho1W5 : o1 ∈ ctx.W5 := (ctx.mem_M5_props hM5 he1M).2.2 (mem_insert_of_mem (mem_singleton_self _))
  have hb3_bOf : ∃ c1 : Fin 5, b3 = ctx.bOf c1 := by
    have h := ctx.hL3_eq b3 hb3L
    rcases h with ⟨c, rfl | rfl⟩ | rfl | rfl
    · exfalso; exact (mem_sdiff.mp ho1O).2 (mem_biUnion.mpr ⟨c, mem_univ _,
        mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp ho1O).1).1, hb3_eq.symm ▸ mem_insert_of_mem ho1O⟩⟩)
    · exact ⟨c, rfl⟩
    · exfalso; exact (mem_sdiff.mp ho1W5).2 (mem_union_left _ (hb3_eq.symm ▸ mem_insert_of_mem ho1O))
    · exfalso; exact (mem_sdiff.mp ho1W5).2 (mem_union_right _ (hb3_eq.symm ▸ mem_insert_of_mem ho1O))
  obtain ⟨c1, hb3_c1⟩ := hb3_bOf
  -- v1 must lie in sOf c1 (since o1 ∈ bOf c1 ⊆ U5 c1 and {v1, o1} ∈ M5 prevents isWeakM5 v1 c1).
  have hv1_U5c1 : v1 ∈ ctx.U5 c1 := by
    by_contra hnv1
    have hw := (mem_filter.mp (mem_inter.mp (mem_filter.mp hv1Z2).1).1).2 c1 hnv1
    apply hw.2.2.2
    refine ⟨{v1, o1}, he1M, mem_insert_self _ _, ?_⟩
    rw [not_disjoint_iff]
    exact ⟨o1, mem_insert_of_mem (mem_singleton_self _), mem_union_right _ (hb3_c1 ▸ hb3_eq.symm ▸ mem_insert_of_mem ho1O)⟩
  have hv1_s1 : v1 ∈ (ctx.sOf c1).erase ctx.v0 := by
    have hv1V := (mem_inter.mp (mem_filter.mp hv1Z2).1).2
    have hv1d1 := (mem_filter.mp hv1Z2).2
    obtain ⟨k, _, hvk⟩ := mem_biUnion.mp hv1V
    rcases mem_union.mp hv1_U5c1 with hs | hb
    · exact mem_erase.mpr ⟨(mem_erase.mp hvk).1, hs⟩
    · exfalso
      have hsub : ({ctx.sOf k, ctx.bOf c1} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => v1 ∈ b := by
        intro b hb'; rcases mem_insert.mp hb' with rfl | hb'
        · exact mem_filter.mpr ⟨ctx.hsOf_mem k, (mem_erase.mp hvk).2⟩
        · rw [mem_singleton.mp hb']; exact mem_filter.mpr ⟨ctx.hbOf_mem c1, hb⟩
      have hne_sb : ctx.sOf k ≠ ctx.bOf c1 := fun h => ctx.hbOf_nv0 c1 (h ▸ ctx.hsOf_v0 k)
      have hle := card_le_card hsub; rw [card_pair hne_sb] at hle; change 2 ≤ ctx.d3 v1 at hle; omega
  have hv2_s1 : v2 ∈ (ctx.sOf c1).erase ctx.v0 := by
    have hv2_U5c1 : v2 ∈ ctx.U5 c1 := by
      by_contra hnv2
      have hw := (mem_filter.mp (mem_inter.mp (mem_filter.mp hv2Z2).1).1).2 c1 hnv2
      apply hw.2.2.2
      refine ⟨{v2, o2}, he2M, mem_insert_self _ _, ?_⟩
      rw [not_disjoint_iff]
      exact ⟨o2, mem_insert_of_mem (mem_singleton_self _), mem_union_right _ (hb3_c1 ▸ hb3_eq.symm ▸ mem_insert_of_mem ho2O)⟩
    have hv2V := (mem_inter.mp (mem_filter.mp hv2Z2).1).2
    have hv2d1 := (mem_filter.mp hv2Z2).2
    obtain ⟨k, _, hvk⟩ := mem_biUnion.mp hv2V
    rcases mem_union.mp hv2_U5c1 with hs | hb
    · exact mem_erase.mpr ⟨(mem_erase.mp hvk).1, hs⟩
    · exfalso
      have hsub : ({ctx.sOf k, ctx.bOf c1} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => v2 ∈ b := by
        intro b hb'; rcases mem_insert.mp hb' with rfl | hb'
        · exact mem_filter.mpr ⟨ctx.hsOf_mem k, (mem_erase.mp hvk).2⟩
        · rw [mem_singleton.mp hb']; exact mem_filter.mpr ⟨ctx.hbOf_mem c1, hb⟩
      have hne_sb : ctx.sOf k ≠ ctx.bOf c1 := fun h => ctx.hbOf_nv0 c1 (h ▸ ctx.hsOf_v0 k)
      have hle := card_le_card hsub; rw [card_pair hne_sb] at hle; change 2 ≤ ctx.d3 v2 at hle; omega
  -- Pick c2 ∉ {c1, kv3}: bOf c2 is disjoint from Out, sOf c1, sOf kv3, sOf c2 -> StarWeak c2 ≥ 3 > 2 + 0!
  obtain ⟨kv3, _, hv3kv⟩ := mem_biUnion.mp (mem_inter.mp (mem_filter.mp hv3Z3).1).2
  have hkv3_ne_c1 : kv3 ≠ c1 := by
    intro h; subst h
    exact disjoint_left.mp (ctx.disj_sOf_bOf kv3) (mem_erase.mp hv3kv).2
      (hb3_c1 ▸ hb3_eq.symm ▸ mem_insert_self _ _)
  have hex_c2 : ∃ c2 : Fin 5, c2 ≠ c1 ∧ c2 ≠ kv3 := by
    have hne : ((univ : Finset (Fin 5)) \ {c1, kv3}).Nonempty := by
      rw [← card_pos]; have := card_sdiff_add_card_eq_card (subset_univ ({c1, kv3} : Finset (Fin 5)))
      rw [card_univ, Fintype.card_fin, card_pair hkv3_ne_c1.symm] at this; omega
    obtain ⟨c2, hc2⟩ := hne
    have hnot := (mem_sdiff.mp hc2).2
    simp only [mem_insert, mem_singleton, not_or] at hnot
    exact ⟨c2, hnot.1, hnot.2⟩
  obtain ⟨c2, hc2_c1, hc2_kv3⟩ := hex_c2
  have hv1_nUc2 : v1 ∉ ctx.U5 c2 := by
    intro h; rcases mem_union.mp h with hs | hb
    · exact disjoint_left.mp (ctx.star_disj hc2_c1) (mem_erase.mpr ⟨(mem_erase.mp hv1_s1).1, hs⟩) hv1_s1
    · have hsub : ({ctx.sOf c1, ctx.bOf c2} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => v1 ∈ b := by
        intro b hb'; rcases mem_insert.mp hb' with rfl | hb'
        · exact mem_filter.mpr ⟨ctx.hsOf_mem c1, (mem_erase.mp hv1_s1).2⟩
        · rw [mem_singleton.mp hb']; exact mem_filter.mpr ⟨ctx.hbOf_mem c2, hb⟩
      have hne_sb : ctx.sOf c1 ≠ ctx.bOf c2 := fun h => ctx.hbOf_nv0 c2 (h ▸ ctx.hsOf_v0 c1)
      have hle := card_le_card hsub; rw [card_pair hne_sb] at hle
      have hd1 := (mem_filter.mp hv1Z2).2; change 2 ≤ ctx.d3 v1 at hle; omega
  have hv2_nUc2 : v2 ∉ ctx.U5 c2 := by
    intro h; rcases mem_union.mp h with hs | hb
    · exact disjoint_left.mp (ctx.star_disj hc2_c1) (mem_erase.mpr ⟨(mem_erase.mp hv2_s1).1, hs⟩) hv2_s1
    · have hsub : ({ctx.sOf c1, ctx.bOf c2} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => v2 ∈ b := by
        intro b hb'; rcases mem_insert.mp hb' with rfl | hb'
        · exact mem_filter.mpr ⟨ctx.hsOf_mem c1, (mem_erase.mp hv2_s1).2⟩
        · rw [mem_singleton.mp hb']; exact mem_filter.mpr ⟨ctx.hbOf_mem c2, hb⟩
      have hne_sb : ctx.sOf c1 ≠ ctx.bOf c2 := fun h => ctx.hbOf_nv0 c2 (h ▸ ctx.hsOf_v0 c1)
      have hle := card_le_card hsub; rw [card_pair hne_sb] at hle
      have hd1 := (mem_filter.mp hv2Z2).2; change 2 ≤ ctx.d3 v2 at hle; omega
  have hv3_nUc2 : v3 ∉ ctx.U5 c2 := by
    intro h; rcases mem_union.mp h with hs | hb
    · exact disjoint_left.mp (ctx.star_disj hc2_kv3) (mem_erase.mpr ⟨(mem_erase.mp hv3kv).1, hs⟩) hv3kv
    · have hsub : ({ctx.sOf kv3, ctx.bOf c1, ctx.bOf c2} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => v3 ∈ b := by
        intro b hb'; simp only [mem_insert, mem_singleton] at hb'
        rcases hb' with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨ctx.hsOf_mem kv3, (mem_erase.mp hv3kv).2⟩
        · exact mem_filter.mpr ⟨ctx.hbOf_mem c1, hb3_c1 ▸ hb3_eq.symm ▸ mem_insert_self _ _⟩
        · exact mem_filter.mpr ⟨ctx.hbOf_mem c2, hb⟩
      have hne1 : ctx.sOf kv3 ≠ ctx.bOf c1 := fun h => ctx.hbOf_nv0 c1 (h ▸ ctx.hsOf_v0 kv3)
      have hne2 : ctx.sOf kv3 ≠ ctx.bOf c2 := fun h => ctx.hbOf_nv0 c2 (h ▸ ctx.hsOf_v0 kv3)
      have hne3 : ctx.bOf c1 ≠ ctx.bOf c2 := fun h => hc2_c1 (ctx.bOf_inj h).symm
      have h3 : ({ctx.sOf kv3, ctx.bOf c1, ctx.bOf c2} : Finset (Finset (Fin 13))).card = 3 := by
        rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3]
      have hle := card_le_card hsub; rw [h3] at hle
      have hd2 := (mem_filter.mp hv3Z3).2; change 3 ≤ ctx.d3 v3 at hle; omega
  have hw1 := (mem_filter.mp (mem_inter.mp (mem_filter.mp hv1Z2).1).1).2 c2 hv1_nUc2
  have hw2 := (mem_filter.mp (mem_inter.mp (mem_filter.mp hv2Z2).1).1).2 c2 hv2_nUc2
  have hw3 := (mem_filter.mp (mem_inter.mp (mem_filter.mp hv3Z3).1).1).2 c2 hv3_nUc2
  -- bOf c2 ∩ Out = ∅ (from hw1 and hw2 via M5 edges {v1, o1} and {v2, o2}).
  have hb2_Out : (ctx.bOf c2 ∩ ctx.Out).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro o ho
    have hob := (mem_inter.mp ho).1
    have hoO := (mem_inter.mp ho).2
    rw [hOut_eq, mem_insert, mem_singleton] at hoO
    rcases hoO with ho1 | ho2
    · rw [ho1] at hob
      exact hw1.2.2.2 ⟨{v1, o1}, he1M, mem_insert_self _ _,
        not_disjoint_iff.mpr ⟨o1, mem_insert_of_mem (mem_singleton_self _), mem_union_right _ hob⟩⟩
    · rw [ho2] at hob
      exact hw2.2.2.2 ⟨{v2, o2}, he2M, mem_insert_self _ _,
        not_disjoint_iff.mpr ⟨o2, mem_insert_of_mem (mem_singleton_self _), mem_union_right _ hob⟩⟩
  -- {c2, c1, kv3} ⊆ StarWeak c2, contradicting bOf_starWeak_bound!
  have hsw := (ctx.bOf_starWeak_bound c2).2
  have h3sub : ({c2, c1, kv3} : Finset (Fin 5)) ⊆
      univ.filter fun k : Fin 5 => Disjoint ((ctx.sOf k).erase ctx.v0) (ctx.bOf c2) := by
    intro k hk; simp only [mem_insert, mem_singleton] at hk
    rcases hk with hk2 | hk1 | hkv
    · rw [hk2]; exact (ctx.bOf_starWeak_bound c2).1
    · rw [hk1]; exact mem_filter.mpr ⟨mem_univ _, ctx.weak_star_disj_bOf hv1_s1 hw1⟩
    · rw [hkv]; exact mem_filter.mpr ⟨mem_univ _, ctx.weak_star_disj_bOf hv3kv hw3⟩
  have h3card : ({c2, c1, kv3} : Finset (Fin 5)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hc2_c1, hc2_kv3]), card_pair hkv3_ne_c1.symm]
  have := card_le_card h3sub; rw [h3card] at this; omega


lemma exists_strong_in_A (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {S : Fin 13 → Finset (Fin 5)} {F : Finset (Fin 5)}
    (hM5 : ctx.IsK5Matching M5)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M5)
    (hScard : ∀ v, (S v).card = ctx.need5 tight2 M5 v)
    (hSdisj : ∀ v, Disjoint (S v) (ctx.forb5 v))
    (hEmin : ∀ S' : Fin 13 → Finset (Fin 5),
      (∀ v, (S' v).card = ctx.need5 tight2 M5 v) →
      (∀ v, Disjoint (S' v) (ctx.forb5 v)) →
      schedEnergy S ≤ schedEnergy S')
    (hGmin : ∀ S' : Fin 13 → Finset (Fin 5),
      (∀ v, (S' v).card = ctx.need5 tight2 M5 v) →
      (∀ v, Disjoint (S' v) (ctx.forb5 v)) →
      schedEnergy S' = schedEnergy S →
      ctx.schedAux tight2 M5 S ≤ ctx.schedAux tight2 M5 S')
    (hload3 : ∀ c : Fin 5, (univ.filter fun v => c ∈ S v).card ≤ 3)
    (hFfrag : ∀ c ∈ F, (univ.filter fun v => c ∈ S v).card = 3 ∧ ∀ v, c ∈ S v → ctx.isWeakM5 tight2 M5 v c)
    (hFclosed : ∀ c ∈ F, ∀ v, c ∈ S v → S v ⊆ F)
    {c : Fin 5} (hcF : c ∈ F) :
    ∃ v : Fin 13, c ∈ S v ∧ ∃ c' : Fin 5,
      c' ≠ c ∧ c' ∉ S v ∧ c' ∉ ctx.forb5 v ∧
      ¬ ctx.isWeakM5 tight2 M5 v c' ∧
      (univ.filter fun u => c' ∈ S u).card = 3 := by
  let A := univ.filter fun v => c ∈ S v
  let Z0 := ctx.Act.filter fun v => ∀ k : Fin 5, v ∉ ctx.U5 k → ctx.isWeakM5 tight2 M5 v k
  have hA3 : A.card = 3 := (hFfrag c hcF).1
  have hZ0_le2 : Z0.card ≤ 2 := ctx.zeroStrong_card_le_2 hM5 hmax
  have hne : (A \ Z0).Nonempty := by
    rw [← card_pos]; have := card_sdiff_add_card_inter A Z0
    have := card_le_card (inter_subset_right (s₁ := A) (s₂ := Z0)); omega
  obtain ⟨v, hv⟩ := hne
  have hvc : c ∈ S v := (mem_filter.mp (mem_sdiff.mp hv).1).2
  have hvAct : v ∈ ctx.Act := by
    by_contra h
    have h0 : (S v).card = 0 := by rw [hScard v]; simp [need5, h]
    have hpos : 0 < (S v).card := card_pos.mpr ⟨c, hvc⟩
    omega
  have hvnZ0 : v ∉ Z0 := (mem_sdiff.mp hv).2
  have hnotall : ¬ ∀ k : Fin 5, v ∉ ctx.U5 k → ctx.isWeakM5 tight2 M5 v k := fun h =>
    hvnZ0 (mem_filter.mpr ⟨hvAct, h⟩)
  push Not at hnotall
  obtain ⟨c', hvnUc', hnw'⟩ := hnotall
  have hvnf' : c' ∉ ctx.forb5 v := fun h => hvnUc' (mem_filter.mp h).2
  have hvc'_notS : c' ∉ S v := fun h => by
    have hc'F : c' ∈ F := hFclosed c hcF v hvc h
    exact hnw' ((hFfrag c' hc'F).2 v h)
  have hcc' : c ≠ c' := fun h => hvc'_notS (h ▸ hvc)
  have hr1 := ctx.rule1_move_props hScard hSdisj hEmin hGmin hcc' (hFfrag c hcF).1 (hFfrag c hcF).2
    hvc hvc'_notS hvnf'
  have hload_eq3 : (univ.filter fun u => c' ∈ S u).card = 3 := by
    have hle := hload3 c'
    by_contra hne3
    have h2 : (univ.filter fun u => c' ∈ S u).card = 2 := by omega
    exact hnw' (hr1.2 h2).1
  exact ⟨v, hvc, c', hcc'.symm, hvc'_notS, hvnf', hnw', hload_eq3⟩


lemma rule2a_edge_props (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {S : Fin 13 → Finset (Fin 5)} {F : Finset (Fin 5)}
    (hScard : ∀ v, (S v).card = ctx.need5 tight2 M5 v)
    (hSdisj : ∀ v, Disjoint (S v) (ctx.forb5 v))
    (hGmin : ∀ S' : Fin 13 → Finset (Fin 5),
      (∀ v, (S' v).card = ctx.need5 tight2 M5 v) →
      (∀ v, Disjoint (S' v) (ctx.forb5 v)) →
      schedEnergy S' = schedEnergy S →
      ctx.schedAux tight2 M5 S ≤ ctx.schedAux tight2 M5 S')
    (hFfrag : ∀ c ∈ F, (univ.filter fun v => c ∈ S v).card = 3 ∧ ∀ v, c ∈ S v → ctx.isWeakM5 tight2 M5 v c)
    {c c' : Fin 5} (hcF : c ∈ F) (hc'F : c' ∈ F) (hcc' : c ≠ c')
    {v : Fin 13} (hvc : c ∈ S v) (hvc' : c' ∉ S v) (hvnf' : c' ∉ ctx.forb5 v)
    (hvnw' : ¬ ctx.isWeakM5 tight2 M5 v c') :
    (∀ w : Fin 13, c' ∈ S w → c ∉ S w → w ∈ ctx.U5 c) ∧
    ¬ ∃ w : Fin 13, c' ∈ S w ∧ c ∉ ctx.forb5 w ∧ ¬ ctx.isWeakM5 tight2 M5 w c := by
  have h1 : ∀ w : Fin 13, c' ∈ S w → c ∉ S w → w ∈ ctx.U5 c := by
    intro w hwc' hwnc
    by_contra hwnU
    have hwnf : c ∉ ctx.forb5 w := fun h => hwnU (mem_filter.mp h).2
    have hvw : v ≠ w := fun h => hvc' (h ▸ hwc')
    have hr2 := ctx.rule2_swap_props hScard hSdisj hGmin hcc' (hFfrag c hcF).1 (hFfrag c hcF).2
      (hFfrag c' hc'F).1 hvw hvc hvc' hvnf' hvnw' hwc' hwnc hwnf
    exact hr2.1 (hFfrag c' hc'F).2
  refine ⟨h1, ?_⟩
  rintro ⟨w, hwc', hwnf, hwnw⟩
  have hwnc : c ∉ S w := fun h => hwnw ((hFfrag c hcF).2 w h)
  exact hwnf (mem_filter.mpr ⟨mem_univ _, h1 w hwc' hwnc⟩)


lemma close_H2_f2_q2 (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {S : Fin 13 → Finset (Fin 5)} {F : Finset (Fin 5)}
    (hM5 : ctx.IsK5Matching M5)
    (hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M5)
    (hScard : ∀ v, (S v).card = ctx.need5 tight2 M5 v)
    (hSdisj : ∀ v, Disjoint (S v) (ctx.forb5 v))
    (hload3 : ∀ c : Fin 5, (univ.filter fun v => c ∈ S v).card ≤ 3)
    (hEmin : ∀ S' : Fin 13 → Finset (Fin 5),
      (∀ v, (S' v).card = ctx.need5 tight2 M5 v) →
      (∀ v, Disjoint (S' v) (ctx.forb5 v)) →
      schedEnergy S ≤ schedEnergy S')
    (hGmin : ∀ S' : Fin 13 → Finset (Fin 5),
      (∀ v, (S' v).card = ctx.need5 tight2 M5 v) →
      (∀ v, Disjoint (S' v) (ctx.forb5 v)) →
      schedEnergy S' = schedEnergy S →
      ctx.schedAux tight2 M5 S ≤ ctx.schedAux tight2 M5 S')
    (hFfrag : ∀ c ∈ F, (univ.filter fun v => c ∈ S v).card = 3 ∧ ∀ v, c ∈ S v → ctx.isWeakM5 tight2 M5 v c)
    (hFclosed : ∀ c ∈ F, ∀ v, c ∈ S v → S v ⊆ F)
    (hF2 : F.card = 2)
    (hQF : ∀ c : Fin 5, (univ.filter fun v => c ∈ S v).card = 3 → c ∈ F) : False := by
  obtain ⟨c0, c1, hc01, hFeq⟩ := card_eq_two.mp hF2
  have hc0F : c0 ∈ F := hFeq.symm ▸ mem_insert_self _ _
  have hc1F : c1 ∈ F := hFeq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨v0, hv0c0, c0', hc0'ne, hv0nc0', hv0nf, hv0nw, hc0'3⟩ :=
    ctx.exists_strong_in_A hM5 hmax hScard hSdisj hEmin hGmin hload3 hFfrag hFclosed hc0F
  have hc0'F := hQF c0' hc0'3
  rw [hFeq, mem_insert, mem_singleton] at hc0'F
  have hc0'eq : c0' = c1 := hc0'F.elim (fun h => absurd h hc0'ne) id
  subst hc0'eq
  obtain ⟨v1, hv1c1, c1', hc1'ne, _, hv1nf, hv1nw, hc1'3⟩ :=
    ctx.exists_strong_in_A hM5 hmax hScard hSdisj hEmin hGmin hload3 hFfrag hFclosed hc1F
  have hc1'F := hQF c1' hc1'3
  rw [hFeq, mem_insert, mem_singleton] at hc1'F
  have hc1'eq : c1' = c0 := hc1'F.elim id (fun h => absurd h hc1'ne)
  subst hc1'eq
  exact (ctx.rule2a_edge_props hScard hSdisj hGmin hFfrag hc0F hc1F hc01 hv0c0 hv0nc0' hv0nf hv0nw).2
    ⟨v1, hv1c1, hv1nf, hv1nw⟩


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

lemma disj_forb5_iff_raw (ctx : Bal6Ctx) {S : Fin 13 → Finset (Fin 5)} {v : Fin 13} :
    Disjoint (S v) (ctx.forb5 v) ↔ ∀ c ∈ S v, v ∉ ctx.U5 c := by
  rw [disjoint_left]
  exact ⟨fun h c hc hvU => h hc (mem_filter.mpr ⟨mem_univ _, hvU⟩),
         fun h c hc hcf => h c hc (mem_filter.mp hcf).2⟩

end E19H1BalK6

open Finset Function E19H1BalK6 E19H1BalK6.Bal6Ctx
open scoped Classical

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro L v0 s b a5 b5 _E _P _T _d _U _VS _O _W _A _dis
    hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
    t M S F _K _sc _V _nd _wk _ld _ok _En _G
    _htA _hOA _ht_card hMK hMdis hMmax hSok hSld hSlex hFge2 hFprop hQle2
  let ctx := mkBal6Ctx L v0 s b a5 b5 hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
  have hM5 : ctx.IsK5Matching M := ⟨hMK, hMdis⟩
  have hmax : ∀ M', ctx.IsK5Matching M' → ctx.matchScore M' ≤ ctx.matchScore M :=
    fun M' hM' => hMmax M' hM'.1 hM'.2
  have hScard : ∀ v, (S v).card = ctx.need5 t M v := fun v => (hSok v).1
  have hSdisj : ∀ v, Disjoint (S v) (ctx.forb5 v) := fun v => (disj_forb5_iff_raw ctx).mpr (hSok v).2
  have hwk_eq : ∀ v c, (v ∉ s c ∪ b c ∧ (v ∈ univ.biUnion (fun c => (s c).erase v0) → v ∉ t) ∧
      (∀ w ∈ (s c ∪ b c).erase v0, w ≠ v → ¬ ∃ e ∈ L.filter (3 ≤ #·), v ∈ e ∧ w ∈ e) ∧
      ¬ ∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (s c ∪ b c)) ↔ ctx.isWeakM5 t M v c :=
    fun v c => (isWeakM5_iff_raw ctx).symm
  have hG_eq : ∀ S' : Fin 13 → Finset (Fin 5),
      (100 * #(univ.filter fun c => #(univ.filter (c ∈ S' ·)) = 3 ∧ ∀ v, c ∈ S' v →
        (v ∉ s c ∪ b c ∧ (v ∈ univ.biUnion (fun c => (s c).erase v0) → v ∉ t) ∧
          (∀ w ∈ (s c ∪ b c).erase v0, w ≠ v → ¬ ∃ e ∈ L.filter (3 ≤ #·), v ∈ e ∧ w ∈ e) ∧
          ¬ ∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (s c ∪ b c))) +
       ∑ c : Fin 5, #(univ.filter fun v => c ∈ S' v ∧
        (v ∉ s c ∪ b c ∧ (v ∈ univ.biUnion (fun c => (s c).erase v0) → v ∉ t) ∧
          (∀ w ∈ (s c ∪ b c).erase v0, w ≠ v → ¬ ∃ e ∈ L.filter (3 ≤ #·), v ∈ e ∧ w ∈ e) ∧
          ¬ ∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (s c ∪ b c)))) = ctx.schedAux t M S' := by
    intro S'; unfold schedAux; simp only [hwk_eq]
  have hEmin : ∀ S' : Fin 13 → Finset (Fin 5), (∀ v, (S' v).card = ctx.need5 t M v) →
      (∀ v, Disjoint (S' v) (ctx.forb5 v)) → schedEnergy S ≤ schedEnergy S' :=
    fun S' hc hd => (hSlex S' (fun v => ⟨hc v, (disj_forb5_iff_raw ctx).mp (hd v)⟩)).1
  have hGmin : ∀ S' : Fin 13 → Finset (Fin 5), (∀ v, (S' v).card = ctx.need5 t M v) →
      (∀ v, Disjoint (S' v) (ctx.forb5 v)) → schedEnergy S' = schedEnergy S →
      ctx.schedAux t M S ≤ ctx.schedAux t M S' := fun S' hc hd hEq => by
    have h := (hSlex S' (fun v => ⟨hc v, (disj_forb5_iff_raw ctx).mp (hd v)⟩)).2 hEq
    rw [← hG_eq S, ← hG_eq S']; exact h
  let Q := univ.filter fun c : Fin 5 => (univ.filter fun v => c ∈ S v).card = 3
  have hQle2' : Q.card ≤ 2 := hQle2
  have hF_sub_Q : F ⊆ Q := fun c hc => mem_filter.mpr ⟨mem_univ _, (hFprop c hc).1⟩
  have hF2 : F.card = 2 := by have := card_le_card hF_sub_Q; omega
  have hFQ : F = Q := eq_of_subset_of_card_le hF_sub_Q (by omega)
  exact ctx.close_H2_f2_q2 hM5 hmax hScard hSdisj hSld hEmin hGmin
    (fun c hc => ⟨(hFprop c hc).1, fun v hvc => (isWeakM5_iff_raw ctx).mpr ((hFprop c hc).2 v hvc).1⟩)
    (fun c hc v hvc => ((hFprop c hc).2 v hvc).2)
    hF2 (fun c hc => hFQ ▸ mem_filter.mpr ⟨mem_univ _, hc⟩)
