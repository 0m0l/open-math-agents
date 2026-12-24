import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Proof of Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H3.R1.H3. -/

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


def Vstar (ctx : Bal6Ctx) : Finset (Fin 13) := univ.biUnion fun c : Fin 5 => (ctx.sOf c).erase ctx.v0


def Out (ctx : Bal6Ctx) : Finset (Fin 13) := (univ.erase ctx.v0) \ ctx.Vstar


def Act (ctx : Bal6Ctx) : Finset (Fin 13) := univ.filter fun v => ctx.d3 v ≤ 2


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


def need5 (ctx : Bal6Ctx) (tight2 : Finset (Fin 13)) (M : Finset (Finset (Fin 13)))
    (v : Fin 13) : ℕ :=
  if v ∈ ctx.Act then
    6 - 2 * ctx.d3 v - (if v ∈ tight2 then 1 else 0) - (if v ∈ M.biUnion id then 1 else 0)
  else 0


def forb5 (ctx : Bal6Ctx) (v : Fin 13) : Finset (Fin 5) :=
  univ.filter fun c : Fin 5 => v ∈ ctx.U5 c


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


lemma full_star_disj_U5 (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {j c : Fin 5} (hjc : j ≠ c)
    (h : ∀ v ∈ (ctx.sOf j).erase ctx.v0, v ∈ ctx.U5 c ∨ ctx.isWeakM5 tight2 M5 v c) :
    Disjoint ((ctx.sOf j).erase ctx.v0) (ctx.U5 c) := by
  have hcard2 : ((ctx.sOf j).erase ctx.v0).card = 2 := by
    rw [card_erase_of_mem (ctx.hsOf_v0 j), ctx.card3 (ctx.hsOf_mem j)]
  have hle1 : (((ctx.sOf j).erase ctx.v0) ∩ ctx.U5 c).card ≤ 1 := by
    have hsub : ((ctx.sOf j).erase ctx.v0) ∩ ctx.U5 c ⊆ ctx.sOf j ∩ ctx.bOf c := by
      intro x hx
      have hxs := (mem_inter.mp hx).1
      have hxU := (mem_inter.mp hx).2
      rcases mem_union.mp hxU with hxsc | hxbc
      · exfalso
        have hdisj := ctx.star_disj hjc
        exact disjoint_left.mp hdisj hxs (mem_erase.mpr ⟨(mem_erase.mp hxs).1, hxsc⟩)
      · exact mem_inter.mpr ⟨(mem_erase.mp hxs).2, hxbc⟩
    have hne : ctx.sOf j ≠ ctx.bOf c := fun heq => ctx.hbOf_nv0 c (heq ▸ ctx.hsOf_v0 j)
    exact (card_le_card hsub).trans (ctx.hlin3 (ctx.hsOf_mem j) (ctx.hbOf_mem c) hne)
  have hsdiff_pos : 0 < (((ctx.sOf j).erase ctx.v0) \ ctx.U5 c).card := by
    have hsp := card_sdiff_add_card_inter ((ctx.sOf j).erase ctx.v0) (ctx.U5 c)
    omega
  obtain ⟨v, hv⟩ := card_pos.mp hsdiff_pos
  have hvs := (mem_sdiff.mp hv).1
  have hvnU := (mem_sdiff.mp hv).2
  have hvw : ctx.isWeakM5 tight2 M5 v c := (h v hvs).resolve_left hvnU
  exact ctx.weak_triple_disj (ctx.hsOf_mem j) (mem_erase.mp hvs).2 (mem_erase.mp hvs).1 hvw


lemma weak_star_upper_props (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    (c : Fin 5) :
    let StarWeak := univ.filter fun k : Fin 5 => Disjoint ((ctx.sOf k).erase ctx.v0) (ctx.bOf c)
    let Wstar := ((StarWeak.erase c).biUnion fun k => (ctx.sOf k).erase ctx.v0) ∪ (ctx.Out \ ctx.bOf c)
    StarWeak.card = 2 + (ctx.bOf c ∩ ctx.Out).card ∧
    Wstar.card = 4 + (ctx.bOf c ∩ ctx.Out).card ∧
    Disjoint Wstar (ctx.U5 c) ∧
    (∀ v : Fin 13, ctx.isWeakM5 tight2 M5 v c → v ∈ Wstar) := by
  intro StarWeak Wstar
  have hc_in : c ∈ StarWeak := (ctx.bOf_starWeak_bound c).1
  have hSW_le : StarWeak.card ≤ 2 + (ctx.bOf c ∩ ctx.Out).card := (ctx.bOf_starWeak_bound c).2
  -- Also prove reverse inequality: each k ∉ StarWeak has a vertex in bOf c ∩ Vstar (distinct for distinct k).
  have hSW_ge : 2 + (ctx.bOf c ∩ ctx.Out).card ≤ StarWeak.card := by
    have hhit : ∀ k ∈ univ \ StarWeak, ∃ w ∈ ctx.bOf c ∩ ctx.Vstar, w ∈ (ctx.sOf k).erase ctx.v0 := by
      intro k hk
      have hnd : ¬ Disjoint ((ctx.sOf k).erase ctx.v0) (ctx.bOf c) := by
        intro hd; exact (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨mem_univ _, hd⟩)
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨w, hws, hwb⟩ := hnd
      have hwV : w ∈ ctx.Vstar := mem_biUnion.mpr ⟨k, mem_univ _, hws⟩
      exact ⟨w, mem_inter.mpr ⟨hwb, hwV⟩, hws⟩
    choose f hf using hhit
    let g : Fin 5 → Fin 13 := fun k => if h : k ∈ univ \ StarWeak then f k h else ctx.v0
    have hsub : (univ \ StarWeak).image g ⊆ ctx.bOf c ∩ ctx.Vstar := by
      intro w hw; obtain ⟨k, hk, rfl⟩ := mem_image.mp hw
      simp only [g, dif_pos hk]; exact (hf k hk).1
    have hinj : Set.InjOn g (↑(univ \ StarWeak) : Set (Fin 5)) := by
      intro k1 hk1 k2 hk2 hEq
      have hk1' : k1 ∈ univ \ StarWeak := mem_coe.mp hk1
      have hk2' : k2 ∈ univ \ StarWeak := mem_coe.mp hk2
      simp only [g, dif_pos hk1', dif_pos hk2'] at hEq
      by_contra hne
      have h1 := (hf k1 hk1').2
      have h2 := hEq ▸ (hf k2 hk2').2
      exact disjoint_left.mp (ctx.star_disj hne) h1 h2
    have hle : (univ \ StarWeak).card ≤ (ctx.bOf c ∩ ctx.Vstar).card := by
      calc (univ \ StarWeak).card = ((univ \ StarWeak).image g).card := (card_image_of_injOn hinj).symm
        _ ≤ (ctx.bOf c ∩ ctx.Vstar).card := card_le_card hsub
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
  have hSW_eq : StarWeak.card = 2 + (ctx.bOf c ∩ ctx.Out).card := by omega
  have hdisj_bi : Disjoint ((StarWeak.erase c).biUnion fun k => (ctx.sOf k).erase ctx.v0) (ctx.Out \ ctx.bOf c) := by
    rw [disjoint_left]
    intro v hv1 hv2
    obtain ⟨k, _, hvk⟩ := mem_biUnion.mp hv1
    have hvV : v ∈ ctx.Vstar := mem_biUnion.mpr ⟨k, mem_univ _, hvk⟩
    exact (mem_sdiff.mp (mem_sdiff.mp hv2).1).2 hvV
  have hbi_card : ((StarWeak.erase c).biUnion fun k => (ctx.sOf k).erase ctx.v0).card =
      2 * (StarWeak.erase c).card := by
    rw [card_biUnion (fun a _ b _ hab => ctx.star_disj hab)]
    rw [sum_const_nat (fun k _ => by rw [card_erase_of_mem (ctx.hsOf_v0 k), ctx.card3 (ctx.hsOf_mem k)])]
    ring
  have hout_card : (ctx.Out \ ctx.bOf c).card = 2 - (ctx.bOf c ∩ ctx.Out).card := by
    have hsp := card_sdiff_add_card_inter ctx.Out (ctx.bOf c)
    rw [ctx.card_Out, inter_comm] at hsp
    have hle2 : (ctx.bOf c ∩ ctx.Out).card ≤ 2 := by
      have := card_le_card (inter_subset_right (s₁ := ctx.bOf c) (s₂ := ctx.Out))
      rw [ctx.card_Out] at this; exact this
    omega
  have hWcard : Wstar.card = 4 + (ctx.bOf c ∩ ctx.Out).card := by
    dsimp only [Wstar]
    rw [card_union_of_disjoint hdisj_bi, hbi_card, card_erase_of_mem hc_in, hSW_eq, hout_card]
    have hle2 : (ctx.bOf c ∩ ctx.Out).card ≤ 2 := by
      have := card_le_card (inter_subset_right (s₁ := ctx.bOf c) (s₂ := ctx.Out))
      rw [ctx.card_Out] at this; exact this
    omega
  have hWdisj : Disjoint Wstar (ctx.U5 c) := by
    rw [disjoint_left]
    intro v hvW hvU
    rcases mem_union.mp hvW with hvS | hvO
    · obtain ⟨k, hk, hvk⟩ := mem_biUnion.mp hvS
      have hkc : k ≠ c := (mem_erase.mp hk).1
      have hkSW : Disjoint ((ctx.sOf k).erase ctx.v0) (ctx.bOf c) := (mem_filter.mp (mem_erase.mp hk).2).2
      rcases mem_union.mp hvU with hvsc | hvbc
      · exact disjoint_left.mp (ctx.star_disj hkc) hvk (mem_erase.mpr ⟨(mem_erase.mp hvk).1, hvsc⟩)
      · exact disjoint_left.mp hkSW hvk hvbc
    · have hvOut := (mem_sdiff.mp hvO).1
      have hvnb := (mem_sdiff.mp hvO).2
      rcases mem_union.mp hvU with hvsc | hvbc
      · have hv0 : v ≠ ctx.v0 := (mem_erase.mp (mem_sdiff.mp hvOut).1).1
        have hvV : v ∈ ctx.Vstar := mem_biUnion.mpr ⟨c, mem_univ _, mem_erase.mpr ⟨hv0, hvsc⟩⟩
        exact (mem_sdiff.mp hvOut).2 hvV
      · exact hvnb hvbc
  have hweak_mem : ∀ v : Fin 13, ctx.isWeakM5 tight2 M5 v c → v ∈ Wstar := by
    intro v hvw
    have hv0 : v ≠ ctx.v0 := fun h => hvw.1 (h ▸ ctx.v0_mem_U5 c)
    by_cases hvV : v ∈ ctx.Vstar
    · obtain ⟨k, _, hvk⟩ := mem_biUnion.mp hvV
      have hkc : k ≠ c := fun h => hvw.1 (mem_union_left _ (h ▸ (mem_erase.mp hvk).2))
      have hkSW : k ∈ StarWeak := mem_filter.mpr ⟨mem_univ _, ctx.weak_star_disj_bOf hvk hvw⟩
      exact mem_union_left _ (mem_biUnion.mpr ⟨k, mem_erase.mpr ⟨hkc, hkSW⟩, hvk⟩)
    · have hvO : v ∈ ctx.Out := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hvV⟩
      have hvnb : v ∉ ctx.bOf c := fun h => hvw.1 (mem_union_right _ h)
      exact mem_union_right _ (mem_sdiff.mpr ⟨hvO, hvnb⟩)
  exact ⟨hSW_eq, hWcard, hWdisj, hweak_mem⟩


lemma bOf_subset_Wstar_forces_star_hit (ctx : Bal6Ctx)
    {c1 c2 : Fin 5} (hne : c1 ≠ c2)
    (hsub : ctx.bOf c1 ⊆
      (((univ.filter fun k : Fin 5 => Disjoint ((ctx.sOf k).erase ctx.v0) (ctx.bOf c2)).erase c2).biUnion
        fun k => (ctx.sOf k).erase ctx.v0) ∪ (ctx.Out \ ctx.bOf c2)) :
    ¬ Disjoint ((ctx.sOf c1).erase ctx.v0) (ctx.bOf c2) := by
  intro hdisj
  let StarWeak := univ.filter fun k : Fin 5 => Disjoint ((ctx.sOf k).erase ctx.v0) (ctx.bOf c2)
  have hwp := ctx.weak_star_upper_props (tight2 := ∅) (M5 := ∅) c2
  dsimp only at hwp
  have hSW_eq : StarWeak.card = 2 + (ctx.bOf c2 ∩ ctx.Out).card := hwp.1
  have hc2_SW : c2 ∈ StarWeak := (ctx.bOf_starWeak_bound c2).1
  have hc1_SW : c1 ∈ StarWeak := mem_filter.mpr ⟨mem_univ _, hdisj⟩
  have hsub' : ctx.bOf c1 ⊆
      (((StarWeak.erase c2).erase c1).biUnion fun k => (ctx.sOf k).erase ctx.v0) ∪ (ctx.Out \ ctx.bOf c2) := by
    intro v hv
    rcases mem_union.mp (hsub hv) with hvS | hvO
    · obtain ⟨k, hk, hvk⟩ := mem_biUnion.mp hvS
      have hkc1 : k ≠ c1 := fun h =>
        disjoint_left.mp (ctx.disj_sOf_bOf c1) (h ▸ (mem_erase.mp hvk).2) hv
      exact mem_union_left _ (mem_biUnion.mpr ⟨k, mem_erase.mpr ⟨hkc1, hk⟩, hvk⟩)
    · exact mem_union_right _ hvO
  -- Each star in (StarWeak.erase c2).erase c1 meets bOf c1 in ≤ 1 vertex.
  have hcard_le : (ctx.bOf c1).card ≤ ((StarWeak.erase c2).erase c1).card + (ctx.Out \ ctx.bOf c2).card := by
    have hsp : ctx.bOf c1 ⊆
        (((StarWeak.erase c2).erase c1).biUnion fun k => ctx.bOf c1 ∩ (ctx.sOf k).erase ctx.v0) ∪
        (ctx.Out \ ctx.bOf c2) := by
      intro v hv
      rcases mem_union.mp (hsub' hv) with hvS | hvO
      · obtain ⟨k, hk, hvk⟩ := mem_biUnion.mp hvS
        exact mem_union_left _ (mem_biUnion.mpr ⟨k, hk, mem_inter.mpr ⟨hv, hvk⟩⟩)
      · exact mem_union_right _ hvO
    calc (ctx.bOf c1).card
        ≤ ((((StarWeak.erase c2).erase c1).biUnion fun k => ctx.bOf c1 ∩ (ctx.sOf k).erase ctx.v0) ∪
            (ctx.Out \ ctx.bOf c2)).card := card_le_card hsp
      _ ≤ (((StarWeak.erase c2).erase c1).biUnion fun k => ctx.bOf c1 ∩ (ctx.sOf k).erase ctx.v0).card +
            (ctx.Out \ ctx.bOf c2).card := card_union_le _ _
      _ ≤ (∑ k ∈ (StarWeak.erase c2).erase c1, (ctx.bOf c1 ∩ (ctx.sOf k).erase ctx.v0).card) +
            (ctx.Out \ ctx.bOf c2).card := Nat.add_le_add_right card_biUnion_le _
      _ ≤ (∑ _k ∈ (StarWeak.erase c2).erase c1, 1) + (ctx.Out \ ctx.bOf c2).card := by
            refine Nat.add_le_add_right (sum_le_sum fun k _ => ?_) _
            have hne_bs : ctx.bOf c1 ≠ ctx.sOf k := fun h => ctx.hbOf_nv0 c1 (h ▸ ctx.hsOf_v0 k)
            exact (card_le_card (inter_subset_inter_left (erase_subset _ _))).trans
              (ctx.hlin3 (ctx.hbOf_mem c1) (ctx.hsOf_mem k) hne_bs)
      _ = ((StarWeak.erase c2).erase c1).card + (ctx.Out \ ctx.bOf c2).card := by simp
  have hc1_in_er : c1 ∈ StarWeak.erase c2 := mem_erase.mpr ⟨hne, hc1_SW⟩
  have her_card : ((StarWeak.erase c2).erase c1).card = (ctx.bOf c2 ∩ ctx.Out).card := by
    rw [card_erase_of_mem hc1_in_er, card_erase_of_mem hc2_SW, hSW_eq]; omega
  have hout_card : (ctx.Out \ ctx.bOf c2).card = 2 - (ctx.bOf c2 ∩ ctx.Out).card := by
    have hsp := card_sdiff_add_card_inter ctx.Out (ctx.bOf c2)
    rw [ctx.card_Out, inter_comm] at hsp
    have hle2 : (ctx.bOf c2 ∩ ctx.Out).card ≤ 2 := by
      have := card_le_card (inter_subset_right (s₁ := ctx.bOf c2) (s₂ := ctx.Out))
      rw [ctx.card_Out] at this; exact this
    omega
  have hle2 : (ctx.bOf c2 ∩ ctx.Out).card ≤ 2 := by
    have := card_le_card (inter_subset_right (s₁ := ctx.bOf c2) (s₂ := ctx.Out))
    rw [ctx.card_Out] at this; exact this
  rw [ctx.card3 (ctx.hbOf_mem c1), her_card, hout_card] at hcard_le
  omega


lemma U5_subset_weak_impossible (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {c1 c2 : Fin 5} (hne : c1 ≠ c2)
    (hw : ∀ v ∈ (ctx.U5 c1).erase ctx.v0, ctx.isWeakM5 tight2 M5 v c2) : False := by
  have hwp := ctx.weak_star_upper_props (tight2 := tight2) (M5 := M5) c2
  dsimp only at hwp
  have hb_sub : ctx.bOf c1 ⊆
      (((univ.filter fun k : Fin 5 => Disjoint ((ctx.sOf k).erase ctx.v0) (ctx.bOf c2)).erase c2).biUnion
        fun k => (ctx.sOf k).erase ctx.v0) ∪ (ctx.Out \ ctx.bOf c2) := fun v hv =>
    hwp.2.2.2 v (hw v (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c1 (h ▸ hv), mem_union_right _ hv⟩))
  have hhit := ctx.bOf_subset_Wstar_forces_star_hit hne hb_sub
  have hs_pos : 0 < ((ctx.sOf c1).erase ctx.v0).card := by
    rw [card_erase_of_mem (ctx.hsOf_v0 c1), ctx.card3 (ctx.hsOf_mem c1)]; omega
  obtain ⟨v, hv⟩ := card_pos.mp hs_pos
  have hvw := hw v (mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_union_left _ (mem_erase.mp hv).2⟩)
  exact hhit (ctx.weak_star_disj_bOf hv hvw)


lemma inter_card_of_weak_in_U5 (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {c0 c1 : Fin 5} (hne : c0 ≠ c1) :
    (∀ x ∈ (ctx.U5 c0).erase ctx.v0, ctx.isWeakM5 tight2 M5 x c1 →
      ((ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0).card ≤ 2 ∧
      8 ≤ ((ctx.U5 c0 ∪ ctx.U5 c1).erase ctx.v0).card ∧
      (x ∈ ctx.bOf c0 → ((ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0).card ≤ 1 ∧
        9 ≤ ((ctx.U5 c0 ∪ ctx.U5 c1).erase ctx.v0).card)) ∧
    ((∃ x ∈ (ctx.U5 c0).erase ctx.v0, ctx.isWeakM5 tight2 M5 x c1) →
     (∃ y ∈ (ctx.U5 c1).erase ctx.v0, ctx.isWeakM5 tight2 M5 y c0) →
      ((ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0).card ≤ 1 ∧
      9 ≤ ((ctx.U5 c0 ∪ ctx.U5 c1).erase ctx.v0).card) := by
  have hU_eq : ∀ a : Fin 5, ((ctx.U5 a).erase ctx.v0).card = 5 := fun a => by
    rw [card_erase_of_mem (ctx.v0_mem_U5 a), ctx.card_U5 a]
  have hsum : ((ctx.U5 c0 ∪ ctx.U5 c1).erase ctx.v0).card +
      ((ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0).card = 10 := by
    have h1 : (ctx.U5 c0 ∪ ctx.U5 c1).erase ctx.v0 =
        (ctx.U5 c0).erase ctx.v0 ∪ (ctx.U5 c1).erase ctx.v0 := by
      ext z; simp [mem_erase, mem_union]; tauto
    have h2 : (ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0 =
        (ctx.U5 c0).erase ctx.v0 ∩ (ctx.U5 c1).erase ctx.v0 := by
      ext z; simp [mem_erase, mem_inter]; tauto
    rw [h1, h2, card_union_add_card_inter, hU_eq c0, hU_eq c1]
  have hb_inter_U_le2 : ∀ a b : Fin 5, a ≠ b → (ctx.bOf a ∩ ctx.U5 b).card ≤ 2 := fun a b hab => by
    have hsub : ctx.bOf a ∩ ctx.U5 b ⊆ (ctx.bOf a ∩ ctx.sOf b) ∪ (ctx.bOf a ∩ ctx.bOf b) := by
      intro z hz; rcases mem_union.mp (mem_inter.mp hz).2 with h1 | h2
      · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hz).1, h1⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hz).1, h2⟩)
    have h1 : ctx.bOf a ≠ ctx.sOf b := fun h => ctx.hbOf_nv0 a (h ▸ ctx.hsOf_v0 b)
    have h2 : ctx.bOf a ≠ ctx.bOf b := fun h => hab (ctx.bOf_inj h)
    calc (ctx.bOf a ∩ ctx.U5 b).card
        ≤ ((ctx.bOf a ∩ ctx.sOf b) ∪ (ctx.bOf a ∩ ctx.bOf b)).card := card_le_card hsub
      _ ≤ (ctx.bOf a ∩ ctx.sOf b).card + (ctx.bOf a ∩ ctx.bOf b).card := card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (ctx.hlin3 (ctx.hbOf_mem a) (ctx.hsOf_mem b) h1)
          (ctx.hlin3 (ctx.hbOf_mem a) (ctx.hbOf_mem b) h2)
      _ = 2 := rfl
  have hs_inter_U_le1 : ∀ a b : Fin 5, a ≠ b → (((ctx.sOf a).erase ctx.v0) ∩ ctx.U5 b).card ≤ 1 :=
    fun a b hab => by
    have hsub : ((ctx.sOf a).erase ctx.v0) ∩ ctx.U5 b ⊆ ctx.sOf a ∩ ctx.bOf b := by
      intro z hz
      have hzs := (mem_inter.mp hz).1
      rcases mem_union.mp (mem_inter.mp hz).2 with h1 | h2
      · exfalso; exact disjoint_left.mp (ctx.star_disj hab) hzs (mem_erase.mpr ⟨(mem_erase.mp hzs).1, h1⟩)
      · exact mem_inter.mpr ⟨(mem_erase.mp hzs).2, h2⟩
    have h1 : ctx.sOf a ≠ ctx.bOf b := fun h => ctx.hbOf_nv0 b (h ▸ ctx.hsOf_v0 a)
    exact (card_le_card hsub).trans (ctx.hlin3 (ctx.hsOf_mem a) (ctx.hbOf_mem b) h1)
  have hpart1 : ∀ x ∈ (ctx.U5 c0).erase ctx.v0, ctx.isWeakM5 tight2 M5 x c1 →
      ((ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0).card ≤ 2 ∧
      8 ≤ ((ctx.U5 c0 ∪ ctx.U5 c1).erase ctx.v0).card ∧
      (x ∈ ctx.bOf c0 → ((ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0).card ≤ 1 ∧
        9 ≤ ((ctx.U5 c0 ∪ ctx.U5 c1).erase ctx.v0).card) := by
    intro x hx hxw
    have hx0 : x ≠ ctx.v0 := (mem_erase.mp hx).1
    have hxb_case : x ∈ ctx.bOf c0 → ((ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0).card ≤ 1 := by
      intro hxb
      have hdb := ctx.weak_triple_disj (ctx.hbOf_mem c0) hxb hx0 hxw
      have hsub : (ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0 ⊆ ((ctx.sOf c0).erase ctx.v0) ∩ ctx.U5 c1 := by
        intro z hz
        have hz0 := (mem_erase.mp hz).1
        have hzU0 := (mem_inter.mp (mem_erase.mp hz).2).1
        have hzU1 := (mem_inter.mp (mem_erase.mp hz).2).2
        rcases mem_union.mp hzU0 with hzs | hzb
        · exact mem_inter.mpr ⟨mem_erase.mpr ⟨hz0, hzs⟩, hzU1⟩
        · exact absurd hzU1 (disjoint_left.mp hdb (mem_erase.mpr ⟨hz0, hzb⟩))
      exact (card_le_card hsub).trans (hs_inter_U_le1 c0 c1 hne)
    have hle2 : ((ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0).card ≤ 2 := by
      rcases mem_union.mp (mem_erase.mp hx).2 with hxs | hxb
      · have hds := ctx.weak_triple_disj (ctx.hsOf_mem c0) hxs hx0 hxw
        have hsub : (ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0 ⊆ ctx.bOf c0 ∩ ctx.U5 c1 := by
          intro z hz
          have hz0 := (mem_erase.mp hz).1
          have hzU0 := (mem_inter.mp (mem_erase.mp hz).2).1
          have hzU1 := (mem_inter.mp (mem_erase.mp hz).2).2
          rcases mem_union.mp hzU0 with hzs | hzb
          · exact absurd hzU1 (disjoint_left.mp hds (mem_erase.mpr ⟨hz0, hzs⟩))
          · exact mem_inter.mpr ⟨hzb, hzU1⟩
        exact (card_le_card hsub).trans (hb_inter_U_le2 c0 c1 hne)
      · exact (hxb_case hxb).trans (by omega)
    exact ⟨hle2, by omega, fun hxb => ⟨hxb_case hxb, by have := hxb_case hxb; omega⟩⟩
  refine ⟨hpart1, fun ⟨x, hx, hxw⟩ ⟨y, hy, hyw⟩ => ?_⟩
  have hle1 : ((ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0).card ≤ 1 := by
    by_cases hxb : x ∈ ctx.bOf c0
    · exact (hpart1 x hx hxw).2.2 hxb |>.1
    · by_cases hyb : y ∈ ctx.bOf c1
      · have hdb := ctx.weak_triple_disj (ctx.hbOf_mem c1) hyb (mem_erase.mp hy).1 hyw
        have hsub : (ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0 ⊆ ((ctx.sOf c1).erase ctx.v0) ∩ ctx.U5 c0 := by
          intro z hz
          have hz0 := (mem_erase.mp hz).1
          have hzU0 := (mem_inter.mp (mem_erase.mp hz).2).1
          have hzU1 := (mem_inter.mp (mem_erase.mp hz).2).2
          rcases mem_union.mp hzU1 with hzs | hzb
          · exact mem_inter.mpr ⟨mem_erase.mpr ⟨hz0, hzs⟩, hzU0⟩
          · exact absurd hzU0 (disjoint_left.mp hdb (mem_erase.mpr ⟨hz0, hzb⟩))
        exact (card_le_card hsub).trans (hs_inter_U_le1 c1 c0 hne.symm)
      · have hxs : x ∈ ctx.sOf c0 := (mem_union.mp (mem_erase.mp hx).2).resolve_right hxb
        have hys : y ∈ ctx.sOf c1 := (mem_union.mp (mem_erase.mp hy).2).resolve_right hyb
        have hds0 := ctx.weak_triple_disj (ctx.hsOf_mem c0) hxs (mem_erase.mp hx).1 hxw
        have hds1 := ctx.weak_triple_disj (ctx.hsOf_mem c1) hys (mem_erase.mp hy).1 hyw
        have hsub : (ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0 ⊆ ctx.bOf c0 ∩ ctx.bOf c1 := by
          intro z hz
          have hz0 := (mem_erase.mp hz).1
          have hzU0 := (mem_inter.mp (mem_erase.mp hz).2).1
          have hzU1 := (mem_inter.mp (mem_erase.mp hz).2).2
          rcases mem_union.mp hzU0 with hzs0 | hzb0
          · exact absurd hzU1 (disjoint_left.mp hds0 (mem_erase.mpr ⟨hz0, hzs0⟩))
          · rcases mem_union.mp hzU1 with hzs1 | hzb1
            · exact absurd hzU0 (disjoint_left.mp hds1 (mem_erase.mpr ⟨hz0, hzs1⟩))
            · exact mem_inter.mpr ⟨hzb0, hzb1⟩
        exact (card_le_card hsub).trans
          (ctx.hlin3 (ctx.hbOf_mem c0) (ctx.hbOf_mem c1) (fun h => hne (ctx.bOf_inj h)))
  exact ⟨hle1, by omega⟩


lemma no_disjoint_A1_eq_bOf (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {c0 c1 c_lo : Fin 5} (_hc01 : c0 ≠ c1) (hc0l : c0 ≠ c_lo) (_hc1l : c1 ≠ c_lo)
    {A0 A1 Alo : Finset (Fin 13)}
    (hA0_card : A0.card = 3) (hAlo_card : Alo.card = 2)
    (hdisj01 : Disjoint A0 A1) (hdisj0l : Disjoint A0 Alo) (hdisj1l : Disjoint A1 Alo)
    (hA0_w0 : ∀ v ∈ A0, ctx.isWeakM5 tight2 M5 v c0)
    (hAlo_wl : ∀ v ∈ Alo, ctx.isWeakM5 tight2 M5 v c_lo)
    (hR1 : ∀ v ∈ A0 ∪ A1, v ∈ ctx.U5 c_lo ∨ ctx.isWeakM5 tight2 M5 v c_lo)
    (hA1_eq : A1 = ctx.bOf c0) : False := by
  -- Since |bOf c0 ∩ U5 c_lo| ≤ 2 < 3 = |bOf c0|, bOf c0 has a vertex weak at c_lo,
  -- hence bOf c0 is disjoint from U5 c_lo and ALL of bOf c0 is weak at c_lo.
  have hb0_inter_le2 : (ctx.bOf c0 ∩ ctx.U5 c_lo).card ≤ 2 := by
    have hsub : ctx.bOf c0 ∩ ctx.U5 c_lo ⊆ (ctx.bOf c0 ∩ ctx.sOf c_lo) ∪ (ctx.bOf c0 ∩ ctx.bOf c_lo) := by
      intro z hz; rcases mem_union.mp (mem_inter.mp hz).2 with h1 | h2
      · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hz).1, h1⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hz).1, h2⟩)
    have h1 : ctx.bOf c0 ≠ ctx.sOf c_lo := fun h => ctx.hbOf_nv0 c0 (h ▸ ctx.hsOf_v0 c_lo)
    have h2 : ctx.bOf c0 ≠ ctx.bOf c_lo := fun h => hc0l (ctx.bOf_inj h)
    calc (ctx.bOf c0 ∩ ctx.U5 c_lo).card
        ≤ ((ctx.bOf c0 ∩ ctx.sOf c_lo) ∪ (ctx.bOf c0 ∩ ctx.bOf c_lo)).card := card_le_card hsub
      _ ≤ (ctx.bOf c0 ∩ ctx.sOf c_lo).card + (ctx.bOf c0 ∩ ctx.bOf c_lo).card := card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (ctx.hlin3 (ctx.hbOf_mem c0) (ctx.hsOf_mem c_lo) h1)
          (ctx.hlin3 (ctx.hbOf_mem c0) (ctx.hbOf_mem c_lo) h2)
      _ = 2 := rfl
  have hb0_diff_pos : 0 < (ctx.bOf c0 \ ctx.U5 c_lo).card := by
    have hsp := card_sdiff_add_card_inter (ctx.bOf c0) (ctx.U5 c_lo)
    rw [ctx.card3 (ctx.hbOf_mem c0)] at hsp; omega
  obtain ⟨x, hx⟩ := card_pos.mp hb0_diff_pos
  have hxb0 := (mem_sdiff.mp hx).1
  have hxnUl := (mem_sdiff.mp hx).2
  have hxwl : ctx.isWeakM5 tight2 M5 x c_lo :=
    (hR1 x (mem_union_right _ (hA1_eq ▸ hxb0))).resolve_left hxnUl
  have hb0_disj_Ul : Disjoint (ctx.bOf c0) (ctx.U5 c_lo) := by
    have hd := ctx.weak_triple_disj (ctx.hbOf_mem c0) hxb0 (fun h => ctx.hbOf_nv0 c0 (h ▸ hxb0)) hxwl
    exact disjoint_left.mpr fun z hzb => disjoint_left.mp hd (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c0 (h ▸ hzb), hzb⟩)
  have hA1_wl : ∀ v ∈ A1, ctx.isWeakM5 tight2 M5 v c_lo := fun v hv =>
    (hR1 v (mem_union_right _ hv)).resolve_left (disjoint_left.mp hb0_disj_Ul (hA1_eq ▸ hv))
  let StarWeak := univ.filter fun k : Fin 5 => Disjoint ((ctx.sOf k).erase ctx.v0) (ctx.bOf c_lo)
  let Wstar := ((StarWeak.erase c_lo).biUnion fun k => (ctx.sOf k).erase ctx.v0) ∪ (ctx.Out \ ctx.bOf c_lo)
  have hwp := ctx.weak_star_upper_props (tight2 := tight2) (M5 := M5) c_lo
  dsimp only at hwp
  have hb0_sub_W : ctx.bOf c0 ⊆ Wstar := fun v hv => hwp.2.2.2 v (hA1_wl v (hA1_eq ▸ hv))
  -- Therefore sOf c0 hits bOf c_lo!
  have hs0_hit_bl : ¬ Disjoint ((ctx.sOf c0).erase ctx.v0) (ctx.bOf c_lo) :=
    ctx.bOf_subset_Wstar_forces_star_hit hc0l hb0_sub_W
  -- Hence NO vertex of bOf c_lo is weak at c0, so A0 ∩ U5 c_lo ⊆ (sOf c_lo).erase v0 (size ≤ 2).
  have hA0_nbl : ∀ v ∈ A0, v ∉ ctx.bOf c_lo := by
    intro v hvA0 hvbl
    rw [Finset.not_disjoint_iff] at hs0_hit_bl
    obtain ⟨u, hus0, hubl⟩ := hs0_hit_bl
    have hdv := ctx.weak_triple_disj (ctx.hbOf_mem c_lo) hvbl (fun h => ctx.hbOf_nv0 c_lo (h ▸ hvbl)) (hA0_w0 v hvA0)
    exact disjoint_left.mp hdv (mem_erase.mpr ⟨(mem_erase.mp hus0).1, hubl⟩)
      (mem_union_left _ (mem_erase.mp hus0).2)
  have hA0_inter_le2 : (A0 ∩ ctx.U5 c_lo).card ≤ 2 := by
    have hsub : A0 ∩ ctx.U5 c_lo ⊆ (ctx.sOf c_lo).erase ctx.v0 := by
      intro v hv
      have hvA0 := (mem_inter.mp hv).1
      have hvUl := (mem_inter.mp hv).2
      have hv0 : v ≠ ctx.v0 := fun h => (hA0_w0 v hvA0).1 (h ▸ ctx.v0_mem_U5 c0)
      exact mem_erase.mpr ⟨hv0, (mem_union.mp hvUl).resolve_right (hA0_nbl v hvA0)⟩
    calc (A0 ∩ ctx.U5 c_lo).card ≤ ((ctx.sOf c_lo).erase ctx.v0).card := card_le_card hsub
      _ = 2 := by rw [card_erase_of_mem (ctx.hsOf_v0 c_lo), ctx.card3 (ctx.hsOf_mem c_lo)]
  have hA0_out_pos : 0 < (A0 \ ctx.U5 c_lo).card := by
    have hsp := card_sdiff_add_card_inter A0 (ctx.U5 c_lo); omega
  obtain ⟨z, hz⟩ := card_pos.mp hA0_out_pos
  have hzA0 := (mem_sdiff.mp hz).1
  have hznUl := (mem_sdiff.mp hz).2
  have hzwl : ctx.isWeakM5 tight2 M5 z c_lo := (hR1 z (mem_union_left _ hzA0)).resolve_left hznUl
  have hzW : z ∈ Wstar := hwp.2.2.2 z hzwl
  -- Now A1 ∪ Alo ∪ {z} ⊆ Wstar has size 6!
  have h6_sub : insert z (A1 ∪ Alo) ⊆ Wstar := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv1
    · exact hzW
    · rcases mem_union.mp hv1 with hvA1 | hvAl
      · exact hwp.2.2.2 v (hA1_wl v hvA1)
      · exact hwp.2.2.2 v (hAlo_wl v hvAl)
  have hz_not_in : z ∉ A1 ∪ Alo := fun h => (mem_union.mp h).elim
    (disjoint_left.mp hdisj01 hzA0) (disjoint_left.mp hdisj0l hzA0)
  have hW_ge6 : 6 ≤ Wstar.card := by
    have hle := card_le_card h6_sub
    rw [card_insert_of_notMem hz_not_in, card_union_of_disjoint hdisj1l, hA1_eq,
      ctx.card3 (ctx.hbOf_mem c0), hAlo_card] at hle
    exact hle
  have hm2_le2 : (ctx.bOf c_lo ∩ ctx.Out).card ≤ 2 := by
    have := card_le_card (inter_subset_right (s₁ := ctx.bOf c_lo) (s₂ := ctx.Out))
    rw [ctx.card_Out] at this; exact this
  have hm2_eq2 : (ctx.bOf c_lo ∩ ctx.Out).card = 2 := by
    have hW_eq : Wstar.card = 4 + (ctx.bOf c_lo ∩ ctx.Out).card := hwp.2.1
    omega
  have hout_empty : ctx.Out \ ctx.bOf c_lo = ∅ := by
    have hsp := card_sdiff_add_card_inter ctx.Out (ctx.bOf c_lo)
    rw [ctx.card_Out, inter_comm, hm2_eq2] at hsp
    exact card_eq_zero.mp (by omega)
  -- So Wstar = biUnion over 3 stars of StarWeak.erase c_lo, and bOf c0 (size 3) hits ALL 3 stars!
  have hz_in_bi : z ∈ (StarWeak.erase c_lo).biUnion fun k => (ctx.sOf k).erase ctx.v0 := by
    rcases mem_union.mp hzW with h1 | h2
    · exact h1
    · rw [hout_empty] at h2; exact absurd h2 (notMem_empty _)
  obtain ⟨kz, hkz, hzk⟩ := mem_biUnion.mp hz_in_bi
  -- Every star k ∈ StarWeak.erase c_lo must meet bOf c0!
  have hb0_hits_kz : ((ctx.sOf kz).erase ctx.v0 ∩ ctx.bOf c0).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hsub_rem : ctx.bOf c0 ⊆
        (((StarWeak.erase c_lo).erase kz).biUnion fun k => ctx.bOf c0 ∩ (ctx.sOf k).erase ctx.v0) := by
      intro v hv
      have hvW := hb0_sub_W hv
      rcases mem_union.mp hvW with hvS | hvO
      · obtain ⟨k, hk, hvk⟩ := mem_biUnion.mp hvS
        have hkkz : k ≠ kz := fun h => by
          have : v ∈ (ctx.sOf kz).erase ctx.v0 ∩ ctx.bOf c0 := mem_inter.mpr ⟨h ▸ hvk, hv⟩
          rw [hempty] at this; exact notMem_empty _ this
        exact mem_biUnion.mpr ⟨k, mem_erase.mpr ⟨hkkz, hk⟩, mem_inter.mpr ⟨hv, hvk⟩⟩
      · rw [hout_empty] at hvO; exact absurd hvO (notMem_empty _)
    have hle : (ctx.bOf c0).card ≤ ((StarWeak.erase c_lo).erase kz).card := by
      calc (ctx.bOf c0).card
          ≤ (((StarWeak.erase c_lo).erase kz).biUnion fun k => ctx.bOf c0 ∩ (ctx.sOf k).erase ctx.v0).card :=
            card_le_card hsub_rem
        _ ≤ ∑ k ∈ (StarWeak.erase c_lo).erase kz, (ctx.bOf c0 ∩ (ctx.sOf k).erase ctx.v0).card := card_biUnion_le
        _ ≤ ∑ _k ∈ (StarWeak.erase c_lo).erase kz, 1 := sum_le_sum fun k _ => by
              have hne_bs : ctx.bOf c0 ≠ ctx.sOf k := fun h => ctx.hbOf_nv0 c0 (h ▸ ctx.hsOf_v0 k)
              exact (card_le_card (inter_subset_inter_left (erase_subset _ _))).trans
                (ctx.hlin3 (ctx.hbOf_mem c0) (ctx.hsOf_mem k) hne_bs)
        _ = ((StarWeak.erase c_lo).erase kz).card := by simp
    have hSW_card : StarWeak.card = 4 := by rw [hwp.1, hm2_eq2]
    have hc_in_SW : c_lo ∈ StarWeak := (ctx.bOf_starWeak_bound c_lo).1
    rw [ctx.card3 (ctx.hbOf_mem c0), card_erase_of_mem hkz, card_erase_of_mem hc_in_SW, hSW_card] at hle
    omega
  obtain ⟨u, hu⟩ := hb0_hits_kz
  have hdz := ctx.weak_triple_disj (ctx.hsOf_mem kz) (mem_erase.mp hzk).2 (mem_erase.mp hzk).1 (hA0_w0 z hzA0)
  exact disjoint_left.mp hdz (mem_inter.mp hu).1 (mem_union_right _ (mem_inter.mp hu).2)

set_option maxHeartbeats 800000 in


lemma no_disjoint_U0_U1 (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {c0 c1 c_lo : Fin 5} (hc01 : c0 ≠ c1) (hc0l : c0 ≠ c_lo) (hc1l : c1 ≠ c_lo)
    {A0 A1 Alo : Finset (Fin 13)}
    (hA0_card : A0.card = 3) (hA1_card : A1.card = 3) (hAlo_card : Alo.card = 2)
    (hdisj01 : Disjoint A0 A1) (hdisj0l : Disjoint A0 Alo) (hdisj1l : Disjoint A1 Alo)
    (hA0_w0 : ∀ v ∈ A0, ctx.isWeakM5 tight2 M5 v c0)
    (hA1_w1 : ∀ v ∈ A1, ctx.isWeakM5 tight2 M5 v c1)
    (hAlo_wl : ∀ v ∈ Alo, ctx.isWeakM5 tight2 M5 v c_lo)
    (hR1 : ∀ v ∈ A0 ∪ A1, v ∈ ctx.U5 c_lo ∨ ctx.isWeakM5 tight2 M5 v c_lo)
    (hU01_disj : Disjoint ((ctx.U5 c0).erase ctx.v0) ((ctx.U5 c1).erase ctx.v0)) : False := by
  let V := (univ : Finset (Fin 13)).erase ctx.v0
  let U0 := (ctx.U5 c0).erase ctx.v0
  let U1 := (ctx.U5 c1).erase ctx.v0
  let U2 := (ctx.U5 c_lo).erase ctx.v0
  let R := V \ (U0 ∪ U1)
  have hV_card : V.card = 12 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hU0_card : U0.card = 5 := by rw [card_erase_of_mem (ctx.v0_mem_U5 c0), ctx.card_U5 c0]
  have hU1_card : U1.card = 5 := by rw [card_erase_of_mem (ctx.v0_mem_U5 c1), ctx.card_U5 c1]
  have hU2_card : U2.card = 5 := by rw [card_erase_of_mem (ctx.v0_mem_U5 c_lo), ctx.card_U5 c_lo]
  have hU01_card : (U0 ∪ U1).card = 10 := by rw [card_union_of_disjoint hU01_disj, hU0_card, hU1_card]
  have hR_card : R.card = 2 := by
    have hsub : U0 ∪ U1 ⊆ V := fun v hv => by
      rcases mem_union.mp hv with h | h <;> exact mem_erase.mpr ⟨(mem_erase.mp h).1, mem_univ _⟩
    have hsp := card_sdiff_add_card_eq_card hsub
    dsimp only [R]; rw [hU01_card, hV_card] at hsp; omega
  let StarWeak := univ.filter fun k : Fin 5 => Disjoint ((ctx.sOf k).erase ctx.v0) (ctx.bOf c_lo)
  let Wstar := ((StarWeak.erase c_lo).biUnion fun k => (ctx.sOf k).erase ctx.v0) ∪ (ctx.Out \ ctx.bOf c_lo)
  have hwp := ctx.weak_star_upper_props (tight2 := tight2) (M5 := M5) c_lo
  dsimp only at hwp
  have hW_card : Wstar.card = 4 + (ctx.bOf c_lo ∩ ctx.Out).card := hwp.2.1
  have hm2_le2 : (ctx.bOf c_lo ∩ ctx.Out).card ≤ 2 := by
    have := card_le_card (inter_subset_right (s₁ := ctx.bOf c_lo) (s₂ := ctx.Out))
    rw [ctx.card_Out] at this; exact this
  have hW_sub_V : Wstar ⊆ V := fun v hv =>
    mem_erase.mpr ⟨fun h => disjoint_left.mp hwp.2.2.1 hv (h ▸ ctx.v0_mem_U5 c_lo), mem_univ _⟩
  have hU2_sub_V : U2 ⊆ V := fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩
  have hA0_sub_V : A0 ⊆ V := fun v hv =>
    mem_erase.mpr ⟨fun h => (hA0_w0 v hv).1 (h ▸ ctx.v0_mem_U5 c0), mem_univ _⟩
  have hA1_sub_V : A1 ⊆ V := fun v hv =>
    mem_erase.mpr ⟨fun h => (hA1_w1 v hv).1 (h ▸ ctx.v0_mem_U5 c1), mem_univ _⟩
  have hAlo_sub_V : Alo ⊆ V := fun v hv =>
    mem_erase.mpr ⟨fun h => (hAlo_wl v hv).1 (h ▸ ctx.v0_mem_U5 c_lo), mem_univ _⟩
  have hdisj_W_U2 : Disjoint Wstar U2 := hwp.2.2.1.mono_right (erase_subset _ _)
  let P2 := V \ (U2 ∪ Wstar)
  have hP2_card : P2.card = 3 - (ctx.bOf c_lo ∩ ctx.Out).card := by
    have hsub : U2 ∪ Wstar ⊆ V := union_subset hU2_sub_V hW_sub_V
    have hsp := card_sdiff_add_card_eq_card hsub
    rw [card_union_of_disjoint hdisj_W_U2.symm, hU2_card, hW_card, hV_card] at hsp
    dsimp only [P2]; omega
  -- Helper: any vertex v ∈ (sOf k).erase v0 whose star partner is in bOf c_lo lies in P2.
  have hpartner_in_P2 : ∀ (k : Fin 5) (x y : Fin 13), k ≠ c_lo →
      x ∈ (ctx.sOf k).erase ctx.v0 → y ∈ (ctx.sOf k).erase ctx.v0 → x ≠ y →
      x ∈ ctx.bOf c_lo → y ∈ P2 := by
    intro k x y hkc hxk hyk hxy hxb
    have hyV : y ∈ V := mem_erase.mpr ⟨(mem_erase.mp hyk).1, mem_univ _⟩
    have hynU2 : y ∉ U2 := by
      intro hyU2
      rcases mem_union.mp (mem_erase.mp hyU2).2 with hys | hyb
      · exact disjoint_left.mp (ctx.star_disj hkc) hyk (mem_erase.mpr ⟨(mem_erase.mp hyk).1, hys⟩)
      · have hne : ctx.sOf k ≠ ctx.bOf c_lo := fun h => ctx.hbOf_nv0 c_lo (h ▸ ctx.hsOf_v0 k)
        have hsub : ({x, y} : Finset (Fin 13)) ⊆ ctx.sOf k ∩ ctx.bOf c_lo :=
          insert_subset (mem_inter.mpr ⟨(mem_erase.mp hxk).2, hxb⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hyk).2, hyb⟩))
        have hle := (card_le_card hsub).trans (ctx.hlin3 (ctx.hsOf_mem k) (ctx.hbOf_mem c_lo) hne)
        rw [card_pair hxy] at hle; omega
    have hynW : y ∉ Wstar := by
      intro hyW
      rcases mem_union.mp hyW with hyS | hyO
      · obtain ⟨k', hk', hyk'⟩ := mem_biUnion.mp hyS
        have heq : k' = k := by
          by_contra hne; exact disjoint_left.mp (ctx.star_disj hne) hyk' hyk
        subst heq
        have hd := (mem_filter.mp (mem_erase.mp hk').2).2
        exact disjoint_left.mp hd hxk hxb
      · have hyVstar : y ∈ ctx.Vstar := mem_biUnion.mpr ⟨k, mem_univ _, hyk⟩
        exact (mem_sdiff.mp (mem_sdiff.mp hyO).1).2 hyVstar
    exact mem_sdiff.mpr ⟨hyV, fun h => (mem_union.mp h).elim hynU2 hynW⟩
  -- Helper: symmetric killer when Disjoint (bOf a) (U5 b) fails for neither or fails for one!
  have kill_b2_disj_one : ∀ (a b : Fin 5) (Aa Ab : Finset (Fin 13)),
      a ≠ b → a ≠ c_lo → b ≠ c_lo →
      Aa.card = 3 → Ab.card = 3 →
      Disjoint Aa Ab → Disjoint Aa Alo → Disjoint Ab Alo →
      (∀ v ∈ Aa, ctx.isWeakM5 tight2 M5 v a) →
      (∀ v ∈ Ab, ctx.isWeakM5 tight2 M5 v b) →
      (∀ v ∈ Aa ∪ Ab, v ∈ ctx.U5 c_lo ∨ ctx.isWeakM5 tight2 M5 v c_lo) →
      Disjoint ((ctx.U5 a).erase ctx.v0) ((ctx.U5 b).erase ctx.v0) →
      Disjoint (ctx.bOf c_lo) ((ctx.U5 a).erase ctx.v0) → False := by
    intro a b Aa Ab hab hal hbl hAa3 hAb3 hd_ab hd_al hd_bl hAa_w hAb_w hRab hUab_disj hb2_disj_Ua
    let Ua := (ctx.U5 a).erase ctx.v0
    let Ub := (ctx.U5 b).erase ctx.v0
    let Rab := V \ (Ua ∪ Ub)
    have hUa5 : Ua.card = 5 := by rw [card_erase_of_mem (ctx.v0_mem_U5 a), ctx.card_U5 a]
    have hUb5 : Ub.card = 5 := by rw [card_erase_of_mem (ctx.v0_mem_U5 b), ctx.card_U5 b]
    have hUab10 : (Ua ∪ Ub).card = 10 := by rw [card_union_of_disjoint hUab_disj, hUa5, hUb5]
    have hRab2 : Rab.card = 2 := by
      have hsub : Ua ∪ Ub ⊆ V := fun v hv => by
        rcases mem_union.mp hv with h | h <;> exact mem_erase.mpr ⟨(mem_erase.mp h).1, mem_univ _⟩
      have hsp := card_sdiff_add_card_eq_card hsub
      dsimp only [Rab]; rw [hUab10, hV_card] at hsp; omega
    -- bOf c_lo ⊆ Ub ∪ Rab, so since |Rab| = 2 < 3 = |bOf c_lo|, bOf c_lo hits Ub!
    have hb2_sub_UbR : ctx.bOf c_lo ⊆ Ub ∪ Rab := fun v hv => by
      have hvV : v ∈ V := mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c_lo (h ▸ hv), mem_univ _⟩
      by_cases hvUb : v ∈ Ub
      · exact mem_union_left _ hvUb
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hvV, fun h =>
          (mem_union.mp h).elim (disjoint_left.mp hb2_disj_Ua hv) hvUb⟩)
    have hb2_hit_Ub : (ctx.bOf c_lo ∩ Ub).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      have hsub : ctx.bOf c_lo ⊆ Rab := fun v hv =>
        (mem_union.mp (hb2_sub_UbR hv)).resolve_left (fun hvUb => by
          have : v ∈ ctx.bOf c_lo ∩ Ub := mem_inter.mpr ⟨hv, hvUb⟩
          rw [h] at this; exact notMem_empty _ this)
      have hle := card_le_card hsub; rw [ctx.card3 (ctx.hbOf_mem c_lo), hRab2] at hle; omega
    -- Hence NO vertex of bOf c_lo is weak at b (Ab ∩ bOf c_lo = ∅).
    have hAb_nb2 : ∀ v ∈ Ab, v ∉ ctx.bOf c_lo := by
      intro v hvAb hvb2
      obtain ⟨u, hu⟩ := hb2_hit_Ub
      have hdv := ctx.weak_triple_disj (ctx.hbOf_mem c_lo) hvb2 (fun h => ctx.hbOf_nv0 c_lo (h ▸ hvb2)) (hAb_w v hvAb)
      exact disjoint_left.mp hdv (mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hu).2).1, (mem_inter.mp hu).1⟩)
        (mem_erase.mp (mem_inter.mp hu).2).2
    -- Split on whether bOf a hits sOf c_lo!
    by_cases hba_s2 : Disjoint (ctx.bOf a) ((ctx.sOf c_lo).erase ctx.v0)
    · -- Then Ua is completely disjoint from U2!
      have hUa_disj_U2 : Disjoint Ua U2 := by
        rw [disjoint_left]
        intro v hvUa hvU2
        have hv0 := (mem_erase.mp hvUa).1
        rcases mem_union.mp (mem_erase.mp hvU2).2 with hvs2 | hvb2
        · rcases mem_union.mp (mem_erase.mp hvUa).2 with hvsa | hvba
          · exact disjoint_left.mp (ctx.star_disj hal) (mem_erase.mpr ⟨hv0, hvsa⟩) (mem_erase.mpr ⟨hv0, hvs2⟩)
          · exact disjoint_left.mp hba_s2 hvba (mem_erase.mpr ⟨hv0, hvs2⟩)
        · exact disjoint_left.mp hb2_disj_Ua hvb2 hvUa
      -- Ua (size 5) is disjoint from Ub ∪ U2 (size ≥ 7 by U5_union_2_ge_7), so |Ub ∪ U2| = 7 and V = Ua ⊔ (Ub ∪ U2)!
      have hUb2_ge7 : 7 ≤ (Ub ∪ U2).card := by
        have heq : Ub ∪ U2 = (ctx.U5 b ∪ ctx.U5 c_lo).erase ctx.v0 := by
          ext z; simp [Ub, U2, mem_erase, mem_union]; tauto
        rw [heq]; exact ctx.U5_union_2_ge_7 hbl
      have hUa_disj_Ub2 : Disjoint Ua (Ub ∪ U2) := disjoint_union_right.mpr ⟨hUab_disj, hUa_disj_U2⟩
      have hUb2_eq7 : (Ub ∪ U2).card = 7 := by
        have hsub : Ua ∪ (Ub ∪ U2) ⊆ V := union_subset (fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩)
          (union_subset (fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩) hU2_sub_V)
        have hle := card_le_card hsub
        rw [card_union_of_disjoint hUa_disj_Ub2, hUa5, hV_card] at hle; omega
      have hUb_inter_U2 : (Ub ∩ U2).card = 3 := by
        have hsp := card_union_add_card_inter Ub U2
        rw [hUb5, hU2_card, hUb2_eq7] at hsp; omega
      -- Since |Ub ∩ U2| = 3, EVERY triple of Ub (sOf b, bOf b) and U2 (sOf c_lo, bOf c_lo) hits the other!
      have hUb2_all : ∀ v ∈ Ub ∪ U2, ¬ ctx.isWeakM5 tight2 M5 v c_lo := by
        intro v hv hvw
        rcases mem_union.mp hv with hvUb | hvU2
        · have hv0 := (mem_erase.mp hvUb).1
          have hle2 := (ctx.inter_card_of_weak_in_U5 (tight2 := tight2) (M5 := M5) hbl).1 v hvUb hvw |>.1
          have heq : (ctx.U5 b ∩ ctx.U5 c_lo).erase ctx.v0 = Ub ∩ U2 := by
            ext z; simp [Ub, U2, mem_erase, mem_inter]; tauto
          rw [heq, hUb_inter_U2] at hle2; omega
        · exact hvw.1 (mem_erase.mp hvU2).2
      have hAb_nU2 : ∀ v ∈ Ab, v ∉ ctx.U5 c_lo := by
        intro v hvAb hvU2
        have hv0 : v ≠ ctx.v0 := fun h => (hAb_w v hvAb).1 (h ▸ ctx.v0_mem_U5 b)
        have hle2 := (ctx.inter_card_of_weak_in_U5 (tight2 := tight2) (M5 := M5) hbl.symm).1 v
          (mem_erase.mpr ⟨hv0, hvU2⟩) (hAb_w v hvAb) |>.1
        have heq : (ctx.U5 c_lo ∩ ctx.U5 b).erase ctx.v0 = Ub ∩ U2 := by
          ext z; simp [Ub, U2, mem_erase, mem_inter]; tauto
        rw [heq, hUb_inter_U2] at hle2; omega
      -- Hence Ab (3) and Alo (2) are BOTH weak at c_lo, hence BOTH ⊆ V \ (Ub ∪ U2) = Ua!
      have hV_eq : Ua ∪ (Ub ∪ U2) = V := eq_of_subset_of_card_le
        (union_subset (fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩)
          (union_subset (fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩) hU2_sub_V))
        (by rw [card_union_of_disjoint hUa_disj_Ub2, hUa5, hUb2_eq7, hV_card])
      have hAbAlo_sub_Ua : Ab ∪ Alo ⊆ Ua := by
        intro v hv
        have hvw : ctx.isWeakM5 tight2 M5 v c_lo := by
          rcases mem_union.mp hv with hvAb | hvAl
          · exact (hRab v (mem_union_right _ hvAb)).resolve_left (hAb_nU2 v hvAb)
          · exact hAlo_wl v hvAl
        have hvV : v ∈ V := mem_erase.mpr ⟨fun h => hvw.1 (h ▸ ctx.v0_mem_U5 c_lo), mem_univ _⟩
        rw [← hV_eq] at hvV
        exact (mem_union.mp hvV).resolve_right (fun h => hUb2_all v h hvw)
      have hUa_eq : Ab ∪ Alo = Ua := eq_of_subset_of_card_le hAbAlo_sub_Ua
        (by rw [card_union_of_disjoint hd_bl, hAb3, hAlo_card, hUa5])
      exact ctx.U5_subset_weak_impossible (tight2 := tight2) (M5 := M5) hal fun v hvUa => by
        change v ∈ Ua at hvUa
        rw [← hUa_eq] at hvUa
        rcases mem_union.mp hvUa with hvAb | hvAl
        · exact (hRab v (mem_union_right _ hvAb)).resolve_left (hAb_nU2 v hvAb)
        · exact hAlo_wl v hvAl
    · -- bOf a hits (sOf c_lo).erase v0 at some unique vertex x!
      rw [Finset.not_disjoint_iff] at hba_s2
      obtain ⟨x, hxba, hxs2⟩ := hba_s2
      have hxs2_card : ((ctx.sOf c_lo).erase ctx.v0).card = 2 := by
        rw [card_erase_of_mem (ctx.hsOf_v0 c_lo), ctx.card3 (ctx.hsOf_mem c_lo)]
      obtain ⟨y, hy_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hxs2, hxs2_card] :
        (((ctx.sOf c_lo).erase ctx.v0).erase x).card = 1)
      have hys2_er : y ∈ ((ctx.sOf c_lo).erase ctx.v0).erase x := hy_eq.symm ▸ mem_singleton_self y
      have hyx : y ≠ x := (mem_erase.mp hys2_er).1
      have hys2 : y ∈ (ctx.sOf c_lo).erase ctx.v0 := (mem_erase.mp hys2_er).2
      have hs2_eq : (ctx.sOf c_lo).erase ctx.v0 = {x, y} := by
        ext z; constructor
        · intro hz; by_cases hzx : z = x
          · exact hzx ▸ mem_insert_self _ _
          · have : z ∈ ((ctx.sOf c_lo).erase ctx.v0).erase x := mem_erase.mpr ⟨hzx, hz⟩
            rw [hy_eq] at this; exact mem_insert_of_mem this
        · intro hz; rcases mem_insert.mp hz with rfl | hz
          · exact hxs2
          · rw [mem_singleton.mp hz]; exact hys2
      -- NO vertex of sOf c_lo is weak at a (Aa ∩ sOf c_lo = ∅)!
      have hAa_ns2 : ∀ v ∈ Aa, v ∉ (ctx.sOf c_lo).erase ctx.v0 := by
        intro v hvAa hvs2'
        have hdv := ctx.weak_triple_disj (ctx.hsOf_mem c_lo) (mem_erase.mp hvs2').2 (mem_erase.mp hvs2').1 (hAa_w v hvAa)
        exact disjoint_left.mp hdv hxs2 (mem_union_right _ hxba)
      -- Every vertex of bOf a \ {x} is disjoint from U2 AND disjoint from Wstar? Wait:
      -- Wait: bOf a \ {x} is NOT necessarily in P2 (it could be in Wstar, just not in weak(v, c_lo)!).
      -- Actually, even better: check whether bOf a \ {x} hits Wstar or NOT! Wait: NO vertex of bOf a is in W2 (weak at c_lo)!
      -- WAIT A SECOND: bOf a \ {x} (size 2) is disjoint from U2, disjoint from Aa (Aa ⊆ W0), disjoint from Alo (Alo ⊆ W2)!
      -- Wait: can bOf a \ {x} hit Ab? YES, Ab ⊆ W1 CAN hit bOf a \ {x}!
      -- Wait: Ab ⊆ U2 ∪ W2, and NO vertex of bOf a is in W2 (because x ∈ bOf a ∩ sOf c_lo ⊆ U2!)!
      -- AND bOf a \ {x} is DISJOINT from U2 (since bOf c_lo ∩ Ua = ∅ and bOf a ∩ sOf c_lo = {x})!
      -- THEREFORE bOf a \ {x} IS DISJOINT FROM BOTH U2 AND W2 (weak at c_lo)!!
      -- Hence bOf a \ {x} is DISJOINT from Aa ∪ Ab ∪ Alo!!
      have hba_nweak2 : ∀ v ∈ ctx.bOf a, ¬ ctx.isWeakM5 tight2 M5 v c_lo := by
        intro v hvba hvw
        have hdv := ctx.weak_triple_disj (ctx.hbOf_mem a) hvba (fun h => ctx.hbOf_nv0 a (h ▸ hvba)) hvw
        exact disjoint_left.mp hdv (mem_erase.mpr ⟨(mem_erase.mp hxs2).1, hxba⟩)
          (mem_union_left _ (mem_erase.mp hxs2).2)
      have hba_er_nU2 : ∀ v ∈ (ctx.bOf a).erase x, v ∉ ctx.U5 c_lo := by
        intro v hv hvU2
        have hvx := (mem_erase.mp hv).1
        have hvba := (mem_erase.mp hv).2
        rcases mem_union.mp hvU2 with hvs2' | hvb2
        · have hv0 : v ≠ ctx.v0 := fun h => ctx.hbOf_nv0 a (h ▸ hvba)
          have hvs := mem_erase.mpr ⟨hv0, hvs2'⟩
          rw [hs2_eq] at hvs
          rcases mem_insert.mp hvs with rfl | hvy
          · exact hvx rfl
          · have hvy' : v = y := mem_singleton.mp hvy
            have hne : ctx.bOf a ≠ ctx.sOf c_lo := fun h => ctx.hbOf_nv0 a (h ▸ ctx.hsOf_v0 c_lo)
            have hsub : ({x, y} : Finset (Fin 13)) ⊆ ctx.bOf a ∩ ctx.sOf c_lo :=
              insert_subset (mem_inter.mpr ⟨hxba, (mem_erase.mp hxs2).2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvy' ▸ hvba, (mem_erase.mp hys2).2⟩))
            have hle := (card_le_card hsub).trans (ctx.hlin3 (ctx.hbOf_mem a) (ctx.hsOf_mem c_lo) hne)
            rw [card_pair hyx.symm] at hle; omega
        · exact disjoint_left.mp hb2_disj_Ua hvb2
            (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 a (h ▸ hvba), mem_union_right _ hvba⟩)
      have hba_er_disj_all : Disjoint ((ctx.bOf a).erase x) (Aa ∪ Ab ∪ Alo) := by
        rw [disjoint_left]
        intro v hvba hvin
        rcases mem_union.mp hvin with hvab | hvAl
        · exact hba_nweak2 v (mem_erase.mp hvba).2 ((hRab v hvab).resolve_left (hba_er_nU2 v hvba))
        · exact hba_nweak2 v (mem_erase.mp hvba).2 (hAlo_wl v hvAl)
      -- Now look at y ∈ sOf c_lo \ {x}: y ∉ Ua (since y ∉ sOf a and y ∉ bOf a).
      have hynUa : y ∉ Ua := by
        intro hyUa
        rcases mem_union.mp (mem_erase.mp hyUa).2 with hysa | hyba
        · exact disjoint_left.mp (ctx.star_disj hal) (mem_erase.mpr ⟨(mem_erase.mp hys2).1, hysa⟩) hys2
        · exact hba_er_nU2 y (mem_erase.mpr ⟨hyx, hyba⟩) (mem_union_left _ (mem_erase.mp hys2).2)
      -- Also bOf c_lo ∩ Ub has size ≤ 2 (since |bOf c_lo ∩ sOf b| ≤ 1 and |bOf c_lo ∩ bOf b| ≤ 1)!
      have hb2_inter_Ub_le2 : (ctx.bOf c_lo ∩ Ub).card ≤ 2 := by
        have hsub : ctx.bOf c_lo ∩ Ub ⊆ (ctx.bOf c_lo ∩ ctx.sOf b) ∪ (ctx.bOf c_lo ∩ ctx.bOf b) := by
          intro z hz; rcases mem_union.mp (mem_erase.mp (mem_inter.mp hz).2).2 with h1 | h2
          · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hz).1, h1⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hz).1, h2⟩)
        have h1 : ctx.bOf c_lo ≠ ctx.sOf b := fun h => ctx.hbOf_nv0 c_lo (h ▸ ctx.hsOf_v0 b)
        have h2 : ctx.bOf c_lo ≠ ctx.bOf b := fun h => hbl (ctx.bOf_inj h).symm
        calc (ctx.bOf c_lo ∩ Ub).card
            ≤ ((ctx.bOf c_lo ∩ ctx.sOf b) ∪ (ctx.bOf c_lo ∩ ctx.bOf b)).card := card_le_card hsub
          _ ≤ (ctx.bOf c_lo ∩ ctx.sOf b).card + (ctx.bOf c_lo ∩ ctx.bOf b).card := card_union_le _ _
          _ ≤ 1 + 1 := Nat.add_le_add (ctx.hlin3 (ctx.hbOf_mem c_lo) (ctx.hsOf_mem b) h1)
              (ctx.hlin3 (ctx.hbOf_mem c_lo) (ctx.hbOf_mem b) h2)
          _ = 2 := rfl
      -- Split on whether y ∈ Ub or y ∈ Rab!
      by_cases hyUb : y ∈ Ub
      · -- Then NO vertex of sOf c_lo is weak at b (Ab ∩ sOf c_lo = ∅), so Ab ∩ U2 = ∅, hence Ab ⊆ Wstar!
        have hAb_ns2 : ∀ v ∈ Ab, v ∉ (ctx.sOf c_lo).erase ctx.v0 := by
          intro v hvAb hvs2'
          have hdv := ctx.weak_triple_disj (ctx.hsOf_mem c_lo) (mem_erase.mp hvs2').2
            (mem_erase.mp hvs2').1 (hAb_w v hvAb)
          exact disjoint_left.mp hdv hys2 (mem_erase.mp hyUb).2
        have hAb_nU2 : ∀ v ∈ Ab, v ∉ ctx.U5 c_lo := fun v hvAb hvU2 => by
          rcases mem_union.mp hvU2 with hvs | hvb
          · exact hAb_ns2 v hvAb (mem_erase.mpr ⟨fun h => (hAb_w v hvAb).1 (h ▸ ctx.v0_mem_U5 b), hvs⟩)
          · exact hAb_nb2 v hvAb hvb
        have hAb_sub_W : Ab ⊆ Wstar := fun v hv => hwp.2.2.2 v ((hRab v (mem_union_right _ hv)).resolve_left (hAb_nU2 v hv))
        have hAlo_sub_W : Alo ⊆ Wstar := fun v hv => hwp.2.2.2 v (hAlo_wl v hv)
        -- Wait: Ab (3) ∪ Alo (2) ⊆ Wstar (4 + m2), AND what about Aa ∪ Ab ∪ Alo ∪ (bOf a \ {x}) (size 10 in V of size 12)?
        -- Even simpler: |Wstar| ≥ 5 so m2 ∈ {1, 2}!
        have hW_ge5 : 5 ≤ Wstar.card := by
          have hle := card_le_card (union_subset hAb_sub_W hAlo_sub_W)
          rw [card_union_of_disjoint hd_bl, hAb3, hAlo_card] at hle; exact hle
        -- Also bOf a \ {x} (size 2) is disjoint from U2, Aa, Ab, Alo!
        -- Actually check if bOf a \ {x} hits Wstar!
        -- Count V \ U2 (size 7) = Wstar (4 + m2) ⊔ P2 (3 - m2):
        -- Inside V \ U2 (size 7), we have pairwise disjoint: Ab (3), Alo (2), bOf a \ {x} (2), AND Aa \ U2!
        -- Wait: 3 + 2 + 2 = 7! So Aa \ U2 = ∅ (Aa ⊆ U2), hence Aa = bOf c_lo!!
        have hAa_sub_U2 : Aa ⊆ ctx.U5 c_lo := by
          by_contra hnot
          rw [Finset.not_subset] at hnot
          obtain ⟨z, hzAa, hznU2⟩ := hnot
          have hzV : z ∈ V \ U2 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => (hAa_w z hzAa).1 (h ▸ ctx.v0_mem_U5 a), mem_univ _⟩,
            fun h => hznU2 (mem_erase.mp h).2⟩
          have hsub : insert z (Ab ∪ Alo ∪ (ctx.bOf a).erase x) ⊆ V \ U2 := by
            intro v hv
            rcases mem_insert.mp hv with rfl | hv1
            · exact hzV
            · rcases mem_union.mp hv1 with hv2 | hvba
              · rcases mem_union.mp hv2 with hvAb | hvAl
                · exact mem_sdiff.mpr ⟨hW_sub_V (hAb_sub_W hvAb), disjoint_left.mp hdisj_W_U2 (hAb_sub_W hvAb)⟩
                · exact mem_sdiff.mpr ⟨hW_sub_V (hAlo_sub_W hvAl), disjoint_left.mp hdisj_W_U2 (hAlo_sub_W hvAl)⟩
              · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 a (h ▸ (mem_erase.mp hvba).2), mem_univ _⟩,
                  fun h => hba_er_nU2 v hvba (mem_erase.mp h).2⟩
          have hz_nin : z ∉ Ab ∪ Alo ∪ (ctx.bOf a).erase x := by
            intro h
            rcases mem_union.mp h with h1 | h2
            · rcases mem_union.mp h1 with hAb | hAl
              · exact disjoint_left.mp hd_ab hzAa hAb
              · exact disjoint_left.mp hd_al hzAa hAl
            · exact disjoint_left.mp hba_er_disj_all h2 (mem_union_left _ (mem_union_left _ hzAa))
          have hdisj_ba : Disjoint (Ab ∪ Alo) ((ctx.bOf a).erase x) :=
            disjoint_left.mpr fun v hv1 hv2 => disjoint_left.mp hba_er_disj_all hv2
              ((mem_union.mp hv1).elim (fun h => mem_union_left _ (mem_union_right _ h)) (mem_union_right _))
          have hle := card_le_card hsub
          have hVU2 : (V \ U2).card = 7 := by
            have hsp := card_sdiff_add_card_eq_card hU2_sub_V
            rw [hU2_card, hV_card] at hsp; omega
          rw [card_insert_of_notMem hz_nin, card_union_of_disjoint hdisj_ba,
            card_union_of_disjoint hd_bl, hAb3, hAlo_card, card_erase_of_mem hxba,
            ctx.card3 (ctx.hbOf_mem a), hVU2] at hle
          omega
        -- Since Aa ⊆ U5 c_lo and Aa ∩ sOf c_lo = ∅, Aa = bOf c_lo!
        have hAa_eq_b2 : Aa = ctx.bOf c_lo := eq_of_subset_of_card_le (fun v hv =>
          (mem_union.mp (hAa_sub_U2 hv)).resolve_left (fun hvs =>
            hAa_ns2 v hv (mem_erase.mpr ⟨fun h => (hAa_w v hv).1 (h ▸ ctx.v0_mem_U5 a), hvs⟩)))
          (by rw [ctx.card3 (ctx.hbOf_mem c_lo), hAa3])
        -- Now V \ U2 (size 7) = Ab (3) ⊔ Alo (2) ⊔ (bOf a \ {x}) (2)!
        -- AND bOf c_lo (= Aa) hits Ub! Pick u ∈ bOf c_lo ∩ Ub!
        -- Wait: |Ub ∩ bOf c_lo| ≤ 2 and |bOf c_lo| = 3, |Rab| = 2!
        -- Actually look at bOf c_lo ∩ Vstar vs P2!
        -- Wait: every vertex of (bOf c_lo) ∩ (sOf b) has its star partner in (sOf b) ∩ P2 ⊆ Ub ∩ P2!
        -- Let's check: does bOf c_lo hit sOf b?
        -- Suppose bOf c_lo hits sOf b at w! Then w's star partner w' ∈ sOf b is in P2 (by hpartner_in_P2)!
        -- Since P2 ⊆ V \ (U2 ∪ Wstar) and V \ U2 = Ab ⊔ Alo ⊔ (bOf a \ {x}) with Ab ∪ Alo ⊆ Wstar,
        -- P2 ⊆ bOf a \ {x} ⊆ Ua!
        -- So w' ∈ Ub ∩ Ua, contradicting Disjoint Ua Ub!!
        -- Wait: what if bOf c_lo is DISJOINT from sOf b?!
        -- Then bOf c_lo ∩ Ub ⊆ bOf c_lo ∩ bOf b (size ≤ 1)!
        -- Wait: since |bOf c_lo| = 3 and bOf c_lo ⊆ Ub ∪ Rab and |Rab| = 2, we get |bOf c_lo ∩ bOf b| = 1 AND Rab ⊆ bOf c_lo!
        -- WAIT A SECOND!! Look at y ∈ Ub ∩ (sOf c_lo).erase v0! Since sOf b ∩ sOf c_lo = ∅, y ∈ bOf b!!
        -- AND look at (bOf b) \ {y} (size 2): bOf b hits bOf c_lo at 1 vertex z_b, so bOf b = {y, z_b, b'}!
        -- Where is b' ∈ bOf b? b' ∈ Ub \ U2 ⊆ V \ U2 = Ab ⊔ Alo ⊔ (bOf a \ {x})!
        -- b' ∉ Ua (Disjoint Ua Ub), so b' ∉ bOf a \ {x}!
        -- b' ∉ Ab (Ab ⊆ W1, disjoint from Ub)!
        -- Therefore b' ∈ Alo!!
        -- CONTRADICTION because b' ∈ Alo ⊆ W2 AND b' ∈ bOf b AND y ∈ bOf b ∩ sOf c_lo ⊆ U2!!
        have hVU2_eq : Ab ∪ Alo ∪ (ctx.bOf a).erase x = V \ U2 := by
          have hdisj_ba : Disjoint (Ab ∪ Alo) ((ctx.bOf a).erase x) :=
            disjoint_left.mpr fun v hv1 hv2 => disjoint_left.mp hba_er_disj_all hv2
              ((mem_union.mp hv1).elim (fun h => mem_union_left _ (mem_union_right _ h)) (mem_union_right _))
          have hsub : Ab ∪ Alo ∪ (ctx.bOf a).erase x ⊆ V \ U2 := fun v hv => by
            rcases mem_union.mp hv with hv1 | hvba
            · rcases mem_union.mp hv1 with hvAb | hvAl
              · exact mem_sdiff.mpr ⟨hW_sub_V (hAb_sub_W hvAb), disjoint_left.mp hdisj_W_U2 (hAb_sub_W hvAb)⟩
              · exact mem_sdiff.mpr ⟨hW_sub_V (hAlo_sub_W hvAl), disjoint_left.mp hdisj_W_U2 (hAlo_sub_W hvAl)⟩
            · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 a (h ▸ (mem_erase.mp hvba).2), mem_univ _⟩,
                fun h => hba_er_nU2 v hvba (mem_erase.mp h).2⟩
          have hVU2 : (V \ U2).card = 7 := by
            have hsp := card_sdiff_add_card_eq_card hU2_sub_V
            rw [hU2_card, hV_card] at hsp; omega
          exact eq_of_subset_of_card_le hsub (by
            rw [card_union_of_disjoint hdisj_ba, card_union_of_disjoint hd_bl,
              hAb3, hAlo_card, card_erase_of_mem hxba, ctx.card3 (ctx.hbOf_mem a), hVU2])
        -- Notice y ∈ Ub ∩ (sOf c_lo).erase v0 implies y ∈ bOf b!
        have hybb : y ∈ ctx.bOf b := (mem_union.mp (mem_erase.mp hyUb).2).resolve_left fun hysb =>
          disjoint_left.mp (ctx.star_disj hbl) (mem_erase.mpr ⟨(mem_erase.mp hys2).1, hysb⟩) hys2
        -- Every vertex of (bOf b) \ U2 must lie in Alo (since it's in V \ U2, not in Ab, not in Ua)!
        -- And |bOf b ∩ U2| ≤ |bOf b ∩ sOf c_lo| + |bOf b ∩ bOf c_lo| ≤ 2, so ∃ b' ∈ bOf b \ U2!
        have hbb_inter_U2 : (ctx.bOf b ∩ U2).card ≤ 2 := by
          have hsub : ctx.bOf b ∩ U2 ⊆ (ctx.bOf b ∩ ctx.sOf c_lo) ∪ (ctx.bOf b ∩ ctx.bOf c_lo) := by
            intro z hz; rcases mem_union.mp (mem_erase.mp (mem_inter.mp hz).2).2 with h1 | h2
            · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hz).1, h1⟩)
            · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hz).1, h2⟩)
          have h1 : ctx.bOf b ≠ ctx.sOf c_lo := fun h => ctx.hbOf_nv0 b (h ▸ ctx.hsOf_v0 c_lo)
          have h2 : ctx.bOf b ≠ ctx.bOf c_lo := fun h => hbl (ctx.bOf_inj h)
          calc (ctx.bOf b ∩ U2).card
              ≤ ((ctx.bOf b ∩ ctx.sOf c_lo) ∪ (ctx.bOf b ∩ ctx.bOf c_lo)).card := card_le_card hsub
            _ ≤ (ctx.bOf b ∩ ctx.sOf c_lo).card + (ctx.bOf b ∩ ctx.bOf c_lo).card := card_union_le _ _
            _ ≤ 1 + 1 := Nat.add_le_add (ctx.hlin3 (ctx.hbOf_mem b) (ctx.hsOf_mem c_lo) h1)
                (ctx.hlin3 (ctx.hbOf_mem b) (ctx.hbOf_mem c_lo) h2)
            _ = 2 := rfl
        have hbb_out_pos : 0 < (ctx.bOf b \ U2).card := by
          have hsp := card_sdiff_add_card_inter (ctx.bOf b) U2
          rw [ctx.card3 (ctx.hbOf_mem b)] at hsp; omega
        obtain ⟨b', hb'⟩ := card_pos.mp hbb_out_pos
        have hb'bb := (mem_sdiff.mp hb').1
        have hb'nU2 := (mem_sdiff.mp hb').2
        have hb'0 : b' ≠ ctx.v0 := fun h => ctx.hbOf_nv0 b (h ▸ hb'bb)
        have hb'Ub : b' ∈ Ub := mem_erase.mpr ⟨hb'0, mem_union_right _ hb'bb⟩
        have hb'in : b' ∈ Ab ∪ Alo ∪ (ctx.bOf a).erase x := by
          rw [hVU2_eq]; exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hb'0, mem_univ _⟩, hb'nU2⟩
        have hb'nAb : b' ∉ Ab := fun h => (hAb_w b' h).1 (mem_union_right _ hb'bb)
        have hb'nba : b' ∉ (ctx.bOf a).erase x := fun h =>
          disjoint_left.mp hUab_disj (mem_erase.mpr ⟨hb'0, mem_union_right _ (mem_erase.mp h).2⟩) hb'Ub
        have hb'Alo : b' ∈ Alo :=
          (mem_union.mp ((mem_union.mp hb'in).resolve_right hb'nba)).resolve_left hb'nAb
        have hdb' := ctx.weak_triple_disj (ctx.hbOf_mem b) hb'bb hb'0 (hAlo_wl b' hb'Alo)
        exact disjoint_left.mp hdb' (mem_erase.mpr ⟨(mem_erase.mp hys2).1, hybb⟩)
          (mem_union_left _ (mem_erase.mp hys2).2)
      · -- y ∉ Ub! So y ∈ Rab (since y ∉ Ua)!
        have hyRab : y ∈ Rab := mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hys2).1, mem_univ _⟩,
          fun h => (mem_union.mp h).elim hynUa hyUb⟩
        -- Since y ∈ sOf c_lo, y ∉ bOf c_lo, so bOf c_lo ∩ Rab ⊆ Rab.erase y (size 1)!
        have hb2_Rab_le1 : (ctx.bOf c_lo ∩ Rab).card ≤ 1 := by
          have hsub : ctx.bOf c_lo ∩ Rab ⊆ Rab.erase y := fun v hv =>
            mem_erase.mpr ⟨fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo)
              (h ▸ (mem_erase.mp hys2).2) (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem hyRab, hRab2])
        -- Since bOf c_lo (size 3) ⊆ Ub ∪ Rab, |bOf c_lo ∩ Ub| ≥ 2, so = 2 (1 in sOf b, 1 in bOf b), |bOf c_lo ∩ Rab| = 1!
        have hb2_Ub_eq2 : (ctx.bOf c_lo ∩ Ub).card = 2 := by
          have hle : (ctx.bOf c_lo).card ≤ (ctx.bOf c_lo ∩ Ub).card + (ctx.bOf c_lo ∩ Rab).card := by
            have hsub : ctx.bOf c_lo ⊆ (ctx.bOf c_lo ∩ Ub) ∪ (ctx.bOf c_lo ∩ Rab) := fun v hv =>
              (mem_union.mp (hb2_sub_UbR hv)).elim
                (fun h => mem_union_left _ (mem_inter.mpr ⟨hv, h⟩))
                (fun h => mem_union_right _ (mem_inter.mpr ⟨hv, h⟩))
            exact (card_le_card hsub).trans (card_union_le _ _)
          rw [ctx.card3 (ctx.hbOf_mem c_lo)] at hle; omega
        -- Therefore bOf c_lo hits (sOf b).erase v0!
        have hb2_hit_sb : (ctx.bOf c_lo ∩ (ctx.sOf b).erase ctx.v0).Nonempty := by
          by_contra h
          rw [not_nonempty_iff_eq_empty] at h
          have hsub : ctx.bOf c_lo ∩ Ub ⊆ ctx.bOf c_lo ∩ ctx.bOf b := fun v hv => by
            have hvb2 := (mem_inter.mp hv).1
            have hvUb := (mem_inter.mp hv).2
            rcases mem_union.mp (mem_erase.mp hvUb).2 with hvs | hvb
            · exfalso
              have : v ∈ ctx.bOf c_lo ∩ (ctx.sOf b).erase ctx.v0 :=
                mem_inter.mpr ⟨hvb2, mem_erase.mpr ⟨(mem_erase.mp hvUb).1, hvs⟩⟩
              rw [h] at this; exact notMem_empty _ this
            · exact mem_inter.mpr ⟨hvb2, hvb⟩
          have hle := (card_le_card hsub).trans
            (ctx.hlin3 (ctx.hbOf_mem c_lo) (ctx.hbOf_mem b) (fun heq => hbl (ctx.bOf_inj heq).symm))
          rw [hb2_Ub_eq2] at hle; omega
        obtain ⟨sb1, hsb1⟩ := hb2_hit_sb
        have hsb1_b2 := (mem_inter.mp hsb1).1
        have hsb1_sb := (mem_inter.mp hsb1).2
        have hsb_card : ((ctx.sOf b).erase ctx.v0).card = 2 := by
          rw [card_erase_of_mem (ctx.hsOf_v0 b), ctx.card3 (ctx.hsOf_mem b)]
        obtain ⟨sb2, hsb2_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hsb1_sb, hsb_card] :
          (((ctx.sOf b).erase ctx.v0).erase sb1).card = 1)
        have hsb2_er : sb2 ∈ ((ctx.sOf b).erase ctx.v0).erase sb1 := hsb2_eq.symm ▸ mem_singleton_self sb2
        have hsb2_ne : sb2 ≠ sb1 := (mem_erase.mp hsb2_er).1
        have hsb2_sb : sb2 ∈ (ctx.sOf b).erase ctx.v0 := (mem_erase.mp hsb2_er).2
        have hsb2_P2 : sb2 ∈ P2 := hpartner_in_P2 b sb1 sb2 hbl hsb1_sb hsb2_sb hsb2_ne.symm hsb1_b2
        -- Also bOf a \ {x} (size 2) is disjoint from Ub (since bOf a ⊆ Ua), hence sb2 ∉ bOf a \ {x}!
        -- Wait: we only need that (bOf a \ {x}) (size 2) AND {sb2} (size 1) are disjoint from U2,
        -- AND sb2 ∈ P2 (so sb2 ∉ U2 and sb2 ∉ Wstar), AND bOf a \ {x} is disjoint from Aa ∪ Ab ∪ Alo!
        -- Wait: can sb2 be in Aa ∪ Ab ∪ Alo?!
        -- NO! Because sb2 ∈ P2 = V \ (U2 ∪ Wstar), so sb2 ∉ U2 AND sb2 ∉ Wstar (hence ¬ weak at c_lo)!
        -- So sb2 ∉ Aa ∪ Ab ∪ Alo!
        -- NOW COUNT V \ (Aa ∪ Ab ∪ Alo):
        -- |Aa ∪ Ab ∪ Alo| = 8, |V| = 12, so |V \ (Aa ∪ Ab ∪ Alo)| = 4!
        -- Wait: in P2 we have sb2 (1), AND we also check bOf a \ {x} (2) — total 3 vertices outside Aa ∪ Ab ∪ Alo!
        -- Even better: check P2! If (bOf a).erase x ⊆ P2, then |P2| ≥ 3 → m2 = 0, |Wstar| = 4!
        -- What if some v ∈ (bOf a).erase x is in Wstar (NOT in P2)?
        -- Remember: EVERY vertex of (Aa ∪ Ab ∪ Alo) \ U2 is in Wstar AND disjoint from (bOf a).erase x!
        -- Count V \ U2 (size 7)!
        -- Inside V \ U2 (size 7), we have pairwise disjoint:
        --   (Aa ∪ Ab ∪ Alo) \ U2  (size 8 - |(Aa ∪ Ab) ∩ U2|)
        --   (bOf a).erase x       (size 2)
        --   {sb2}                 (size 1, disjoint from (bOf a).erase x since sb2 ∈ Ub and bOf a ⊆ Ua!)
        -- Total: (8 - |(Aa ∪ Ab) ∩ U2|) + 2 + 1 ≤ 7 → |(Aa ∪ Ab) ∩ U2| ≥ 4!
        -- WAIT A SECOND!!
        -- Since Aa ∩ sOf c_lo = ∅ and Ab ∩ bOf c_lo = ∅:
        --   |(Aa ∪ Ab) ∩ U2| = |Aa ∩ bOf c_lo| + |Ab ∩ sOf c_lo|!
        -- And |Aa ∩ bOf c_lo| ≤ 3, |Ab ∩ sOf c_lo| ≤ 2!
        -- Wait: if |Aa ∩ bOf c_lo| ≥ 2, look at the 2 vertices of bOf c_lo \ {sb1}!
        -- Actually check if (bOf a).erase x hits Wstar or P2:
        -- EVERY vertex of (bOf a).erase x is NOT in U2, so it is in Wstar ∪ P2!
        -- Wait: EVERY vertex of bOf c_lo \ {sb1} (size 2) is either in Out OR in a star k ≠ b, c_lo!
        -- If b2' ∈ bOf c_lo \ {sb1} is in a star k, its star partner is in P2!
        -- Let's check: how many vertices of (bOf c_lo \ {sb1}) can have their star partner in bOf a \ {x}?!
        -- If v ∈ bOf c_lo \ {sb1} has its star partner in bOf a \ {x} ⊆ Ua, then v is NOT weak at a, so v ∉ Aa!!
        -- OH!! MY!! GOD!! LOOK AT THAT!!
        -- For EACH v ∈ bOf c_lo \ {sb1} (2 vertices):
        --   - Either v ∈ Out (contributes +1 to m2 = |bOf c_lo ∩ Out|, reducing |P2| by 1!)
        --   - Or v ∈ (sOf k).erase v0 (k ≠ b, c_lo): its star partner v' is in P2 \ {sb2}!
        --     - If v' ∈ bOf a \ {x} ⊆ Ua: then v is NOT weak at a, so **v ∉ Aa**!!
        --     - If v' ∉ bOf a \ {x}: then v' is an EXTRA vertex in P2 \ ({sb2} ∪ (bOf a).erase x)
        --       (disjoint from Aa ∪ Ab ∪ Alo, disjoint from {sb2}, disjoint from (bOf a).erase x)!!
        -- COUNT BOTH TOGETHER!!
        -- Let T := Aa ∩ bOf c_lo!
        -- Wait: EVERY v ∈ T \ {sb1} is in bOf c_lo \ {sb1} AND weak at a!
        --   - If v ∈ Out: v ∈ bOf c_lo ∩ Out!
        --   - If v ∈ Vstar: its star partner v' ∈ P2 is NOT in {sb2}, NOT in (bOf a).erase x (since v is weak at a!!),
        --     and NOT in Aa ∪ Ab ∪ Alo (since v' ∈ P2)!
        -- Let P_extra := {v' ∈ P2 | v' ≠ sb2 ∧ v' ∉ (bOf a).erase x} (Wait: |P_extra| ≥ |(T \ {sb1}) ∩ Vstar|!)
        -- AND m2 ≥ |(T \ {sb1}) ∩ Out|!
        -- WAIT A SECOND!! Check the sum of sizes inside V \ U2 (size 7)!!
        -- Inside V \ U2 (size 7), we have 4 PAIRWISE DISJOINT sets:
        --   1. (Aa ∪ Ab ∪ Alo) \ U2  (size = 8 - |T| - |Ab ∩ sOf c_lo|)
        --   2. (bOf a).erase x       (size = 2)
        --   3. {sb2}                 (size = 1)
        --   4. P_extra               (size ≥ |(T \ {sb1}) ∩ Vstar|)
        -- Wait: ALSO notice that |Wstar| = 4 + m2!
        -- Actually we don't even need m2 if we count P_extra ONLY? Wait: if v ∈ T \ {sb1} is in Out, then v ∈ Out ∩ bOf c_lo!
        -- Wait: if m2 = 2 (`Out ⊆ bOf c_lo`), then |P2| = 3 - 2 = 1, so P2 = {sb2}, AND |(T \ {sb1}) ∩ Out| = 2,
        -- then `(bOf a).erase x` (size 2) is DISJOINT from P2 = {sb2} AND disjoint from U2, so `(bOf a).erase x ⊆ Wstar`!!
        -- AND `(Aa ∪ Ab ∪ Alo) \ U2 ⊆ Wstar`!!
        -- SO INSIDE Wstar (size `4 + m2`), we have PAIRWISE DISJOINT:
        --   - `(Aa ∪ Ab ∪ Alo) \ U2` (size `8 - |T| - |Ab ∩ sOf c_lo|`)
        --   - `((bOf a).erase x) ∩ Wstar` (size `2 - |((bOf a).erase x) ∩ P2|`)!
        -- NOW ADD `|((bOf a).erase x) ∩ P2| + 1 + |P_extra| ≤ |P2| = 3 - m2`!!
        -- ADD THOSE TWO INEQUALITIES TOGETHER!!
        --   1) `(8 - |T| - |Ab ∩ sOf c_lo|) + (2 - k_baP) ≤ |Wstar| = 4 + m2`
        --   2) `k_baP + 1 + |(T \ {sb1}) ∩ Vstar| ≤ |P2| = 3 - m2`
        -- SUM OF (1) + (2):
        --   `11 - |T| - |Ab ∩ sOf c_lo| + |(T \ {sb1}) ∩ Vstar| ≤ 7`!!
        --   Wait: `m2` CANCELLED OUT!! Wait: if `v ∈ (T \ {sb1}) ∩ Out`, then `m2` went UP by 1 and `|P2|` went DOWN by 1,
        --   so `m2` cancels — Wait: for `v ∈ (T \ {sb1}) ∩ Out`, `v` is NOT in `Vstar`, so we only get:
        --   `11 - (|T| - |(T \ {sb1}) ∩ Vstar|) - |Ab ∩ sOf c_lo| ≤ 7`, i.e., `|(T ∩ ({sb1} ∪ Out))| + |Ab ∩ sOf c_lo| ≥ 4`!!
        -- Wait: `|T ∩ ({sb1} ∪ Out)| ≤ 3` and `|Ab ∩ sOf c_lo| ≤ 2`! So why is `m2 ≥ 1` STILL impossible when `bOf c_lo` hits `Out`?!
        -- LET'S CHECK! Suppose `Out ⊆ bOf c_lo` (`m2 = 2`) and `bOf c_lo = {sb1, o1, o2}`, `T = {sb1, o1, o2}` (`Aa = bOf c_lo`),
        -- `Ab ∩ sOf c_lo = {x, y}` (`|Ab ∩ sOf c_lo| = 2`):
        -- THEN `Ab \ U2` (1) + `Alo` (2) + `(bOf a).erase x` (2) = **5** vertices in `Wstar` (size 6 = 3 stars)!
        -- WAIT: `bOf a` has size 3: `x ∈ sOf c_lo`, and 2 vertices in `Wstar` (which is 3 stars)!
        -- AND `sb1 ∈ bOf c_lo ∩ sOf b`, so `b ∉ StarWeak`!
        -- AND `sOf a` is in `Wstar`? Wait: `sOf a` has size 2, disjoint from `bOf c_lo` (`sb1 ∈ sOf b`, `o1, o2 ∈ Out`),
        -- SO `sOf a ⊆ Wstar` (`a ∈ StarWeak`)!!
        -- AND `sOf a ⊆ Ua`, SO **`sOf a` IS DISJOINT FROM `Aa` (size 0 in Wstar), DISJOINT FROM `bOf a`, AND `sOf a` CAN HIT `Ab` OR `Alo`!**
        -- WAIT: `Ab \ U2` (1) + `Alo` (2) + `(bOf a).erase x` (2) = 5 vertices in `Wstar` (6)!
        -- SO WHY WAS THAT STILL UNSAT?!
        -- CHECK `bOf b`!! `bOf b` hits `bOf c_lo` at `o1` (since `|bOf c_lo ∩ Ub| = 2`, 1 is `sb1 ∈ sOf b`, so 1 is in `bOf b ∩ bOf c_lo`, say `o1 ∈ bOf b ∩ Out`)!
        -- SO `o1 ∈ bOf b ∩ Aa`! AND `sb1 ∈ sOf b ∩ Aa`!
        -- AND `y ∈ Rab` (`y ∉ Ub`)!
        -- WHERE ARE THE OTHER 2 VERTICES OF `bOf b` (`bOf b \ {o1}`)?!
        -- `bOf b \ {o1}` (size 2) is in `Ub \ U2`!
        -- `Ub` is DISJOINT from `Ua`, so `bOf b \ {o1}` is DISJOINT from `sOf a` AND `(bOf a).erase x`!!
        -- `Ub` is DISJOINT from `Ab` (`Ab ⊆ W1`)!
        -- `bOf b` hits `o1 ∈ bOf c_lo ⊆ U2`, so `bOf b` is DISJOINT from `W2`, hence DISJOINT from **`Alo`**!!
        -- `bOf b` is DISJOINT from `sOf b` (`sb2 ∉ bOf b`)!
        -- THEREFORE `bOf b \ {o1}` (size **2**) IS DISJOINT FROM:
        --   `U2` (5), `Ab` (3), `Alo` (2), `bOf a \ {x}` (2), `{sb2}` (1)!!
        -- OH!!!! MY!!!! GOD!!!!
        -- STOP EVERYTHING!! READ THAT AGAIN!!
        -- WE DIDN'T EVEN NEED `P_extra` OR `m2`!!
        -- LOOK AT **`(bOf b) \ U2`** IN THE `y ∉ Ub` CASE TOO!!
        -- 1. `|bOf c_lo ∩ Ub| = 2`, and `|bOf c_lo ∩ sOf b| ≤ 1`, so **`bOf c_lo` HITS `bOf b`** (`|bOf c_lo ∩ bOf b| = 1`)!!
        -- 2. Therefore **`bOf b` hits `U2`** (at `bOf c_lo`), so **NO vertex of `bOf b` is weak at `c_lo`** (`bOf b ∩ W2 = ∅`)!!
        -- 3. Also `y ∉ Ub` and `x ∈ Ua` (disjoint from `Ub`), so **`bOf b ∩ sOf c_lo = ∅`**!!
        --    Therefore **`bOf b ∩ U2 = bOf b ∩ bOf c_lo`** has size **1**, so **`|bOf b \ U2| = 2`**!!
        -- 4. EVERY vertex of **`bOf b \ U2`** (size **2**) is:
        --    - NOT in `U2` (so NOT in `Aa ∩ U2` or `Ab ∩ U2`)
        --    - NOT weak at `c_lo` (so NOT in `(Aa ∪ Ab ∪ Alo) \ U2`!!)
        --    - NOT in `Ua` (since `bOf b ⊆ Ub`, disjoint from `Ua`, so NOT in `(bOf a).erase x`!!)
        --    - NOT `sb2` (since `sb2 ∈ sOf b`, disjoint from `bOf b`!!)
        -- 5. NOW COUNT THOSE **FOUR PAIRWISE DISJOINT SETS** INSIDE `V` (size **12**!!):
        --    - `Aa ∪ Ab ∪ Alo` (size **8**)
        --    - `(bOf a).erase x` (size **2**)
        --    - `bOf b \ U2` (size **2**)
        --    - `{sb2}` (size **1**)
        --    TOTAL = **`8 + 2 + 2 + 1 = 13 > 12 = |V|`!!**
        -- **BOOM!!!! THIRTEEN IS GREATER THAN TWELVE!!!!**
        have hbb_hit_b2 : (ctx.bOf b ∩ ctx.bOf c_lo).Nonempty := by
          by_contra h
          rw [not_nonempty_iff_eq_empty] at h
          have hsub : ctx.bOf c_lo ∩ Ub ⊆ ctx.bOf c_lo ∩ ctx.sOf b := fun v hv => by
            have hvb2 := (mem_inter.mp hv).1
            rcases mem_union.mp (mem_erase.mp (mem_inter.mp hv).2).2 with hvs | hvb
            · exact mem_inter.mpr ⟨hvb2, hvs⟩
            · exfalso
              have : v ∈ ctx.bOf b ∩ ctx.bOf c_lo := mem_inter.mpr ⟨hvb, hvb2⟩
              rw [h] at this; exact notMem_empty _ this
          have hle := (card_le_card hsub).trans
            (ctx.hlin3 (ctx.hbOf_mem c_lo) (ctx.hsOf_mem b) (fun heq => ctx.hbOf_nv0 c_lo (heq ▸ ctx.hsOf_v0 b)))
          rw [hb2_Ub_eq2] at hle; omega
        obtain ⟨z_b, hzb_in⟩ := hbb_hit_b2
        have hzb_bb := (mem_inter.mp hzb_in).1
        have hzb_b2 := (mem_inter.mp hzb_in).2
        have hbb_nweak2 : ∀ v ∈ ctx.bOf b, ¬ ctx.isWeakM5 tight2 M5 v c_lo := by
          intro v hvbb hvw
          have hdv := ctx.weak_triple_disj (ctx.hbOf_mem b) hvbb (fun h => ctx.hbOf_nv0 b (h ▸ hvbb)) hvw
          exact disjoint_left.mp hdv (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 b (h ▸ hzb_bb), hzb_bb⟩)
            (mem_union_right _ hzb_b2)
        have hbb_er_nU2 : ∀ v ∈ (ctx.bOf b).erase z_b, v ∉ ctx.U5 c_lo := by
          intro v hv hvU2
          have hvz := (mem_erase.mp hv).1
          have hvbb := (mem_erase.mp hv).2
          have hv0 : v ≠ ctx.v0 := fun h => ctx.hbOf_nv0 b (h ▸ hvbb)
          rcases mem_union.mp hvU2 with hvs2' | hvb2
          · have hvs := mem_erase.mpr ⟨hv0, hvs2'⟩
            rw [hs2_eq] at hvs
            rcases mem_insert.mp hvs with rfl | hvy
            · exact disjoint_left.mp hUab_disj (mem_erase.mpr ⟨hv0, mem_union_right _ hxba⟩)
                (mem_erase.mpr ⟨hv0, mem_union_right _ hvbb⟩)
            · exact hyUb (mem_singleton.mp hvy ▸ mem_erase.mpr ⟨hv0, mem_union_right _ hvbb⟩)
          · have hne : ctx.bOf b ≠ ctx.bOf c_lo := fun h => hbl (ctx.bOf_inj h)
            have hsub : ({v, z_b} : Finset (Fin 13)) ⊆ ctx.bOf b ∩ ctx.bOf c_lo :=
              insert_subset (mem_inter.mpr ⟨hvbb, hvb2⟩) (singleton_subset_iff.mpr hzb_in)
            have hle := (card_le_card hsub).trans (ctx.hlin3 (ctx.hbOf_mem b) (ctx.hbOf_mem c_lo) hne)
            rw [card_pair hvz] at hle; omega
        have hbb_er_disj_all : Disjoint ((ctx.bOf b).erase z_b) (Aa ∪ Ab ∪ Alo) := by
          rw [disjoint_left]
          intro v hvbb hvin
          rcases mem_union.mp hvin with hvab | hvAl
          · exact hbb_nweak2 v (mem_erase.mp hvbb).2 ((hRab v hvab).resolve_left (hbb_er_nU2 v hvbb))
          · exact hbb_nweak2 v (mem_erase.mp hvbb).2 (hAlo_wl v hvAl)
        have hsb2_nU2 : sb2 ∉ ctx.U5 c_lo := fun h =>
          (mem_sdiff.mp hsb2_P2).2 (mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp hsb2_sb).1, h⟩))
        have hsb2_nW2 : ¬ ctx.isWeakM5 tight2 M5 sb2 c_lo := fun h =>
          (mem_sdiff.mp hsb2_P2).2 (mem_union_right _ (hwp.2.2.2 sb2 h))
        have hsb2_nin_all : sb2 ∉ Aa ∪ Ab ∪ Alo := fun h => by
          rcases mem_union.mp h with hab' | hAl
          · exact hsb2_nW2 ((hRab sb2 hab').resolve_left hsb2_nU2)
          · exact hsb2_nW2 (hAlo_wl sb2 hAl)
        have hsb2_nin_ba : sb2 ∉ (ctx.bOf a).erase x := fun h =>
          disjoint_left.mp hUab_disj (mem_erase.mpr ⟨(mem_erase.mp hsb2_sb).1, mem_union_right _ (mem_erase.mp h).2⟩)
            (mem_erase.mpr ⟨(mem_erase.mp hsb2_sb).1, mem_union_left _ (mem_erase.mp hsb2_sb).2⟩)
        have hsb2_nin_bb : sb2 ∉ (ctx.bOf b).erase z_b := fun h =>
          disjoint_left.mp (ctx.disj_sOf_bOf b) (mem_erase.mp hsb2_sb).2 (mem_erase.mp h).2
        have hd_babb : Disjoint ((ctx.bOf a).erase x) ((ctx.bOf b).erase z_b) :=
          disjoint_left.mpr fun v hva hvb =>
            disjoint_left.mp hUab_disj
              (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 a (h ▸ (mem_erase.mp hva).2), mem_union_right _ (mem_erase.mp hva).2⟩)
              (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 b (h ▸ (mem_erase.mp hvb).2), mem_union_right _ (mem_erase.mp hvb).2⟩)
        have h13_sub : insert sb2 ((Aa ∪ Ab ∪ Alo) ∪ ((ctx.bOf a).erase x ∪ (ctx.bOf b).erase z_b)) ⊆ V := by
          intro v hv
          rcases mem_insert.mp hv with rfl | hv1
          · exact mem_erase.mpr ⟨(mem_erase.mp hsb2_sb).1, mem_univ _⟩
          · rcases mem_union.mp hv1 with hv2 | hv3
            · rcases mem_union.mp hv2 with hv4 | hvAl
              · rcases mem_union.mp hv4 with hvAa | hvAb
                · exact mem_erase.mpr ⟨fun h => (hAa_w v hvAa).1 (h ▸ ctx.v0_mem_U5 a), mem_univ _⟩
                · exact mem_erase.mpr ⟨fun h => (hAb_w v hvAb).1 (h ▸ ctx.v0_mem_U5 b), mem_univ _⟩
              · exact hAlo_sub_V hvAl
            · rcases mem_union.mp hv3 with hva | hvb
              · exact mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 a (h ▸ (mem_erase.mp hva).2), mem_univ _⟩
              · exact mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 b (h ▸ (mem_erase.mp hvb).2), mem_univ _⟩
        have hle := card_le_card h13_sub
        have hsb2_nin : sb2 ∉ (Aa ∪ Ab ∪ Alo) ∪ ((ctx.bOf a).erase x ∪ (ctx.bOf b).erase z_b) := fun h =>
          (mem_union.mp h).elim hsb2_nin_all (fun h' => (mem_union.mp h').elim hsb2_nin_ba hsb2_nin_bb)
        have hd_big : Disjoint (Aa ∪ Ab ∪ Alo) ((ctx.bOf a).erase x ∪ (ctx.bOf b).erase z_b) :=
          disjoint_union_right.mpr ⟨hba_er_disj_all.symm, hbb_er_disj_all.symm⟩
        have hd_abAl : Disjoint (Aa ∪ Ab) Alo := disjoint_union_left.mpr ⟨hd_al, hd_bl⟩
        rw [card_insert_of_notMem hsb2_nin, card_union_of_disjoint hd_big,
          card_union_of_disjoint hd_abAl, card_union_of_disjoint hd_ab,
          card_union_of_disjoint hd_babb, hAa3, hAb3, hAlo_card,
          card_erase_of_mem hxba, ctx.card3 (ctx.hbOf_mem a),
          card_erase_of_mem hzb_bb, ctx.card3 (ctx.hbOf_mem b), hV_card] at hle
        omega
  -- Now dispatch on whether bOf c_lo is disjoint from U0, disjoint from U1, or hits BOTH!
  by_cases h0 : Disjoint (ctx.bOf c_lo) U0
  · exact kill_b2_disj_one c0 c1 A0 A1 hc01 hc0l hc1l hA0_card hA1_card hdisj01 hdisj0l hdisj1l
      hA0_w0 hA1_w1 hR1 hU01_disj h0
  · by_cases h1 : Disjoint (ctx.bOf c_lo) U1
    · exact kill_b2_disj_one c1 c0 A1 A0 hc01.symm hc1l hc0l hA1_card hA0_card hdisj01.symm hdisj1l hdisj0l
        hA1_w1 hA0_w0 (fun v hv => hR1 v (by rw [union_comm]; exact hv)) hU01_disj.symm h1
    · -- bOf c_lo hits BOTH U0 and U1! So NO vertex of bOf c_lo is in A0 ∪ A1!
      rw [Finset.not_disjoint_iff] at h0 h1
      obtain ⟨u0, hu0b, hu0U0⟩ := h0
      obtain ⟨u1, hu1b, hu1U1⟩ := h1
      have hA_nb2 : ∀ v ∈ A0 ∪ A1, v ∉ ctx.bOf c_lo := by
        intro v hv hvb2
        rcases mem_union.mp hv with hv0 | hv1
        · have hd := ctx.weak_triple_disj (ctx.hbOf_mem c_lo) hvb2 (fun h => ctx.hbOf_nv0 c_lo (h ▸ hvb2)) (hA0_w0 v hv0)
          exact disjoint_left.mp hd (mem_erase.mpr ⟨(mem_erase.mp hu0U0).1, hu0b⟩) (mem_erase.mp hu0U0).2
        · have hd := ctx.weak_triple_disj (ctx.hbOf_mem c_lo) hvb2 (fun h => ctx.hbOf_nv0 c_lo (h ▸ hvb2)) (hA1_w1 v hv1)
          exact disjoint_left.mp hd (mem_erase.mpr ⟨(mem_erase.mp hu1U1).1, hu1b⟩) (mem_erase.mp hu1U1).2
      -- Hence A0 ∪ A1 ∪ Alo (size 8) ⊆ (sOf c_lo).erase v0 (size 2) ∪ Wstar (size 4 + m2 ≤ 6)!
      have hsub8 : A0 ∪ A1 ∪ Alo ⊆ (ctx.sOf c_lo).erase ctx.v0 ∪ Wstar := by
        intro v hv
        rcases mem_union.mp hv with hv01 | hvAl
        · rcases hR1 v hv01 with hvU2 | hvw2
          · have hv0 : v ≠ ctx.v0 := by
              rcases mem_union.mp hv01 with h | h
              · exact fun he => (hA0_w0 v h).1 (he ▸ ctx.v0_mem_U5 c0)
              · exact fun he => (hA1_w1 v h).1 (he ▸ ctx.v0_mem_U5 c1)
            exact mem_union_left _ (mem_erase.mpr ⟨hv0, (mem_union.mp hvU2).resolve_right (hA_nb2 v hv01)⟩)
          · exact mem_union_right _ (hwp.2.2.2 v hvw2)
        · exact mem_union_right _ (hwp.2.2.2 v (hAlo_wl v hvAl))
      have hdisj_sW : Disjoint ((ctx.sOf c_lo).erase ctx.v0) Wstar :=
        hwp.2.2.1.symm.mono_left (fun v hv => mem_union_left _ (mem_erase.mp hv).2)
      have hdisj_all : Disjoint (A0 ∪ A1) Alo := disjoint_union_left.mpr ⟨hdisj0l, hdisj1l⟩
      have hle8 := card_le_card hsub8
      rw [card_union_of_disjoint hdisj_all, card_union_of_disjoint hdisj01,
        hA0_card, hA1_card, hAlo_card, card_union_of_disjoint hdisj_sW,
        card_erase_of_mem (ctx.hsOf_v0 c_lo), ctx.card3 (ctx.hsOf_mem c_lo), hW_card] at hle8
      have hm2_eq2 : (ctx.bOf c_lo ∩ ctx.Out).card = 2 := by omega
      have hP2_eq1 : P2.card = 1 := by rw [hP2_card, hm2_eq2]
      have heq8 : A0 ∪ A1 ∪ Alo = (ctx.sOf c_lo).erase ctx.v0 ∪ Wstar :=
        eq_of_subset_of_card_le hsub8 (by
          rw [card_union_of_disjoint hdisj_all, card_union_of_disjoint hdisj01,
            hA0_card, hA1_card, hAlo_card, card_union_of_disjoint hdisj_sW,
            card_erase_of_mem (ctx.hsOf_v0 c_lo), ctx.card3 (ctx.hsOf_mem c_lo), hW_card, hm2_eq2])
      -- EVERY vertex of Wstar is in A0 ∪ A1 ∪ Alo and NOT in U2, hence weak at c_lo!
      have hW_all_weak : ∀ v ∈ Wstar, ctx.isWeakM5 tight2 M5 v c_lo := fun v hvW => by
        have hv8 : v ∈ A0 ∪ A1 ∪ Alo := heq8.symm ▸ mem_union_right _ hvW
        rcases mem_union.mp hv8 with hv01 | hvAl
        · exact (hR1 v hv01).resolve_left (disjoint_left.mp hwp.2.2.1 hvW)
        · exact hAlo_wl v hvAl
      -- Obtain the unique vertex p' of P2!
      obtain ⟨p', hp'_eq⟩ := card_eq_one.mp hP2_eq1
      -- For any color a ∈ {c0, c1}, if bOf a hits U2, then bOf a is disjoint from Wstar, hence bOf a ⊆ U2 ∪ {p'}!
      -- Since |bOf a ∩ U2| ≤ 2 and |bOf a| = 3, that forces p' ∈ bOf a!
      have hba_hit_U2_forces_p' : ∀ (a : Fin 5), a ≠ c_lo →
          (ctx.bOf a ∩ U2).Nonempty → p' ∈ ctx.bOf a := by
        intro a hal ⟨z, hz⟩
        have hba_disj_W : Disjoint (ctx.bOf a) Wstar := disjoint_left.mpr fun v hvba hvW => by
          have hd := ctx.weak_triple_disj (ctx.hbOf_mem a) hvba (fun h => ctx.hbOf_nv0 a (h ▸ hvba)) (hW_all_weak v hvW)
          exact disjoint_left.mp hd (mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hz).2).1, (mem_inter.mp hz).1⟩)
            (mem_erase.mp (mem_inter.mp hz).2).2
        have hba_sub : ctx.bOf a ⊆ U2 ∪ {p'} := fun v hv => by
          have hvV : v ∈ V := mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 a (h ▸ hv), mem_univ _⟩
          by_cases hvU2 : v ∈ U2
          · exact mem_union_left _ hvU2
          · have hvP2 : v ∈ P2 := mem_sdiff.mpr ⟨hvV, fun h => (mem_union.mp h).elim hvU2 (disjoint_left.mp hba_disj_W hv)⟩
            rw [hp'_eq] at hvP2; exact mem_union_right _ hvP2
        have hle2 : (ctx.bOf a ∩ U2).card ≤ 2 := by
          have hsub : ctx.bOf a ∩ U2 ⊆ (ctx.bOf a ∩ ctx.sOf c_lo) ∪ (ctx.bOf a ∩ ctx.bOf c_lo) := by
            intro w hw; rcases mem_union.mp (mem_erase.mp (mem_inter.mp hw).2).2 with h1 | h2
            · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hw).1, h1⟩)
            · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hw).1, h2⟩)
          have h1 : ctx.bOf a ≠ ctx.sOf c_lo := fun h => ctx.hbOf_nv0 a (h ▸ ctx.hsOf_v0 c_lo)
          have h2 : ctx.bOf a ≠ ctx.bOf c_lo := fun h => hal (ctx.bOf_inj h)
          calc (ctx.bOf a ∩ U2).card
              ≤ ((ctx.bOf a ∩ ctx.sOf c_lo) ∪ (ctx.bOf a ∩ ctx.bOf c_lo)).card := card_le_card hsub
            _ ≤ (ctx.bOf a ∩ ctx.sOf c_lo).card + (ctx.bOf a ∩ ctx.bOf c_lo).card := card_union_le _ _
            _ ≤ 1 + 1 := Nat.add_le_add (ctx.hlin3 (ctx.hbOf_mem a) (ctx.hsOf_mem c_lo) h1)
                (ctx.hlin3 (ctx.hbOf_mem a) (ctx.hbOf_mem c_lo) h2)
            _ = 2 := rfl
        by_contra hp'n
        have hsub : ctx.bOf a ⊆ U2 := fun v hv =>
          (mem_union.mp (hba_sub hv)).resolve_right (fun h => hp'n (mem_singleton.mp h ▸ hv))
        have hle := card_le_card (subset_inter Subset.rfl hsub)
        rw [ctx.card3 (ctx.hbOf_mem a)] at hle; omega
      -- Can BOTH bOf c0 and bOf c1 hit U2? No, that puts p' ∈ bOf c0 ∩ bOf c1, contradicting Disjoint U0 U1!
      by_cases hb0U2 : (ctx.bOf c0 ∩ U2).Nonempty
      · have hp'0 : p' ∈ ctx.bOf c0 := hba_hit_U2_forces_p' c0 hc0l hb0U2
        have hb1_nU2 : ¬ (ctx.bOf c1 ∩ U2).Nonempty := fun hb1U2 => by
          have hp'1 := hba_hit_U2_forces_p' c1 hc1l hb1U2
          exact disjoint_left.mp hU01_disj
            (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c0 (h ▸ hp'0), mem_union_right _ hp'0⟩)
            (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c1 (h ▸ hp'1), mem_union_right _ hp'1⟩)
        -- Since u1 ∈ bOf c_lo ∩ U1 and bOf c1 ∩ U2 = ∅, u1 ∈ (sOf c1).erase v0!
        have hu1_s1 : u1 ∈ (ctx.sOf c1).erase ctx.v0 := by
          rcases mem_union.mp (mem_erase.mp hu1U1).2 with hs | hb
          · exact mem_erase.mpr ⟨(mem_erase.mp hu1U1).1, hs⟩
          · exfalso; exact hb1_nU2 ⟨u1, mem_inter.mpr ⟨hb, mem_erase.mpr ⟨(mem_erase.mp hu1U1).1, mem_union_right _ hu1b⟩⟩⟩
        -- So the star partner of u1 in sOf c1 is in P2 = {p'}, hence p' ∈ sOf c1 ⊆ U1!
        -- Contradiction with p' ∈ bOf c0 ⊆ U0 and Disjoint U0 U1!
        have hs1_card : ((ctx.sOf c1).erase ctx.v0).card = 2 := by
          rw [card_erase_of_mem (ctx.hsOf_v0 c1), ctx.card3 (ctx.hsOf_mem c1)]
        obtain ⟨u1', hu1'_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hu1_s1, hs1_card] :
          (((ctx.sOf c1).erase ctx.v0).erase u1).card = 1)
        have hu1'_er : u1' ∈ ((ctx.sOf c1).erase ctx.v0).erase u1 := hu1'_eq.symm ▸ mem_singleton_self u1'
        have hu1'_P2 : u1' ∈ P2 := hpartner_in_P2 c1 u1 u1' hc1l hu1_s1 (mem_erase.mp hu1'_er).2
          (mem_erase.mp hu1'_er).1.symm hu1b
        rw [hp'_eq] at hu1'_P2
        have hEq : u1' = p' := mem_singleton.mp hu1'_P2
        exact disjoint_left.mp hU01_disj
          (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c0 (h ▸ hp'0), mem_union_right _ hp'0⟩)
          (hEq ▸ mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hu1'_er).2).1,
            mem_union_left _ (mem_erase.mp (mem_erase.mp hu1'_er).2).2⟩)
      · -- bOf c0 ∩ U2 = ∅! So u0 ∈ (sOf c0).erase v0, hence p' ∈ (sOf c0).erase v0 ⊆ U0!
        have hu0_s0 : u0 ∈ (ctx.sOf c0).erase ctx.v0 := by
          rcases mem_union.mp (mem_erase.mp hu0U0).2 with hs | hb
          · exact mem_erase.mpr ⟨(mem_erase.mp hu0U0).1, hs⟩
          · exfalso; exact hb0U2 ⟨u0, mem_inter.mpr ⟨hb, mem_erase.mpr ⟨(mem_erase.mp hu0U0).1, mem_union_right _ hu0b⟩⟩⟩
        have hs0_card : ((ctx.sOf c0).erase ctx.v0).card = 2 := by
          rw [card_erase_of_mem (ctx.hsOf_v0 c0), ctx.card3 (ctx.hsOf_mem c0)]
        obtain ⟨u0', hu0'_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hu0_s0, hs0_card] :
          (((ctx.sOf c0).erase ctx.v0).erase u0).card = 1)
        have hu0'_er : u0' ∈ ((ctx.sOf c0).erase ctx.v0).erase u0 := hu0'_eq.symm ▸ mem_singleton_self u0'
        have hu0'_P2 : u0' ∈ P2 := hpartner_in_P2 c0 u0 u0' hc0l hu0_s0 (mem_erase.mp hu0'_er).2
          (mem_erase.mp hu0'_er).1.symm hu0b
        rw [hp'_eq] at hu0'_P2
        have hEq : u0' = p' := mem_singleton.mp hu0'_P2
        have hp'U0 : p' ∈ U0 := hEq ▸ mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hu0'_er).2).1,
          mem_union_left _ (mem_erase.mp (mem_erase.mp hu0'_er).2).2⟩
        -- Since u0 ∈ bOf c_lo ∩ sOf c0 and |bOf c_lo ∩ Out| = 2, bOf c_lo ⊆ {u0} ∪ Out!
        -- So u1 ∈ bOf c_lo ∩ U1 cannot be u0 (Disjoint U0 U1), hence u1 ∈ Out, hence u1 ∈ bOf c1 (since Out ∩ sOf c1 = ∅)!
        have hu1_b1 : u1 ∈ ctx.bOf c1 := by
          rcases mem_union.mp (mem_erase.mp hu1U1).2 with hs | hb
          · exfalso
            have hu1_ne_u0 : u1 ≠ u0 := fun h => disjoint_left.mp hU01_disj hu0U0 (h ▸ hu1U1)
            have hu1_nOut : u1 ∉ ctx.Out := fun h =>
              (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨c1, mem_univ _, mem_erase.mpr ⟨(mem_erase.mp hu1U1).1, hs⟩⟩)
            have hu0_nOut : u0 ∉ ctx.Out := fun h =>
              (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨c0, mem_univ _, hu0_s0⟩)
            have hsub : insert u0 (insert u1 (ctx.bOf c_lo ∩ ctx.Out)) ⊆ ctx.bOf c_lo :=
              insert_subset hu0b (insert_subset hu1b inter_subset_left)
            have hle := card_le_card hsub
            rw [card_insert_of_notMem (fun h => (mem_insert.mp h).elim hu1_ne_u0.symm (fun h' => hu0_nOut (mem_inter.mp h').2)),
              card_insert_of_notMem (fun h => hu1_nOut (mem_inter.mp h).2),
              hm2_eq2, ctx.card3 (ctx.hbOf_mem c_lo)] at hle
            omega
          · exact hb
        have hp'1 := hba_hit_U2_forces_p' c1 hc1l
          ⟨u1, mem_inter.mpr ⟨hu1_b1, mem_erase.mpr ⟨(mem_erase.mp hu1U1).1, mem_union_right _ hu1b⟩⟩⟩
        exact disjoint_left.mp hU01_disj hp'U0
          (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c1 (h ▸ hp'1), mem_union_right _ hp'1⟩)

set_option maxHeartbeats 800000 in


lemma no_disjoint_s0_sub_A1 (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {c0 c1 c_lo : Fin 5} (hc01 : c0 ≠ c1) (hc0l : c0 ≠ c_lo) (hc1l : c1 ≠ c_lo)
    {A0 A1 Alo : Finset (Fin 13)}
    (hA0_card : A0.card = 3) (hA1_card : A1.card = 3) (hAlo_card : Alo.card = 2)
    (hdisj01 : Disjoint A0 A1) (hdisj0l : Disjoint A0 Alo) (hdisj1l : Disjoint A1 Alo)
    (hA0_w0 : ∀ v ∈ A0, ctx.isWeakM5 tight2 M5 v c0)
    (hA1_w1 : ∀ v ∈ A1, ctx.isWeakM5 tight2 M5 v c1)
    (hAlo_wl : ∀ v ∈ Alo, ctx.isWeakM5 tight2 M5 v c_lo)
    (hR1 : ∀ v ∈ A0 ∪ A1, v ∈ ctx.U5 c_lo ∨ ctx.isWeakM5 tight2 M5 v c_lo)
    (hA0_r2 : ∀ v ∈ A0, v ∈ ctx.U5 c1 ∨ ctx.isWeakM5 tight2 M5 v c1)
    (hA1_r2 : ∀ v ∈ A1, v ∈ ctx.U5 c0 ∨ ctx.isWeakM5 tight2 M5 v c0)
    (hA0_nU1 : ¬ A0 ⊆ ctx.U5 c1)
    (hs0_sub : (ctx.sOf c0).erase ctx.v0 ⊆ A1)
    (hU01_pos : 1 ≤ ((ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0).card) : False := by
  let V := (univ : Finset (Fin 13)).erase ctx.v0
  let U0 := (ctx.U5 c0).erase ctx.v0
  let U1 := (ctx.U5 c1).erase ctx.v0
  let U2 := (ctx.U5 c_lo).erase ctx.v0
  let S0 := (ctx.sOf c0).erase ctx.v0
  let S1 := (ctx.sOf c1).erase ctx.v0
  let S2 := (ctx.sOf c_lo).erase ctx.v0
  have hV_card : V.card = 12 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hU0_card : U0.card = 5 := by rw [card_erase_of_mem (ctx.v0_mem_U5 c0), ctx.card_U5 c0]
  have hU1_card : U1.card = 5 := by rw [card_erase_of_mem (ctx.v0_mem_U5 c1), ctx.card_U5 c1]
  have hU2_card : U2.card = 5 := by rw [card_erase_of_mem (ctx.v0_mem_U5 c_lo), ctx.card_U5 c_lo]
  have hS0_card : S0.card = 2 := by rw [card_erase_of_mem (ctx.hsOf_v0 c0), ctx.card3 (ctx.hsOf_mem c0)]
  have hS1_card : S1.card = 2 := by rw [card_erase_of_mem (ctx.hsOf_v0 c1), ctx.card3 (ctx.hsOf_mem c1)]
  have hS2_card : S2.card = 2 := by rw [card_erase_of_mem (ctx.hsOf_v0 c_lo), ctx.card3 (ctx.hsOf_mem c_lo)]
  have hS0_disj_U1 : Disjoint S0 (ctx.U5 c1) := by
    obtain ⟨v0', hv0'⟩ := card_pos.mp (by omega : 0 < S0.card)
    exact ctx.weak_triple_disj (ctx.hsOf_mem c0) (mem_erase.mp hv0').2 (mem_erase.mp hv0').1 (hA1_w1 v0' (hs0_sub hv0'))
  -- Since S0 ⊆ A1 ⊆ U5 c_lo ∪ W2, S0 is disjoint from U5 c_lo, hence S0 ⊆ W2!
  have hS0_disj_U2 : Disjoint S0 (ctx.U5 c_lo) :=
    ctx.full_star_disj_U5 hc0l (fun v hv => hR1 v (mem_union_right _ (hs0_sub hv)))
  have hS0_w2 : ∀ v ∈ S0, ctx.isWeakM5 tight2 M5 v c_lo := fun v hv =>
    (hR1 v (mem_union_right _ (hs0_sub hv))).resolve_left (disjoint_left.mp hS0_disj_U2 hv)
  -- Since |U0 ∩ U1| ≥ 1 and S0 ∩ U1 = ∅, bOf c0 hits U1!
  have hb0_hit_U1 : (ctx.bOf c0 ∩ ctx.U5 c1).Nonempty := by
    obtain ⟨w, hw⟩ := card_pos.mp hU01_pos
    have hw0 := (mem_erase.mp hw).1
    have hwU0 := (mem_inter.mp (mem_erase.mp hw).2).1
    have hwU1 := (mem_inter.mp (mem_erase.mp hw).2).2
    rcases mem_union.mp hwU0 with hws0 | hwb0
    · exact absurd hwU1 (disjoint_left.mp hS0_disj_U1 (mem_erase.mpr ⟨hw0, hws0⟩))
    · exact ⟨w, mem_inter.mpr ⟨hwb0, hwU1⟩⟩
  -- Hence NO vertex of bOf c0 is weak at c1, so A1 ∩ bOf c0 = ∅!
  have hA1_nb0 : ∀ v ∈ A1, v ∉ ctx.bOf c0 := by
    intro v hvA1 hvb0
    obtain ⟨w, hw⟩ := hb0_hit_U1
    have hd := ctx.weak_triple_disj (ctx.hbOf_mem c0) hvb0 (fun h => ctx.hbOf_nv0 c0 (h ▸ hvb0)) (hA1_w1 v hvA1)
    exact disjoint_left.mp hd (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c0 (h ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).1⟩)
      (mem_inter.mp hw).2
  -- Therefore A1 \ S0 has size 1, call it {a1}, with a1 ∈ W0 ∩ W1 (disjoint from U0 ∪ U1)!
  have hA1_sdiff_card : (A1 \ S0).card = 1 := by
    have hsp := card_sdiff_add_card_eq_card (s := S0) (t := A1) hs0_sub
    rw [hS0_card, hA1_card] at hsp; omega
  obtain ⟨a1, ha1_eq⟩ := card_eq_one.mp hA1_sdiff_card
  have ha1_mem : a1 ∈ A1 \ S0 := ha1_eq.symm ▸ mem_singleton_self a1
  have ha1_A1 : a1 ∈ A1 := (mem_sdiff.mp ha1_mem).1
  have ha1_nS0 : a1 ∉ S0 := (mem_sdiff.mp ha1_mem).2
  have ha1_nU0 : a1 ∉ ctx.U5 c0 := fun h => by
    have ha1_0 : a1 ≠ ctx.v0 := fun he => (hA1_w1 a1 ha1_A1).1 (he ▸ ctx.v0_mem_U5 c1)
    rcases mem_union.mp h with hs | hb
    · exact ha1_nS0 (mem_erase.mpr ⟨ha1_0, hs⟩)
    · exact hA1_nb0 a1 ha1_A1 hb
  have ha1_w0 : ctx.isWeakM5 tight2 M5 a1 c0 := (hA1_r2 a1 ha1_A1).resolve_left ha1_nU0
  have ha1_w1 : ctx.isWeakM5 tight2 M5 a1 c1 := hA1_w1 a1 ha1_A1
  have hA1_eq : A1 = insert a1 S0 := by
    ext v; constructor
    · intro hv; by_cases hvS : v ∈ S0
      · exact mem_insert_of_mem hvS
      · have : v ∈ A1 \ S0 := mem_sdiff.mpr ⟨hv, hvS⟩
        rw [ha1_eq] at this; exact mem_insert.mpr (Or.inl (mem_singleton.mp this))
    · intro hv; rcases mem_insert.mp hv with rfl | hvS
      · exact ha1_A1
      · exact hs0_sub hvS
  -- From S0 ⊆ U0 ∩ W1, |U0 ∩ U1| ≤ 2!
  have hU01_le2 : ((ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0).card ≤ 2 := by
    obtain ⟨v0', hv0'⟩ := card_pos.mp (by omega : 0 < S0.card)
    exact (ctx.inter_card_of_weak_in_U5 (tight2 := tight2) (M5 := M5) hc01).1 v0'
      (mem_erase.mpr ⟨(mem_erase.mp hv0').1, mem_union_left _ (mem_erase.mp hv0').2⟩)
      (hA1_w1 v0' (hs0_sub hv0')) |>.1
  let StarWeak := univ.filter fun k : Fin 5 => Disjoint ((ctx.sOf k).erase ctx.v0) (ctx.bOf c_lo)
  let Wstar := ((StarWeak.erase c_lo).biUnion fun k => (ctx.sOf k).erase ctx.v0) ∪ (ctx.Out \ ctx.bOf c_lo)
  have hwp := ctx.weak_star_upper_props (tight2 := tight2) (M5 := M5) c_lo
  dsimp only at hwp
  have hm2_le2 : (ctx.bOf c_lo ∩ ctx.Out).card ≤ 2 := by
    have := card_le_card (inter_subset_right (s₁ := ctx.bOf c_lo) (s₂ := ctx.Out))
    rw [ctx.card_Out] at this; exact this
  have hS0_sub_Wstar : S0 ⊆ Wstar := fun v hv => hwp.2.2.2 v (hS0_w2 v hv)
  -- Split on |U0 ∩ U1| = 2 vs |U0 ∩ U1| = 1!
  by_cases hU01_2 : ((ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0).card = 2
  · -- Case |U0 ∩ U1| = 2!
    -- Then A0 ∩ U1 = ∅ (otherwise inter_card_of_weak_in_U5 gives |U0 ∩ U1| ≤ 1)!
    have hA0_nU1_all : ∀ v ∈ A0, v ∉ ctx.U5 c1 := fun v hv hvU1 => by
      obtain ⟨v0', hv0'⟩ := card_pos.mp (by omega : 0 < S0.card)
      have hv0 : v ≠ ctx.v0 := fun h => (hA0_w0 v hv).1 (h ▸ ctx.v0_mem_U5 c0)
      have hle1 := (ctx.inter_card_of_weak_in_U5 (tight2 := tight2) (M5 := M5) hc01).2
        ⟨v0', mem_erase.mpr ⟨(mem_erase.mp hv0').1, mem_union_left _ (mem_erase.mp hv0').2⟩, hA1_w1 v0' (hs0_sub hv0')⟩
        ⟨v, mem_erase.mpr ⟨hv0, hvU1⟩, hA0_w0 v hv⟩ |>.1
      omega
    have hA0_w1 : ∀ v ∈ A0, ctx.isWeakM5 tight2 M5 v c1 := fun v hv =>
      (hA0_r2 v hv).resolve_left (hA0_nU1_all v hv)
    -- Now V \ (U0 ∪ U1) has size 4, and insert a1 A0 (size 4) ⊆ V \ (U0 ∪ U1)!
    have hU01_union8 : (U0 ∪ U1).card = 8 := by
      have h1 : (ctx.U5 c0 ∪ ctx.U5 c1).erase ctx.v0 = U0 ∪ U1 := by
        ext z; simp [U0, U1, mem_erase, mem_union]; tauto
      have h2 : (ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0 = U0 ∩ U1 := by
        ext z; simp [U0, U1, mem_erase, mem_inter]; tauto
      have hsp := card_union_add_card_inter U0 U1
      rw [hU0_card, hU1_card, ← h2, hU01_2] at hsp; omega
    let R01 := V \ (U0 ∪ U1)
    have hR01_card : R01.card = 4 := by
      have hsub : U0 ∪ U1 ⊆ V := union_subset (fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩)
        (fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩)
      have hsp := card_sdiff_add_card_eq_card hsub
      dsimp only [R01]; rw [hU01_union8, hV_card] at hsp; omega
    have ha1_nA0 : a1 ∉ A0 := fun h => disjoint_left.mp hdisj01 h ha1_A1
    have hR01_eq : insert a1 A0 = R01 := eq_of_subset_of_card_le (fun v hv => by
      rcases mem_insert.mp hv with rfl | hvA0
      · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => ha1_w0.1 (h ▸ ctx.v0_mem_U5 c0), mem_univ _⟩,
          fun h => (mem_union.mp h).elim (fun h' => ha1_nU0 (mem_erase.mp h').2)
            (fun h' => ha1_w1.1 (mem_erase.mp h').2)⟩
      · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => (hA0_w0 v hvA0).1 (h ▸ ctx.v0_mem_U5 c0), mem_univ _⟩,
          fun h => (mem_union.mp h).elim (fun h' => (hA0_w0 v hvA0).1 (mem_erase.mp h').2)
            (fun h' => hA0_nU1_all v hvA0 (mem_erase.mp h').2)⟩)
      (by rw [card_insert_of_notMem ha1_nA0, hA0_card, hR01_card])
    -- Every vertex in R01 is in W0 ∩ W1, so NO star k can be split between U0 ∪ U1 and R01!
    have hstar_nosplit : ∀ k : Fin 5, ((ctx.sOf k).erase ctx.v0 ⊆ R01) ∨ Disjoint ((ctx.sOf k).erase ctx.v0) R01 := by
      intro k
      by_cases hd : Disjoint ((ctx.sOf k).erase ctx.v0) R01
      · exact Or.inr hd
      · left
        rw [Finset.not_disjoint_iff] at hd
        obtain ⟨u, huk, huR⟩ := hd
        have hu_in : u ∈ insert a1 A0 := hR01_eq.symm ▸ huR
        have huw0 : ctx.isWeakM5 tight2 M5 u c0 := (mem_insert.mp hu_in).elim (fun h => h ▸ ha1_w0) (hA0_w0 u)
        have huw1 : ctx.isWeakM5 tight2 M5 u c1 := (mem_insert.mp hu_in).elim (fun h => h ▸ ha1_w1) (hA0_w1 u)
        have hd0 := ctx.weak_triple_disj (ctx.hsOf_mem k) (mem_erase.mp huk).2 (mem_erase.mp huk).1 huw0
        have hd1 := ctx.weak_triple_disj (ctx.hsOf_mem k) (mem_erase.mp huk).2 (mem_erase.mp huk).1 huw1
        intro v hvk
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hvk).1, mem_univ _⟩, fun h =>
          (mem_union.mp h).elim (fun h' => disjoint_left.mp hd0 hvk (mem_erase.mp h').2)
            (fun h' => disjoint_left.mp hd1 hvk (mem_erase.mp h').2)⟩
    -- Look at w ∈ bOf c0 ∩ bOf c1 (must exist since |U0 ∩ U1| = 2, S0 ∩ U1 = ∅, |bOf c0 ∩ S1| ≤ 1)!
    have hb0b1_ne : (ctx.bOf c0 ∩ ctx.bOf c1).Nonempty := by
      by_contra h; rw [not_nonempty_iff_eq_empty] at h
      have hsub : (ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0 ⊆ ctx.bOf c0 ∩ ctx.sOf c1 := fun z hz => by
        have hz0 := (mem_erase.mp hz).1
        have hzU0 := (mem_inter.mp (mem_erase.mp hz).2).1
        have hzU1 := (mem_inter.mp (mem_erase.mp hz).2).2
        have hzb0 : z ∈ ctx.bOf c0 := (mem_union.mp hzU0).resolve_left fun hzs0 =>
          disjoint_left.mp hS0_disj_U1 (mem_erase.mpr ⟨hz0, hzs0⟩) hzU1
        rcases mem_union.mp hzU1 with hzs1 | hzb1
        · exact mem_inter.mpr ⟨hzb0, hzs1⟩
        · exfalso; have : z ∈ ctx.bOf c0 ∩ ctx.bOf c1 := mem_inter.mpr ⟨hzb0, hzb1⟩
          rw [h] at this; exact notMem_empty _ this
      have hle := (card_le_card hsub).trans
        (ctx.hlin3 (ctx.hbOf_mem c0) (ctx.hsOf_mem c1) (fun heq => ctx.hbOf_nv0 c0 (heq ▸ ctx.hsOf_v0 c1)))
      rw [hU01_2] at hle; omega
    obtain ⟨w, hw_b0b1⟩ := hb0b1_ne
    have hwb0 := (mem_inter.mp hw_b0b1).1
    have hwb1 := (mem_inter.mp hw_b0b1).2
    -- w MUST be in Out! (If w ∈ sOf k, its star partner w' is not in bOf c0 and not in bOf c1,
    -- and k ∉ {c0, c1} since w ∈ bOf c0 ∩ bOf c1, so w' ∈ R01, splitting sOf k!)
    have hw_Out : w ∈ ctx.Out := by
      have hw0 : w ≠ ctx.v0 := fun h => ctx.hbOf_nv0 c0 (h ▸ hwb0)
      by_contra hnO
      have hwV : w ∈ ctx.Vstar := by
        by_contra hnV; exact hnO (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hw0, mem_univ _⟩, hnV⟩)
      obtain ⟨k, _, hwk⟩ := mem_biUnion.mp hwV
      have hkc0 : k ≠ c0 := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c0) (h ▸ (mem_erase.mp hwk).2) hwb0
      have hkc1 : k ≠ c1 := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c1) (h ▸ (mem_erase.mp hwk).2) hwb1
      have hsk2 : ((ctx.sOf k).erase ctx.v0).card = 2 := by
        rw [card_erase_of_mem (ctx.hsOf_v0 k), ctx.card3 (ctx.hsOf_mem k)]
      obtain ⟨w', hw'_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hwk, hsk2] :
        (((ctx.sOf k).erase ctx.v0).erase w).card = 1)
      have hw'_er : w' ∈ ((ctx.sOf k).erase ctx.v0).erase w := hw'_eq.symm ▸ mem_singleton_self w'
      have hw'k : w' ∈ (ctx.sOf k).erase ctx.v0 := (mem_erase.mp hw'_er).2
      have hw'ne : w' ≠ w := (mem_erase.mp hw'_er).1
      have hw'R : w' ∈ R01 := by
        refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hw'k).1, mem_univ _⟩, fun h => ?_⟩
        rcases mem_union.mp h with hU0 | hU1
        · rcases mem_union.mp (mem_erase.mp hU0).2 with hs | hb
          · exact disjoint_left.mp (ctx.star_disj hkc0) hw'k (mem_erase.mpr ⟨(mem_erase.mp hw'k).1, hs⟩)
          · have hsub : ({w, w'} : Finset (Fin 13)) ⊆ ctx.sOf k ∩ ctx.bOf c0 :=
              insert_subset (mem_inter.mpr ⟨(mem_erase.mp hwk).2, hwb0⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw'k).2, hb⟩))
            have hle := (card_le_card hsub).trans
              (ctx.hlin3 (ctx.hsOf_mem k) (ctx.hbOf_mem c0) (fun heq => ctx.hbOf_nv0 c0 (heq ▸ ctx.hsOf_v0 k)))
            rw [card_pair hw'ne.symm] at hle; omega
        · rcases mem_union.mp (mem_erase.mp hU1).2 with hs | hb
          · exact disjoint_left.mp (ctx.star_disj hkc1) hw'k (mem_erase.mpr ⟨(mem_erase.mp hw'k).1, hs⟩)
          · have hsub : ({w, w'} : Finset (Fin 13)) ⊆ ctx.sOf k ∩ ctx.bOf c1 :=
              insert_subset (mem_inter.mpr ⟨(mem_erase.mp hwk).2, hwb1⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw'k).2, hb⟩))
            have hle := (card_le_card hsub).trans
              (ctx.hlin3 (ctx.hsOf_mem k) (ctx.hbOf_mem c1) (fun heq => ctx.hbOf_nv0 c1 (heq ▸ ctx.hsOf_v0 k)))
            rw [card_pair hw'ne.symm] at hle; omega
      rcases hstar_nosplit k with hsub | hdisj
      · exact (mem_sdiff.mp (hsub hwk)).2 (mem_union_left _ (mem_erase.mpr ⟨hw0, mem_union_right _ hwb0⟩))
      · exact disjoint_left.mp hdisj hw'k hw'R
    -- Also |bOf c0 ∩ S1| = 1 (since |U0 ∩ U1| = 2 and |bOf c0 ∩ bOf c1| = 1), so bOf c0 \ (S1 ∪ {w}) has size 1!
    -- Wait: (U0 ∪ U1) \ (S0 ∪ S1) has size 4, and contains w ∈ Out, plus 3 other vertices:
    -- 1 from bOf c0 \ (S1 ∪ {w}) and 2 from bOf c1 \ {w}!
    -- Any star k ≠ c0, c1 contained in (U0 ∪ U1) \ (S0 ∪ S1) must contain 1 vertex from bOf c0 \ (S1 ∪ {w})
    -- and 1 vertex from bOf c1 \ {w}! So AT MOST ONE star k is in (U0 ∪ U1) \ (S0 ∪ S1)!
    -- Therefore (U0 ∪ U1) \ (S0 ∪ S1) (size 4) has ≤ 2 vertices in Vstar and ≥ 2 vertices in Out,
    -- which forces Out ⊆ U0 ∪ U1 AND specifically Out ⊆ bOf c1 (since |bOf c0 \ (S1 ∪ {w})| = 1 and |bOf c1 \ {w}| = 2)!
    -- Even better: ALL 4 vertices of R01 are in Vstar (2 full stars k1, k2 ≠ c0, c1)!
    let K_R := univ.filter fun k : Fin 5 => (ctx.sOf k).erase ctx.v0 ⊆ R01
    have hKR_disj01 : c0 ∉ K_R ∧ c1 ∉ K_R := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < S0.card)
        exact (mem_sdiff.mp ((mem_filter.mp h).2 hx)).2
          (mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_union_left _ (mem_erase.mp hx).2⟩))
      · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < S1.card)
        exact (mem_sdiff.mp ((mem_filter.mp h).2 hx)).2
          (mem_union_right _ (mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_union_left _ (mem_erase.mp hx).2⟩))
    -- Any star k ∉ K_R with k ≠ c0, c1 has (sOf k).erase v0 ⊆ bOf c0 ∪ bOf c1, hence hits bOf c0 \ (S1 ∪ {w})!
    -- Since |bOf c0 ∩ S1| = 1 and w ∈ bOf c0 ∩ Out, |(bOf c0 \ (S1 ∪ {w}))| = 1, so at most ONE such star k exists!
    have hb0_S1 : (ctx.bOf c0 ∩ S1).card = 1 := by
      have hle1 : (ctx.bOf c0 ∩ S1).card ≤ 1 :=
        (card_le_card (inter_subset_inter_left (erase_subset _ _))).trans
          (ctx.hlin3 (ctx.hbOf_mem c0) (ctx.hsOf_mem c1) (fun h => ctx.hbOf_nv0 c0 (h ▸ ctx.hsOf_v0 c1)))
      have hsub : (ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0 ⊆ (ctx.bOf c0 ∩ S1) ∪ (ctx.bOf c0 ∩ ctx.bOf c1) := by
        intro z hz
        have hz0 := (mem_erase.mp hz).1
        have hzU0 := (mem_inter.mp (mem_erase.mp hz).2).1
        have hzU1 := (mem_inter.mp (mem_erase.mp hz).2).2
        have hzb0 : z ∈ ctx.bOf c0 := (mem_union.mp hzU0).resolve_left fun hzs0 =>
          disjoint_left.mp hS0_disj_U1 (mem_erase.mpr ⟨hz0, hzs0⟩) hzU1
        rcases mem_union.mp hzU1 with hzs1 | hzb1
        · exact mem_union_left _ (mem_inter.mpr ⟨hzb0, mem_erase.mpr ⟨hz0, hzs1⟩⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hzb0, hzb1⟩)
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      have hb01_le1 := ctx.hlin3 (ctx.hbOf_mem c0) (ctx.hbOf_mem c1) (fun h => hc01 (ctx.bOf_inj h))
      rw [hU01_2] at hle; omega
    have hK_out_le1 : ((univ.erase c0).erase c1 \ K_R).card ≤ 1 := by
      have hmap : ∀ k ∈ (univ.erase c0).erase c1 \ K_R, ∃ v ∈ (ctx.bOf c0 \ S1).erase w, v ∈ (ctx.sOf k).erase ctx.v0 := by
        intro k hk
        have hk0 : k ≠ c0 := (mem_erase.mp (mem_erase.mp (mem_sdiff.mp hk).1).2).1
        have hk1 : k ≠ c1 := (mem_erase.mp (mem_sdiff.mp hk).1).1
        have hknKR : k ∉ K_R := (mem_sdiff.mp hk).2
        have hdisj : Disjoint ((ctx.sOf k).erase ctx.v0) R01 :=
          (hstar_nosplit k).resolve_left fun h => hknKR (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hsub : (ctx.sOf k).erase ctx.v0 ⊆ ctx.bOf c0 ∪ ctx.bOf c1 := fun v hv => by
          have hvU01 : v ∈ U0 ∪ U1 := by
            by_contra hn
            exact disjoint_left.mp hdisj hv (mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩, hn⟩)
          rcases mem_union.mp hvU01 with hU0 | hU1
          · exact mem_union_left _ ((mem_union.mp (mem_erase.mp hU0).2).resolve_left fun hs =>
              disjoint_left.mp (ctx.star_disj hk0) hv (mem_erase.mpr ⟨(mem_erase.mp hv).1, hs⟩))
          · exact mem_union_right _ ((mem_union.mp (mem_erase.mp hU1).2).resolve_left fun hs =>
              disjoint_left.mp (ctx.star_disj hk1) hv (mem_erase.mpr ⟨(mem_erase.mp hv).1, hs⟩))
        have hle1 : ((ctx.sOf k).erase ctx.v0 ∩ ctx.bOf c1).card ≤ 1 :=
          (card_le_card (inter_subset_inter_right (erase_subset _ _))).trans
            (ctx.hlin3 (ctx.hsOf_mem k) (ctx.hbOf_mem c1) (fun h => ctx.hbOf_nv0 c1 (h ▸ ctx.hsOf_v0 k)))
        have hpos : 0 < ((ctx.sOf k).erase ctx.v0 \ ctx.bOf c1).card := by
          have hsp := card_sdiff_add_card_inter ((ctx.sOf k).erase ctx.v0) (ctx.bOf c1)
          rw [card_erase_of_mem (ctx.hsOf_v0 k), ctx.card3 (ctx.hsOf_mem k)] at hsp; omega
        obtain ⟨v, hv⟩ := card_pos.mp hpos
        have hvk := (mem_sdiff.mp hv).1
        have hvnb1 := (mem_sdiff.mp hv).2
        have hvb0 : v ∈ ctx.bOf c0 := (mem_union.mp (hsub hvk)).resolve_right hvnb1
        have hvnS1 : v ∉ S1 := fun h => disjoint_left.mp (ctx.star_disj hk1) hvk h
        have hvnw : v ≠ w := fun h => hvnb1 (h ▸ hwb1)
        exact ⟨v, mem_erase.mpr ⟨hvnw, mem_sdiff.mpr ⟨hvb0, hvnS1⟩⟩, hvk⟩
      choose f hf using hmap
      let g : Fin 5 → Fin 13 := fun k => if h : k ∈ (univ.erase c0).erase c1 \ K_R then f k h else ctx.v0
      have hinj : Set.InjOn g (↑((univ.erase c0).erase c1 \ K_R) : Set (Fin 5)) := by
        intro k1 hk1 k2 hk2 hEq
        have hk1' := mem_coe.mp hk1; have hk2' := mem_coe.mp hk2
        simp only [g, dif_pos hk1', dif_pos hk2'] at hEq
        by_contra hne
        exact disjoint_left.mp (ctx.star_disj hne) (hf k1 hk1').2 (hEq ▸ (hf k2 hk2').2)
      have hsub : ((univ.erase c0).erase c1 \ K_R).image g ⊆ (ctx.bOf c0 \ S1).erase w := by
        intro v hv; obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
        simp only [g, dif_pos hk]; exact (hf k hk).1
      have hw_in : w ∈ ctx.bOf c0 \ S1 := mem_sdiff.mpr ⟨hwb0, fun h =>
        (mem_sdiff.mp hw_Out).2 (mem_biUnion.mpr ⟨c1, mem_univ _, h⟩)⟩
      have hcard1 : ((ctx.bOf c0 \ S1).erase w).card = 1 := by
        have hsp := card_sdiff_add_card_inter (ctx.bOf c0) S1
        rw [ctx.card3 (ctx.hbOf_mem c0), hb0_S1] at hsp
        rw [card_erase_of_mem hw_in]; omega
      calc ((univ.erase c0).erase c1 \ K_R).card
          = (((univ.erase c0).erase c1 \ K_R).image g).card := (card_image_of_injOn hinj).symm
        _ ≤ ((ctx.bOf c0 \ S1).erase w).card := card_le_card hsub
        _ = 1 := hcard1
    have hKR_ge2 : 2 ≤ K_R.card := by
      have hsub : K_R ⊆ (univ.erase c0).erase c1 := fun k hk =>
        mem_erase.mpr ⟨fun h => hKR_disj01.2 (h ▸ hk), mem_erase.mpr ⟨fun h => hKR_disj01.1 (h ▸ hk), mem_univ _⟩⟩
      have hsp := card_sdiff_add_card_eq_card hsub
      have h3 : ((univ.erase c0).erase c1).card = 3 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hc01.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _),
          card_univ, Fintype.card_fin]
      omega
    have hKR_bi_sub : K_R.biUnion (fun k => (ctx.sOf k).erase ctx.v0) ⊆ R01 :=
      biUnion_subset.mpr fun k hk => (mem_filter.mp hk).2
    have hKR_eq2 : K_R.card = 2 := by
      have hle := card_le_card hKR_bi_sub
      rw [card_biUnion (fun a _ b _ hab => ctx.star_disj hab),
        sum_const_nat (fun k _ => by rw [card_erase_of_mem (ctx.hsOf_v0 k), ctx.card3 (ctx.hsOf_mem k)]),
        hR01_card] at hle
      omega
    have hR01_eq_bi : K_R.biUnion (fun k => (ctx.sOf k).erase ctx.v0) = R01 :=
      eq_of_subset_of_card_le hKR_bi_sub (by
        rw [card_biUnion (fun a _ b _ hab => ctx.star_disj hab),
          sum_const_nat (fun k _ => by rw [card_erase_of_mem (ctx.hsOf_v0 k), ctx.card3 (ctx.hsOf_mem k)]),
          hKR_eq2, hR01_card])
    -- Therefore Out ⊆ U0 ∪ U1! And specifically Out ⊆ bOf c1!
    -- Wait: let o2 be the other vertex of Out (Out = {w, o2})!
    -- Since o2 ∉ R01 (R01 ⊆ Vstar!), o2 ∈ U0 ∪ U1, hence o2 ∈ bOf c0 ∪ bOf c1!
    -- And if o2 ∈ bOf c0, then bOf c0 = {w, o2, s1_hit}, leaving ZERO vertices of bOf c0 for the remaining star k ∉ K_R ∪ {c0, c1}!
    -- Wait: the remaining star k_rem MUST have a vertex in (bOf c0 \ S1).erase w (by hK_out_le1 proof!), which is in Vstar!
    -- So (bOf c0 \ S1).erase w ⊆ Vstar, hence o2 ∉ bOf c0, hence o2 ∈ bOf c1, hence Out ⊆ bOf c1!!
    have hK_out_eq1 : ((univ.erase c0).erase c1 \ K_R).card = 1 := by
      have hsub : K_R ⊆ (univ.erase c0).erase c1 := fun k hk =>
        mem_erase.mpr ⟨fun h => hKR_disj01.2 (h ▸ hk), mem_erase.mpr ⟨fun h => hKR_disj01.1 (h ▸ hk), mem_univ _⟩⟩
      have hsp := card_sdiff_add_card_eq_card hsub
      have h3 : ((univ.erase c0).erase c1).card = 3 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hc01.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _),
          card_univ, Fintype.card_fin]
      omega
    obtain ⟨k_rem, hk_rem_eq⟩ := card_eq_one.mp hK_out_eq1
    have hk_rem_mem : k_rem ∈ (univ.erase c0).erase c1 \ K_R := hk_rem_eq.symm ▸ mem_singleton_self k_rem
    have hOut_sub_b1 : ctx.Out ⊆ ctx.bOf c1 := by
      -- First show (bOf c0 \ S1).erase w ⊆ (sOf k_rem).erase v0 (so ⊆ Vstar).
      have hk0 : k_rem ≠ c0 := (mem_erase.mp (mem_erase.mp (mem_sdiff.mp hk_rem_mem).1).2).1
      have hk1 : k_rem ≠ c1 := (mem_erase.mp (mem_sdiff.mp hk_rem_mem).1).1
      have hdisj_rem : Disjoint ((ctx.sOf k_rem).erase ctx.v0) R01 :=
        (hstar_nosplit k_rem).resolve_left fun h => (mem_sdiff.mp hk_rem_mem).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hsub_rem : (ctx.sOf k_rem).erase ctx.v0 ⊆ ctx.bOf c0 ∪ ctx.bOf c1 := fun v hv => by
        have hvU01 : v ∈ U0 ∪ U1 := by
          by_contra hn
          exact disjoint_left.mp hdisj_rem hv (mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩, hn⟩)
        rcases mem_union.mp hvU01 with hU0 | hU1
        · exact mem_union_left _ ((mem_union.mp (mem_erase.mp hU0).2).resolve_left fun hs =>
            disjoint_left.mp (ctx.star_disj hk0) hv (mem_erase.mpr ⟨(mem_erase.mp hv).1, hs⟩))
        · exact mem_union_right _ ((mem_union.mp (mem_erase.mp hU1).2).resolve_left fun hs =>
            disjoint_left.mp (ctx.star_disj hk1) hv (mem_erase.mpr ⟨(mem_erase.mp hv).1, hs⟩))
      have hpos : 0 < ((ctx.sOf k_rem).erase ctx.v0 \ ctx.bOf c1).card := by
        have hle1 : ((ctx.sOf k_rem).erase ctx.v0 ∩ ctx.bOf c1).card ≤ 1 :=
          (card_le_card (inter_subset_inter_right (erase_subset _ _))).trans
            (ctx.hlin3 (ctx.hsOf_mem k_rem) (ctx.hbOf_mem c1) (fun h => ctx.hbOf_nv0 c1 (h ▸ ctx.hsOf_v0 k_rem)))
        have hsp := card_sdiff_add_card_inter ((ctx.sOf k_rem).erase ctx.v0) (ctx.bOf c1)
        rw [card_erase_of_mem (ctx.hsOf_v0 k_rem), ctx.card3 (ctx.hsOf_mem k_rem)] at hsp; omega
      obtain ⟨v_rem, hv_rem⟩ := card_pos.mp hpos
      have hv_rem_k := (mem_sdiff.mp hv_rem).1
      have hv_rem_b0 : v_rem ∈ ctx.bOf c0 := (mem_union.mp (hsub_rem hv_rem_k)).resolve_right (mem_sdiff.mp hv_rem).2
      have hv_rem_in : v_rem ∈ (ctx.bOf c0 \ S1).erase w :=
        mem_erase.mpr ⟨fun h => (mem_sdiff.mp hv_rem).2 (h ▸ hwb1),
          mem_sdiff.mpr ⟨hv_rem_b0, fun h => disjoint_left.mp (ctx.star_disj hk1) hv_rem_k h⟩⟩
      have hw_in : w ∈ ctx.bOf c0 \ S1 := mem_sdiff.mpr ⟨hwb0, fun h =>
        (mem_sdiff.mp hw_Out).2 (mem_biUnion.mpr ⟨c1, mem_univ _, h⟩)⟩
      have hcard1 : ((ctx.bOf c0 \ S1).erase w).card = 1 := by
        have hsp := card_sdiff_add_card_inter (ctx.bOf c0) S1
        rw [ctx.card3 (ctx.hbOf_mem c0), hb0_S1] at hsp; rw [card_erase_of_mem hw_in]; omega
      have her_eq : (ctx.bOf c0 \ S1).erase w = {v_rem} :=
        eq_of_subset_of_card_le (singleton_subset_iff.mpr hv_rem_in) (by rw [card_singleton, hcard1]) |>.symm
      intro o ho
      by_cases how : o = w
      · exact how ▸ hwb1
      · have hoV : o ∈ V := (mem_sdiff.mp ho).1
        have honR : o ∉ R01 := fun h => by
          rw [← hR01_eq_bi] at h
          obtain ⟨k, _, hok⟩ := mem_biUnion.mp h
          exact (mem_sdiff.mp ho).2 (mem_biUnion.mpr ⟨k, mem_univ _, hok⟩)
        have hoU01 : o ∈ U0 ∪ U1 := by
          by_contra hn; exact honR (mem_sdiff.mpr ⟨hoV, hn⟩)
        have honS : ∀ c : Fin 5, o ∉ (ctx.sOf c).erase ctx.v0 := fun c h =>
          (mem_sdiff.mp ho).2 (mem_biUnion.mpr ⟨c, mem_univ _, h⟩)
        rcases mem_union.mp hoU01 with hU0 | hU1
        · exfalso
          have hob0 : o ∈ ctx.bOf c0 := (mem_union.mp (mem_erase.mp hU0).2).resolve_left fun hs =>
            honS c0 (mem_erase.mpr ⟨(mem_erase.mp hU0).1, hs⟩)
          have ho_in : o ∈ (ctx.bOf c0 \ S1).erase w := mem_erase.mpr ⟨how, mem_sdiff.mpr ⟨hob0, honS c1⟩⟩
          rw [her_eq] at ho_in
          have ho_eq : o = v_rem := mem_singleton.mp ho_in
          exact honS k_rem (ho_eq ▸ hv_rem_k)
        · exact (mem_union.mp (mem_erase.mp hU1).2).resolve_left fun hs =>
            honS c1 (mem_erase.mpr ⟨(mem_erase.mp hU1).1, hs⟩)
    -- Now |bOf c_lo ∩ Out| ≤ 1 (by linearity |bOf c_lo ∩ bOf c1| ≤ 1 since Out ⊆ bOf c1)!
    have hm2_le1 : (ctx.bOf c_lo ∩ ctx.Out).card ≤ 1 :=
      (card_le_card (inter_subset_inter_right (s := ctx.Out) (t := ctx.bOf c1) (u := ctx.bOf c_lo) hOut_sub_b1 |> fun h => by rwa [inter_comm, inter_comm (ctx.bOf c1)] at h)).trans
        (ctx.hlin3 (ctx.hbOf_mem c_lo) (ctx.hbOf_mem c1) (fun h => hc1l (ctx.bOf_inj h).symm))
    -- Every star k ∈ insert c0 K_R (3 full stars!) is contained in A0 ∪ A1 ⊆ U5 c_lo ∪ W2!
    -- So for k ∈ insert c0 K_R with k ≠ c_lo, sOf k is DISJOINT from bOf c_lo!
    have hKR_disj_b2 : ∀ k ∈ insert c0 K_R, k ≠ c_lo → Disjoint ((ctx.sOf k).erase ctx.v0) (ctx.bOf c_lo) := by
      intro k hk hkl
      have hsub : (ctx.sOf k).erase ctx.v0 ⊆ A0 ∪ A1 := by
        rcases mem_insert.mp hk with rfl | hkR
        · exact fun v hv => mem_union_right _ (hs0_sub hv)
        · intro v hv
          have hvR : v ∈ R01 := (mem_filter.mp hkR).2 hv
          rw [← hR01_eq] at hvR
          rcases mem_insert.mp hvR with rfl | hvA0
          · exact mem_union_right _ ha1_A1
          · exact mem_union_left _ hvA0
      exact (ctx.full_star_disj_U5 hkl fun v hv => hR1 v (hsub hv)).mono_right subset_union_right
    -- Split on c_lo ∈ K_R vs c_lo ∉ K_R (so c_lo = k_rem)!
    by_cases hcl_KR : c_lo ∈ K_R
    · -- c_lo ∈ K_R: bOf c_lo can only hit {c1, k_rem} (2 stars) + Out (≤ 1 vertex)!
      -- Since |bOf c_lo| = 3, bOf c_lo hits BOTH c1 and k_rem AND 1 vertex of Out!
      -- So StarWeak = {c_lo, c0, k_other}, where k_other ∈ K_R.erase c_lo!
      -- Thus EVERY star of StarWeak.erase c_lo is contained in A0 ∪ A1!
      -- Hence Wstar \ (A0 ∪ A1) ⊆ Out \ bOf c_lo (size 2 - 1 = 1), contradicting |Alo| = 2!
      have hSW_sub : StarWeak.erase c_lo ⊆ insert c0 K_R := by
        -- Actually just show (bOf c_lo ∩ Vstar) ⊆ (sOf c1) ∪ (sOf k_rem) has card ≥ 2, so hits BOTH c1 and k_rem!
        intro k hk
        have hkl := (mem_erase.mp hk).1
        have hkSW := (mem_filter.mp (mem_erase.mp hk).2).2
        by_contra hn
        -- k ∉ insert c0 K_R and k ≠ c_lo, so k ∈ {c1, k_rem}!
        have hVstar_le1 : (ctx.bOf c_lo ∩ ctx.Vstar).card ≤ 1 := by
          have hk_other : ∃ k2 : Fin 5, ∀ j : Fin 5, j ≠ c_lo → j ∉ insert c0 K_R → j ≠ k → j = k2 := by
            have hrem_card : ((univ.erase c_lo \ insert c0 K_R).erase k).card ≤ 1 := by
              have h3 : (insert c0 K_R).card = 3 := by
                rw [card_insert_of_notMem hKR_disj01.1, hKR_eq2]
              have hsub_u : insert c0 K_R ⊆ univ := subset_univ _
              have hsp := card_sdiff_add_card_eq_card hsub_u
              rw [h3, card_univ, Fintype.card_fin] at hsp
              have hsub_s : univ.erase c_lo \ insert c0 K_R ⊆ univ \ insert c0 K_R :=
                sdiff_subset_sdiff (erase_subset _ _) Subset.rfl
              have hle2 := (card_le_card hsub_s).trans (by omega : (univ \ insert c0 K_R).card ≤ 2)
              have hk_in : k ∈ univ.erase c_lo \ insert c0 K_R :=
                mem_sdiff.mpr ⟨mem_erase.mpr ⟨hkl, mem_univ _⟩, hn⟩
              rw [card_erase_of_mem hk_in]; omega
            by_cases h0 : ((univ.erase c_lo \ insert c0 K_R).erase k).card = 0
            · refine ⟨0, fun j hjl hjn hjk => ?_⟩
              have : j ∈ (univ.erase c_lo \ insert c0 K_R).erase k :=
                mem_erase.mpr ⟨hjk, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hjl, mem_univ _⟩, hjn⟩⟩
              rw [card_eq_zero.mp h0] at this; exact absurd this (notMem_empty _)
            · obtain ⟨k2, hk2_eq⟩ := card_eq_one.mp (by omega : ((univ.erase c_lo \ insert c0 K_R).erase k).card = 1)
              refine ⟨k2, fun j hjl hjn hjk => ?_⟩
              have : j ∈ (univ.erase c_lo \ insert c0 K_R).erase k :=
                mem_erase.mpr ⟨hjk, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hjl, mem_univ _⟩, hjn⟩⟩
              rw [hk2_eq] at this; exact mem_singleton.mp this
          obtain ⟨k2, hk2⟩ := hk_other
          have hsub : ctx.bOf c_lo ∩ ctx.Vstar ⊆ ctx.bOf c_lo ∩ ctx.sOf k2 := fun v hv => by
            obtain ⟨j, _, hvj⟩ := mem_biUnion.mp (mem_inter.mp hv).2
            have hvb2 := (mem_inter.mp hv).1
            have hjl : j ≠ c_lo := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (h ▸ (mem_erase.mp hvj).2) hvb2
            have hjk : j ≠ k := fun h => disjoint_left.mp hkSW (h ▸ hvj) hvb2
            have hjn : j ∉ insert c0 K_R := fun h => disjoint_left.mp (hKR_disj_b2 j h hjl) hvj hvb2
            exact mem_inter.mpr ⟨hvb2, hk2 j hjl hjn hjk ▸ (mem_erase.mp hvj).2⟩
          exact (card_le_card hsub).trans
            (ctx.hlin3 (ctx.hbOf_mem c_lo) (ctx.hsOf_mem k2) (fun h => ctx.hbOf_nv0 c_lo (h ▸ ctx.hsOf_v0 k2)))
        have hpart : (ctx.bOf c_lo ∩ ctx.Vstar).card + (ctx.bOf c_lo ∩ ctx.Out).card = 3 := by
          have hsp : ctx.bOf c_lo = (ctx.bOf c_lo ∩ ctx.Vstar) ∪ (ctx.bOf c_lo ∩ ctx.Out) := by
            ext v; simp only [mem_union, mem_inter]
            constructor
            · intro hv; by_cases hV : v ∈ ctx.Vstar
              · exact Or.inl ⟨hv, hV⟩
              · exact Or.inr ⟨hv, mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c_lo (h ▸ hv), mem_univ _⟩, hV⟩⟩
            · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
          have hd : Disjoint (ctx.bOf c_lo ∩ ctx.Vstar) (ctx.bOf c_lo ∩ ctx.Out) :=
            disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
          rw [← card_union_of_disjoint hd, ← hsp]; exact ctx.card3 (ctx.hbOf_mem c_lo)
        omega
      -- Therefore Alo ⊆ Wstar \ (A0 ∪ A1) ⊆ Out \ bOf c_lo!
      have hAlo_sub_Out : Alo ⊆ ctx.Out \ ctx.bOf c_lo := fun v hv => by
        have hvW := hwp.2.2.2 v (hAlo_wl v hv)
        rcases mem_union.mp hvW with hvS | hvO
        · exfalso
          obtain ⟨k, hk, hvk⟩ := mem_biUnion.mp hvS
          have hk_in := hSW_sub hk
          have hv_in : v ∈ A0 ∪ A1 := by
            rcases mem_insert.mp hk_in with rfl | hkR
            · exact mem_union_right _ (hs0_sub hvk)
            · have hvR : v ∈ R01 := (mem_filter.mp hkR).2 hvk
              rw [← hR01_eq] at hvR
              rcases mem_insert.mp hvR with rfl | hvA0
              · exact mem_union_right _ ha1_A1
              · exact mem_union_left _ hvA0
          exact (mem_union.mp hv_in).elim (fun h => disjoint_left.mp hdisj0l h hv)
            (fun h => disjoint_left.mp hdisj1l h hv)
        · exact hvO
      -- Since |bOf c_lo ∩ Out| = 1 (from hpart: ≤ 2 stars + ≤ 1 Out = 3), |Out \ bOf c_lo| = 1 < 2 = |Alo|!
      have hm2_ge1 : 1 ≤ (ctx.bOf c_lo ∩ ctx.Out).card := by
        have hle := card_le_card hAlo_sub_Out
        -- Wait: also prove m2 ≥ 1 directly from bOf c_lo ∩ Vstar ⊆ sOf c1 ∪ sOf k_rem (card ≤ 2)!
        have hVstar_le2 : (ctx.bOf c_lo ∩ ctx.Vstar).card ≤ 2 := by
          have hsub : ctx.bOf c_lo ∩ ctx.Vstar ⊆ (ctx.bOf c_lo ∩ ctx.sOf c1) ∪ (ctx.bOf c_lo ∩ ctx.sOf k_rem) := by
            intro v hv
            obtain ⟨j, _, hvj⟩ := mem_biUnion.mp (mem_inter.mp hv).2
            have hvb2 := (mem_inter.mp hv).1
            have hjl : j ≠ c_lo := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (h ▸ (mem_erase.mp hvj).2) hvb2
            have hjn : j ∉ insert c0 K_R := fun h => disjoint_left.mp (hKR_disj_b2 j h hjl) hvj hvb2
            by_cases hj1 : j = c1
            · exact mem_union_left _ (mem_inter.mpr ⟨hvb2, hj1 ▸ (mem_erase.mp hvj).2⟩)
            · have hj0 : j ≠ c0 := fun h => hjn (h ▸ mem_insert_self _ _)
              have hj_in : j ∈ (univ.erase c0).erase c1 \ K_R :=
                mem_sdiff.mpr ⟨mem_erase.mpr ⟨hj1, mem_erase.mpr ⟨hj0, mem_univ _⟩⟩, fun h => hjn (mem_insert_of_mem h)⟩
              rw [hk_rem_eq] at hj_in
              exact mem_union_right _ (mem_inter.mpr ⟨hvb2, mem_singleton.mp hj_in ▸ (mem_erase.mp hvj).2⟩)
          calc (ctx.bOf c_lo ∩ ctx.Vstar).card
              ≤ ((ctx.bOf c_lo ∩ ctx.sOf c1) ∪ (ctx.bOf c_lo ∩ ctx.sOf k_rem)).card := card_le_card hsub
            _ ≤ (ctx.bOf c_lo ∩ ctx.sOf c1).card + (ctx.bOf c_lo ∩ ctx.sOf k_rem).card := card_union_le _ _
            _ ≤ 1 + 1 := Nat.add_le_add
                (ctx.hlin3 (ctx.hbOf_mem c_lo) (ctx.hsOf_mem c1) (fun h => ctx.hbOf_nv0 c_lo (h ▸ ctx.hsOf_v0 c1)))
                (ctx.hlin3 (ctx.hbOf_mem c_lo) (ctx.hsOf_mem k_rem) (fun h => ctx.hbOf_nv0 c_lo (h ▸ ctx.hsOf_v0 k_rem)))
            _ = 2 := rfl
        have hpart : (ctx.bOf c_lo ∩ ctx.Vstar).card + (ctx.bOf c_lo ∩ ctx.Out).card = 3 := by
          have hsp : ctx.bOf c_lo = (ctx.bOf c_lo ∩ ctx.Vstar) ∪ (ctx.bOf c_lo ∩ ctx.Out) := by
            ext v; simp only [mem_union, mem_inter]
            constructor
            · intro hv; by_cases hV : v ∈ ctx.Vstar
              · exact Or.inl ⟨hv, hV⟩
              · exact Or.inr ⟨hv, mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c_lo (h ▸ hv), mem_univ _⟩, hV⟩⟩
            · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
          have hd : Disjoint (ctx.bOf c_lo ∩ ctx.Vstar) (ctx.bOf c_lo ∩ ctx.Out) :=
            disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
          rw [← card_union_of_disjoint hd, ← hsp]; exact ctx.card3 (ctx.hbOf_mem c_lo)
        omega
      have hle := card_le_card hAlo_sub_Out
      have hsp := card_sdiff_add_card_inter ctx.Out (ctx.bOf c_lo)
      rw [ctx.card_Out, inter_comm] at hsp
      rw [hAlo_card] at hle; omega
    · -- c_lo ∉ K_R (so c_lo = k_rem)! Then bOf c_lo is disjoint from ALL 4 stars {c_lo, c0} ∪ K_R!
      -- So bOf c_lo ⊆ sOf c1 ∪ Out, hence |bOf c_lo| ≤ |bOf c_lo ∩ sOf c1| + |bOf c_lo ∩ Out| ≤ 1 + 1 = 2 < 3!
      have hsub : ctx.bOf c_lo ⊆ (ctx.bOf c_lo ∩ ctx.sOf c1) ∪ (ctx.bOf c_lo ∩ ctx.Out) := by
        intro v hv
        by_cases hV : v ∈ ctx.Vstar
        · obtain ⟨j, _, hvj⟩ := mem_biUnion.mp hV
          have hjl : j ≠ c_lo := fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (h ▸ (mem_erase.mp hvj).2) hv
          have hjn : j ∉ insert c0 K_R := fun h => disjoint_left.mp (hKR_disj_b2 j h hjl) hvj hv
          have hj1 : j = c1 := by
            by_contra hne
            have hj_in : j ∈ (univ.erase c0).erase c1 \ K_R :=
              mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, mem_erase.mpr ⟨fun h => hjn (h ▸ mem_insert_self _ _), mem_univ _⟩⟩,
                fun h => hjn (mem_insert_of_mem h)⟩
            have hcl_in : c_lo ∈ (univ.erase c0).erase c1 \ K_R :=
              mem_sdiff.mpr ⟨mem_erase.mpr ⟨hc1l.symm, mem_erase.mpr ⟨hc0l.symm, mem_univ _⟩⟩, hcl_KR⟩
            rw [hk_rem_eq] at hj_in hcl_in
            exact hjl (mem_singleton.mp hj_in |>.trans (mem_singleton.mp hcl_in).symm)
          exact mem_union_left _ (mem_inter.mpr ⟨hv, hj1 ▸ (mem_erase.mp hvj).2⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hv,
            mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c_lo (h ▸ hv), mem_univ _⟩, hV⟩⟩)
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      have h1 := ctx.hlin3 (ctx.hbOf_mem c_lo) (ctx.hsOf_mem c1) (fun h => ctx.hbOf_nv0 c_lo (h ▸ ctx.hsOf_v0 c1))
      rw [ctx.card3 (ctx.hbOf_mem c_lo)] at hle; omega
  · -- Case |U0 ∩ U1| = 1!
    have hU01_eq1 : ((ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0).card = 1 := by omega
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp hU01_eq1
    have hw_mem : w ∈ (ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0 := hw_eq.symm ▸ mem_singleton_self w
    have hw0 : w ≠ ctx.v0 := (mem_erase.mp hw_mem).1
    have hwU0 : w ∈ ctx.U5 c0 := (mem_inter.mp (mem_erase.mp hw_mem).2).1
    have hwU1 : w ∈ ctx.U5 c1 := (mem_inter.mp (mem_erase.mp hw_mem).2).2
    have hwb0 : w ∈ ctx.bOf c0 := (mem_union.mp hwU0).resolve_left fun h =>
      disjoint_left.mp hS0_disj_U1 (mem_erase.mpr ⟨hw0, h⟩) hwU1
    have hU01_union9 : (U0 ∪ U1).card = 9 := by
      have h2 : (ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0 = U0 ∩ U1 := by
        ext z; simp [U0, U1, mem_erase, mem_inter]; tauto
      have hsp := card_union_add_card_inter U0 U1
      rw [hU0_card, hU1_card, ← h2, hU01_eq1] at hsp; omega
    let R01 := V \ (U0 ∪ U1)
    have hR01_card : R01.card = 3 := by
      have hsub : U0 ∪ U1 ⊆ V := union_subset (fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩)
        (fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩)
      have hsp := card_sdiff_add_card_eq_card hsub
      dsimp only [R01]; rw [hU01_union9, hV_card] at hsp; omega
    have ha1_nA0 : a1 ∉ A0 := fun h => disjoint_left.mp hdisj01 h ha1_A1
    have ha1_R01 : a1 ∈ R01 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => ha1_w0.1 (h ▸ ctx.v0_mem_U5 c0), mem_univ _⟩,
      fun h => (mem_union.mp h).elim (fun h' => ha1_nU0 (mem_erase.mp h').2)
        (fun h' => ha1_w1.1 (mem_erase.mp h').2)⟩
    -- Notice A0 must hit U1 (since |A0 \ U1| + 1 ≤ |R01| = 3 → |A0 \ U1| ≤ 2 → |A0 ∩ U1| ≥ 1)!
    have hA0_hit_U1 : (A0 ∩ ctx.U5 c1).Nonempty := by
      by_contra h; rw [not_nonempty_iff_eq_empty] at h
      have hsub : insert a1 A0 ⊆ R01 := insert_subset ha1_R01 fun v hv =>
        mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun he => (hA0_w0 v hv).1 (he ▸ ctx.v0_mem_U5 c0), mem_univ _⟩,
          fun hu => (mem_union.mp hu).elim (fun h' => (hA0_w0 v hv).1 (mem_erase.mp h').2)
            (fun h' => by
              have : v ∈ A0 ∩ ctx.U5 c1 := mem_inter.mpr ⟨hv, (mem_erase.mp h').2⟩
              rw [h] at this; exact notMem_empty _ this)⟩
      have hle := card_le_card hsub
      rw [card_insert_of_notMem ha1_nA0, hA0_card, hR01_card] at hle; omega
    -- Split on whether bOf c_lo hits bOf c0 AND whether S2 hits bOf c0!
    by_cases hb2_hit_b0 : (ctx.bOf c_lo ∩ ctx.bOf c0).Nonempty
    · -- bOf c_lo hits bOf c0, so NO vertex of bOf c_lo is weak at c0 (A0 ∩ bOf c_lo = ∅)!
      obtain ⟨xb, hxb_in⟩ := hb2_hit_b0
      have hA0_nb2 : ∀ v ∈ A0, v ∉ ctx.bOf c_lo := fun v hv hvb2 => by
        have hd := ctx.weak_triple_disj (ctx.hbOf_mem c_lo) hvb2 (fun h => ctx.hbOf_nv0 c_lo (h ▸ hvb2)) (hA0_w0 v hv)
        exact disjoint_left.mp hd (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c_lo (h ▸ (mem_inter.mp hxb_in).1),
          (mem_inter.mp hxb_in).1⟩) (mem_union_right _ (mem_inter.mp hxb_in).2)
      by_cases hs2_hit_b0 : (S2 ∩ ctx.bOf c0).Nonempty
      · -- BOTH bOf c_lo AND S2 hit bOf c0 → A0 ∩ U2 = ∅ → A0 ∪ Alo ⊆ Wstar \ S0 (size 2 + m2 ≤ 4 < 5)!
        obtain ⟨xs, hxs_in⟩ := hs2_hit_b0
        have hA0_ns2 : ∀ v ∈ A0, v ∉ S2 := fun v hv hvs2 => by
          have hd := ctx.weak_triple_disj (ctx.hsOf_mem c_lo) (mem_erase.mp hvs2).2
            (mem_erase.mp hvs2).1 (hA0_w0 v hv)
          exact disjoint_left.mp hd (mem_inter.mp hxs_in).1 (mem_union_right _ (mem_inter.mp hxs_in).2)
        have hA0_sub_W : A0 ⊆ Wstar \ S0 := fun v hv =>
          mem_sdiff.mpr ⟨hwp.2.2.2 v ((hR1 v (mem_union_left _ hv)).resolve_left fun hvU2 =>
            (mem_union.mp hvU2).elim (fun hs => hA0_ns2 v hv (mem_erase.mpr ⟨fun h => (hA0_w0 v hv).1 (h ▸ ctx.v0_mem_U5 c0), hs⟩))
              (hA0_nb2 v hv)), fun hs => disjoint_left.mp hdisj01 hv (hs0_sub hs)⟩
        have hAlo_sub_W : Alo ⊆ Wstar \ S0 := fun v hv =>
          mem_sdiff.mpr ⟨hwp.2.2.2 v (hAlo_wl v hv), fun hs => disjoint_left.mp hdisj1l (hs0_sub hs) hv⟩
        have hle := card_le_card (union_subset hA0_sub_W hAlo_sub_W)
        have hsp := card_sdiff_add_card_eq_card hS0_sub_Wstar
        rw [card_union_of_disjoint hdisj0l, hA0_card, hAlo_card] at hle
        rw [hS0_card, hwp.2.1] at hsp; omega
      · -- bOf c_lo hits bOf c0 at xb, S2 ∩ bOf c0 = ∅!
        -- So bOf c0 ∩ U2 = {xb}, and bOf c0 \ {xb} (size 2) is disjoint from U2 AND disjoint from W2!
        have hb0_nW2 : ∀ v ∈ ctx.bOf c0, ¬ ctx.isWeakM5 tight2 M5 v c_lo := fun v hvb hvw => by
          have hd := ctx.weak_triple_disj (ctx.hbOf_mem c0) hvb (fun h => ctx.hbOf_nv0 c0 (h ▸ hvb)) hvw
          exact disjoint_left.mp hd (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c0 (h ▸ (mem_inter.mp hxb_in).2),
            (mem_inter.mp hxb_in).2⟩) (mem_union_right _ (mem_inter.mp hxb_in).1)
        have hb0_er_nU2 : ∀ v ∈ (ctx.bOf c0).erase xb, v ∉ ctx.U5 c_lo := fun v hv hvU2 => by
          rcases mem_union.mp hvU2 with hs | hb
          · exact hs2_hit_b0 ⟨v, mem_inter.mpr ⟨mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c0 (h ▸ (mem_erase.mp hv).2), hs⟩,
              (mem_erase.mp hv).2⟩⟩
          · have hsub : ({v, xb} : Finset (Fin 13)) ⊆ ctx.bOf c0 ∩ ctx.bOf c_lo :=
              insert_subset (mem_inter.mpr ⟨(mem_erase.mp hv).2, hb⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hxb_in).2, (mem_inter.mp hxb_in).1⟩))
            have hle := (card_le_card hsub).trans
              (ctx.hlin3 (ctx.hbOf_mem c0) (ctx.hbOf_mem c_lo) (fun h => hc0l (ctx.bOf_inj h)))
            rw [card_pair (mem_erase.mp hv).1] at hle; omega
        -- Count V \ (S0 ∪ U2) (size 5): pairwise disjoint subsets (bOf c0).erase xb (2), Alo (2), (insert a1 A0) \ U2!
        -- Forces |(insert a1 A0) \ U2| ≤ 1, i.e. |(insert a1 A0) ∩ U2| ≥ 3!
        -- Since A0 ∩ bOf c_lo = ∅, A0 ∩ U2 ⊆ S2 (size ≤ 2) and |{a1} ∩ U2| ≤ 1 → S2 ⊆ A0 AND a1 ∈ bOf c_lo!
        have hV_S0U2 : (V \ (S0 ∪ U2)).card = 5 := by
          have hsub : S0 ∪ U2 ⊆ V := union_subset (fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩)
            (fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩)
          have hsp := card_sdiff_add_card_eq_card hsub
          rw [card_union_of_disjoint (hS0_disj_U2.mono_right (erase_subset _ _)), hS0_card, hU2_card, hV_card] at hsp
          omega
        have h3_in_U2 : 3 ≤ (insert a1 A0 ∩ U2).card := by
          have hsub : ((ctx.bOf c0).erase xb ∪ Alo) ∪ (insert a1 A0 \ U2) ⊆ V \ (S0 ∪ U2) := by
            intro v hv
            rcases mem_union.mp hv with hv1 | hv2
            · rcases mem_union.mp hv1 with hvb | hvAl
              · refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c0 (h ▸ (mem_erase.mp hvb).2), mem_univ _⟩,
                  fun hu => (mem_union.mp hu).elim
                    (fun hs => disjoint_left.mp (ctx.disj_sOf_bOf c0) (mem_erase.mp hs).2 (mem_erase.mp hvb).2)
                    (fun hu2 => hb0_er_nU2 v hvb (mem_erase.mp hu2).2)⟩
              · refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => (hAlo_wl v hvAl).1 (h ▸ ctx.v0_mem_U5 c_lo), mem_univ _⟩,
                  fun hu => (mem_union.mp hu).elim (fun hs => disjoint_left.mp hdisj1l (hs0_sub hs) hvAl)
                    (fun hu2 => (hAlo_wl v hvAl).1 (mem_erase.mp hu2).2)⟩
            · have hv_in := (mem_sdiff.mp hv2).1
              have hvnU2 := (mem_sdiff.mp hv2).2
              rcases mem_insert.mp hv_in with rfl | hvA0
              · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => ha1_w0.1 (h ▸ ctx.v0_mem_U5 c0), mem_univ _⟩,
                  fun hu => (mem_union.mp hu).elim ha1_nS0 hvnU2⟩
              · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => (hA0_w0 v hvA0).1 (h ▸ ctx.v0_mem_U5 c0), mem_univ _⟩,
                  fun hu => (mem_union.mp hu).elim (fun hs => disjoint_left.mp hdisj01 hvA0 (hs0_sub hs)) hvnU2⟩
          have hd1 : Disjoint ((ctx.bOf c0).erase xb) Alo := disjoint_left.mpr fun v hvb hvAl =>
            hb0_nW2 v (mem_erase.mp hvb).2 (hAlo_wl v hvAl)
          have hd2 : Disjoint ((ctx.bOf c0).erase xb ∪ Alo) (insert a1 A0 \ U2) :=
            disjoint_left.mpr fun v hv1 hv2 => by
              have hvin := (mem_sdiff.mp hv2).1
              have hvnU2 := (mem_sdiff.mp hv2).2
              rcases mem_union.mp hv1 with hvb | hvAl
              · rcases mem_insert.mp hvin with rfl | hvA0
                · exact ha1_nU0 (mem_union_right _ (mem_erase.mp hvb).2)
                · exact (hA0_w0 v hvA0).1 (mem_union_right _ (mem_erase.mp hvb).2)
              · rcases mem_insert.mp hvin with rfl | hvA0
                · exact disjoint_left.mp hdisj1l ha1_A1 hvAl
                · exact disjoint_left.mp hdisj0l hvA0 hvAl
          have hle := card_le_card hsub
          rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1,
            card_erase_of_mem (mem_inter.mp hxb_in).2, ctx.card3 (ctx.hbOf_mem c0),
            hAlo_card, hV_S0U2] at hle
          have hsp := card_sdiff_add_card_inter (insert a1 A0) U2
          rw [card_insert_of_notMem ha1_nA0, hA0_card] at hsp; omega
        have hA0_U2_sub_S2 : A0 ∩ U2 ⊆ S2 := fun v hv =>
          mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hv).2).1,
            (mem_union.mp (mem_erase.mp (mem_inter.mp hv).2).2).resolve_right (hA0_nb2 v (mem_inter.mp hv).1)⟩
        have hA0_U2_le2 : (A0 ∩ U2).card ≤ 2 := (card_le_card hA0_U2_sub_S2).trans (by rw [hS2_card])
        have ha1_in_U2 : a1 ∈ U2 := by
          by_contra hn
          have heq : insert a1 A0 ∩ U2 = A0 ∩ U2 := by
            ext v; simp only [mem_inter, mem_insert]; constructor
            · rintro ⟨rfl | hA0, hU2⟩; exact absurd hU2 hn; exact ⟨hA0, hU2⟩
            · rintro ⟨hA0, hU2⟩; exact ⟨Or.inr hA0, hU2⟩
          rw [heq] at h3_in_U2; omega
        have hA0_U2_eq2 : (A0 ∩ U2).card = 2 := by
          have hle : (insert a1 A0 ∩ U2).card ≤ 1 + (A0 ∩ U2).card := by
            have hsub : insert a1 A0 ∩ U2 ⊆ insert a1 (A0 ∩ U2) := fun v hv => by
              rcases mem_insert.mp (mem_inter.mp hv).1 with rfl | hA0
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem (mem_inter.mpr ⟨hA0, (mem_inter.mp hv).2⟩)
            exact (card_le_card hsub).trans (by have := card_insert_le a1 (A0 ∩ U2); omega)
          omega
        have hS2_sub_A0 : S2 ⊆ A0 := by
          have heq := eq_of_subset_of_card_le hA0_U2_sub_S2 (by rw [hS2_card, hA0_U2_eq2])
          rw [← heq]; exact inter_subset_left
        have ha1_b2 : a1 ∈ ctx.bOf c_lo := (mem_union.mp (mem_erase.mp ha1_in_U2).2).resolve_left fun hs =>
          ha1_nA0 (hS2_sub_A0 (mem_erase.mpr ⟨(mem_erase.mp ha1_in_U2).1, hs⟩))
        -- Now S2 ⊆ A0 ⊆ U1 ∪ W1 → S2 is disjoint from U1!
        have hS2_disj_U1 : Disjoint S2 (ctx.U5 c1) :=
          ctx.full_star_disj_U5 hc1l.symm (fun v hv => hA0_r2 v (hS2_sub_A0 hv))
        -- And a1 ∈ A1 ∩ bOf c_lo, a1 ∈ W1 → bOf c_lo is disjoint from U1!
        have hb2_disj_U1 : Disjoint (ctx.bOf c_lo) (ctx.U5 c1) := by
          have hd := ctx.weak_triple_disj (ctx.hbOf_mem c_lo) ha1_b2
            (fun h => ctx.hbOf_nv0 c_lo (h ▸ ha1_b2)) ha1_w1
          exact disjoint_left.mpr fun v hv => disjoint_left.mp hd
            (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c_lo (h ▸ hv), hv⟩)
        -- Therefore S0 (2), S2 (2), U1 (5) are pairwise disjoint (size 9), so V \ (S0 ∪ S2 ∪ U1) has size 3!
        -- AND bOf c_lo (size 3) ⊆ V \ (S0 ∪ S2 ∪ U1), AND (bOf c0).erase w (size 2) ⊆ V \ (S0 ∪ S2 ∪ U1)!
        -- Hence (bOf c0).erase w ⊆ bOf c_lo → |bOf c0 ∩ bOf c_lo| ≥ 2, contradiction!
        have h9_card : (S0 ∪ S2 ∪ U1).card = 9 := by
          have hd1 : Disjoint S0 S2 := ctx.star_disj hc0l
          have hd2 : Disjoint (S0 ∪ S2) U1 := disjoint_union_left.mpr
            ⟨hS0_disj_U1.mono_right (erase_subset _ _), hS2_disj_U1.mono_right (erase_subset _ _)⟩
          rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hS0_card, hS2_card, hU1_card]
        have hV9_card : (V \ (S0 ∪ S2 ∪ U1)).card = 3 := by
          have hsub : S0 ∪ S2 ∪ U1 ⊆ V := union_subset
            (union_subset (fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩)
              (fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩))
            (fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩)
          have hsp := card_sdiff_add_card_eq_card hsub
          rw [h9_card, hV_card] at hsp; omega
        have hb2_sub_V9 : ctx.bOf c_lo ⊆ V \ (S0 ∪ S2 ∪ U1) := fun v hv =>
          mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c_lo (h ▸ hv), mem_univ _⟩, fun hu =>
            (mem_union.mp hu).elim
              (fun h02 => (mem_union.mp h02).elim
                (fun hs0 => disjoint_left.mp hS0_disj_U2 hs0 (mem_union_right _ hv))
                (fun hs2 => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hs2).2 hv))
              (fun hu1 => disjoint_left.mp hb2_disj_U1 hv (mem_erase.mp hu1).2)⟩
        have hb2_eq_V9 : ctx.bOf c_lo = V \ (S0 ∪ S2 ∪ U1) :=
          eq_of_subset_of_card_le hb2_sub_V9 (by rw [hV9_card, ctx.card3 (ctx.hbOf_mem c_lo)])
        have hb0_er_sub : (ctx.bOf c0).erase w ⊆ ctx.bOf c_lo := by
          rw [hb2_eq_V9]
          intro v hv
          have hvw := (mem_erase.mp hv).1
          have hvb0 := (mem_erase.mp hv).2
          have hv0 : v ≠ ctx.v0 := fun h => ctx.hbOf_nv0 c0 (h ▸ hvb0)
          refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, fun hu => ?_⟩
          rcases mem_union.mp hu with h02 | hu1
          · rcases mem_union.mp h02 with hs0 | hs2
            · exact disjoint_left.mp (ctx.disj_sOf_bOf c0) (mem_erase.mp hs0).2 hvb0
            · exact hs2_hit_b0 ⟨v, mem_inter.mpr ⟨hs2, hvb0⟩⟩
          · have hv_in : v ∈ (ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0 :=
              mem_erase.mpr ⟨hv0, mem_inter.mpr ⟨mem_union_right _ hvb0, (mem_erase.mp hu1).2⟩⟩
            rw [hw_eq] at hv_in; exact hvw (mem_singleton.mp hv_in)
        have hle := (card_le_card (subset_inter (erase_subset _ _) hb0_er_sub)).trans
          (ctx.hlin3 (ctx.hbOf_mem c0) (ctx.hbOf_mem c_lo) (fun h => hc0l (ctx.bOf_inj h)))
        rw [card_erase_of_mem hwb0, ctx.card3 (ctx.hbOf_mem c0)] at hle; omega
    · -- bOf c_lo ∩ bOf c0 = ∅! (Hence bOf c_lo ∩ U0 = ∅ since S0 ∩ bOf c_lo = ∅!)
      have hb2_disj_U0 : Disjoint (ctx.bOf c_lo) (ctx.U5 c0) := by
        rw [disjoint_left]
        intro v hvb2 hvU0
        rcases mem_union.mp hvU0 with hs0 | hb0
        · exact disjoint_left.mp hS0_disj_U2
            (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c_lo (h ▸ hvb2), hs0⟩) (mem_union_right _ hvb2)
        · exact hb2_hit_b0 ⟨v, mem_inter.mpr ⟨hvb2, hb0⟩⟩
      by_cases hs2_hit_b0 : (S2 ∩ ctx.bOf c0).Nonempty
      · -- S2 hits bOf c0 at xs, and bOf c_lo ∩ U0 = ∅!
        obtain ⟨xs, hxs_in⟩ := hs2_hit_b0
        have hxs_S2 := (mem_inter.mp hxs_in).1
        have hxs_b0 := (mem_inter.mp hxs_in).2
        -- NO vertex of S2 is weak at c0 (A0 ∩ S2 = ∅)!
        have hA0_ns2 : ∀ v ∈ A0, v ∉ S2 := fun v hv hvs2 => by
          have hd := ctx.weak_triple_disj (ctx.hsOf_mem c_lo) (mem_erase.mp hvs2).2
            (mem_erase.mp hvs2).1 (hA0_w0 v hv)
          exact disjoint_left.mp hd hxs_S2 (mem_union_right _ hxs_b0)
        -- bOf c0 hits U2 (at xs), so bOf c0 ∩ W2 = ∅ and (bOf c0).erase xs is disjoint from U2!
        have hb0_nW2 : ∀ v ∈ ctx.bOf c0, ¬ ctx.isWeakM5 tight2 M5 v c_lo := fun v hvb hvw => by
          have hd := ctx.weak_triple_disj (ctx.hbOf_mem c0) hvb (fun h => ctx.hbOf_nv0 c0 (h ▸ hvb)) hvw
          exact disjoint_left.mp hd (mem_erase.mpr ⟨(mem_erase.mp hxs_S2).1, hxs_b0⟩)
            (mem_union_left _ (mem_erase.mp hxs_S2).2)
        have hb0_er_nU2 : ∀ v ∈ (ctx.bOf c0).erase xs, v ∉ ctx.U5 c_lo := fun v hv hvU2 => by
          rcases mem_union.mp hvU2 with hs | hb
          · have hsub : ({v, xs} : Finset (Fin 13)) ⊆ ctx.bOf c0 ∩ ctx.sOf c_lo :=
              insert_subset (mem_inter.mpr ⟨(mem_erase.mp hv).2, hs⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxs_b0, (mem_erase.mp hxs_S2).2⟩))
            have hle := (card_le_card hsub).trans
              (ctx.hlin3 (ctx.hbOf_mem c0) (ctx.hsOf_mem c_lo) (fun h => ctx.hbOf_nv0 c0 (h ▸ ctx.hsOf_v0 c_lo)))
            rw [card_pair (mem_erase.mp hv).1] at hle; omega
          · exact disjoint_left.mp hb2_disj_U0 hb (mem_union_right _ (mem_erase.mp hv).2)
        -- Same count in V \ (S0 ∪ U2) (size 5): |(insert a1 A0) ∩ U2| ≥ 3!
        have hV_S0U2 : (V \ (S0 ∪ U2)).card = 5 := by
          have hsub : S0 ∪ U2 ⊆ V := union_subset (fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩)
            (fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩)
          have hsp := card_sdiff_add_card_eq_card hsub
          rw [card_union_of_disjoint (hS0_disj_U2.mono_right (erase_subset _ _)), hS0_card, hU2_card, hV_card] at hsp
          omega
        have h3_in_U2 : 3 ≤ (insert a1 A0 ∩ U2).card := by
          have hsub : ((ctx.bOf c0).erase xs ∪ Alo) ∪ (insert a1 A0 \ U2) ⊆ V \ (S0 ∪ U2) := by
            intro v hv
            rcases mem_union.mp hv with hv1 | hv2
            · rcases mem_union.mp hv1 with hvb | hvAl
              · refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c0 (h ▸ (mem_erase.mp hvb).2), mem_univ _⟩,
                  fun hu => (mem_union.mp hu).elim
                    (fun hs => disjoint_left.mp (ctx.disj_sOf_bOf c0) (mem_erase.mp hs).2 (mem_erase.mp hvb).2)
                    (fun hu2 => hb0_er_nU2 v hvb (mem_erase.mp hu2).2)⟩
              · refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => (hAlo_wl v hvAl).1 (h ▸ ctx.v0_mem_U5 c_lo), mem_univ _⟩,
                  fun hu => (mem_union.mp hu).elim (fun hs => disjoint_left.mp hdisj1l (hs0_sub hs) hvAl)
                    (fun hu2 => (hAlo_wl v hvAl).1 (mem_erase.mp hu2).2)⟩
            · have hv_in := (mem_sdiff.mp hv2).1
              have hvnU2 := (mem_sdiff.mp hv2).2
              rcases mem_insert.mp hv_in with rfl | hvA0
              · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => ha1_w0.1 (h ▸ ctx.v0_mem_U5 c0), mem_univ _⟩,
                  fun hu => (mem_union.mp hu).elim ha1_nS0 hvnU2⟩
              · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => (hA0_w0 v hvA0).1 (h ▸ ctx.v0_mem_U5 c0), mem_univ _⟩,
                  fun hu => (mem_union.mp hu).elim (fun hs => disjoint_left.mp hdisj01 hvA0 (hs0_sub hs)) hvnU2⟩
          have hd1 : Disjoint ((ctx.bOf c0).erase xs) Alo := disjoint_left.mpr fun v hvb hvAl =>
            hb0_nW2 v (mem_erase.mp hvb).2 (hAlo_wl v hvAl)
          have hd2 : Disjoint ((ctx.bOf c0).erase xs ∪ Alo) (insert a1 A0 \ U2) :=
            disjoint_left.mpr fun v hv1 hv2 => by
              have hvin := (mem_sdiff.mp hv2).1
              rcases mem_union.mp hv1 with hvb | hvAl
              · rcases mem_insert.mp hvin with rfl | hvA0
                · exact ha1_nU0 (mem_union_right _ (mem_erase.mp hvb).2)
                · exact (hA0_w0 v hvA0).1 (mem_union_right _ (mem_erase.mp hvb).2)
              · rcases mem_insert.mp hvin with rfl | hvA0
                · exact disjoint_left.mp hdisj1l ha1_A1 hvAl
                · exact disjoint_left.mp hdisj0l hvA0 hvAl
          have hle := card_le_card hsub
          rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1,
            card_erase_of_mem hxs_b0, ctx.card3 (ctx.hbOf_mem c0),
            hAlo_card, hV_S0U2] at hle
          have hsp := card_sdiff_add_card_inter (insert a1 A0) U2
          rw [card_insert_of_notMem ha1_nA0, hA0_card] at hsp; omega
        -- Notice a1 ∉ S2 (because xs ∈ S2 ∩ bOf c0 and a1 ∈ W0)!
        have ha1_nS2 : a1 ∉ S2 := fun h => by
          have hd := ctx.weak_triple_disj (ctx.hsOf_mem c_lo) (mem_erase.mp h).2 (mem_erase.mp h).1 ha1_w0
          exact disjoint_left.mp hd hxs_S2 (mem_union_right _ hxs_b0)
        by_cases ha1_b2 : a1 ∈ ctx.bOf c_lo
        · -- Case 2a: a1 ∈ bOf c_lo! Then bOf c_lo ∩ U1 = ∅ (since a1 ∈ W1), so bOf c_lo ⊆ R01, hence bOf c_lo = R01!
          have hb2_disj_U1 : Disjoint (ctx.bOf c_lo) (ctx.U5 c1) := by
            have hd := ctx.weak_triple_disj (ctx.hbOf_mem c_lo) ha1_b2
              (fun h => ctx.hbOf_nv0 c_lo (h ▸ ha1_b2)) ha1_w1
            exact disjoint_left.mpr fun v hv => disjoint_left.mp hd
              (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c_lo (h ▸ hv), hv⟩)
          have hb2_eq_R01 : ctx.bOf c_lo = R01 := eq_of_subset_of_card_le (fun v hv =>
            mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c_lo (h ▸ hv), mem_univ _⟩, fun hu =>
              (mem_union.mp hu).elim (fun h0 => disjoint_left.mp hb2_disj_U0 hv (mem_erase.mp h0).2)
                (fun h1 => disjoint_left.mp hb2_disj_U1 hv (mem_erase.mp h1).2)⟩)
            (by rw [hR01_card, ctx.card3 (ctx.hbOf_mem c_lo)])
          -- Let y be the other vertex of S2 (S2 = {xs, y}). Since y ∉ bOf c_lo = R01 and y ∉ U0, y ∈ U1 (hence y ∈ bOf c1)!
          obtain ⟨y, hy_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hxs_S2, hS2_card] : (S2.erase xs).card = 1)
          have hy_er : y ∈ S2.erase xs := hy_eq.symm ▸ mem_singleton_self y
          have hy_S2 : y ∈ S2 := (mem_erase.mp hy_er).2
          have hy_U1 : y ∈ U1 := by
            have hyV : y ∈ V := mem_erase.mpr ⟨(mem_erase.mp hy_S2).1, mem_univ _⟩
            have hynR : y ∉ R01 := by rw [← hb2_eq_R01]; exact fun h => disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp hy_S2).2 h
            have hynU0 : y ∉ U0 := fun h => by
              rcases mem_union.mp (mem_erase.mp h).2 with hs | hb
              · exact disjoint_left.mp (ctx.star_disj hc0l) (mem_erase.mpr ⟨(mem_erase.mp hy_S2).1, hs⟩) hy_S2
              · exact hb0_er_nU2 y (mem_erase.mpr ⟨(mem_erase.mp hy_er).1, hb⟩) (mem_union_left _ (mem_erase.mp hy_S2).2)
            by_contra hynU1
            exact hynR (mem_sdiff.mpr ⟨hyV, fun hu => (mem_union.mp hu).elim hynU0 hynU1⟩)
          have hy_b1 : y ∈ ctx.bOf c1 := (mem_union.mp (mem_erase.mp hy_U1).2).resolve_left fun hs =>
            disjoint_left.mp (ctx.star_disj hc1l) (mem_erase.mpr ⟨(mem_erase.mp hy_S2).1, hs⟩) hy_S2
          -- Now Alo (size 2) and A0 \ bOf c_lo (size ≥ 1, since a1 ∈ bOf c_lo \ A0) are disjoint subsets of U1 \ {w, y} (size 3)!
          -- So EVERY vertex of U1 \ {w, y} is weak at c_lo!
          have hA0_out_pos : 0 < (A0 \ ctx.bOf c_lo).card := by
            have hsub : A0 ∩ ctx.bOf c_lo ⊆ (ctx.bOf c_lo).erase a1 := fun v hv =>
              mem_erase.mpr ⟨fun h => ha1_nA0 (h ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩
            have hle2 : (A0 ∩ ctx.bOf c_lo).card ≤ 2 :=
              (card_le_card hsub).trans (by rw [card_erase_of_mem ha1_b2, ctx.card3 (ctx.hbOf_mem c_lo)])
            have hsp := card_sdiff_add_card_inter A0 (ctx.bOf c_lo); rw [hA0_card] at hsp; omega
          have hU1_wy_sub : Alo ∪ (A0 \ ctx.bOf c_lo) ⊆ (U1.erase w).erase y := by
            intro v hv
            have hvw2 : ctx.isWeakM5 tight2 M5 v c_lo := by
              rcases mem_union.mp hv with hvAl | hvA0
              · exact hAlo_wl v hvAl
              · exact (hR1 v (mem_union_left _ (mem_sdiff.mp hvA0).1)).resolve_left fun hU2 =>
                  (mem_union.mp hU2).elim
                    (fun hs => hA0_ns2 v (mem_sdiff.mp hvA0).1
                      (mem_erase.mpr ⟨fun h => (hA0_w0 v (mem_sdiff.mp hvA0).1).1 (h ▸ ctx.v0_mem_U5 c0), hs⟩))
                    (mem_sdiff.mp hvA0).2
            have hv0 : v ≠ ctx.v0 := fun h => hvw2.1 (h ▸ ctx.v0_mem_U5 c_lo)
            have hvnU0 : v ∉ U0 := fun h => by
              rcases mem_union.mp (mem_erase.mp h).2 with hs | hb
              · exact (mem_union.mp hv).elim (fun hAl => disjoint_left.mp hdisj1l (hs0_sub (mem_erase.mpr ⟨hv0, hs⟩)) hAl)
                  (fun hA0 => (hA0_w0 v (mem_sdiff.mp hA0).1).1 (mem_erase.mp h).2)
              · exact hb0_nW2 v hb hvw2
            have hvnR01 : v ∉ R01 := by rw [← hb2_eq_R01]; exact fun h => hvw2.1 (mem_union_right _ h)
            have hvU1 : v ∈ U1 := by
              by_contra hn
              exact hvnR01 (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, fun hu => (mem_union.mp hu).elim hvnU0 hn⟩)
            exact mem_erase.mpr ⟨fun h => hvw2.1 (h ▸ mem_union_left _ (mem_erase.mp hy_S2).2),
              mem_erase.mpr ⟨fun h => hvnU0 (h ▸ mem_erase.mpr ⟨hw0, hwU0⟩), hvU1⟩⟩
          have hwy_ne : y ≠ w := fun h => by
            have : y ∈ U0 := h ▸ mem_erase.mpr ⟨hw0, hwU0⟩
            rcases mem_union.mp (mem_erase.mp this).2 with hs | hb
            · exact disjoint_left.mp (ctx.star_disj hc0l) (mem_erase.mpr ⟨(mem_erase.mp hy_S2).1, hs⟩) hy_S2
            · exact hb0_er_nU2 y (mem_erase.mpr ⟨(mem_erase.mp hy_er).1, hb⟩) (mem_union_left _ (mem_erase.mp hy_S2).2)
          have hU1_wy_card : ((U1.erase w).erase y).card = 3 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hwy_ne, hy_U1⟩),
              card_erase_of_mem (mem_erase.mpr ⟨hw0, hwU1⟩), hU1_card]
          have hd_alA0 : Disjoint Alo (A0 \ ctx.bOf c_lo) := hdisj0l.symm.mono_right sdiff_subset
          have hU1_wy_eq : Alo ∪ (A0 \ ctx.bOf c_lo) = (U1.erase w).erase y :=
            eq_of_subset_of_card_le hU1_wy_sub (by rw [card_union_of_disjoint hd_alA0, hAlo_card, hU1_wy_card]; omega)
          -- Pick ANY b' ∈ ((bOf c1).erase w).erase y (card ≥ 3 - 2 = 1)!
          -- Then b' ∈ (U1.erase w).erase y = Alo ∪ (A0 \ bOf c_lo), so b' is weak at c_lo!
          -- Contradiction because b' ∈ bOf c1 and y ∈ bOf c1 ∩ S2 ⊆ U2!
          have hb1_rem_pos : 0 < (((ctx.bOf c1).erase w).erase y).card := by
            have h1 : ((ctx.bOf c1).erase w).card ≥ 2 := by
              by_cases hw1 : w ∈ ctx.bOf c1
              · rw [card_erase_of_mem hw1, ctx.card3 (ctx.hbOf_mem c1)]
              · rw [erase_eq_of_notMem hw1, ctx.card3 (ctx.hbOf_mem c1)]; omega
            rw [card_erase_of_mem (mem_erase.mpr ⟨hwy_ne, hy_b1⟩)]; omega
          obtain ⟨b', hb'⟩ := card_pos.mp hb1_rem_pos
          have hb'y := (mem_erase.mp hb').1
          have hb'w := (mem_erase.mp (mem_erase.mp hb').2).1
          have hb'b1 := (mem_erase.mp (mem_erase.mp hb').2).2
          have hb'0 : b' ≠ ctx.v0 := fun h => ctx.hbOf_nv0 c1 (h ▸ hb'b1)
          have hb'in : b' ∈ Alo ∪ (A0 \ ctx.bOf c_lo) := by
            rw [hU1_wy_eq]; exact mem_erase.mpr ⟨hb'y, mem_erase.mpr ⟨hb'w, mem_erase.mpr ⟨hb'0, mem_union_right _ hb'b1⟩⟩⟩
          have hb'w2 : ctx.isWeakM5 tight2 M5 b' c_lo := by
            rcases mem_union.mp hb'in with hAl | hA0
            · exact hAlo_wl b' hAl
            · exact (hR1 b' (mem_union_left _ (mem_sdiff.mp hA0).1)).resolve_left fun hU2 =>
                (mem_union.mp hU2).elim
                  (fun hs => hA0_ns2 b' (mem_sdiff.mp hA0).1 (mem_erase.mpr ⟨hb'0, hs⟩))
                  (mem_sdiff.mp hA0).2
          have hd := ctx.weak_triple_disj (ctx.hbOf_mem c1) hb'b1 hb'0 hb'w2
          exact disjoint_left.mp hd (mem_erase.mpr ⟨(mem_erase.mp hy_S2).1, hy_b1⟩)
            (mem_union_left _ (mem_erase.mp hy_S2).2)
        · -- Case 2b: a1 ∉ bOf c_lo (and a1 ∉ S2), so a1 ∉ U2!
          -- Then |A0 ∩ U2| ≥ 3, hence A0 ⊆ bOf c_lo, hence A0 = bOf c_lo!
          -- Since A0 ⊈ U5 c1 (`hA0_nU1`), ∃ z ∈ bOf c_lo \ U5 c1, so z ∈ A0 \ U5 c1 ⊆ W1!
          -- By weak_triple_disj on bOf c_lo, bOf c_lo is disjoint from U5 c1, contradicting hA0_hit_U1!
          have ha1_nU2 : a1 ∉ U2 := fun h =>
            (mem_union.mp (mem_erase.mp h).2).elim (fun hs => ha1_nS2 (mem_erase.mpr ⟨(mem_erase.mp h).1, hs⟩)) ha1_b2
          have hA0_U2_ge3 : 3 ≤ (A0 ∩ U2).card := by
            have heq : insert a1 A0 ∩ U2 = A0 ∩ U2 := by
              ext v; simp only [mem_inter, mem_insert]; constructor
              · rintro ⟨rfl | hA0, hU2⟩; exact absurd hU2 ha1_nU2; exact ⟨hA0, hU2⟩
              · rintro ⟨hA0, hU2⟩; exact ⟨Or.inr hA0, hU2⟩
            rw [← heq]; exact h3_in_U2
          have hA0_eq_b2 : A0 = ctx.bOf c_lo := eq_of_subset_of_card_le (fun v hv => by
            have hvU2 : v ∈ U2 := by
              have hsub : A0 ∩ U2 = A0 := eq_of_subset_of_card_le inter_subset_left (by rw [hA0_card]; exact hA0_U2_ge3)
              exact (mem_inter.mp (hsub.symm ▸ hv)).2
            exact (mem_union.mp (mem_erase.mp hvU2).2).resolve_left fun hs =>
              hA0_ns2 v hv (mem_erase.mpr ⟨(mem_erase.mp hvU2).1, hs⟩))
            (by rw [ctx.card3 (ctx.hbOf_mem c_lo), hA0_card])
          rw [Finset.not_subset] at hA0_nU1
          obtain ⟨z, hzA0, hznU1⟩ := hA0_nU1
          have hzw1 : ctx.isWeakM5 tight2 M5 z c1 := (hA0_r2 z hzA0).resolve_left hznU1
          have hzb2 : z ∈ ctx.bOf c_lo := hA0_eq_b2 ▸ hzA0
          have hd := ctx.weak_triple_disj (ctx.hbOf_mem c_lo) hzb2
            (fun h => ctx.hbOf_nv0 c_lo (h ▸ hzb2)) hzw1
          obtain ⟨u, hu⟩ := hA0_hit_U1
          have hub2 : u ∈ ctx.bOf c_lo := hA0_eq_b2 ▸ (mem_inter.mp hu).1
          exact disjoint_left.mp hd (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c_lo (h ▸ hub2), hub2⟩) (mem_inter.mp hu).2
      · -- bOf c_lo ∩ U0 = ∅ AND S2 ∩ bOf c0 = ∅ → U0 is completely disjoint from U2!
        have hU0_disj_U2 : Disjoint U0 U2 := by
          rw [disjoint_left]
          intro v hvU0 hvU2
          have hv0 := (mem_erase.mp hvU0).1
          rcases mem_union.mp (mem_erase.mp hvU2).2 with hvs2 | hvb2
          · rcases mem_union.mp (mem_erase.mp hvU0).2 with hvs0 | hvb0
            · exact disjoint_left.mp (ctx.star_disj hc0l) (mem_erase.mpr ⟨hv0, hvs0⟩) (mem_erase.mpr ⟨hv0, hvs2⟩)
            · exact hs2_hit_b0 ⟨v, mem_inter.mpr ⟨mem_erase.mpr ⟨hv0, hvs2⟩, hvb0⟩⟩
          · exact disjoint_left.mp hb2_disj_U0 hvb2 (mem_erase.mp hvU0).2
        let R02 := V \ (U0 ∪ U2)
        have hR02_card : R02.card = 2 := by
          have hsub : U0 ∪ U2 ⊆ V := union_subset (fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩)
            (fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩)
          have hsp := card_sdiff_add_card_eq_card hsub
          dsimp only [R02]; rw [card_union_of_disjoint hU0_disj_U2, hU0_card, hU2_card, hV_card] at hsp; omega
        -- U1 \ {w} (size 4) ⊆ U2 ∪ R02 (size 7), so |U1 ∩ U2| ≥ 4 - 2 = 2, and |U1 ∩ U2| ≤ 3 (U5_union_2_ge_7)!
        have hU1_sub_U2R : U1.erase w ⊆ U2 ∪ R02 := fun v hv => by
          have hvw := (mem_erase.mp hv).1
          have hvU1 := (mem_erase.mp hv).2
          have hv0 := (mem_erase.mp hvU1).1
          have hvnU0 : v ∉ U0 := fun hvU0 => by
            have : v ∈ (ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0 :=
              mem_erase.mpr ⟨hv0, mem_inter.mpr ⟨(mem_erase.mp hvU0).2, (mem_erase.mp hvU1).2⟩⟩
            rw [hw_eq] at this; exact hvw (mem_singleton.mp this)
          by_cases hvU2 : v ∈ U2
          · exact mem_union_left _ hvU2
          · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩,
              fun hu => (mem_union.mp hu).elim hvnU0 hvU2⟩)
        have hU12_le3 : (U1 ∩ U2).card ≤ 3 := by
          have h1 : (ctx.U5 c1 ∪ ctx.U5 c_lo).erase ctx.v0 = U1 ∪ U2 := by
            ext z; simp [U1, U2, mem_erase, mem_union]; tauto
          have hge7 : 7 ≤ (U1 ∪ U2).card := h1 ▸ ctx.U5_union_2_ge_7 hc1l
          have hsp := card_union_add_card_inter U1 U2; rw [hU1_card, hU2_card] at hsp; omega
        have hU12_ge2 : 2 ≤ (U1 ∩ U2).card := by
          have hle : (U1.erase w).card ≤ (U1 ∩ U2).card + R02.card := by
            have hsub : U1.erase w ⊆ (U1 ∩ U2) ∪ R02 := fun v hv =>
              (mem_union.mp (hU1_sub_U2R hv)).elim
                (fun h => mem_union_left _ (mem_inter.mpr ⟨(mem_erase.mp hv).2, h⟩))
                (fun h => mem_union_right _ h)
            exact (card_le_card hsub).trans (card_union_le _ _)
          rw [card_erase_of_mem (mem_erase.mpr ⟨hw0, hwU1⟩), hU1_card, hR02_card] at hle; omega
        by_cases hU12_3 : (U1 ∩ U2).card = 3
        · -- |U1 ∩ U2| = 3! Then NO vertex of U1 is weak at c_lo, AND NO vertex of U2 is weak at c1!
          have hU1_nW2 : ∀ v ∈ U1, ¬ ctx.isWeakM5 tight2 M5 v c_lo := fun v hv hvw => by
            have hle2 := (ctx.inter_card_of_weak_in_U5 (tight2 := tight2) (M5 := M5) hc1l).1 v hv hvw |>.1
            have heq : (ctx.U5 c1 ∩ ctx.U5 c_lo).erase ctx.v0 = U1 ∩ U2 := by
              ext z; simp [U1, U2, mem_erase, mem_inter]; tauto
            rw [heq, hU12_3] at hle2; omega
          have hU2_nW1 : ∀ v ∈ U2, ¬ ctx.isWeakM5 tight2 M5 v c1 := fun v hv hvw => by
            have hle2 := (ctx.inter_card_of_weak_in_U5 (tight2 := tight2) (M5 := M5) hc1l.symm).1 v hv hvw |>.1
            have heq : (ctx.U5 c_lo ∩ ctx.U5 c1).erase ctx.v0 = U1 ∩ U2 := by
              ext z; simp [U1, U2, mem_erase, mem_inter]; tauto
            rw [heq, hU12_3] at hle2; omega
          -- Since a1 ∈ W0 ∩ W1, a1 ∉ U0, a1 ∉ U1, and a1 ∉ U2 (by hU2_nW1)! So a1 ∈ R02 \ U1!
          -- And |U1 ∩ R02| = |U1 \ {w}| - |U1 ∩ U2| = 4 - 3 = 1, so |R02 \ U1| = 1, hence R02 \ U1 = {a1}!
          -- Now for every v ∈ A0: v ∉ U0, so v ∈ U2 ∪ R02.
          --   - If v ∈ U2 \ U1: then v ∈ A0 \ U1 ⊆ W1, contradicting hU2_nW1!
          --   - If v ∈ R02 \ U1: then v = a1, contradicting Disjoint A0 A1!
          -- Therefore A0 ⊆ U1 (contradicting hA0_nU1)!
          have hw_nU2 : w ∉ U2 := fun h => disjoint_left.mp hU0_disj_U2 (mem_erase.mpr ⟨hw0, hwU0⟩) h
          have hU1_R02_card : (U1 ∩ R02).card = 1 := by
            have heq : U1.erase w = (U1 ∩ U2) ∪ (U1 ∩ R02) := by
              ext v; constructor
              · intro hv
                rcases mem_union.mp (hU1_sub_U2R hv) with hU2 | hR
                · exact mem_union_left _ (mem_inter.mpr ⟨(mem_erase.mp hv).2, hU2⟩)
                · exact mem_union_right _ (mem_inter.mpr ⟨(mem_erase.mp hv).2, hR⟩)
              · intro hv
                rcases mem_union.mp hv with h1 | h2
                · exact mem_erase.mpr ⟨fun h => hw_nU2 (h ▸ (mem_inter.mp h1).2), (mem_inter.mp h1).1⟩
                · exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_inter.mp h2).2).2
                    (mem_union_left _ (h ▸ mem_erase.mpr ⟨hw0, hwU0⟩)), (mem_inter.mp h2).1⟩
            have hd : Disjoint (U1 ∩ U2) (U1 ∩ R02) := disjoint_left.mpr fun v h1 h2 =>
              (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_union_right _ (mem_inter.mp h1).2)
            have hc := congr_arg Finset.card heq
            rw [card_erase_of_mem (mem_erase.mpr ⟨hw0, hwU1⟩), hU1_card, card_union_of_disjoint hd, hU12_3] at hc
            omega
          have hR02_diff_card : (R02 \ U1).card = 1 := by
            have hsp := card_sdiff_add_card_inter R02 U1
            rw [hR02_card, inter_comm, hU1_R02_card] at hsp; omega
          have ha1_in_R02d : a1 ∈ R02 \ U1 := by
            have ha1_0 : a1 ≠ ctx.v0 := fun h => ha1_w0.1 (h ▸ ctx.v0_mem_U5 c0)
            refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨ha1_0, mem_univ _⟩, fun hu =>
              (mem_union.mp hu).elim (fun h => ha1_nU0 (mem_erase.mp h).2)
                (fun h => hU2_nW1 a1 h ha1_w1)⟩, fun h => ha1_w1.1 (mem_erase.mp h).2⟩
          have hR02d_eq : R02 \ U1 = {a1} :=
            eq_of_subset_of_card_le (singleton_subset_iff.mpr ha1_in_R02d) (by rw [card_singleton, hR02_diff_card]) |>.symm
          apply hA0_nU1
          intro v hvA0
          by_contra hvnU1
          have hv0 : v ≠ ctx.v0 := fun h => (hA0_w0 v hvA0).1 (h ▸ ctx.v0_mem_U5 c0)
          have hvw1 : ctx.isWeakM5 tight2 M5 v c1 := (hA0_r2 v hvA0).resolve_left hvnU1
          have hvnU2 : v ∉ U2 := fun hvU2 => hU2_nW1 v hvU2 hvw1
          have hv_in : v ∈ R02 \ U1 := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩,
            fun hu => (mem_union.mp hu).elim (fun h => (hA0_w0 v hvA0).1 (mem_erase.mp h).2) hvnU2⟩,
            fun h => hvnU1 (mem_erase.mp h).2⟩
          rw [hR02d_eq] at hv_in
          exact ha1_nA0 (mem_singleton.mp hv_in ▸ hvA0)
        · -- |U1 ∩ U2| = 2! Then R02 ⊆ U1 (since |U1 \ {w}| = 4 and |U1 ∩ U2| = 2)!
          have hU12_eq2 : (U1 ∩ U2).card = 2 := by omega
          have hw_nU2 : w ∉ U2 := fun h => disjoint_left.mp hU0_disj_U2 (mem_erase.mpr ⟨hw0, hwU0⟩) h
          have hU1_R02_card : (U1 ∩ R02).card = 2 := by
            have heq : U1.erase w = (U1 ∩ U2) ∪ (U1 ∩ R02) := by
              ext v; constructor
              · intro hv
                rcases mem_union.mp (hU1_sub_U2R hv) with hU2 | hR
                · exact mem_union_left _ (mem_inter.mpr ⟨(mem_erase.mp hv).2, hU2⟩)
                · exact mem_union_right _ (mem_inter.mpr ⟨(mem_erase.mp hv).2, hR⟩)
              · intro hv
                rcases mem_union.mp hv with h1 | h2
                · exact mem_erase.mpr ⟨fun h => hw_nU2 (h ▸ (mem_inter.mp h1).2), (mem_inter.mp h1).1⟩
                · exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_inter.mp h2).2).2
                    (mem_union_left _ (h ▸ mem_erase.mpr ⟨hw0, hwU0⟩)), (mem_inter.mp h2).1⟩
            have hd : Disjoint (U1 ∩ U2) (U1 ∩ R02) := disjoint_left.mpr fun v h1 h2 =>
              (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_union_right _ (mem_inter.mp h1).2)
            have hc := congr_arg Finset.card heq
            rw [card_erase_of_mem (mem_erase.mpr ⟨hw0, hwU1⟩), hU1_card, card_union_of_disjoint hd, hU12_eq2] at hc
            omega
          have hR02_sub_U1 : R02 ⊆ U1 := by
            have heq : U1 ∩ R02 = R02 := eq_of_subset_of_card_le inter_subset_right (by rw [hR02_card, hU1_R02_card])
            rw [← heq]; exact inter_subset_left
          -- Therefore a1 ∈ U2 \ U1 (since a1 ∉ U0, a1 ∉ U1, so a1 ∉ R02)!
          have ha1_0 : a1 ≠ ctx.v0 := fun h => ha1_w0.1 (h ▸ ctx.v0_mem_U5 c0)
          have ha1_U2 : a1 ∈ U2 := by
            by_contra hn
            have ha1_R02 : a1 ∈ R02 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨ha1_0, mem_univ _⟩,
              fun hu => (mem_union.mp hu).elim (fun h => ha1_nU0 (mem_erase.mp h).2) hn⟩
            exact ha1_w1.1 (mem_erase.mp (hR02_sub_U1 ha1_R02)).2
          -- Since a1 ∈ U2 ∩ W1 and |U1 ∩ U2| = 2, a1 CANNOT be in bOf c_lo (by inter_card_of_weak_in_U5)!
          have ha1_S2 : a1 ∈ S2 := by
            rcases mem_union.mp (mem_erase.mp ha1_U2).2 with hs | hb
            · exact mem_erase.mpr ⟨ha1_0, hs⟩
            · exfalso
              have hle1 := ((ctx.inter_card_of_weak_in_U5 (tight2 := tight2) (M5 := M5) hc1l.symm).1 a1 ha1_U2 ha1_w1).2.2 hb |>.1
              have heq : (ctx.U5 c_lo ∩ ctx.U5 c1).erase ctx.v0 = U1 ∩ U2 := by
                ext z; simp [U1, U2, mem_erase, mem_inter]; tauto
              rw [heq, hU12_eq2] at hle1; omega
          -- Hence S2 is disjoint from U1, so U1 ∩ U2 = bOf c_lo ∩ U1 has size 2 (1 in S1, 1 in bOf c1)!
          have hS2_disj_U1 : Disjoint S2 (ctx.U5 c1) :=
            ctx.weak_triple_disj (ctx.hsOf_mem c_lo) (mem_erase.mp ha1_S2).2 ha1_0 ha1_w1
          have hb2_U1_eq2 : (ctx.bOf c_lo ∩ U1).card = 2 := by
            have heq : U1 ∩ U2 = ctx.bOf c_lo ∩ U1 := by
              ext v; simp only [mem_inter]; constructor
              · rintro ⟨hvU1, hvU2⟩
                exact ⟨(mem_union.mp (mem_erase.mp hvU2).2).resolve_left fun hs =>
                  disjoint_left.mp hS2_disj_U1 (mem_erase.mpr ⟨(mem_erase.mp hvU2).1, hs⟩) (mem_erase.mp hvU1).2, hvU1⟩
              · rintro ⟨hvb2, hvU1⟩
                exact ⟨hvU1, mem_erase.mpr ⟨(mem_erase.mp hvU1).1, mem_union_right _ hvb2⟩⟩
            rw [← heq]; exact hU12_eq2
          -- Since bOf c_lo hits S1 (at s1) and bOf c1 (at b1):
          --   - NO vertex of U1 \ U2 is weak at c_lo (s1' shares S1 with s1 ∈ bOf c_lo; bOf c1 \ {b1} shares bOf c1 with b1 ∈ bOf c_lo)!
          --   - NO vertex of bOf c_lo \ U1 is weak at c1 (shares bOf c_lo with s1 ∈ U1)!
          --   - Wait: A0 (size 3) ⊆ V \ U0 = U2 ∪ R02 = S2 ∪ bOf c_lo ∪ (U1 \ U2)!
          --   - A0 cannot hit U1 \ U2 (since A0 ⊆ U2 ∪ W2, and NO vertex of U1 \ U2 is in W2)!
          --   - A0 cannot hit bOf c_lo \ U1 (since A0 ⊆ U1 ∪ W1, and NO vertex of bOf c_lo \ U1 is in W1)!
          --   - A0 cannot contain a1 (Disjoint A0 A1)!
          --   - Therefore A0 ⊆ (bOf c_lo ∩ U1) ∪ (S2.erase a1), which has size 2 + 1 = 3!
          --   - So bOf c_lo ∩ U1 ⊆ A0 (BOTH s1 ∈ S1 and b1 ∈ bOf c1 are in A0 ⊆ W0)!
          --   - Contradiction with w ∈ bOf c0 ∩ U1 (if w ∈ S1 then w blocks s1 from W0; if w ∈ bOf c1 then w blocks b1 from W0)!
          have hb2_hit_S1 : (ctx.bOf c_lo ∩ S1).Nonempty := by
            by_contra h; rw [not_nonempty_iff_eq_empty] at h
            have hsub : ctx.bOf c_lo ∩ U1 ⊆ ctx.bOf c_lo ∩ ctx.bOf c1 := fun v hv => by
              rcases mem_union.mp (mem_erase.mp (mem_inter.mp hv).2).2 with hs | hb
              · exfalso
                have : v ∈ ctx.bOf c_lo ∩ S1 := mem_inter.mpr ⟨(mem_inter.mp hv).1, mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hv).2).1, hs⟩⟩
                rw [h] at this; exact notMem_empty _ this
              · exact mem_inter.mpr ⟨(mem_inter.mp hv).1, hb⟩
            have hle := (card_le_card hsub).trans
              (ctx.hlin3 (ctx.hbOf_mem c_lo) (ctx.hbOf_mem c1) (fun heq => hc1l (ctx.bOf_inj heq).symm))
            rw [hb2_U1_eq2] at hle; omega
          have hb2_hit_b1 : (ctx.bOf c_lo ∩ ctx.bOf c1).Nonempty := by
            by_contra h; rw [not_nonempty_iff_eq_empty] at h
            have hsub : ctx.bOf c_lo ∩ U1 ⊆ ctx.bOf c_lo ∩ ctx.sOf c1 := fun v hv => by
              rcases mem_union.mp (mem_erase.mp (mem_inter.mp hv).2).2 with hs | hb
              · exact mem_inter.mpr ⟨(mem_inter.mp hv).1, hs⟩
              · exfalso
                have : v ∈ ctx.bOf c_lo ∩ ctx.bOf c1 := mem_inter.mpr ⟨(mem_inter.mp hv).1, hb⟩
                rw [h] at this; exact notMem_empty _ this
            have hle := (card_le_card hsub).trans
              (ctx.hlin3 (ctx.hbOf_mem c_lo) (ctx.hsOf_mem c1) (fun heq => ctx.hbOf_nv0 c_lo (heq ▸ ctx.hsOf_v0 c1)))
            rw [hb2_U1_eq2] at hle; omega
          obtain ⟨s1v, hs1v⟩ := hb2_hit_S1
          obtain ⟨b1v, hb1v⟩ := hb2_hit_b1
          have hA0_sub3 : A0 ⊆ (ctx.bOf c_lo ∩ U1) ∪ S2.erase a1 := by
            intro v hvA0
            have hv0 : v ≠ ctx.v0 := fun h => (hA0_w0 v hvA0).1 (h ▸ ctx.v0_mem_U5 c0)
            have hvnU0 : v ∉ U0 := fun h => (hA0_w0 v hvA0).1 (mem_erase.mp h).2
            by_cases hvU2 : v ∈ U2
            · rcases mem_union.mp (mem_erase.mp hvU2).2 with hs | hb
              · exact mem_union_right _ (mem_erase.mpr ⟨fun h => ha1_nA0 (h ▸ hvA0), mem_erase.mpr ⟨hv0, hs⟩⟩)
              · by_cases hvU1 : v ∈ U1
                · exact mem_union_left _ (mem_inter.mpr ⟨hb, hvU1⟩)
                · exfalso
                  have hvw1 : ctx.isWeakM5 tight2 M5 v c1 := (hA0_r2 v hvA0).resolve_left fun h => hvU1 (mem_erase.mpr ⟨hv0, h⟩)
                  have hd := ctx.weak_triple_disj (ctx.hbOf_mem c_lo) hb hv0 hvw1
                  exact disjoint_left.mp hd (mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hs1v).2).1, (mem_inter.mp hs1v).1⟩)
                    (mem_union_left _ (mem_erase.mp (mem_inter.mp hs1v).2).2)
            · exfalso
              have hvw2 : ctx.isWeakM5 tight2 M5 v c_lo := (hR1 v (mem_union_left _ hvA0)).resolve_left fun h => hvU2 (mem_erase.mpr ⟨hv0, h⟩)
              have hvR02 : v ∈ R02 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, fun hu => (mem_union.mp hu).elim hvnU0 hvU2⟩
              have hvU1 : v ∈ U1 := hR02_sub_U1 hvR02
              rcases mem_union.mp (mem_erase.mp hvU1).2 with hs | hb
              · have hd := ctx.weak_triple_disj (ctx.hsOf_mem c1) hs hv0 hvw2
                exact disjoint_left.mp hd (mem_inter.mp hs1v).2 (mem_union_right _ (mem_inter.mp hs1v).1)
              · have hd := ctx.weak_triple_disj (ctx.hbOf_mem c1) hb hv0 hvw2
                exact disjoint_left.mp hd (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c1 (h ▸ (mem_inter.mp hb1v).2), (mem_inter.mp hb1v).2⟩)
                  (mem_union_right _ (mem_inter.mp hb1v).1)
          have hdisj_3 : Disjoint (ctx.bOf c_lo ∩ U1) (S2.erase a1) :=
            disjoint_left.mpr fun v h1 h2 =>
              disjoint_left.mp (ctx.disj_sOf_bOf c_lo) (mem_erase.mp (mem_erase.mp h2).2).2 (mem_inter.mp h1).1
          have hA0_eq3 : A0 = (ctx.bOf c_lo ∩ U1) ∪ S2.erase a1 := eq_of_subset_of_card_le hA0_sub3 (by
            rw [card_union_of_disjoint hdisj_3, hb2_U1_eq2, card_erase_of_mem ha1_S2, hS2_card, hA0_card])
          have hs1v_A0 : s1v ∈ A0 := hA0_eq3.symm ▸ mem_union_left _
            (mem_inter.mpr ⟨(mem_inter.mp hs1v).1, mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hs1v).2).1,
              mem_union_left _ (mem_erase.mp (mem_inter.mp hs1v).2).2⟩⟩)
          have hb1v_A0 : b1v ∈ A0 := hA0_eq3.symm ▸ mem_union_left _
            (mem_inter.mpr ⟨(mem_inter.mp hb1v).1, mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c1 (h ▸ (mem_inter.mp hb1v).2),
              mem_union_right _ (mem_inter.mp hb1v).2⟩⟩)
          rcases mem_union.mp hwU1 with hws1 | hwb1
          · have hd := ctx.weak_triple_disj (ctx.hsOf_mem c1) (mem_erase.mp (mem_inter.mp hs1v).2).2
              (mem_erase.mp (mem_inter.mp hs1v).2).1 (hA0_w0 s1v hs1v_A0)
            exact disjoint_left.mp hd (mem_erase.mpr ⟨hw0, hws1⟩) hwU0
          · have hd := ctx.weak_triple_disj (ctx.hbOf_mem c1) (mem_inter.mp hb1v).2
              (fun h => ctx.hbOf_nv0 c1 (h ▸ (mem_inter.mp hb1v).2)) (hA0_w0 b1v hb1v_A0)
            exact disjoint_left.mp hd (mem_erase.mpr ⟨hw0, hwb1⟩) hwU0


lemma no_disjoint_F_R1 (ctx : Bal6Ctx)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    {c0 c1 c_lo : Fin 5} (hc01 : c0 ≠ c1) (hc0l : c0 ≠ c_lo) (hc1l : c1 ≠ c_lo)
    {A0 A1 Alo : Finset (Fin 13)}
    (hA0_card : A0.card = 3) (hA1_card : A1.card = 3) (hAlo_card : Alo.card = 2)
    (hdisj01 : Disjoint A0 A1) (hdisj0l : Disjoint A0 Alo) (hdisj1l : Disjoint A1 Alo)
    (hA0_w0 : ∀ v ∈ A0, ctx.isWeakM5 tight2 M5 v c0)
    (hA1_w1 : ∀ v ∈ A1, ctx.isWeakM5 tight2 M5 v c1)
    (hAlo_wl : ∀ v ∈ Alo, ctx.isWeakM5 tight2 M5 v c_lo)
    (hR1 : ∀ v ∈ A0 ∪ A1, v ∈ ctx.U5 c_lo ∨ ctx.isWeakM5 tight2 M5 v c_lo)
    (hR2a : A1 ⊆ ctx.U5 c0 ∨ A0 ⊆ ctx.U5 c1 ∨
      ((∀ v ∈ A0, v ∈ ctx.U5 c1 ∨ ctx.isWeakM5 tight2 M5 v c1) ∧
       (∀ v ∈ A1, v ∈ ctx.U5 c0 ∨ ctx.isWeakM5 tight2 M5 v c0))) : False := by
  -- Helper for Case A (`Aa ⊆ U5 b`): either `Aa = bOf b` or `Disjoint Ua Ub`!
  have kill_caseA : ∀ (a b : Fin 5) (Aa Ab : Finset (Fin 13)),
      a ≠ b → a ≠ c_lo → b ≠ c_lo →
      Aa.card = 3 → Ab.card = 3 →
      Disjoint Aa Ab → Disjoint Aa Alo → Disjoint Ab Alo →
      (∀ v ∈ Aa, ctx.isWeakM5 tight2 M5 v a) →
      (∀ v ∈ Ab, ctx.isWeakM5 tight2 M5 v b) →
      (∀ v ∈ Aa ∪ Ab, v ∈ ctx.U5 c_lo ∨ ctx.isWeakM5 tight2 M5 v c_lo) →
      Aa ⊆ ctx.U5 b → False := by
    intro a b Aa Ab hab hal hbl hAa3 hAb3 hd_ab hd_al hd_bl hAa_w hAb_w hRab hAa_sub
    by_cases heq : Aa = ctx.bOf b
    · exact ctx.no_disjoint_A1_eq_bOf hab.symm hbl hal hAb3 hAlo_card hd_ab.symm hd_bl hd_al
        hAb_w hAlo_wl (fun v hv => hRab v (by rw [union_comm]; exact hv)) heq
    · -- Aa ⊆ U5 b, |Aa| = 3, Aa ≠ bOf b → Aa hits BOTH sOf b AND bOf b!
      have hhit_s : (Aa ∩ (ctx.sOf b).erase ctx.v0).Nonempty := by
        by_contra h; rw [not_nonempty_iff_eq_empty] at h
        have hsub : Aa ⊆ ctx.bOf b := fun v hv =>
          (mem_union.mp (hAa_sub hv)).resolve_left fun hs => by
            have hv0 : v ≠ ctx.v0 := fun he => (hAa_w v hv).1 (he ▸ ctx.v0_mem_U5 a)
            have : v ∈ Aa ∩ (ctx.sOf b).erase ctx.v0 := mem_inter.mpr ⟨hv, mem_erase.mpr ⟨hv0, hs⟩⟩
            rw [h] at this; exact notMem_empty _ this
        exact heq (eq_of_subset_of_card_le hsub (by rw [ctx.card3 (ctx.hbOf_mem b), hAa3]))
      have hhit_b : (Aa ∩ ctx.bOf b).Nonempty := by
        by_contra h; rw [not_nonempty_iff_eq_empty] at h
        have hsub : Aa ⊆ (ctx.sOf b).erase ctx.v0 := fun v hv =>
          mem_erase.mpr ⟨fun he => (hAa_w v hv).1 (he ▸ ctx.v0_mem_U5 a),
            (mem_union.mp (hAa_sub hv)).resolve_right fun hb => by
              have : v ∈ Aa ∩ ctx.bOf b := mem_inter.mpr ⟨hv, hb⟩
              rw [h] at this; exact notMem_empty _ this⟩
        have hle := card_le_card hsub
        rw [hAa3, card_erase_of_mem (ctx.hsOf_v0 b), ctx.card3 (ctx.hsOf_mem b)] at hle; omega
      obtain ⟨xs, hxs⟩ := hhit_s
      obtain ⟨xb, hxb⟩ := hhit_b
      have hds := ctx.weak_triple_disj (ctx.hsOf_mem b) (mem_erase.mp (mem_inter.mp hxs).2).2
        (mem_erase.mp (mem_inter.mp hxs).2).1 (hAa_w xs (mem_inter.mp hxs).1)
      have hdb := ctx.weak_triple_disj (ctx.hbOf_mem b) (mem_inter.mp hxb).2
        (fun h => ctx.hbOf_nv0 b (h ▸ (mem_inter.mp hxb).2)) (hAa_w xb (mem_inter.mp hxb).1)
      have hdisj_U : Disjoint ((ctx.U5 b).erase ctx.v0) ((ctx.U5 a).erase ctx.v0) := by
        rw [disjoint_left]
        intro v hvUb hvUa
        have hv0 := (mem_erase.mp hvUb).1
        rcases mem_union.mp (mem_erase.mp hvUb).2 with hs | hb
        · exact disjoint_left.mp hds (mem_erase.mpr ⟨hv0, hs⟩) (mem_erase.mp hvUa).2
        · exact disjoint_left.mp hdb (mem_erase.mpr ⟨hv0, hb⟩) (mem_erase.mp hvUa).2
      exact ctx.no_disjoint_U0_U1 hab.symm hbl hal hAb3 hAa3 hAlo_card hd_ab.symm hd_bl hd_al
        hAb_w hAa_w hAlo_wl (fun v hv => hRab v (by rw [union_comm]; exact hv)) hdisj_U
  rcases hR2a with hA1_sub | hA0_sub | ⟨hA0_r2, hA1_r2⟩
  · exact kill_caseA c1 c0 A1 A0 hc01.symm hc1l hc0l hA1_card hA0_card hdisj01.symm hdisj1l hdisj0l
      hA1_w1 hA0_w0 (fun v hv => hR1 v (by rw [union_comm]; exact hv)) hA1_sub
  · exact kill_caseA c0 c1 A0 A1 hc01 hc0l hc1l hA0_card hA1_card hdisj01 hdisj0l hdisj1l
      hA0_w0 hA1_w1 hR1 hA0_sub
  · -- Case B! Check if A1 ⊆ U5 c0 or A0 ⊆ U5 c1 first:
    by_cases hA1_sub : A1 ⊆ ctx.U5 c0
    · exact kill_caseA c1 c0 A1 A0 hc01.symm hc1l hc0l hA1_card hA0_card hdisj01.symm hdisj1l hdisj0l
        hA1_w1 hA0_w0 (fun v hv => hR1 v (by rw [union_comm]; exact hv)) hA1_sub
    by_cases hA0_sub : A0 ⊆ ctx.U5 c1
    · exact kill_caseA c0 c1 A0 A1 hc01 hc0l hc1l hA0_card hA1_card hdisj01 hdisj0l hdisj1l
        hA0_w0 hA1_w1 hR1 hA0_sub
    -- Check if U0 ∩ U1 = ∅!
    by_cases hU01_0 : ((ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0).card = 0
    · have hdisj_U : Disjoint ((ctx.U5 c0).erase ctx.v0) ((ctx.U5 c1).erase ctx.v0) := by
        rw [disjoint_left]
        intro v hv0 hv1
        have : v ∈ (ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0 :=
          mem_erase.mpr ⟨(mem_erase.mp hv0).1, mem_inter.mpr ⟨(mem_erase.mp hv0).2, (mem_erase.mp hv1).2⟩⟩
        rw [card_eq_zero.mp hU01_0] at this; exact notMem_empty _ this
      exact ctx.no_disjoint_U0_U1 hc01 hc0l hc1l hA0_card hA1_card hAlo_card hdisj01 hdisj0l hdisj1l
        hA0_w0 hA1_w1 hAlo_wl hR1 hdisj_U
    have hU01_pos : 1 ≤ ((ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0).card := by omega
    -- Now check if (sOf c0).erase v0 ⊆ A1 or (sOf c1).erase v0 ⊆ A0!
    by_cases hs0 : (ctx.sOf c0).erase ctx.v0 ⊆ A1
    · exact ctx.no_disjoint_s0_sub_A1 hc01 hc0l hc1l hA0_card hA1_card hAlo_card hdisj01 hdisj0l hdisj1l
        hA0_w0 hA1_w1 hAlo_wl hR1 hA0_r2 hA1_r2 hA0_sub hs0 hU01_pos
    by_cases hs1 : (ctx.sOf c1).erase ctx.v0 ⊆ A0
    · have hU10_pos : 1 ≤ ((ctx.U5 c1 ∩ ctx.U5 c0).erase ctx.v0).card := by rwa [inter_comm]
      exact ctx.no_disjoint_s0_sub_A1 hc01.symm hc1l hc0l hA1_card hA0_card hAlo_card hdisj01.symm hdisj1l hdisj0l
        hA1_w1 hA0_w0 hAlo_wl (fun v hv => hR1 v (by rw [union_comm]; exact hv)) hA1_r2 hA0_r2 hA1_sub hs1 hU10_pos
    -- Neither S0 ⊆ A1 nor S1 ⊆ A0, AND |U0 ∩ U1| ≥ 1!
    -- Show |A0 \ U5 c1| + |A1 \ U5 c0| > |V \ (U0 ∪ U1)|!
    let V := (univ : Finset (Fin 13)).erase ctx.v0
    let U0 := (ctx.U5 c0).erase ctx.v0
    let U1 := (ctx.U5 c1).erase ctx.v0
    have hV_card : V.card = 12 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have hU01_sub_V : U0 ∪ U1 ⊆ V := union_subset (fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩)
      (fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩)
    have hR01_bound : (A0 \ ctx.U5 c1).card + (A1 \ ctx.U5 c0).card ≤ 12 - (U0 ∪ U1).card := by
      have hsub : (A0 \ ctx.U5 c1) ∪ (A1 \ ctx.U5 c0) ⊆ V \ (U0 ∪ U1) := fun v hv => by
        rcases mem_union.mp hv with h0 | h1
        · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => (hA0_w0 v (mem_sdiff.mp h0).1).1 (h ▸ ctx.v0_mem_U5 c0), mem_univ _⟩,
            fun hu => (mem_union.mp hu).elim (fun h => (hA0_w0 v (mem_sdiff.mp h0).1).1 (mem_erase.mp h).2)
              (fun h => (mem_sdiff.mp h0).2 (mem_erase.mp h).2)⟩
        · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => (hA1_w1 v (mem_sdiff.mp h1).1).1 (h ▸ ctx.v0_mem_U5 c1), mem_univ _⟩,
            fun hu => (mem_union.mp hu).elim (fun h => (mem_sdiff.mp h1).2 (mem_erase.mp h).2)
              (fun h => (hA1_w1 v (mem_sdiff.mp h1).1).1 (mem_erase.mp h).2)⟩
      have hd : Disjoint (A0 \ ctx.U5 c1) (A1 \ ctx.U5 c0) := hdisj01.mono sdiff_subset sdiff_subset
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hd] at hle
      have hsp := card_sdiff_add_card_eq_card hU01_sub_V; rw [hV_card] at hsp; omega
    -- Also |U0 ∪ U1| ≥ 7 (U5_union_2_ge_7)!
    have hU01_ge7 : 7 ≤ (U0 ∪ U1).card := by
      have heq : (ctx.U5 c0 ∪ ctx.U5 c1).erase ctx.v0 = U0 ∪ U1 := by
        ext z; simp [U0, U1, mem_erase, mem_union]; tauto
      rw [← heq]; exact ctx.U5_union_2_ge_7 hc01
    have hU01_eq_er : (ctx.U5 c0 ∪ ctx.U5 c1).erase ctx.v0 = U0 ∪ U1 := by
      ext z; simp [U0, U1, mem_erase, mem_union]; tauto
    -- Since |A0 \ U5 c1| + |A1 \ U5 c0| ≤ 5, at least one of A0 ∩ U5 c1, A1 ∩ U5 c0 is nonempty!
    -- Even better: for any (a, b, Aa, Ab), if Aa ∩ U5 b has card ≥ 2 and ¬ (sOf b).erase v0 ⊆ Aa,
    -- then Aa hits bOf b!
    have hge2_hits_b : ∀ (a b : Fin 5) (Aa : Finset (Fin 13)),
        (∀ v ∈ Aa, ctx.isWeakM5 tight2 M5 v a) →
        ¬ (ctx.sOf b).erase ctx.v0 ⊆ Aa →
        2 ≤ (Aa ∩ ctx.U5 b).card → (Aa ∩ ctx.bOf b).Nonempty := by
      intro a b Aa hAa_w hns hge2
      by_contra h; rw [not_nonempty_iff_eq_empty] at h
      have hsub : Aa ∩ ctx.U5 b ⊆ (ctx.sOf b).erase ctx.v0 := fun v hv =>
        mem_erase.mpr ⟨fun he => (hAa_w v (mem_inter.mp hv).1).1 (he ▸ ctx.v0_mem_U5 a),
          (mem_union.mp (mem_inter.mp hv).2).resolve_right fun hb => by
            have : v ∈ Aa ∩ ctx.bOf b := mem_inter.mpr ⟨(mem_inter.mp hv).1, hb⟩
            rw [h] at this; exact notMem_empty _ this⟩
      have heq := eq_of_subset_of_card_le hsub (by
        rw [card_erase_of_mem (ctx.hsOf_v0 b), ctx.card3 (ctx.hsOf_mem b)]; exact hge2)
      exact hns (heq ▸ inter_subset_left)
    -- If BOTH A0 hits U1 and A1 hits U0, then |U0 ∪ U1| ≥ 9 (so |A0 \ U1| + |A1 \ U0| ≤ 3 → one has |Aa ∩ Ub| = 2)!
    -- Actually, check if BOTH A0 ∩ U1 and A1 ∩ U0 are nonempty:
    have hsp0 : (A0 \ ctx.U5 c1).card + (A0 ∩ ctx.U5 c1).card = 3 := by
      rw [card_sdiff_add_card_inter, hA0_card]
    have hsp1 : (A1 \ ctx.U5 c0).card + (A1 ∩ ctx.U5 c0).card = 3 := by
      rw [card_sdiff_add_card_inter, hA1_card]
    have hA0_n3 : (A0 ∩ ctx.U5 c1).card ≤ 2 := by
      by_contra h; apply hA0_sub
      have heq := eq_of_subset_of_card_le inter_subset_left (by rw [hA0_card]; omega : A0.card ≤ (A0 ∩ ctx.U5 c1).card)
      rw [← heq]; exact inter_subset_right
    have hA1_n3 : (A1 ∩ ctx.U5 c0).card ≤ 2 := by
      by_contra h; apply hA1_sub
      have heq := eq_of_subset_of_card_le inter_subset_left (by rw [hA1_card]; omega : A1.card ≤ (A1 ∩ ctx.U5 c0).card)
      rw [← heq]; exact inter_subset_right
    -- Case split: does A0 hit U1? Does A1 hit U0?
    by_cases h0_hit : (A0 ∩ ctx.U5 c1).Nonempty
    · by_cases h1_hit : (A1 ∩ ctx.U5 c0).Nonempty
      · -- BOTH hit! So |U0 ∪ U1| ≥ 9 (and |U0 ∩ U1| = 1)!
        have h0_pos : 1 ≤ (A0 ∩ ctx.U5 c1).card := card_pos.mpr h0_hit
        have h1_pos : 1 ≤ (A1 ∩ ctx.U5 c0).card := card_pos.mpr h1_hit
        obtain ⟨y, hy⟩ := h0_hit
        obtain ⟨x, hx⟩ := h1_hit
        have h9 := (ctx.inter_card_of_weak_in_U5 (tight2 := tight2) (M5 := M5) hc01).2
          ⟨x, mem_erase.mpr ⟨fun h => (hA1_w1 x (mem_inter.mp hx).1).1 (h ▸ ctx.v0_mem_U5 c1), (mem_inter.mp hx).2⟩,
            hA1_w1 x (mem_inter.mp hx).1⟩
          ⟨y, mem_erase.mpr ⟨fun h => (hA0_w0 y (mem_inter.mp hy).1).1 (h ▸ ctx.v0_mem_U5 c0), (mem_inter.mp hy).2⟩,
            hA0_w0 y (mem_inter.mp hy).1⟩
        rw [hU01_eq_er] at h9
        -- So (A0 \ U1).card + (A1 \ U0).card ≤ 3, hence (A0 ∩ U1).card + (A1 ∩ U0).card ≥ 3!
        -- Therefore at least one of them is = 2 (WLOG assume (A1 ∩ U0).card = 2, or symmetric)!
        -- Wait: if (A1 ∩ U0).card = 2 and ¬ S0 ⊆ A1, then A1 hits bOf c0 → bOf c0 ∩ U1 = ∅!
        -- Then U0 ∩ U1 ⊆ S0 ∩ bOf c1! Since |U0 ∩ U1| = 1, S0 hits bOf c1!
        -- Therefore NO vertex of S0 is weak at c1 (A1 ∩ S0 = ∅), AND NO vertex of bOf c1 is weak at c0 (A0 ∩ bOf c1 = ∅)!
        -- Since A1 ∩ S0 = ∅, A1 ∩ U0 ⊆ bOf c0 (size 2 in bOf c0)!
        -- And since A0 ∩ bOf c1 = ∅, A0 ∩ U1 ⊆ S1!
        -- Wait: if |A0 ∩ U1| = 2, then S1 ⊆ A0, contradicting hs1!!
        -- So |A0 ∩ U1| = 1!
        -- Then |A0 \ U1| + |A1 \ U0| = 2 + 1 = 3 = |V \ (U0 ∪ U1)|, so R01 = (A0 \ U1) ∪ (A1 \ U0) ⊆ W0 ∩ W1!
        -- AND EVERY star k ≠ c0, c1 contained in U0 ∪ U1 has 1 vertex in bOf c0 and 1 vertex in bOf c1,
        -- so NO vertex of bOf c0 in Vstar is weak at c1!
        -- Since |bOf c0 ∩ Out| ≤ 1 (wait: R01 has size 3, ODD, so |R01 ∩ Out| = 1, leaving ONLY 1 Out vertex in U0 ∪ U1!),
        -- |bOf c0 ∩ W1| ≤ 1, contradicting |A1 ∩ bOf c0| = 2!!
        -- Let's package that symmetric killer!
        have kill_2_1 : ∀ (a b : Fin 5) (Aa Ab : Finset (Fin 13)),
            a ≠ b →
            Aa.card = 3 → Ab.card = 3 → Disjoint Aa Ab →
            (∀ v ∈ Aa, ctx.isWeakM5 tight2 M5 v a) →
            (∀ v ∈ Ab, ctx.isWeakM5 tight2 M5 v b) →
            (∀ v ∈ Aa, v ∈ ctx.U5 b ∨ ctx.isWeakM5 tight2 M5 v b) →
            (∀ v ∈ Ab, v ∈ ctx.U5 a ∨ ctx.isWeakM5 tight2 M5 v a) →
            ¬ (ctx.sOf a).erase ctx.v0 ⊆ Ab →
            ¬ (ctx.sOf b).erase ctx.v0 ⊆ Aa →
            (Ab ∩ ctx.U5 a).card = 2 →
            1 ≤ (Aa ∩ ctx.U5 b).card →
            (Aa ∩ ctx.U5 b).card ≤ 2 →
            ((ctx.U5 a ∩ ctx.U5 b).erase ctx.v0).card = 1 → False := by
          intro a b Aa Ab hab hAa3 hAb3 hd_ab hAa_w hAb_w hAa_r2 hAb_r2 hnsa hnsb hAb2 hAa_ge1 hAa_le2 hUab1
          obtain ⟨xb, hxb⟩ := hge2_hits_b b a Ab hAb_w hnsa hAb2.ge
          have hba_disj_Ub : Disjoint (ctx.bOf a) (ctx.U5 b) := by
            have hd := ctx.weak_triple_disj (ctx.hbOf_mem a) (mem_inter.mp hxb).2
              (fun h => ctx.hbOf_nv0 a (h ▸ (mem_inter.mp hxb).2)) (hAb_w xb (mem_inter.mp hxb).1)
            exact disjoint_left.mpr fun v hv => disjoint_left.mp hd
              (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 a (h ▸ hv), hv⟩)
          -- Since |Ua ∩ Ub| = 1 and bOf a ∩ Ub = ∅, Ua ∩ Ub = {w} with w ∈ S_a ∩ bOf b!
          obtain ⟨w, hw_eq⟩ := card_eq_one.mp hUab1
          have hw_mem : w ∈ (ctx.U5 a ∩ ctx.U5 b).erase ctx.v0 := hw_eq.symm ▸ mem_singleton_self w
          have hw0 := (mem_erase.mp hw_mem).1
          have hwUa := (mem_inter.mp (mem_erase.mp hw_mem).2).1
          have hwUb := (mem_inter.mp (mem_erase.mp hw_mem).2).2
          have hw_sa : w ∈ (ctx.sOf a).erase ctx.v0 := mem_erase.mpr ⟨hw0, (mem_union.mp hwUa).resolve_right fun h =>
            disjoint_left.mp hba_disj_Ub h hwUb⟩
          have hw_bb : w ∈ ctx.bOf b := (mem_union.mp hwUb).resolve_left fun h =>
            disjoint_left.mp (ctx.star_disj hab) hw_sa (mem_erase.mpr ⟨hw0, h⟩)
          -- Therefore NO vertex of bOf b is weak at a (Aa ∩ bOf b = ∅)!
          have hAa_nbb : ∀ v ∈ Aa, v ∉ ctx.bOf b := fun v hv hvb => by
            have hd := ctx.weak_triple_disj (ctx.hbOf_mem b) hvb (fun h => ctx.hbOf_nv0 b (h ▸ hvb)) (hAa_w v hv)
            exact disjoint_left.mp hd (mem_erase.mpr ⟨hw0, hw_bb⟩) hwUa
          -- So Aa ∩ U5 b ⊆ (sOf b).erase v0! Since ¬ (sOf b).erase v0 ⊆ Aa, |Aa ∩ U5 b| ≤ 1, hence = 1!
          have hAa_eq1 : (Aa ∩ ctx.U5 b).card = 1 := by
            by_contra hne1
            have hge2 : 2 ≤ (Aa ∩ ctx.U5 b).card := by omega
            obtain ⟨z, hz⟩ := hge2_hits_b a b Aa hAa_w hnsb hge2
            exact hAa_nbb z (mem_inter.mp hz).1 (mem_inter.mp hz).2
          -- Also NO vertex of sOf a is weak at b (Ab ∩ sOf a = ∅), so Ab ∩ U5 a ⊆ bOf a (size 2)!
          have hAb_nsa : ∀ v ∈ Ab, v ∉ ctx.sOf a := fun v hv hvs => by
            have hv0 : v ≠ ctx.v0 := fun h => (hAb_w v hv).1 (h ▸ ctx.v0_mem_U5 b)
            have hd := ctx.weak_triple_disj (ctx.hsOf_mem a) hvs hv0 (hAb_w v hv)
            exact disjoint_left.mp hd hw_sa hwUb
          have hAb_sub_ba : Ab ∩ ctx.U5 a ⊆ ctx.bOf a := fun v hv =>
            (mem_union.mp (mem_inter.mp hv).2).resolve_left (hAb_nsa v (mem_inter.mp hv).1)
          -- Now R := V \ (Ua ∪ Ub) has size 3, and (Aa \ U5 b) ∪ (Ab \ U5 a) has size 2 + 1 = 3, so R = (Aa \ U5 b) ∪ (Ab \ U5 a) ⊆ W_a ∩ W_b!
          let Ua := (ctx.U5 a).erase ctx.v0
          let Ub := (ctx.U5 b).erase ctx.v0
          let Rab := V \ (Ua ∪ Ub)
          have hUab9 : (Ua ∪ Ub).card = 9 := by
            have h2 : (ctx.U5 a ∩ ctx.U5 b).erase ctx.v0 = Ua ∩ Ub := by
              ext z; simp [Ua, Ub, mem_erase, mem_inter]; tauto
            have hsp := card_union_add_card_inter Ua Ub
            rw [card_erase_of_mem (ctx.v0_mem_U5 a), ctx.card_U5 a,
              card_erase_of_mem (ctx.v0_mem_U5 b), ctx.card_U5 b, ← h2, hUab1] at hsp; omega
          have hRab3 : Rab.card = 3 := by
            have hsub : Ua ∪ Ub ⊆ V := union_subset (fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩)
              (fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩)
            have hsp := card_sdiff_add_card_eq_card hsub; dsimp only [Rab]; rw [hUab9, hV_card] at hsp; omega
          have hRab_eq : (Aa \ ctx.U5 b) ∪ (Ab \ ctx.U5 a) = Rab := by
            have hsub : (Aa \ ctx.U5 b) ∪ (Ab \ ctx.U5 a) ⊆ Rab := fun v hv => by
              rcases mem_union.mp hv with h1 | h2
              · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => (hAa_w v (mem_sdiff.mp h1).1).1 (h ▸ ctx.v0_mem_U5 a), mem_univ _⟩,
                  fun hu => (mem_union.mp hu).elim (fun h => (hAa_w v (mem_sdiff.mp h1).1).1 (mem_erase.mp h).2)
                    (fun h => (mem_sdiff.mp h1).2 (mem_erase.mp h).2)⟩
              · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => (hAb_w v (mem_sdiff.mp h2).1).1 (h ▸ ctx.v0_mem_U5 b), mem_univ _⟩,
                  fun hu => (mem_union.mp hu).elim (fun h => (mem_sdiff.mp h2).2 (mem_erase.mp h).2)
                    (fun h => (hAb_w v (mem_sdiff.mp h2).1).1 (mem_erase.mp h).2)⟩
            have hd := hd_ab.mono (sdiff_subset (t := ctx.U5 b)) (sdiff_subset (t := ctx.U5 a))
            have hspA := card_sdiff_add_card_inter Aa (ctx.U5 b); rw [hAa3, hAa_eq1] at hspA
            have hspB := card_sdiff_add_card_inter Ab (ctx.U5 a); rw [hAb3, hAb2] at hspB
            exact eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint hd, hRab3]; omega)
          -- Every vertex of Rab is in W_a ∩ W_b, so NO star is split between Ua ∪ Ub and Rab!
          -- Therefore EVERY vertex v ∈ (Ab ∩ U5 a) (⊆ bOf a) must be in Out!
          -- (If v ∈ sOf k, then k ≠ a, b and its partner v' cannot be in Rab (v ∈ bOf a ⊆ Ua!) and cannot be in bOf a (linearity)
          -- and cannot be in sOf a or sOf b, so v' ∈ bOf b ⊆ Ub, contradicting v ∈ W_b!)
          have hAb_sub_Out : Ab ∩ ctx.U5 a ⊆ ctx.Out := by
            intro v hv
            have hvAb := (mem_inter.mp hv).1
            have hvba := hAb_sub_ba hv
            have hv0 : v ≠ ctx.v0 := fun h => ctx.hbOf_nv0 a (h ▸ hvba)
            by_contra hnO
            have hvV : v ∈ ctx.Vstar := by
              by_contra hnV; exact hnO (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ _⟩, hnV⟩)
            obtain ⟨k, _, hvk⟩ := mem_biUnion.mp hvV
            have hka : k ≠ a := fun h => disjoint_left.mp (ctx.disj_sOf_bOf a) (h ▸ (mem_erase.mp hvk).2) hvba
            have hkb : k ≠ b := fun h => (hAb_w v hvAb).1 (mem_union_left _ (h ▸ (mem_erase.mp hvk).2))
            have hsk2 : ((ctx.sOf k).erase ctx.v0).card = 2 := by
              rw [card_erase_of_mem (ctx.hsOf_v0 k), ctx.card3 (ctx.hsOf_mem k)]
            obtain ⟨v', hv'_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hvk, hsk2] :
              (((ctx.sOf k).erase ctx.v0).erase v).card = 1)
            have hv'_er : v' ∈ ((ctx.sOf k).erase ctx.v0).erase v := hv'_eq.symm ▸ mem_singleton_self v'
            have hv'ne : v' ≠ v := (mem_erase.mp hv'_er).1
            have hv'k : v' ∈ (ctx.sOf k).erase ctx.v0 := (mem_erase.mp hv'_er).2
            have hv'nUb : v' ∉ ctx.U5 b := disjoint_left.mp
              (ctx.weak_triple_disj (ctx.hsOf_mem k) (mem_erase.mp hvk).2 hv0 (hAb_w v hvAb)) hv'k
            have hv'nUa : v' ∉ ctx.U5 a := fun h => by
              rcases mem_union.mp h with hs | hb
              · exact disjoint_left.mp (ctx.star_disj hka) hv'k (mem_erase.mpr ⟨(mem_erase.mp hv'k).1, hs⟩)
              · have hsub : ({v, v'} : Finset (Fin 13)) ⊆ ctx.sOf k ∩ ctx.bOf a :=
                  insert_subset (mem_inter.mpr ⟨(mem_erase.mp hvk).2, hvba⟩)
                    (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hv'k).2, hb⟩))
                have hle := (card_le_card hsub).trans
                  (ctx.hlin3 (ctx.hsOf_mem k) (ctx.hbOf_mem a) (fun heq => ctx.hbOf_nv0 a (heq ▸ ctx.hsOf_v0 k)))
                rw [card_pair hv'ne.symm] at hle; omega
            have hv'R : v' ∈ Rab := mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hv'k).1, mem_univ _⟩,
              fun hu => (mem_union.mp hu).elim (fun h => hv'nUa (mem_erase.mp h).2) (fun h => hv'nUb (mem_erase.mp h).2)⟩
            rw [← hRab_eq] at hv'R
            have hv'wa : ctx.isWeakM5 tight2 M5 v' a := (mem_union.mp hv'R).elim
              (fun h => hAa_w v' (mem_sdiff.mp h).1)
              (fun h => (hAb_r2 v' (mem_sdiff.mp h).1).resolve_left (mem_sdiff.mp h).2)
            exact disjoint_left.mp (ctx.weak_triple_disj (ctx.hsOf_mem k) (mem_erase.mp hv'k).2 (mem_erase.mp hv'k).1 hv'wa)
              hvk (mem_union_right _ hvba)
          -- Therefore Out ⊆ Ab ∩ U5 a ⊆ Ua (since |Ab ∩ U5 a| = 2 = |Out|)!
          have hOut_eq : Ab ∩ ctx.U5 a = ctx.Out := eq_of_subset_of_card_le hAb_sub_Out (by rw [ctx.card_Out, hAb2])
          -- Hence Rab (size 3) is DISJOINT from Out, so Rab ⊆ Vstar!
          -- Every star k hitting Rab is ENTIRELY contained in Rab (since Rab ⊆ W_a ∩ W_b)!
          -- So Rab.card is EVEN (= 2 * |K_R|), contradicting Rab.card = 3!!
          have hRab_sub_Vstar : Rab ⊆ ctx.Vstar := fun v hv => by
            by_contra hnV
            have hvO : v ∈ ctx.Out := mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, hnV⟩
            rw [← hOut_eq] at hvO
            exact (mem_sdiff.mp hv).2 (mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hv).1).1, (mem_inter.mp hvO).2⟩))
          let K_R := univ.filter fun k : Fin 5 => (ctx.sOf k).erase ctx.v0 ⊆ Rab
          have hRab_eq_bi : Rab = K_R.biUnion fun k => (ctx.sOf k).erase ctx.v0 := by
            ext v; constructor
            · intro hv
              obtain ⟨k, _, hvk⟩ := mem_biUnion.mp (hRab_sub_Vstar hv)
              refine mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, fun u huk => ?_⟩, hvk⟩
              have hv_in : v ∈ (Aa \ ctx.U5 b) ∪ (Ab \ ctx.U5 a) := hRab_eq.symm ▸ hv
              have hvwa : ctx.isWeakM5 tight2 M5 v a := (mem_union.mp hv_in).elim
                (fun h => hAa_w v (mem_sdiff.mp h).1)
                (fun h => (hAb_r2 v (mem_sdiff.mp h).1).resolve_left (mem_sdiff.mp h).2)
              have hvwb : ctx.isWeakM5 tight2 M5 v b := (mem_union.mp hv_in).elim
                (fun h => (hAa_r2 v (mem_sdiff.mp h).1).resolve_left (mem_sdiff.mp h).2)
                (fun h => hAb_w v (mem_sdiff.mp h).1)
              have hda := ctx.weak_triple_disj (ctx.hsOf_mem k) (mem_erase.mp hvk).2 (mem_erase.mp hvk).1 hvwa
              have hdb := ctx.weak_triple_disj (ctx.hsOf_mem k) (mem_erase.mp hvk).2 (mem_erase.mp hvk).1 hvwb
              exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp huk).1, mem_univ _⟩, fun hu =>
                (mem_union.mp hu).elim (fun h => disjoint_left.mp hda huk (mem_erase.mp h).2)
                  (fun h => disjoint_left.mp hdb huk (mem_erase.mp h).2)⟩
            · intro hv; obtain ⟨k, hk, hvk⟩ := mem_biUnion.mp hv; exact (mem_filter.mp hk).2 hvk
          have hcard_even := congr_arg Finset.card hRab_eq_bi
          rw [hRab3, card_biUnion (fun x _ y _ hxy => ctx.star_disj hxy),
            sum_const_nat (fun k _ => by rw [card_erase_of_mem (ctx.hsOf_v0 k), ctx.card3 (ctx.hsOf_mem k)])] at hcard_even
          omega
        have hU01_1 : ((ctx.U5 c0 ∩ ctx.U5 c1).erase ctx.v0).card = 1 := by omega
        by_cases h12 : (A1 ∩ ctx.U5 c0).card = 2
        · exact kill_2_1 c0 c1 A0 A1 hc01 hA0_card hA1_card hdisj01 hA0_w0 hA1_w1 hA0_r2 hA1_r2 hs0 hs1
            h12 h0_pos hA0_n3 hU01_1
        · have h02 : (A0 ∩ ctx.U5 c1).card = 2 := by omega
          have hU10_1 : ((ctx.U5 c1 ∩ ctx.U5 c0).erase ctx.v0).card = 1 := by rwa [inter_comm]
          exact kill_2_1 c1 c0 A1 A0 hc01.symm hA1_card hA0_card hdisj01.symm hA1_w1 hA0_w0 hA1_r2 hA0_r2 hs1 hs0
            h02 h1_pos hA1_n3 hU10_1
      · -- A0 hits U1, A1 does NOT hit U0!
        have h10 : (A1 ∩ ctx.U5 c0).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h1_hit)
        obtain ⟨y, hy⟩ := h0_hit
        have h8 := (ctx.inter_card_of_weak_in_U5 (tight2 := tight2) (M5 := M5) hc01.symm).1 y
          (mem_erase.mpr ⟨fun h => (hA0_w0 y (mem_inter.mp hy).1).1 (h ▸ ctx.v0_mem_U5 c0), (mem_inter.mp hy).2⟩)
          (hA0_w0 y (mem_inter.mp hy).1)
        have hU01_ge8 : 8 ≤ (U0 ∪ U1).card := by
          have := h8.2.1; rw [union_comm, hU01_eq_er] at this; exact this
        have h02 : (A0 ∩ ctx.U5 c1).card = 2 := by omega
        -- Since (A0 ∩ U1).card = 2 and ¬ S1 ⊆ A0, A0 hits bOf c1 → |U0 ∪ U1| ≥ 9!
        obtain ⟨zb, hzb⟩ := hge2_hits_b c0 c1 A0 hA0_w0 hs1 h02.ge
        have h9 := ((ctx.inter_card_of_weak_in_U5 (tight2 := tight2) (M5 := M5) hc01.symm).1 zb
          (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c1 (h ▸ (mem_inter.mp hzb).2), mem_union_right _ (mem_inter.mp hzb).2⟩)
          (hA0_w0 zb (mem_inter.mp hzb).1)).2.2 (mem_inter.mp hzb).2 |>.2
        rw [union_comm, hU01_eq_er] at h9
        omega
    · -- A0 does NOT hit U1!
      have h01 : (A0 ∩ ctx.U5 c1).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h0_hit)
      by_cases h1_hit : (A1 ∩ ctx.U5 c0).Nonempty
      · obtain ⟨x, hx⟩ := h1_hit
        have h8 := (ctx.inter_card_of_weak_in_U5 (tight2 := tight2) (M5 := M5) hc01).1 x
          (mem_erase.mpr ⟨fun h => (hA1_w1 x (mem_inter.mp hx).1).1 (h ▸ ctx.v0_mem_U5 c1), (mem_inter.mp hx).2⟩)
          (hA1_w1 x (mem_inter.mp hx).1)
        have hU01_ge8 : 8 ≤ (U0 ∪ U1).card := by rw [← hU01_eq_er]; exact h8.2.1
        have h12 : (A1 ∩ ctx.U5 c0).card = 2 := by omega
        obtain ⟨zb, hzb⟩ := hge2_hits_b c1 c0 A1 hA1_w1 hs0 h12.ge
        have h9 := ((ctx.inter_card_of_weak_in_U5 (tight2 := tight2) (M5 := M5) hc01).1 zb
          (mem_erase.mpr ⟨fun h => ctx.hbOf_nv0 c0 (h ▸ (mem_inter.mp hzb).2), mem_union_right _ (mem_inter.mp hzb).2⟩)
          (hA1_w1 zb (mem_inter.mp hzb).1)).2.2 (mem_inter.mp hzb).2 |>.2
        rw [hU01_eq_er] at h9
        omega
      · have h10 : (A1 ∩ ctx.U5 c0).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h1_hit)
        omega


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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro L v0 s b a5 b5 _E _P _T _d _U _VS _O _W _A _dis
    hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
    t M S F cl _K _sc _V _nd _wk _ld _ok _En _G
    _htA _hOA _ht_card _hMK _hMdis _hMmax hSok _hSld hSlex _hFge2 hFprop hcl_le2
  let ctx := mkBal6Ctx L v0 s b a5 b5 hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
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
  have hFfrag : ∀ c ∈ F, (univ.filter fun v => c ∈ S v).card = 3 ∧ ∀ v, c ∈ S v → ctx.isWeakM5 t M v c :=
    fun c hc => ⟨(hFprop c hc).1, fun v hvc => (isWeakM5_iff_raw ctx).mpr ((hFprop c hc).2 v hvc).1⟩
  have hFclosed : ∀ c ∈ F, ∀ v, c ∈ S v → S v ⊆ F := fun c hc v hvc => ((hFprop c hc).2 v hvc).2
  have hcl_le2 : (univ.filter fun v => cl ∈ S v).card ≤ 2 := hcl_le2
  have hcl_nF : cl ∉ F := fun h => by have := (hFfrag cl h).1; omega
  let A : Fin 5 → Finset (Fin 13) := fun c => univ.filter fun v => c ∈ S v
  let VF : Finset (Fin 13) := F.biUnion A
  have hdisj_Alo_VF : Disjoint (A cl) VF := disjoint_left.mpr fun v hv1 hv2 => by
    obtain ⟨c, hcF, hvc⟩ := mem_biUnion.mp hv2
    exact hcl_nF (hFclosed c hcF v (mem_filter.mp hvc).2 (mem_filter.mp hv1).2)
  by_cases hVF_U : VF ⊆ ctx.U5 cl
  · refine ⟨fun c hc v hvc => Or.inl (hVF_U (mem_biUnion.mpr ⟨c, hc, mem_filter.mpr ⟨mem_univ _, hvc⟩⟩)),
      fun c0 hc0 c1 hc1 hne => ?_⟩
    have hsub0 : A c0 ⊆ (ctx.U5 cl).erase ctx.v0 := fun v hv =>
      mem_erase.mpr ⟨fun h => ((hFfrag c0 hc0).2 v (mem_filter.mp hv).2).1 (h ▸ ctx.v0_mem_U5 c0),
        hVF_U (mem_biUnion.mpr ⟨c0, hc0, hv⟩)⟩
    have hsub1 : A c1 ⊆ (ctx.U5 cl).erase ctx.v0 := fun v hv =>
      mem_erase.mpr ⟨fun h => ((hFfrag c1 hc1).2 v (mem_filter.mp hv).2).1 (h ▸ ctx.v0_mem_U5 c1),
        hVF_U (mem_biUnion.mpr ⟨c1, hc1, hv⟩)⟩
    have hsp := card_union_add_card_inter (A c0) (A c1)
    have hle5 : (A c0 ∪ A c1).card ≤ 5 := (card_le_card (union_subset hsub0 hsub1)).trans
      (by rw [card_erase_of_mem (ctx.v0_mem_U5 cl), ctx.card_U5 cl])
    rw [(hFfrag c0 hc0).1, (hFfrag c1 hc1).1] at hsp
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (A c0 ∩ A c1).card)
    exact ⟨v, (mem_filter.mp (mem_inter.mp hv).1).2, (mem_filter.mp (mem_inter.mp hv).2).2⟩
  · rw [Finset.not_subset] at hVF_U
    obtain ⟨v_out, hv_out_VF, hv_out_nU⟩ := hVF_U
    obtain ⟨c_out, hc_out_F, hv_out_c⟩ := mem_biUnion.mp hv_out_VF
    have hco_ne : c_out ≠ cl := fun h => hcl_nF (h ▸ hc_out_F)
    have hv_out_nc : cl ∉ S v_out := fun h => hcl_nF (hFclosed c_out hc_out_F v_out (mem_filter.mp hv_out_c).2 h)
    have hv_out_nf : cl ∉ ctx.forb5 v_out := fun h => hv_out_nU (mem_filter.mp h).2
    have hr1_out := ctx.rule1_move_props hScard hSdisj hEmin hGmin hco_ne
      (hFfrag c_out hc_out_F).1 (hFfrag c_out hc_out_F).2 (mem_filter.mp hv_out_c).2 hv_out_nc hv_out_nf
    have hAlo_eq2 : (A cl).card = 2 := by have h2 := hr1_out.1; dsimp only [A]; omega
    have hAlo_wl : ∀ w ∈ A cl, ctx.isWeakM5 t M w cl := fun w hw =>
      (hr1_out.2 hAlo_eq2).2 w (mem_filter.mp hw).2
    have hR1_lo : ∀ v ∈ VF, v ∈ ctx.U5 cl ∨ ctx.isWeakM5 t M v cl := by
      intro v hv
      by_cases hvU : v ∈ ctx.U5 cl
      · exact Or.inl hvU
      · right
        obtain ⟨cv, hcvF, hvc⟩ := mem_biUnion.mp hv
        have hr1 := ctx.rule1_move_props hScard hSdisj hEmin hGmin
          (fun h : cv = cl => hcl_nF (h ▸ hcvF)) (hFfrag cv hcvF).1 (hFfrag cv hcvF).2
          (mem_filter.mp hvc).2 (fun h => hcl_nF (hFclosed cv hcvF v (mem_filter.mp hvc).2 h))
          (fun h => hvU (mem_filter.mp h).2)
        exact (hr1.2 hAlo_eq2).1
    refine ⟨fun c hc v hvc => (hR1_lo v (mem_biUnion.mpr ⟨c, hc, mem_filter.mpr ⟨mem_univ _, hvc⟩⟩)).elim Or.inl
        (fun hw => Or.inr ((hwk_eq v cl).mpr hw)),
      fun c0 hc0 c1 hc1 hne => ?_⟩
    by_contra hno
    have hdisj01 : Disjoint (A c0) (A c1) := disjoint_left.mpr fun v hv0 hv1 =>
      hno ⟨v, (mem_filter.mp hv0).2, (mem_filter.mp hv1).2⟩
    have hdisj0l : Disjoint (A c0) (A cl) := hdisj_Alo_VF.symm.mono_left (subset_biUnion_of_mem A hc0)
    have hdisj1l : Disjoint (A c1) (A cl) := hdisj_Alo_VF.symm.mono_left (subset_biUnion_of_mem A hc1)
    have hR2a : A c1 ⊆ ctx.U5 c0 ∨ A c0 ⊆ ctx.U5 c1 ∨
        ((∀ v ∈ A c0, v ∈ ctx.U5 c1 ∨ ctx.isWeakM5 t M v c1) ∧
         (∀ v ∈ A c1, v ∈ ctx.U5 c0 ∨ ctx.isWeakM5 t M v c0)) := by
      by_cases h0 : ∃ v ∈ A c0, v ∉ ctx.U5 c1 ∧ ¬ ctx.isWeakM5 t M v c1
      · obtain ⟨v, hv0, hvnU, hvnw⟩ := h0
        left; intro w hw1
        exact (ctx.rule2a_edge_props hScard hSdisj hGmin hFfrag hc0 hc1 hne (mem_filter.mp hv0).2
          (fun h => disjoint_left.mp hdisj01 hv0 (mem_filter.mpr ⟨mem_univ _, h⟩))
          (fun h => hvnU (mem_filter.mp h).2) hvnw).1 w (mem_filter.mp hw1).2
          (fun h => disjoint_left.mp hdisj01 (mem_filter.mpr ⟨mem_univ _, h⟩) hw1)
      · by_cases h1 : ∃ w ∈ A c1, w ∉ ctx.U5 c0 ∧ ¬ ctx.isWeakM5 t M w c0
        · obtain ⟨w, hw1, hwnU, hwnw⟩ := h1
          right; left; intro v hv0
          exact (ctx.rule2a_edge_props hScard hSdisj hGmin hFfrag hc1 hc0 hne.symm (mem_filter.mp hw1).2
            (fun h => disjoint_left.mp hdisj01 (mem_filter.mpr ⟨mem_univ _, h⟩) hw1)
            (fun h => hwnU (mem_filter.mp h).2) hwnw).1 v (mem_filter.mp hv0).2
            (fun h => disjoint_left.mp hdisj01 hv0 (mem_filter.mpr ⟨mem_univ _, h⟩))
        · right; right; push Not at h0 h1
          exact ⟨fun v hv => by by_cases hU : v ∈ ctx.U5 c1; exact Or.inl hU; exact Or.inr (h0 v hv hU),
            fun w hw => by by_cases hU : w ∈ ctx.U5 c0; exact Or.inl hU; exact Or.inr (h1 w hw hU)⟩
    exact ctx.no_disjoint_F_R1 hne (fun h : c0 = cl => hcl_nF (h ▸ hc0)) (fun h : c1 = cl => hcl_nF (h ▸ hc1))
      (hFfrag c0 hc0).1 (hFfrag c1 hc1).1 hAlo_eq2 hdisj01 hdisj0l hdisj1l
      (fun v hv => (hFfrag c0 hc0).2 v (mem_filter.mp hv).2)
      (fun v hv => (hFfrag c1 hc1).2 v (mem_filter.mp hv).2)
      hAlo_wl
      (fun v hv => hR1_lo v ((mem_union.mp hv).elim (fun h => mem_biUnion.mpr ⟨c0, hc0, h⟩)
        (fun h => mem_biUnion.mpr ⟨c1, hc1, h⟩))) hR2a
