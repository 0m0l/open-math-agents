import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-! Proof of Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H4. -/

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


def Act (ctx : Bal6Ctx) : Finset (Fin 13) := univ.filter fun v => ctx.d3 v ≤ 2


def K5 (ctx : Bal6Ctx) : Finset (Finset (Fin 13)) :=
  (ctx.L.filter fun e => e.card = 2).filter fun e => e ⊆ ctx.W5


def N3 (ctx : Bal6Ctx) (v : Fin 13) : Finset (Fin 13) :=
  univ.filter fun w => w ≠ v ∧ ∃ b ∈ ctx.L3, v ∈ b ∧ w ∈ b


lemma card3 (ctx : Bal6Ctx) {b : Finset (Fin 13)} (hb : b ∈ ctx.L3) : b.card = 3 := by
  have h1 := (mem_filter.mp hb).2
  have h2 := ctx.hb3 b (mem_filter.mp hb).1
  omega


lemma U_castSucc (ctx : Bal6Ctx) (c : Fin 5) : ctx.U c.castSucc = ctx.U5 c := by
  simp [U, U5]


lemma U_last (ctx : Bal6Ctx) : ctx.U 5 = ctx.Ulast := by
  have h5 : (5 : Fin 6) = Fin.last 5 := rfl
  rw [h5, U, Fin.lastCases_last, Ulast]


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


lemma card_U5 (ctx : Bal6Ctx) (c : Fin 5) : (ctx.U5 c).card = 6 := by
  rw [U5, card_union_of_disjoint (ctx.disj_sOf_bOf c),
    ctx.card3 (ctx.hsOf_mem c), ctx.card3 (ctx.hbOf_mem c)]


lemma sub_U (ctx : Bal6Ctx) (A : ↑ctx.L3) : A.1 ⊆ ctx.U (ctx.c3 A) := by
  rcases A with ⟨a, ha⟩
  rcases ctx.hL3_eq a ha with ⟨c, rfl | rfl⟩ | rfl | rfl
  · rw [ctx.hsOf_col c, ctx.U_castSucc]; exact subset_union_left
  · rw [ctx.hbOf_col c, ctx.U_castSucc]; exact subset_union_right
  · rw [ctx.hb5a_col, ctx.U_last]; exact subset_union_left
  · rw [ctx.hb5b_col, ctx.U_last]; exact subset_union_right


lemma v0_mem_U5 (ctx : Bal6Ctx) (c : Fin 5) : ctx.v0 ∈ ctx.U5 c :=
  mem_union_left _ (ctx.hsOf_v0 c)


def IsK5Matching (ctx : Bal6Ctx) (M : Finset (Finset (Fin 13))) : Prop :=
  M ⊆ ctx.K5 ∧ ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2


def need5 (ctx : Bal6Ctx) (tight2 : Finset (Fin 13)) (M : Finset (Finset (Fin 13)))
    (v : Fin 13) : ℕ :=
  if v ∈ ctx.Act then
    6 - 2 * ctx.d3 v - (if v ∈ tight2 then 1 else 0) - (if v ∈ M.biUnion id then 1 else 0)
  else 0


def forb5 (ctx : Bal6Ctx) (v : Fin 13) : Finset (Fin 5) :=
  univ.filter fun c : Fin 5 => v ∈ ctx.U5 c


lemma Ulast_disj_W5 (ctx : Bal6Ctx) : Disjoint ctx.Ulast ctx.W5 :=
  disjoint_sdiff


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


lemma ev_inter_matching_card (ctx : Bal6Ctx) {M : Finset (Finset (Fin 13))}
    (hM_sub : M ⊆ ctx.L.filter fun e => e.card = 2)
    (hM_match : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (v : Fin 13) :
    ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ M).card = if v ∈ M.biUnion id then 1 else 0 := by
  let Ev := ctx.L.filter fun e => e.card = 2 ∧ v ∈ e
  change (Ev ∩ M).card = _
  by_cases hvM : v ∈ M.biUnion id
  · rw [if_pos hvM]
    obtain ⟨e0, he0M, hve0⟩ := mem_biUnion.mp hvM
    have he0L2 := hM_sub he0M
    have he0_in : e0 ∈ Ev ∩ M :=
      mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he0L2).1, (mem_filter.mp he0L2).2, hve0⟩, he0M⟩
    have heq : Ev ∩ M = {e0} := eq_singleton_iff_unique_mem.mpr ⟨he0_in, fun e he => by
      by_contra hne
      exact disjoint_left.mp (hM_match e (mem_inter.mp he).2 e0 he0M hne)
        (mem_filter.mp (mem_inter.mp he).1).2.2 hve0⟩
    rw [heq, card_singleton]
  · rw [if_neg hvM, card_eq_zero, eq_empty_iff_forall_notMem]
    intro e he
    exact hvM (mem_biUnion.mpr ⟨e, (mem_inter.mp he).2, (mem_filter.mp (mem_inter.mp he).1).2.2⟩)


def HasMCore (L : Finset (Finset (Fin 13))) : Prop :=
  ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1


lemma close_of_k6_precover_tight2 (ctx : Bal6Ctx)
    (hMcore : HasMCore ctx.L)
    {tight2 : Finset (Fin 13)} (ht2_le2 : tight2.card ≤ 2)
    (N : Fin 6 → Finset (Finset (Fin 13)))
    (hN_match : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN_disjB : ∀ B : ↑ctx.L3, ∀ e ∈ N (ctx.c3 B), Disjoint B.1 e)
    (hcov_act : ∀ v ∈ ctx.Act,
      6 - 2 * ctx.d3 v - (if v ∈ tight2 then 1 else 0) ≤
        ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ (univ : Finset (Fin 6)).biUnion N).card) :
    False := by
  have hs12 : ∃ s1 s2 : Fin 13, ∀ v ∈ tight2, v = s1 ∨ v = s2 := by
    by_cases h0 : tight2.card = 0
    · rw [card_eq_zero] at h0; exact ⟨0, 0, fun v hv => absurd (h0 ▸ hv) (notMem_empty _)⟩
    · by_cases h1 : tight2.card = 1
      · obtain ⟨a, ha⟩ := card_eq_one.mp h1
        exact ⟨a, a, fun v hv => Or.inl (mem_singleton.mp (ha ▸ hv))⟩
      · have h2 : tight2.card = 2 := by omega
        obtain ⟨a, b, _, hab⟩ := card_eq_two.mp h2
        exact ⟨a, b, fun v hv => by rw [hab] at hv; simpa using hv⟩
  obtain ⟨s1, s2, hs12_cov⟩ := hs12
  have hrem : ∀ v : Fin 13,
      ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e) \ (univ : Finset (Fin 6)).biUnion N).card ≤
        6 + (if v ∈ tight2 then 1 else 0) := by
    intro v
    have h12 := deg_eq_12_n4_zero ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb3 v
    have hsplit := card_sdiff_add_card_inter
      (ctx.L.filter fun e => e.card = 2 ∧ v ∈ e) ((univ : Finset (Fin 6)).biUnion N)
    change (ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * ctx.d3 v = 12 at h12
    by_cases hvA : v ∈ ctx.Act
    · have hc := hcov_act v hvA
      have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
      split_ifs at hc ⊢ <;> omega
    · have hd3 : 3 ≤ ctx.d3 v := by
        have : ¬ ctx.d3 v ≤ 2 := fun h => hvA (mem_filter.mpr ⟨mem_univ _, h⟩); omega
      omega
  exact close_of_k6_precover ctx.L hMcore ctx.c3 ctx.hc3_prop N hN_match hN_disjB s1 s2
    (fun v => (hrem v).trans (by split_ifs <;> omega))
    (fun v hv1 hv2 => by
      have hnt : v ∉ tight2 := fun h => by rcases hs12_cov v h with rfl | rfl <;> contradiction
      have h := hrem v; rw [if_neg hnt] at h; exact h)


lemma build_staircase_3 (A : Finset (Fin 13)) (hA3 : A.card ≤ 3)
    (P : Fin 13 → ℕ → Prop)
    (h1 : ∀ v ∈ A, P v 1)
    (h2 : ∀ v ∈ A, P v 2)
    (h3 : A.card = 3 → ∃ vstar ∈ A, P vstar 3) :
    ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ A = Finset.univ.image f ∧
      ∀ i : Fin r, P (f i) (i.1 + 1) := by
  by_cases hcard3 : A.card = 3
  · obtain ⟨vstar, hvstar_A, hvstar_P⟩ := h3 hcard3
    have hrem2 : (A.erase vstar).card = 2 := by rw [card_erase_of_mem hvstar_A, hcard3]
    obtain ⟨v0, v1, hv01, hrem_eq⟩ := card_eq_two.mp hrem2
    have hv0_in : v0 ∈ A.erase vstar := hrem_eq.symm ▸ mem_insert_self _ _
    have hv1_in : v1 ∈ A.erase vstar := hrem_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have hv0_ne : v0 ≠ vstar := (mem_erase.mp hv0_in).1
    have hv1_ne : v1 ≠ vstar := (mem_erase.mp hv1_in).1
    have hv0_A : v0 ∈ A := (mem_erase.mp hv0_in).2
    have hv1_A : v1 ∈ A := (mem_erase.mp hv1_in).2
    let f : Fin 3 → Fin 13 := fun i => if i.1 = 0 then v0 else if i.1 = 1 then v1 else vstar
    refine ⟨3, f, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
      · exact absurd hij hv01
      · exact absurd hij hv0_ne
      · exact absurd hij hv01.symm
      · exact absurd hij hv1_ne
      · exact absurd hij hv0_ne.symm
      · exact absurd hij hv1_ne.symm
    · ext x; constructor
      · intro hx
        by_cases hxs : x = vstar
        · subst hxs; exact mem_image.mpr ⟨2, mem_univ _, by simp [f]⟩
        · have hx' : x ∈ A.erase vstar := mem_erase.mpr ⟨hxs, hx⟩
          rw [hrem_eq] at hx'
          rcases mem_insert.mp hx' with rfl | hx''
          · exact mem_image.mpr ⟨0, mem_univ _, by simp [f]⟩
          · rw [mem_singleton.mp hx'']; exact mem_image.mpr ⟨1, mem_univ _, by simp [f]⟩
      · intro hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx
        fin_cases i
        · simpa [f] using hv0_A
        · simpa [f] using hv1_A
        · simpa [f] using hvstar_A
    · intro i; fin_cases i
      · simpa [f] using h1 v0 hv0_A
      · simpa [f] using h2 v1 hv1_A
      · simpa [f] using hvstar_P
  · let e := A.equivFin
    refine ⟨A.card, fun i => (e.symm i).1,
      fun i j hij => e.symm.injective (Subtype.ext hij), ?_, ?_⟩
    · ext x; constructor
      · intro hx; exact mem_image.mpr ⟨e ⟨x, hx⟩, mem_univ _, by simp⟩
      · intro hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact (e.symm i).2
    · intro i
      have hi2 : i.1 < 2 := by have := i.2; omega
      have hmem : (e.symm i).1 ∈ A := (e.symm i).2
      have h01 : i.1 = 0 ∨ i.1 = 1 := by omega
      rcases h01 with h0 | h1'
      · rw [h0]; exact h1 _ hmem
      · rw [h1']; exact h2 _ hmem


lemma close_of_M5_F_precover (ctx : Bal6Ctx)
    (hMcore : HasMCore ctx.L)
    {tight2 : Finset (Fin 13)} {M5 : Finset (Finset (Fin 13))}
    (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (ht2_le2 : tight2.card ≤ 2) (hM5 : ctx.IsK5Matching M5)
    (C_pre : Finset (Fin 5))
    (M_pre : Fin 5 → Finset (Finset (Fin 13)))
    (hMpre_sub : ∀ c ∈ C_pre, M_pre c ⊆ (ctx.L \ M5).filter fun e => e.card = 2)
    (hMpre_match : ∀ c ∈ C_pre, ∀ e₁ ∈ M_pre c, ∀ e₂ ∈ M_pre c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMpre_disjU : ∀ c ∈ C_pre, ∀ e ∈ M_pre c, Disjoint e (ctx.U5 c))
    (hMpre_disjC : ∀ c₁ ∈ C_pre, ∀ c₂ ∈ C_pre, c₁ ≠ c₂ → Disjoint (M_pre c₁) (M_pre c₂))
    (S' : Fin 13 → Finset (Fin 5))
    (hS'_sub : ∀ v, S' v ⊆ univ \ C_pre)
    (hS'_card : ∀ v, (S' v).card =
      ctx.need5 tight2 M5 v - (C_pre.filter fun c => v ∈ (M_pre c).biUnion id).card)
    (hS'_forb : ∀ v, Disjoint (S' v) (ctx.forb5 v))
    (hS'_load3 : ∀ c, c ∉ C_pre → (univ.filter fun v => c ∈ S' v).card ≤ 3)
    (cols : Fin (5 - C_pre.card) → Fin 5)
    (hcols_inj : Function.Injective cols)
    (hcols_nC : ∀ t, cols t ∉ C_pre)
    (hgood : ∀ t,
      (univ.filter fun v => cols t ∈ S' v).card = 3 →
      ∃ v : Fin 13, cols t ∈ S' v ∧
        (¬ ctx.isWeakM5 tight2 M5 v (cols t) ∨
         (∃ c' ∈ C_pre, ∃ e ∈ M_pre c', v ∈ e ∧ ¬ Disjoint e (ctx.U5 (cols t))) ∨
         (∃ t' : Fin (5 - C_pre.card), t.1 < t'.1 ∧ cols t' ∈ S' v))) :
    False := by
  let M_all : Finset (Finset (Fin 13)) := C_pre.biUnion M_pre
  let cov : Fin 13 → ℕ := fun v => (C_pre.filter fun c => v ∈ (M_pre c).biUnion id).card
  let need' : Fin 13 → ℕ := fun v => ctx.need5 tight2 M5 v - cov v
  have hC_le5 : C_pre.card ≤ 5 := (card_le_card (subset_univ C_pre)).trans (by simp)
  have hcols_surj : ∀ c : Fin 5, c ∉ C_pre → ∃ t : Fin (5 - C_pre.card), cols t = c := by
    have himg : univ.image cols = univ \ C_pre := eq_of_subset_of_card_le
      (fun c hc => by
        obtain ⟨t, _, rfl⟩ := mem_image.mp hc
        exact mem_sdiff.mpr ⟨mem_univ _, hcols_nC t⟩)
      (by
        rw [card_image_of_injective _ hcols_inj, card_univ, Fintype.card_fin]
        have h := card_sdiff_add_card_eq_card (subset_univ C_pre)
        rw [card_univ, Fintype.card_fin] at h; omega)
    intro c hc
    have hmem : c ∈ univ.image cols := himg.symm ▸ mem_sdiff.mpr ⟨mem_univ _, hc⟩
    obtain ⟨t, _, rfl⟩ := mem_image.mp hmem
    exact ⟨t, rfl⟩
  let A' : Fin (5 - C_pre.card) → Finset (Fin 13) := fun t =>
    univ.filter fun v => cols t ∈ S' v
  have hneed'_cov : ∀ v : Fin 13, need' v ≤ (univ.filter fun t : Fin (5 - C_pre.card) => v ∈ A' t).card := by
    intro v
    let Tv := univ.filter fun t : Fin (5 - C_pre.card) => cols t ∈ S' v
    have hTv_card : Tv.card = (S' v).card := by
      have himg : Tv.image cols = S' v := by
        ext c; simp only [mem_image, Tv, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ht
        · intro hc
          have hnc : c ∉ C_pre := (mem_sdiff.mp (hS'_sub v hc)).2
          obtain ⟨t, rfl⟩ := hcols_surj c hnc
          exact ⟨t, hc, rfl⟩
      rw [← himg, card_image_of_injective _ hcols_inj]
    have heq : (univ.filter fun t : Fin (5 - C_pre.card) => v ∈ A' t) = Tv := by
      ext t; simp [A', Tv]
    rw [heq, hTv_card, hS'_card v]
  have hMpre_pw : (↑C_pre : Set (Fin 5)).PairwiseDisjoint M_pre := fun c1 hc1 c2 hc2 hne =>
    hMpre_disjC c1 (mem_coe.mp hc1) c2 (mem_coe.mp hc2) hne
  have havail' : ∀ v : Fin 13, ∀ c : Fin 5, v ∈ ctx.Act → v ∉ ctx.U5 c → 1 ≤ need' v →
      let av' := (((ctx.L \ (M5 ∪ M_all)).filter fun e => e.card = 2 ∧ v ∈ e).filter
        fun e => Disjoint e (ctx.U5 c)).card
      need' v + 1 ≤ av' ∧
      ((¬ ctx.isWeakM5 tight2 M5 v c ∨
        ∃ c' ∈ C_pre, ∃ e ∈ M_pre c', v ∈ e ∧ ¬ Disjoint e (ctx.U5 c)) →
        need' v + 2 ≤ av') := by
    intro v c hvA hvnc hpos' av'
    have ⟨h1, h2⟩ := ctx.avail_M5_bounds hOA hM5 hvA hvnc
    let E1 := ((ctx.L \ M5).filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (ctx.U5 c)
    have hav_eq : av' = (E1 \ M_all).card := by
      dsimp only [av']; congr 1; ext e; simp [E1, mem_sdiff, mem_union, not_or]; tauto
    have hsp := card_sdiff_add_card_inter E1 M_all
    have hEM_eq : (E1 ∩ M_all).card = ∑ c' ∈ C_pre, (E1 ∩ M_pre c').card := by
      have hbi : E1 ∩ M_all = C_pre.biUnion (fun c' => E1 ∩ M_pre c') := by
        ext e; simp only [M_all, mem_inter, mem_biUnion]
        exact ⟨fun ⟨h1, c', hc', h2⟩ => ⟨c', hc', h1, h2⟩, fun ⟨c', hc', h1, h2⟩ => ⟨h1, c', hc', h2⟩⟩
      rw [hbi, card_biUnion]
      intro c1 hc1 c2 hc2 hne
      exact (hMpre_disjC c1 hc1 c2 hc2 hne).mono inter_subset_right inter_subset_right
    have hterm_le : ∀ c' ∈ C_pre,
        (E1 ∩ M_pre c').card ≤ if v ∈ (M_pre c').biUnion id then 1 else 0 := by
      intro c' hc'
      by_cases hvm : v ∈ (M_pre c').biUnion id
      · rw [if_pos hvm]
        refine card_le_one.mpr fun e1 h1' e2 h2' => by
          by_contra hne
          exact disjoint_left.mp (hMpre_match c' hc' e1 (mem_inter.mp h1').2 e2 (mem_inter.mp h2').2 hne)
            (mem_filter.mp (mem_filter.mp (mem_inter.mp h1').1).1).2.2
            (mem_filter.mp (mem_filter.mp (mem_inter.mp h2').1).1).2.2
      · rw [if_neg hvm]
        apply le_of_eq; rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro e he
        exact hvm (mem_biUnion.mpr ⟨e, (mem_inter.mp he).2,
          (mem_filter.mp (mem_filter.mp (mem_inter.mp he).1).1).2.2⟩)
    have hsum_cov : ∑ c' ∈ C_pre, (if v ∈ (M_pre c').biUnion id then 1 else 0) = cov v := by
      rw [← card_filter]
    have hEM_le : (E1 ∩ M_all).card ≤ cov v := by
      rw [hEM_eq, ← hsum_cov]; exact sum_le_sum hterm_le
    change ctx.need5 tight2 M5 v + 1 ≤ E1.card at h1
    change ¬ ctx.isWeakM5 tight2 M5 v c → ctx.need5 tight2 M5 v + 2 ≤ E1.card at h2
    simp only [need'] at hpos' ⊢
    refine ⟨by omega, fun hst => ?_⟩
    rcases hst with hnw | ⟨c', hc'C, e0, he0M, hve0, hndisj⟩
    · have := h2 hnw; omega
    · have hzero : (E1 ∩ M_pre c').card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro e he
        have heE1 := (mem_inter.mp he).1
        have heM := (mem_inter.mp he).2
        have hve := (mem_filter.mp (mem_filter.mp heE1).1).2.2
        have heq : e = e0 := by
          by_contra hne
          exact disjoint_left.mp (hMpre_match c' hc'C e heM e0 he0M hne) hve hve0
        exact hndisj (heq ▸ (mem_filter.mp heE1).2)
      have hv_in_c' : v ∈ (M_pre c').biUnion id := mem_biUnion.mpr ⟨e0, he0M, hve0⟩
      have hEM_le' : (E1 ∩ M_all).card + 1 ≤ cov v := by
        rw [hEM_eq, ← hsum_cov]
        have hsp1 := add_sum_erase C_pre (fun x => (E1 ∩ M_pre x).card) hc'C
        have hsp2 := add_sum_erase C_pre (fun x => if v ∈ (M_pre x).biUnion id then 1 else 0) hc'C
        have hrest : ∑ x ∈ C_pre.erase c', (E1 ∩ M_pre x).card ≤
            ∑ x ∈ C_pre.erase c', (if v ∈ (M_pre x).biUnion id then 1 else 0) :=
          sum_le_sum fun x hx => hterm_le x (mem_of_mem_erase hx)
        rw [hzero] at hsp1
        rw [if_pos hv_in_c'] at hsp2
        omega
      omega
  have hstair : ∀ t : Fin (5 - C_pre.card), ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ A' t = Finset.univ.image f ∧
      ∀ i : Fin r,
        (i.1 + 1) + min
          (Finset.univ.filter fun t' : Fin (5 - C_pre.card) => t'.1 < t.1 ∧ f i ∉ ctx.U5 (cols t')).card
          (need' (f i) - 1 -
            (Finset.univ.filter fun t' : Fin (5 - C_pre.card) => t.1 < t'.1 ∧ f i ∈ A' t').card) ≤
          (((ctx.L \ (M5 ∪ M_all)).filter fun e => e.card = 2 ∧ f i ∈ e).filter
            fun e => Disjoint e (ctx.U5 (cols t))).card := by
    intro t
    have hle3 : (A' t).card ≤ 3 := hS'_load3 (cols t) (hcols_nC t)
    have hmem_props : ∀ v ∈ A' t, v ∈ ctx.Act ∧ v ∉ ctx.U5 (cols t) ∧ 1 ≤ need' v := by
      intro v hv
      have hct : cols t ∈ S' v := (mem_filter.mp hv).2
      have hpos : 1 ≤ need' v := by
        have := card_pos.mpr ⟨cols t, hct⟩
        rw [hS'_card v] at this; exact this
      have hpos5 : 1 ≤ ctx.need5 tight2 M5 v := by simp only [need'] at hpos; omega
      have hvA : v ∈ ctx.Act := by by_contra h; simp [need5, h] at hpos5
      have hvnc : v ∉ ctx.U5 (cols t) := fun h =>
        disjoint_left.mp (hS'_forb v) hct (mem_filter.mpr ⟨mem_univ _, h⟩)
      exact ⟨hvA, hvnc, hpos⟩
    refine build_staircase_3 (A' t) hle3
      (fun v k => k + min
        (Finset.univ.filter fun t' : Fin (5 - C_pre.card) => t'.1 < t.1 ∧ v ∉ ctx.U5 (cols t')).card
        (need' v - 1 -
          (Finset.univ.filter fun t' : Fin (5 - C_pre.card) => t.1 < t'.1 ∧ v ∈ A' t').card) ≤
        (((ctx.L \ (M5 ∪ M_all)).filter fun e => e.card = 2 ∧ v ∈ e).filter
          fun e => Disjoint e (ctx.U5 (cols t))).card)
      (fun v hv => by
        obtain ⟨hvA, hvnc, hpos⟩ := hmem_props v hv
        have ⟨hav1, _⟩ := havail' v (cols t) hvA hvnc hpos
        refine le_trans (Nat.add_le_add_left (le_trans (min_le_right _ _) (Nat.sub_le _ _)) _) ?_
        omega)
      (fun v hv => by
        obtain ⟨hvA, hvnc, hpos⟩ := hmem_props v hv
        have ⟨hav1, _⟩ := havail' v (cols t) hvA hvnc hpos
        refine le_trans (Nat.add_le_add_left (le_trans (min_le_right _ _) (Nat.sub_le _ _)) _) ?_
        omega)
      (fun h3 => by
        obtain ⟨vstar, hvstar_in, hstar_cond⟩ := hgood t h3
        have hvstar_A' : vstar ∈ A' t := mem_filter.mpr ⟨mem_univ _, hvstar_in⟩
        obtain ⟨hvA, hvnc, hpos⟩ := hmem_props vstar hvstar_A'
        have ⟨hav1, hav2⟩ := havail' vstar (cols t) hvA hvnc hpos
        refine ⟨vstar, hvstar_A', ?_⟩
        rcases hstar_cond with hstrong | hhit | ⟨t', htt', hvt'⟩
        · have h2 := hav2 (Or.inl hstrong)
          refine le_trans (Nat.add_le_add_left (le_trans (min_le_right _ _) (Nat.sub_le _ _)) _) ?_
          omega
        · have h2 := hav2 (Or.inr hhit)
          refine le_trans (Nat.add_le_add_left (le_trans (min_le_right _ _) (Nat.sub_le _ _)) _) ?_
          omega
        · have hvt'_A' : vstar ∈ A' t' := mem_filter.mpr ⟨mem_univ _, hvt'⟩
          have hfut : 1 ≤ (univ.filter fun t'' : Fin (5 - C_pre.card) => t.1 < t''.1 ∧ vstar ∈ A' t'').card :=
            card_pos.mpr ⟨t', mem_filter.mpr ⟨mem_univ _, htt', hvt'_A'⟩⟩
          have hneed'_ge2 : 2 ≤ need' vstar := by
            have hne : cols t ≠ cols t' := fun h => by have := hcols_inj h; omega
            have h2c : ({cols t, cols t'} : Finset (Fin 5)) ⊆ S' vstar :=
              insert_subset hvstar_in (singleton_subset_iff.mpr hvt')
            have hge := (by rw [card_pair hne] : 2 ≤ ({cols t, cols t'} : Finset (Fin 5)).card).trans (card_le_card h2c)
            rw [hS'_card vstar] at hge; exact hge
          refine le_trans (Nat.add_le_add_left (min_le_right _ _) _) ?_
          omega)
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, _, hN0_cov⟩ :=
    build_precover_dynamic_future (ctx.L \ (M5 ∪ M_all)) (fun t : Fin (5 - C_pre.card) => ctx.U5 (cols t))
      id Function.injective_id need' A' hneed'_cov hstair
  let N5 : Fin 5 → Finset (Finset (Fin 13)) := fun c =>
    if h : c ∈ C_pre then M_pre c else N0 (hcols_surj c h).choose
  let N : Fin 6 → Finset (Finset (Fin 13)) := Fin.lastCases M5 N5
  have hN_last : N (Fin.last 5) = M5 := Fin.lastCases_last
  have hN_cast : ∀ i : Fin 5, N i.castSucc = N5 i := fun i => Fin.lastCases_castSucc i
  have hN_match : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro c; refine Fin.lastCases ?_ ?_ c
    · rw [hN_last]; exact hM5.2
    · intro i; rw [hN_cast i]; simp only [N5]
      split_ifs with h
      · exact hMpre_match i h
      · exact hN0_match (hcols_surj i h).choose
  have hN_disjB : ∀ B : ↑ctx.L3, ∀ e ∈ N (ctx.c3 B), Disjoint B.1 e := by
    intro B e he
    have hsubU := ctx.sub_U B
    generalize hc : ctx.c3 B = c at he hsubU
    refine Fin.lastCases ?_ ?_ c he hsubU
    · intro he5 hsub5
      rw [hN_last] at he5
      have h5 : Fin.last 5 = (5 : Fin 6) := rfl
      rw [h5, ctx.U_last] at hsub5
      exact ctx.Ulast_disj_W5.mono hsub5 (mem_filter.mp (hM5.1 he5)).2
    · intro i hei hsubi
      rw [hN_cast i] at hei; simp only [N5] at hei
      rw [ctx.U_castSucc] at hsubi
      split_ifs at hei with hi
      · exact (hMpre_disjU i hi e hei).symm.mono_left hsubi
      · have hspec := (hcols_surj i hi).choose_spec
        have hdisj := hN0_disjS (hcols_surj i hi).choose e hei
        rw [hspec] at hdisj
        exact hdisj.symm.mono_left hsubi
  have hbiU_eq : (univ : Finset (Fin 6)).biUnion N =
      M5 ∪ M_all ∪ (univ : Finset (Fin (5 - C_pre.card))).biUnion N0 := by
    ext e; simp only [mem_biUnion, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨c, hc⟩
      refine Fin.lastCases ?_ ?_ c hc
      · intro h; rw [hN_last] at h; exact Or.inl (Or.inl h)
      · intro i h; rw [hN_cast i] at h; simp only [N5] at h
        split_ifs at h with hi
        · exact Or.inl (Or.inr (mem_biUnion.mpr ⟨i, hi, h⟩))
        · exact Or.inr ⟨(hcols_surj i hi).choose, h⟩
    · rintro ((h5 | hall) | ⟨t, ht⟩)
      · exact ⟨Fin.last 5, by rw [hN_last]; exact h5⟩
      · obtain ⟨i, hiC, hie⟩ := mem_biUnion.mp hall
        exact ⟨i.castSucc, by rw [hN_cast i]; simp [N5, hiC, hie]⟩
      · refine ⟨(cols t).castSucc, ?_⟩
        rw [hN_cast (cols t)]; simp only [N5, dif_neg (hcols_nC t)]
        have hteq : (hcols_surj (cols t) (hcols_nC t)).choose = t :=
          hcols_inj (hcols_surj (cols t) (hcols_nC t)).choose_spec
        rw [hteq]; exact ht
  have hM5_disj_Mall : Disjoint M5 M_all := by
    rw [disjoint_biUnion_right]
    intro c hc
    exact disjoint_left.mpr fun e he5 hec => (mem_sdiff.mp (mem_filter.mp (hMpre_sub c hc hec)).1).2 he5
  have h5all_disj_N0 : Disjoint (M5 ∪ M_all) ((univ : Finset (Fin (5 - C_pre.card))).biUnion N0) := by
    rw [disjoint_biUnion_right]
    intro t _
    exact disjoint_left.mpr fun e he5a heN =>
      (mem_sdiff.mp (mem_filter.mp (hN0_sub t heN)).1).2 he5a
  have hM5_L2 : M5 ⊆ ctx.L.filter fun e => e.card = 2 :=
    hM5.1.trans (filter_subset _ _)
  have hcov_act : ∀ v ∈ ctx.Act,
      6 - 2 * ctx.d3 v - (if v ∈ tight2 then 1 else 0) ≤
        ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ (univ : Finset (Fin 6)).biUnion N).card := by
    intro v hvA
    have hEv_M5 := ctx.ev_inter_matching_card hM5_L2 hM5.2 v
    have hEv_Mall : ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ M_all).card = cov v := by
      have hbi : (ctx.L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ M_all =
          C_pre.biUnion (fun c => (ctx.L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ M_pre c) := by
        ext e; simp only [M_all, mem_inter, mem_biUnion]
        exact ⟨fun ⟨h1, c, hc, h2⟩ => ⟨c, hc, h1, h2⟩, fun ⟨c, hc, h1, h2⟩ => ⟨h1, c, hc, h2⟩⟩
      rw [hbi, card_biUnion]
      · have hcongr : ∑ c ∈ C_pre, ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ M_pre c).card =
            ∑ c ∈ C_pre, (if v ∈ (M_pre c).biUnion id then 1 else 0) :=
          sum_congr rfl fun c hc =>
            ctx.ev_inter_matching_card ((hMpre_sub c hc).trans (filter_subset_filter _ sdiff_subset))
              (hMpre_match c hc) v
        rw [hcongr, ← card_filter]
      · intro c1 hc1 c2 hc2 hne
        exact (hMpre_disjC c1 hc1 c2 hc2 hne).mono inter_subset_right inter_subset_right
    have hEv_N0 : need' v ≤
        ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e) ∩
          (univ : Finset (Fin (5 - C_pre.card))).biUnion N0).card :=
      (hN0_cov v).trans (card_le_card fun e he =>
        let h1 := mem_filter.mp (mem_inter.mp he).1
        mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp h1.1).1, h1.2⟩, (mem_inter.mp he).2⟩)
    rw [hbiU_eq, inter_union_distrib_left,
      card_union_of_disjoint (h5all_disj_N0.mono inter_subset_right inter_subset_right),
      inter_union_distrib_left,
      card_union_of_disjoint (hM5_disj_Mall.mono inter_subset_right inter_subset_right),
      hEv_M5, hEv_Mall]
    simp only [need', need5, if_pos hvA] at hEv_N0 ⊢
    omega
  exact ctx.close_of_k6_precover_tight2 hMcore ht2_le2 N hN_match hN_disjB hcov_act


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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro L v0 s b a5 b5 _E _T _d _U _VS _O _A _dis
    hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj hMcore
    t M M0 S C cols _V _nd _wk _ld
    hOA ht_le2 hMK' hMdis hC_le1 hM0sub hM0dis hM0disjU hSprop hSld hcols_inj hcols_nC hgood
  let ctx := mkBal6Ctx L v0 s b a5 b5 hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
  have hMcore' : HasMCore ctx.L := by
    obtain ⟨M1, hM1L, hL3M1, hdeg, hno⟩ := hMcore
    refine ⟨M1, hM1L, hL3M1, hdeg, fun ⟨k, c3', N, h1, h2, h3, h4, h5⟩ => hno ⟨k, c3', N, h1, h2, h3, ?_, ?_⟩⟩
    · intro v
      have heq : ((M1.filter (#· = 2)) \ univ.biUnion N).filter (v ∈ ·) =
          (M1.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N := by
        ext e; simp [mem_sdiff, mem_filter]; tauto
      rw [heq]; exact h4 v
    · intro B hB hBne
      have heq : ∀ v, ((M1.filter (#· = 2)) \ univ.biUnion N).filter (v ∈ ·) =
          (M1.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N := fun v => by
        ext e; simp [mem_sdiff, mem_filter]; tauto
      have hB' : B ⊆ univ.filter (fun v => k + ((M1.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) :=
        fun v hv => mem_filter.mpr ⟨mem_univ _, by rw [← heq v]; exact (mem_filter.mp (hB hv)).2⟩
      exact h5 B hB' hBne
  have hM5 : ctx.IsK5Matching M := ⟨fun e he =>
    mem_filter.mpr ⟨mem_filter.mpr ⟨(hMK' e he).1, (hMK' e he).2.1⟩, fun v hve =>
      mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp (hMK' e he).2.2 hve⟩⟩, hMdis⟩
  have hwk_eq : ∀ v c, (v ∉ s c ∪ b c ∧ (v ∈ univ.biUnion (fun c : Fin 5 => (s c).erase v0) → v ∉ t) ∧
      (∀ w ∈ (s c ∪ b c).erase v0, w ≠ v → ¬ ∃ e ∈ L.filter (3 ≤ #·), v ∈ e ∧ w ∈ e) ∧
      ¬ ∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (s c ∪ b c)) ↔ ctx.isWeakM5 t M v c :=
    fun v c => (isWeakM5_iff_raw ctx).symm
  let M_pre : Fin 5 → Finset (Finset (Fin 13)) := fun _ => M0
  have hcov_eq : ∀ v, (C.filter fun c => v ∈ (M_pre c).biUnion id).card =
      if C ≠ ∅ ∧ v ∈ M0.biUnion id then 1 else 0 := by
    intro v
    by_cases hC : C = ∅
    · simp [hC]
    · have hC1 : C.card = 1 := by
        have hpos : 0 < C.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hC)
        omega
      by_cases hv : v ∈ M0.biUnion id
      · rw [if_pos ⟨hC, hv⟩]
        have heq : C.filter (fun c => v ∈ (M_pre c).biUnion id) = C := filter_true_of_mem fun _ _ => hv
        rw [heq, hC1]
      · rw [if_neg (fun h => hv h.2)]
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro c hc; exact hv (mem_filter.mp hc).2
  exact ctx.close_of_M5_F_precover hMcore' hOA ht_le2 hM5 C M_pre
    (fun _ _ => hM0sub) (fun _ _ => hM0dis) hM0disjU
    (fun c1 h1 c2 h2 hne => by
      exfalso
      have h2' : 2 ≤ C.card := by
        have := card_le_card (insert_subset h1 (singleton_subset_iff.mpr h2))
        rwa [card_pair hne] at this
      omega)
    S (fun v => (hSprop v).1) (fun v => by rw [hcov_eq v]; exact (hSprop v).2.1)
    (fun v => (disj_forb5_iff_raw ctx).mpr (hSprop v).2.2)
    hSld cols hcols_inj hcols_nC
    (fun i hi => by
      obtain ⟨v, hvc, hor⟩ := hgood i hi
      refine ⟨v, hvc, ?_⟩
      rcases hor with hnw | ⟨hCne, e, he, hve, hnd⟩ | ⟨j, hlt, hvj⟩
      · exact Or.inl (fun hw => hnw ((hwk_eq v (cols i)).mpr hw))
      · obtain ⟨c', hc'⟩ := nonempty_iff_ne_empty.mpr hCne
        exact Or.inr (Or.inl ⟨c', hc', e, he, hve, hnd⟩)
      · exact Or.inr (Or.inr ⟨j, Fin.lt_def.mp hlt, hvj⟩))
