import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

open Finset
open scoped Classical

private abbrev Block13 := Finset (Fin 13)

private lemma deg_le_12_any (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin 13) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 12 := by
  let Bv := L.filter fun b => v ∈ b
  have hpw : (Bv : Set Block13).PairwiseDisjoint (fun b => b.erase v) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun x hxa hxb => ?_
    have hsub : ({v, x} : Block13) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
    have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
    rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
  have hcov_u : Bv.biUnion (fun b => b.erase v) = univ.erase v := by
    ext x
    simp only [mem_biUnion, Bv, mem_filter, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨_, _, hne, _⟩; exact hne
    · intro hne
      obtain ⟨e, heL, hve, hxe⟩ := hcov v x hne.symm
      exact ⟨e, ⟨heL, hve⟩, hne, hxe⟩
  have h12 : ∑ b ∈ Bv, (b.erase v).card = 12 := by
    have hc := congrArg Finset.card hcov_u
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hc
    exact hc
  let B2 := L.filter fun e => e.card = 2 ∧ v ∈ e
  let B3 := (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b
  have hdisj : Disjoint B2 B3 := disjoint_left.mpr fun b h2 h3 => by
    have := (mem_filter.mp h2).2.1
    have := (mem_filter.mp (mem_filter.mp h3).1).2
    omega
  have hunion : Bv = B2 ∪ B3 := by
    ext b; simp only [Bv, B2, B3, mem_filter, mem_union]
    constructor
    · rintro ⟨hbL, hvb⟩
      have h2 := hsize b hbL
      by_cases hc : b.card = 2
      · exact Or.inl ⟨hbL, hc, hvb⟩
      · exact Or.inr ⟨⟨hbL, by omega⟩, hvb⟩
    · rintro (⟨hbL, _, hvb⟩ | ⟨⟨hbL, _⟩, hvb⟩) <;> exact ⟨hbL, hvb⟩
  rw [hunion, sum_union hdisj] at h12
  have hs2 : ∑ b ∈ B2, (b.erase v).card = B2.card := by
    calc _ = ∑ _b ∈ B2, 1 := sum_congr rfl fun b hb => by
            rw [card_erase_of_mem (mem_filter.mp hb).2.2, (mem_filter.mp hb).2.1]
      _ = B2.card := by simp
  have hs3 : 2 * B3.card ≤ ∑ b ∈ B3, (b.erase v).card := by
    calc 2 * B3.card = ∑ _b ∈ B3, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ B3, (b.erase v).card := sum_le_sum fun b hb => by
            have h3 := (mem_filter.mp (mem_filter.mp hb).1).2
            rw [card_erase_of_mem (mem_filter.mp hb).2]; omega
  change B2.card + 2 * B3.card ≤ 12; omega


set_option maxHeartbeats 800000 in
/-- Every `K_7` in `L_3` with `n_4 ≤ 2` is a Fano plane on `F = {v | d_C(v) = 3}` (`|F| = 7`),
with `d_C(v) ≤ 1` outside `F`, `|B ∩ F| = 3` for all `B ∈ C`, and `|D ∩ F| ≤ 1` for all `D ∈ L_3 \ C`. -/
private lemma Fano_of_K7_of_c4_le_2 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hC4_le2 : (C.filter fun b => b.card = 4).card ≤ 2)
    (hC7 : C.card = 7)
    (hCint : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) :
    let F := Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
    F.card = 7 ∧
    (∀ v : Fin 13, v ∉ F → (C.filter fun b => v ∈ b).card ≤ 1) ∧
    (∀ B ∈ C, (B ∩ F).card = 3) ∧
    (∀ D ∈ L.filter fun b => 3 ≤ b.card, D ∉ C → (D ∩ F).card ≤ 1) := by
  let dC (v : Fin 13) : ℕ := (C.filter fun b => v ∈ b).card
  obtain ⟨v0, _, hv0max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 13)) dC univ_nonempty
  have hd_le3 : ∀ v : Fin 13, dC v ≤ 3 := by
    intro v
    have hle0 := hv0max v (mem_univ v)
    suffices h : dC v0 ≤ 3 by omega
    by_contra hge4; push Not at hge4
    have hd_le6 : dC v0 ≤ 6 := by
      have h12 := deg_le_12_any L hsize hlin hcov v0
      have hsub : C.filter (fun b => v0 ∈ b) ⊆ (L.filter fun b => 3 ≤ b.card).filter (fun b => v0 ∈ b) :=
        filter_subset_filter _ hCL
      have := card_le_card hsub; dsimp only [dC]; omega
    let Star := C.filter fun b => v0 ∈ b
    let Out := C.filter fun b => v0 ∉ b
    have hOut_card : Out.card = 7 - dC v0 := by
      have hd : Disjoint Star Out := disjoint_left.mpr fun b h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hu : Star ∪ Out = C := by ext b; simp only [Star, Out, mem_union, mem_filter]; tauto
      have hc := congrArg Finset.card hu; rw [card_union_of_disjoint hd, hC7] at hc; dsimp only [dC, Star] at *; omega
    have hOut_ge : ∀ b ∈ Out, dC v0 ≤ b.card := fun b hb => by
      have hbC := (mem_filter.mp hb).1; have hbv0 := (mem_filter.mp hb).2
      have hhit : ∀ a ∈ Star, ∃ x ∈ b, x ∈ a := fun a ha => by
        obtain ⟨x, hx⟩ := hCint a (mem_filter.mp ha).1 b hbC (fun h => hbv0 (h ▸ (mem_filter.mp ha).2))
        exact ⟨x, (mem_inter.mp hx).2, (mem_inter.mp hx).1⟩
      let f : ↑Star → ↑b := fun a => ⟨(hhit a.1 a.2).choose, (hhit a.1 a.2).choose_spec.1⟩
      have hfinj : Function.Injective f := fun a1 a2 heq => by
        apply Subtype.ext; by_contra hne
        have hx1 : (f a1).1 ∈ a1.1 := (hhit a1.1 a1.2).choose_spec.2
        have hx2 : (f a1).1 ∈ a2.1 := by
          rw [congrArg Subtype.val heq]; exact (hhit a2.1 a2.2).choose_spec.2
        have hxne : (f a1).1 ≠ v0 := fun h => hbv0 (h ▸ (f a1).2)
        have hsub : ({(f a1).1, v0} : Block13) ⊆ a1.1 ∩ a2.1 := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz'
          · exact mem_inter.mpr ⟨hx1, hx2⟩
          · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨(mem_filter.mp a1.2).2, (mem_filter.mp a2.2).2⟩
        have h2 : 2 ≤ (a1.1 ∩ a2.1).card := by have := card_le_card hsub; rw [card_pair hxne] at this; exact this
        have h1 := hlin a1.1 (mem_filter.mp (hCL (mem_filter.mp a1.2).1)).1
          a2.1 (mem_filter.mp (hCL (mem_filter.mp a2.2).1)).1 hne
        omega
      have hle := Fintype.card_le_of_injective f hfinj
      rw [Fintype.card_coe, Fintype.card_coe] at hle
      exact hle
    by_cases h5 : 5 ≤ dC v0
    · obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < Out.card)
      have := hOut_ge b hb; have := hb4 b (mem_filter.mp (hCL (mem_filter.mp hb).1)).1; omega
    · have h4 : dC v0 = 4 := by omega
      have hOut4 : Out ⊆ C.filter fun b => b.card = 4 := fun b hb => by
        have hbC := (mem_filter.mp hb).1
        have hbL := (mem_filter.mp (hCL hbC)).1
        have := hOut_ge b hb; have := hb4 b hbL; exact mem_filter.mpr ⟨hbC, by omega⟩
      have := card_le_card hOut4; omega
  -- Double count ordered pairs (a, b) in C.offDiag via their unique intersection vertex!
  have hsum_pairs : ∑ v : Fin 13, dC v * (dC v - 1) = 42 := by
    have hbij : (Finset.univ.biUnion fun v : Fin 13 => (C.filter fun b => v ∈ b).offDiag) = C.offDiag := by
      ext ⟨a, b⟩; simp only [mem_biUnion, mem_univ, true_and, mem_offDiag, mem_filter]
      constructor
      · rintro ⟨v, ⟨ha, _⟩, ⟨hb, _⟩, hne⟩; exact ⟨ha, hb, hne⟩
      · rintro ⟨ha, hb, hne⟩
        obtain ⟨v, hv⟩ := hCint a ha b hb hne
        exact ⟨v, ⟨ha, (mem_inter.mp hv).1⟩, ⟨hb, (mem_inter.mp hv).2⟩, hne⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 13)))
        (fun v : Fin 13 => (C.filter fun b => v ∈ b).offDiag) := by
      intro u _ v _ huv; rw [Function.onFun, disjoint_left]
      rintro ⟨a, b⟩ hu hv
      have hu' := mem_offDiag.mp hu; have hv' := mem_offDiag.mp hv
      have haL := (mem_filter.mp (hCL (mem_filter.mp hu'.1).1)).1
      have hbL := (mem_filter.mp (hCL (mem_filter.mp hu'.2.1).1)).1
      have hsub : ({u, v} : Block13) ⊆ a ∩ b := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨(mem_filter.mp hu'.1).2, (mem_filter.mp hu'.2.1).2⟩
        · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨(mem_filter.mp hv'.1).2, (mem_filter.mp hv'.2.1).2⟩
      have h2 : 2 ≤ (a ∩ b).card := by have := card_le_card hsub; rw [card_pair huv] at this; exact this
      have h1 := hlin a haL b hbL hu'.2.2; omega
    have hc := congrArg Finset.card hbij
    rw [card_biUnion hdisj, offDiag_card, hC7] at hc
    have hterm : ∀ v : Fin 13, (C.filter fun b => v ∈ b).offDiag.card = dC v * (dC v - 1) := fun v => by
      rw [offDiag_card]; dsimp only [dC]
      cases (C.filter fun b => v ∈ b).card with
      | zero => simp
      | succ n => simp only [Nat.add_sub_cancel]; exact Nat.sub_eq_of_eq_add (by ring)
    rw [sum_congr rfl fun v _ => hterm v] at hc
    omega
  have hsum_deg : ∑ v : Fin 13, dC v ≤ 23 := by
    have hsw : ∑ v : Fin 13, dC v = ∑ b ∈ C, b.card := by
      dsimp only [dC]
      simp_rw [card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun b _ => by rw [← card_filter, filter_mem_eq_inter, univ_inter]
    rw [hsw]
    have hc4 : (C.filter fun b => b.card = 4).card ≤ 2 := hC4_le2
    have hle : ∑ b ∈ C, b.card ≤ ∑ b ∈ C, (3 + if b.card = 4 then 1 else 0) :=
      sum_le_sum fun b hb => by have := hb4 b (mem_filter.mp (hCL hb)).1; split_ifs <;> omega
    rw [sum_add_distrib, sum_const, hC7, smul_eq_mul, sum_ite, sum_const, sum_const_zero, add_zero, smul_eq_mul, mul_one] at hle
    omega
  let F := Finset.univ.filter fun v : Fin 13 => dC v = 3
  let G2 := Finset.univ.filter fun v : Fin 13 => dC v = 2
  have h62 : 6 * F.card + 2 * G2.card = 42 := by
    have heq : ∑ v : Fin 13, dC v * (dC v - 1) =
        (∑ v : Fin 13, if dC v = 3 then 6 else 0) + ∑ v : Fin 13, if dC v = 2 then 2 else 0 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      have hv := hd_le3 v
      rcases (by omega : dC v = 0 ∨ dC v = 1 ∨ dC v = 2 ∨ dC v = 3) with h | h | h | h <;> simp [h]
    have h1 : (∑ v : Fin 13, if dC v = 3 then 6 else 0) = 6 * F.card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    have h2 : (∑ v : Fin 13, if dC v = 2 then 2 else 0) = 2 * G2.card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    rw [heq, h1, h2] at hsum_pairs; exact hsum_pairs
  have h32 : 3 * F.card + 2 * G2.card ≤ 23 := by
    have hle : (∑ v : Fin 13, if dC v = 3 then 3 else 0) + (∑ v : Fin 13, if dC v = 2 then 2 else 0) ≤
        ∑ v : Fin 13, dC v := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun v _ => ?_
      have hv := hd_le3 v
      rcases (by omega : dC v = 0 ∨ dC v = 1 ∨ dC v = 2 ∨ dC v = 3) with h | h | h | h <;> simp [h]
    have h1 : (∑ v : Fin 13, if dC v = 3 then 3 else 0) = 3 * F.card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    have h2 : (∑ v : Fin 13, if dC v = 2 then 2 else 0) = 2 * G2.card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    rw [h1, h2] at hle; omega
  have hF7 : F.card = 7 := by omega
  have hG0 : G2.card = 0 := by omega
  have hnotF : ∀ v : Fin 13, v ∉ F → dC v ≤ 1 := fun v hv => by
    have hv3 : dC v ≠ 3 := fun h => hv (mem_filter.mpr ⟨mem_univ v, h⟩)
    have hv2 : dC v ≠ 2 := fun h => by
      have : 0 < G2.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩; omega
    have := hd_le3 v; omega
  have hBF3 : ∀ B ∈ C, (B ∩ F).card = 3 := by
    have hge3 : ∀ B ∈ C, 3 ≤ (B ∩ F).card := fun B hBC => by
      have hcovB : C.erase B ⊆ (B ∩ F).biUnion (fun x => (C.erase B).filter fun a => x ∈ a) := fun a ha => by
        obtain ⟨x, hx⟩ := hCint B hBC a (mem_of_mem_erase ha) (ne_of_mem_erase ha).symm
        have hxF : x ∈ F := by
          by_contra hxnF
          have hle1 := hnotF x hxnF
          have hsub : ({B, a} : Finset Block13) ⊆ C.filter fun b => x ∈ b := fun z hz => by
            rcases mem_insert.mp hz with rfl | hz'
            · exact mem_filter.mpr ⟨hBC, (mem_inter.mp hx).1⟩
            · rw [mem_singleton.mp hz']; exact mem_filter.mpr ⟨mem_of_mem_erase ha, (mem_inter.mp hx).2⟩
          have h2 : 2 ≤ dC x := by have := card_le_card hsub; rw [card_pair (ne_of_mem_erase ha).symm] at this; exact this
          omega
        exact mem_biUnion.mpr ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, hxF⟩, mem_filter.mpr ⟨ha, (mem_inter.mp hx).2⟩⟩
      have hle := (card_le_card hcovB).trans card_biUnion_le
      have hterm : ∀ x ∈ B ∩ F, ((C.erase B).filter fun a => x ∈ a).card ≤ 2 := fun x hx => by
        have heq : (C.erase B).filter (fun a => x ∈ a) = (C.filter fun a => x ∈ a).erase B := by
          ext a; simp only [mem_filter, mem_erase]; tauto
        rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hBC, (mem_inter.mp hx).1⟩)]
        have hx3 := (mem_filter.mp (mem_inter.mp hx).2).2; dsimp only [dC] at hx3; omega
      have hsum_le := (sum_le_sum hterm).trans (by rw [sum_const, smul_eq_mul])
      rw [card_erase_of_mem hBC, hC7] at hle; omega
    have hsum21 : ∑ B ∈ C, (B ∩ F).card = 21 := by
      have h1 : ∀ B ∈ C, (B ∩ F).card = ∑ v ∈ F, if v ∈ B then 1 else 0 := fun B _ => by
        rw [← card_filter, filter_mem_eq_inter, inter_comm]
      have h2 : ∀ v ∈ F, (∑ B ∈ C, if v ∈ B then 1 else 0) = 3 := fun v hv => by
        rw [← card_filter]
        have hv3 := (mem_filter.mp hv).2
        dsimp only [dC] at hv3
        exact hv3
      calc ∑ B ∈ C, (B ∩ F).card
          = ∑ B ∈ C, ∑ v ∈ F, if v ∈ B then 1 else 0 := sum_congr rfl h1
        _ = ∑ v ∈ F, ∑ B ∈ C, if v ∈ B then 1 else 0 := sum_comm
        _ = ∑ _v ∈ F, 3 := sum_congr rfl h2
        _ = 21 := by rw [sum_const, hF7, smul_eq_mul]
    intro B hBC
    by_contra hne3
    have hgt : 4 ≤ (B ∩ F).card := by have := hge3 B hBC; omega
    have hrest : ∑ a ∈ C.erase B, (a ∩ F).card ≥ 3 * (C.erase B).card := by
      calc 3 * (C.erase B).card = ∑ _a ∈ C.erase B, 3 := by rw [sum_const, smul_eq_mul]; ring
        _ ≤ ∑ a ∈ C.erase B, (a ∩ F).card := sum_le_sum fun a ha => hge3 a (mem_of_mem_erase ha)
    rw [card_erase_of_mem hBC, hC7] at hrest
    have hsplit := add_sum_erase C (fun a => (a ∩ F).card) hBC
    omega
  refine ⟨hF7, hnotF, hBF3, ?_⟩
  -- Every pair of distinct vertices in F is covered by a block of C!
  have hF_cov : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ∃ B ∈ C, u ∈ B ∧ v ∈ B := by
    have hbij : (C.biUnion fun B => (B ∩ F).offDiag) = F.offDiag := by
      apply eq_of_subset_of_card_le
      · exact biUnion_subset.mpr fun B _ p hp =>
          mem_offDiag.mpr ⟨(mem_inter.mp (mem_offDiag.mp hp).1).2,
            (mem_inter.mp (mem_offDiag.mp hp).2.1).2, (mem_offDiag.mp hp).2.2⟩
      · have hdisj : Set.PairwiseDisjoint (↑C) (fun B : Block13 => (B ∩ F).offDiag) := by
          intro B1 h1 B2 h2 hne; rw [Function.onFun, disjoint_left]
          rintro ⟨u, v⟩ hu hv
          have hu' := mem_offDiag.mp hu; have hv' := mem_offDiag.mp hv
          have hsub : ({u, v} : Block13) ⊆ B1 ∩ B2 := fun z hz => by
            rcases mem_insert.mp hz with rfl | hz'
            · exact mem_inter.mpr ⟨(mem_inter.mp hu'.1).1, (mem_inter.mp hv'.1).1⟩
            · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨(mem_inter.mp hu'.2.1).1, (mem_inter.mp hv'.2.1).1⟩
          have h2c : 2 ≤ (B1 ∩ B2).card := by have := card_le_card hsub; rw [card_pair hu'.2.2] at this; exact this
          have h1c := hlin B1 (mem_filter.mp (hCL h1)).1 B2 (mem_filter.mp (hCL h2)).1 hne; omega
        rw [card_biUnion hdisj, offDiag_card, hF7]
        have hterm : ∀ B ∈ C, (B ∩ F).offDiag.card = 6 := fun B hBC => by
          rw [offDiag_card, hBF3 B hBC]
        rw [sum_congr rfl hterm, sum_const, hC7, smul_eq_mul]
    intro u hu v hv huv
    have hmem : (u, v) ∈ C.biUnion (fun B => (B ∩ F).offDiag) := by
      rw [hbij]; exact mem_offDiag.mpr ⟨hu, hv, huv⟩
    obtain ⟨B, hBC, hBuv⟩ := mem_biUnion.mp hmem
    have h' := mem_offDiag.mp hBuv
    exact ⟨B, hBC, (mem_inter.mp h'.1).1, (mem_inter.mp h'.2.1).1⟩
  intro D hDL3 hDnC
  by_contra hgt; push Not at hgt
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hgt
  obtain ⟨B, hBC, huB, hvB⟩ := hF_cov u (mem_inter.mp hu).2 v (mem_inter.mp hv).2 huv
  have hne : D ≠ B := fun h => hDnC (h ▸ hBC)
  have hsub : ({u, v} : Block13) ⊆ D ∩ B := fun z hz => by
    rcases mem_insert.mp hz with rfl | hz'
    · exact mem_inter.mpr ⟨(mem_inter.mp hu).1, huB⟩
    · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨(mem_inter.mp hv).1, hvB⟩
  have h2 : 2 ≤ (D ∩ B).card := by have := card_le_card hsub; rw [card_pair huv] at this; exact this
  have h1 := hlin D (mem_filter.mp hDL3).1 B (mem_filter.mp (hCL hBC)).1 hne
  omega


private lemma Fano_deg_E_le3 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (v : Fin 13) (hv3 : (C.filter fun b => v ∈ b).card = 3) :
    (((L.filter fun b => 3 ≤ b.card) \ C).filter fun b => v ∈ b).card ≤ 3 := by
  have h12 := deg_le_12_any L hsize hlin hcov v
  let L3 := L.filter fun b => 3 ≤ b.card
  have hdisj : Disjoint (C.filter fun b => v ∈ b) ((L3 \ C).filter fun b => v ∈ b) :=
    disjoint_left.mpr fun b h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
  have hsub : (C.filter fun b => v ∈ b) ∪ ((L3 \ C).filter fun b => v ∈ b) ⊆ L3.filter fun b => v ∈ b := by
    intro b hb; rcases mem_union.mp hb with h1 | h2
    · exact mem_filter.mpr ⟨hCL (mem_filter.mp h1).1, (mem_filter.mp h1).2⟩
    · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp h2).1).1, (mem_filter.mp h2).2⟩
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hv3] at hle
  dsimp only [L3] at hle
  omega

set_option maxHeartbeats 1200000 in
private lemma Fano_Hall_fail_c4 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hC4_le2 : (C.filter fun b => b.card = 4).card ≤ 2)
    (hC7 : C.card = 7)
    (hCint : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty)
    (eC : ↑C ≃ Fin 7)
    (hHall_fail : ¬ ∀ S : Finset ↑((L.filter fun b => 3 ≤ b.card) \ C),
      S.card ≤ (S.biUnion fun D => Finset.univ.filter fun c : Fin 7 => Disjoint D.1 (eC.symm c).1).card) :
    (C.filter fun B => B.card = 4).card = 2 ∧
    ((L.filter fun b => 3 ≤ b.card) \ C).card = 6 ∧
    ∃ c1 c2 : Fin 7, c1 ≠ c2 ∧
      (eC.symm c1).1 ∈ C.filter (fun B => B.card = 4) ∧
      (eC.symm c2).1 ∈ C.filter (fun B => B.card = 4) ∧
      ∀ D ∈ (L.filter fun b => 3 ≤ b.card) \ C,
        (D ∩ (eC.symm c1).1).Nonempty ∧ (D ∩ (eC.symm c2).1).Nonempty := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let E := L3 \ C
  have hE_le6 : E.card ≤ 6 := by
    have := card_sdiff_of_subset hCL; dsimp only [E, L3] at *; omega
  have hFano := Fano_of_K7_of_c4_le_2 L hsize hlin hcov hb4 C hCL hC4_le2 hC7 hCint
  let F := Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
  obtain ⟨hF7, hnotF, hBF3, hDF1⟩ := hFano
  change F.card = 7 at hF7
  change ∀ v : Fin 13, v ∉ F → (C.filter fun b => v ∈ b).card ≤ 1 at hnotF
  change ∀ B ∈ C, (B ∩ F).card = 3 at hBF3
  change ∀ D ∈ L3, D ∉ C → (D ∩ F).card ≤ 1 at hDF1
  -- Bijection C ≃ Fin 7
  let Bof (c : Fin 7) : Block13 := (eC.symm c).1
  have hBof_mem : ∀ c : Fin 7, Bof c ∈ C := fun c => (eC.symm c).2
  have hBof_inj : Function.Injective Bof := fun c1 c2 h => eC.symm.injective (Subtype.ext h)
  -- Available colors in Fin 7 for each D ∈ E
  let avail (D : Block13) : Finset (Fin 7) := Finset.univ.filter fun c : Fin 7 => Disjoint D (Bof c)
  let hitC (D : Block13) : Finset Block13 := C.filter fun B => (D ∩ B).Nonempty
  have havail_card : ∀ D : Block13, (avail D).card + (hitC D).card = 7 := fun D => by
    have hbij : (Finset.univ.filter fun c : Fin 7 => (D ∩ Bof c).Nonempty).card = (hitC D).card := by
      refine card_bij (fun c _ => Bof c)
        (fun c hc => mem_filter.mpr ⟨hBof_mem c, (mem_filter.mp hc).2⟩)
        (fun c1 _ c2 _ h => hBof_inj h)
        (fun B hB => ⟨eC ⟨B, (mem_filter.mp hB).1⟩,
          mem_filter.mpr ⟨mem_univ _, by simpa [Bof] using (mem_filter.mp hB).2⟩, by simp [Bof]⟩)
    have hdisj : Disjoint (avail D) (Finset.univ.filter fun c : Fin 7 => (D ∩ Bof c).Nonempty) :=
      disjoint_left.mpr fun c h1 h2 => by
        obtain ⟨x, hx⟩ := (mem_filter.mp h2).2
        exact disjoint_left.mp (mem_filter.mp h1).2 (mem_inter.mp hx).1 (mem_inter.mp hx).2
    have hun : avail D ∪ (Finset.univ.filter fun c : Fin 7 => (D ∩ Bof c).Nonempty) = Finset.univ := by
      ext c; simp only [avail, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases h : (D ∩ Bof c).Nonempty
      · exact Or.inr h
      · exact Or.inl (disjoint_left.mpr fun x hx1 hx2 => h ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩)
    have hc := congrArg Finset.card hun
    rw [card_union_of_disjoint hdisj, hbij, card_univ, Fintype.card_fin] at hc
    exact hc
  -- Helper: bound # of blocks in E hitting two distinct blocks B1, B2 ∈ C!
  -- Each B ∈ C has B \ F of card <= 1 (and = 0 iff B.card = 3).
  have hB_sdiff_F : ∀ B ∈ C, (B \ F).card = B.card - 3 := fun B hBC => by
    have h1 := card_sdiff_add_card_inter B F; rw [hBF3 B hBC] at h1; omega
  -- Count of upgraded (4-block) lines in C is <= 2!
  let C4 := C.filter fun B => B.card = 4
  have hC4_le2' : C4.card ≤ 2 := hC4_le2
  have hC4_le2 : C4.card ≤ 2 := hC4_le2'
  -- Every block D ∈ E hits at most 3 blocks of C inside F, and at most 1 block of C at each vertex of D \ F
  -- (actually at most C4.card blocks of C outside F, and at most 1 block of E can contain 2 distinct upgraded vertices!).
  have hhit_le_5 : ∀ D ∈ E, (hitC D).card ≤ 3 + C4.card := fun D hDE => by
    have hDL3 := (mem_sdiff.mp hDE).1; have hDnC := (mem_sdiff.mp hDE).2
    have hsub : hitC D ⊆ (C.filter fun B => (D ∩ (B ∩ F)).Nonempty) ∪ C4 := fun B hB => by
      have hBC := (mem_filter.mp hB).1
      obtain ⟨x, hx⟩ := (mem_filter.mp hB).2
      by_cases hxF : x ∈ F
      · exact mem_union_left _ (mem_filter.mpr ⟨hBC, ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_inter.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩⟩⟩)
      · refine mem_union_right _ (mem_filter.mpr ⟨hBC, ?_⟩)
        have hpos : 0 < (B \ F).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩
        have hs := hB_sdiff_F B hBC
        have hle4 := hb4 B (mem_filter.mp (hCL hBC)).1
        omega
    have hF_le3 : (C.filter fun B => (D ∩ (B ∩ F)).Nonempty).card ≤ 3 := by
      by_cases hem : (D ∩ F).Nonempty
      · obtain ⟨x, hx⟩ := hem
        have hxF : x ∈ F := (mem_inter.mp hx).2
        have huniq : ∀ y ∈ D ∩ F, y = x := fun y hy => by
          by_contra hne
          have h2 : 2 ≤ (D ∩ F).card := by
            have := card_le_card (insert_subset hy (singleton_subset_iff.mpr hx))
            rw [card_pair hne] at this; exact this
          have := hDF1 D hDL3 hDnC; omega
        have hsubx : (C.filter fun B => (D ∩ (B ∩ F)).Nonempty) ⊆ C.filter fun B => x ∈ B := fun B hB => by
          obtain ⟨y, hy⟩ := (mem_filter.mp hB).2
          have hyDF : y ∈ D ∩ F := mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_inter.mp (mem_inter.mp hy).2).2⟩
          rw [huniq y hyDF] at hy
          exact mem_filter.mpr ⟨(mem_filter.mp hB).1, (mem_inter.mp (mem_inter.mp hy).2).1⟩
        exact (card_le_card hsubx).trans (by rw [(mem_filter.mp hxF).2])
      · rw [not_nonempty_iff_eq_empty] at hem
        have hemp : (C.filter fun B => (D ∩ (B ∩ F)).Nonempty) = ∅ := by
          ext B; simp only [mem_filter, notMem_empty, iff_false, not_and]
          rintro _ ⟨y, hy⟩
          have : y ∈ D ∩ F := mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_inter.mp (mem_inter.mp hy).2).2⟩
          rw [hem] at this; exact notMem_empty y this
        rw [hemp, card_empty]; omega
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  -- Helper: any two distinct blocks B1, B2 ∈ C share a unique vertex v* ∈ F!
  have hC_inter_F : ∀ B1 ∈ C, ∀ B2 ∈ C, B1 ≠ B2 → ∃ v ∈ F, v ∈ B1 ∧ v ∈ B2 ∧
      ∀ w, w ∈ B1 → w ∈ B2 → w = v := fun B1 h1 B2 h2 hne => by
    obtain ⟨v, hv⟩ := hCint B1 h1 B2 h2 hne
    have hv1 : v ∈ B1 := (mem_inter.mp hv).1
    have hv2 : v ∈ B2 := (mem_inter.mp hv).2
    have hvF : v ∈ F := by
      by_contra hvnF
      have hle1 := hnotF v hvnF
      have hsub : ({B1, B2} : Finset Block13) ⊆ C.filter fun b => v ∈ b := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_filter.mpr ⟨h1, hv1⟩
        · rw [mem_singleton.mp hz']; exact mem_filter.mpr ⟨h2, hv2⟩
      have h2c : 2 ≤ (C.filter fun b => v ∈ b).card := by
        have := card_le_card hsub; rw [card_pair hne] at this; exact this
      omega
    refine ⟨v, hvF, hv1, hv2, fun w hw1 hw2 => ?_⟩
    by_contra hwnv
    have hsub : ({w, v} : Block13) ⊆ B1 ∩ B2 := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz'
      · exact mem_inter.mpr ⟨hw1, hw2⟩
      · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hv1, hv2⟩
    have h2c : 2 ≤ (B1 ∩ B2).card := by have := card_le_card hsub; rw [card_pair hwnv] at this; exact this
    have h1c := hlin B1 (mem_filter.mp (hCL h1)).1 B2 (mem_filter.mp (hCL h2)).1 hne
    omega
  -- Helper: at most 1 block in E contains two distinct vertices {u1, u2}
  have hE_pair_le1 : ∀ u1 u2 : Fin 13, u1 ≠ u2 → (E.filter fun D => u1 ∈ D ∧ u2 ∈ D).card ≤ 1 := fun u1 u2 hne =>
    card_le_one.mpr fun D1 h1 D2 h2 => by
      by_contra hDne
      have hsub : ({u1, u2} : Block13) ⊆ D1 ∩ D2 := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h2).2.1⟩
        · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨(mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩
      have h2c : 2 ≤ (D1 ∩ D2).card := by have := card_le_card hsub; rw [card_pair hne] at this; exact this
      have h1c := hlin D1 (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).1
        D2 (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h2).1).1).1 hDne
      omega
  -- Helper: for any B1 ≠ B2 ∈ C, count of D ∈ E hitting BOTH B1 and B2!
  -- If B1 ∉ C4 ∧ B2 ∉ C4: every such D must contain v* = B1 ∩ B2 ∈ F (since |D ∩ F| ≤ 1!), so <= 3!
  -- If B1 ∈ C4 ∧ B2 ∉ C4: D either contains v* (<= 3) or contains u1 ∈ B1\F AND some x ∈ (B2 ∩ F)\{v*} (card 2, <= 2!), total <= 5!
  have hhit_both_no4 : ∀ B1 ∈ C, ∀ B2 ∈ C, B1 ≠ B2 → B1 ∉ C4 → B2 ∉ C4 →
      (E.filter fun D => (D ∩ B1).Nonempty ∧ (D ∩ B2).Nonempty).card ≤ 3 := by
    intro B1 h1 B2 h2 hne h1n4 h2n4
    obtain ⟨v, hvF, hv1, hv2, hvuniq⟩ := hC_inter_F B1 h1 B2 h2 hne
    have hB1F : B1 ⊆ F := fun x hx => by
      by_contra hxF
      have hpos : 0 < (B1 \ F).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hx, hxF⟩⟩
      have hs := hB_sdiff_F B1 h1; have hle4 := hb4 B1 (mem_filter.mp (hCL h1)).1
      exact h1n4 (mem_filter.mpr ⟨h1, by omega⟩)
    have hB2F : B2 ⊆ F := fun x hx => by
      by_contra hxF
      have hpos : 0 < (B2 \ F).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hx, hxF⟩⟩
      have hs := hB_sdiff_F B2 h2; have hle4 := hb4 B2 (mem_filter.mp (hCL h2)).1
      exact h2n4 (mem_filter.mpr ⟨h2, by omega⟩)
    have hsub : (E.filter fun D => (D ∩ B1).Nonempty ∧ (D ∩ B2).Nonempty) ⊆ E.filter fun D => v ∈ D := by
      intro D hD
      obtain ⟨hDE, ⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ := mem_filter.mp hD
      have hx1D := (mem_inter.mp hx1).1; have hx1B := (mem_inter.mp hx1).2
      have hx2D := (mem_inter.mp hx2).1; have hx2B := (mem_inter.mp hx2).2
      have hx12 : x1 = x2 := by
        by_contra hne12
        have hsub2 : ({x1, x2} : Block13) ⊆ D ∩ F := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz'
          · exact mem_inter.mpr ⟨hx1D, hB1F hx1B⟩
          · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hx2D, hB2F hx2B⟩
        have h2c : 2 ≤ (D ∩ F).card := by have := card_le_card hsub2; rw [card_pair hne12] at this; exact this
        have := hDF1 D (mem_sdiff.mp hDE).1 (mem_sdiff.mp hDE).2; omega
      have hx1eq : x1 = v := hvuniq x1 hx1B (hx12 ▸ hx2B)
      exact mem_filter.mpr ⟨hDE, hx1eq ▸ hx1D⟩
    exact (card_le_card hsub).trans (Fano_deg_E_le3 L hsize hlin hcov C hCL v (mem_filter.mp hvF).2)
  have hhit_both_one4 : ∀ B1 ∈ C, ∀ B2 ∈ C, B1 ≠ B2 → B1 ∈ C4 → B2 ∉ C4 →
      (E.filter fun D => (D ∩ B1).Nonempty ∧ (D ∩ B2).Nonempty).card ≤ 5 := by
    intro B1 h1 B2 h2 hne h14 h2n4
    obtain ⟨v, hvF, hv1, hv2, hvuniq⟩ := hC_inter_F B1 h1 B2 h2 hne
    have hB2F : B2 ⊆ F := fun x hx => by
      by_contra hxF
      have hpos : 0 < (B2 \ F).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hx, hxF⟩⟩
      have hs := hB_sdiff_F B2 h2; have hle4 := hb4 B2 (mem_filter.mp (hCL h2)).1
      exact h2n4 (mem_filter.mpr ⟨h2, by omega⟩)
    have hB1s : (B1 \ F).card = 1 := by rw [hB_sdiff_F B1 h1, (mem_filter.mp h14).2]
    obtain ⟨u1, hu1eq⟩ := card_eq_one.mp hB1s
    have hu1_in : u1 ∈ B1 \ F := hu1eq ▸ mem_singleton_self u1
    have hu1B1 : u1 ∈ B1 := (mem_sdiff.mp hu1_in).1
    have hu1nF : u1 ∉ F := (mem_sdiff.mp hu1_in).2
    have hsub : (E.filter fun D => (D ∩ B1).Nonempty ∧ (D ∩ B2).Nonempty) ⊆
        (E.filter fun D => v ∈ D) ∪ ((B2.erase v).biUnion fun y => E.filter fun D => u1 ∈ D ∧ y ∈ D) := by
      intro D hD
      obtain ⟨hDE, ⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ := mem_filter.mp hD
      have hx1D := (mem_inter.mp hx1).1; have hx1B := (mem_inter.mp hx1).2
      have hx2D := (mem_inter.mp hx2).1; have hx2B := (mem_inter.mp hx2).2
      by_cases hx1F : x1 ∈ F
      · have hx12 : x1 = x2 := by
          by_contra hne12
          have hsub2 : ({x1, x2} : Block13) ⊆ D ∩ F := fun z hz => by
            rcases mem_insert.mp hz with rfl | hz'
            · exact mem_inter.mpr ⟨hx1D, hx1F⟩
            · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hx2D, hB2F hx2B⟩
          have h2c : 2 ≤ (D ∩ F).card := by have := card_le_card hsub2; rw [card_pair hne12] at this; exact this
          have := hDF1 D (mem_sdiff.mp hDE).1 (mem_sdiff.mp hDE).2; omega
        exact mem_union_left _ (mem_filter.mpr ⟨hDE, (hvuniq x1 hx1B (hx12 ▸ hx2B)) ▸ hx1D⟩)
      · have hx1u1 : x1 = u1 := mem_singleton.mp (hu1eq ▸ mem_sdiff.mpr ⟨hx1B, hx1F⟩)
        by_cases hx2v : x2 = v
        · exact mem_union_left _ (mem_filter.mpr ⟨hDE, hx2v ▸ hx2D⟩)
        · exact mem_union_right _ (mem_biUnion.mpr ⟨x2, mem_erase.mpr ⟨hx2v, hx2B⟩,
            mem_filter.mpr ⟨hDE, hx1u1 ▸ hx1D, hx2D⟩⟩)
    have hB2_card : B2.card = 3 := by
      have h1 := (mem_filter.mp (hCL h2)).2; have h2' := hb4 B2 (mem_filter.mp (hCL h2)).1
      have hne4 : B2.card ≠ 4 := fun h => h2n4 (mem_filter.mpr ⟨h2, h⟩)
      omega
    have hbi_le : ((B2.erase v).biUnion fun y => E.filter fun D => u1 ∈ D ∧ y ∈ D).card ≤ 2 := by
      refine card_biUnion_le.trans ?_
      have hterm : ∀ y ∈ B2.erase v, (E.filter fun D => u1 ∈ D ∧ y ∈ D).card ≤ 1 := fun y hy =>
        hE_pair_le1 u1 y (fun h => hu1nF (h ▸ hB2F (mem_of_mem_erase hy)))
      exact (sum_le_sum hterm).trans (by rw [sum_const, card_erase_of_mem hv2, hB2_card, smul_eq_mul])
    have hv_le : (E.filter fun b => v ∈ b).card ≤ 3 := Fano_deg_E_le3 L hsize hlin hcov C hCL v (mem_filter.mp hvF).2
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  have hHall : ¬ ∀ S : Finset ↑E, S.card ≤ (S.biUnion fun D => avail D.1).card := hHall_fail
  push Not at hHall
  obtain ⟨S, hSbad⟩ := hHall
  let U : Finset (Fin 7) := S.biUnion fun D => avail D.1
  have hU_lt_S : U.card < S.card := hSbad
  let Miss : Finset (Fin 7) := Finset.univ \ U
  have hU_add_Miss : U.card + Miss.card = 7 := by
    have := card_sdiff_add_card_inter (Finset.univ : Finset (Fin 7)) U
    rw [univ_inter, card_univ, Fintype.card_fin] at this; dsimp only [Miss]; omega
  have hS_le6 : S.card ≤ 6 := (card_le_card (subset_univ S)).trans (by rw [card_univ, Fintype.card_coe]; exact hE_le6)
  have hS_pos : 0 < S.card := by omega
  obtain ⟨D0, hD0S⟩ := card_pos.mp hS_pos
  have hU_ge2 : 2 ≤ U.card := by
    have h1 : (avail D0.1).card ≤ U.card := card_le_card (subset_biUnion_of_mem (fun D : ↑E => avail D.1) hD0S)
    have h2 := havail_card D0.1; have h3 := hhit_le_5 D0.1 D0.2; omega
  -- Every c ∈ Miss is hit by EVERY D ∈ S!
  have hMiss_hit : ∀ c ∈ Miss, ∀ D ∈ S, (D.1 ∩ Bof c).Nonempty := fun c hc D hDS => by
    by_contra hnd
    have hdisj : Disjoint D.1 (Bof c) := disjoint_left.mpr fun x hx1 hx2 => hnd ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
    have hcU : c ∈ U := mem_biUnion.mpr ⟨D, hDS, mem_filter.mpr ⟨mem_univ c, hdisj⟩⟩
    exact (mem_sdiff.mp hc).2 hcU
  -- Image of S in E has card S.card
  let SE : Finset Block13 := S.image Subtype.val
  have hSE_card : SE.card = S.card := card_image_of_injective S Subtype.val_injective
  have hSE_sub : SE ⊆ E := fun D hD => by obtain ⟨d, _, rfl⟩ := mem_image.mp hD; exact d.2
  -- Note Miss.card >= 2 (since U.card < S.card <= 6 => U.card <= 5 => Miss.card >= 2)
  have hMiss_ge2 : 2 ≤ Miss.card := by omega
  -- Prove Miss ⊆ {c | Bof c ∈ C4}!
  have hMiss_sub_C4 : ∀ c ∈ Miss, Bof c ∈ C4 := by
    intro c1 hc1
    by_contra hc1n4
    obtain ⟨c2, hc2, hc12⟩ := exists_mem_ne (by omega : 1 < Miss.card) c1
    by_cases hc24 : Bof c2 ∈ C4
    · -- Bof c2 ∈ C4, Bof c1 ∉ C4 => |SE| <= 5!
      have hSE_le5 : SE.card ≤ 5 := by
        have hsub : SE ⊆ E.filter fun D => (D ∩ Bof c2).Nonempty ∧ (D ∩ Bof c1).Nonempty := fun D hD => by
          obtain ⟨d, hdS, rfl⟩ := mem_image.mp hD
          exact mem_filter.mpr ⟨d.2, hMiss_hit c2 hc2 d hdS, hMiss_hit c1 hc1 d hdS⟩
        exact (card_le_card hsub).trans (hhit_both_one4 (Bof c2) (hBof_mem c2) (Bof c1) (hBof_mem c1)
          (fun h => hc12 (hBof_inj h)) hc24 hc1n4)
      -- Since |S| <= 5, U.card <= 4, so Miss.card >= 3!
      have hMiss_ge3 : 3 ≤ Miss.card := by omega
      -- If there is a 2nd non-C4 color c3 ∈ Miss \ {c1}, hhit_both_no4 gives |SE| <= 3!
      by_cases hex3 : ∃ c3 ∈ Miss, c3 ≠ c1 ∧ Bof c3 ∉ C4
      · obtain ⟨c3, hc3, hc31, hc3n4⟩ := hex3
        have hSE_le3 : SE.card ≤ 3 := by
          have hsub : SE ⊆ E.filter fun D => (D ∩ Bof c1).Nonempty ∧ (D ∩ Bof c3).Nonempty := fun D hD => by
            obtain ⟨d, hdS, rfl⟩ := mem_image.mp hD
            exact mem_filter.mpr ⟨d.2, hMiss_hit c1 hc1 d hdS, hMiss_hit c3 hc3 d hdS⟩
          exact (card_le_card hsub).trans (hhit_both_no4 (Bof c1) (hBof_mem c1) (Bof c3) (hBof_mem c3)
            (fun h => hc31 (hBof_inj h).symm) hc1n4 hc3n4)
        -- Then |S| = 3, U.card = 2, Miss.card = 5 => at least 3 non-C4 colors in Miss, wait:
        -- Even simpler: |S| = 3 => U.card = 2 => EVERY D ∈ S hits >= 5 colors of C (in Miss!),
        -- so EVERY D ∈ S hits BOTH C4 colors outside F (else |hitC D| <= 4 => |avail D| >= 3 <= |U|)!
        -- Thus all 3 blocks of SE contain {u1, u2}, contradicting hE_pair_le1!
        have hS3 : S.card = 3 := by omega
        have hU2 : U.card = 2 := by omega
        have hMiss5 : Miss.card = 5 := by omega
        -- Since C4.card <= 2 and Miss.card = 5, every D ∈ S has hitC D >= 5 => C4.card = 2 and every D ∈ SE
        -- contains BOTH unique vertices u1 ∈ B1\F and u2 ∈ B2\F!
        have hC4_eq2 : C4.card = 2 := by
          have h1 : (avail D0.1).card ≤ U.card := card_le_card (subset_biUnion_of_mem (fun D : ↑E => avail D.1) hD0S)
          have h2 := havail_card D0.1; have h3 := hhit_le_5 D0.1 D0.2; omega
        obtain ⟨B1, B2, hB12, hC4eq⟩ := card_eq_two.mp hC4_eq2
        have hB1C4 : B1 ∈ C4 := hC4eq ▸ mem_insert_self B1 {B2}
        have hB2C4 : B2 ∈ C4 := hC4eq ▸ mem_insert_of_mem (mem_singleton_self B2)
        have hB1s : (B1 \ F).card = 1 := by rw [hB_sdiff_F B1 (mem_filter.mp hB1C4).1, (mem_filter.mp hB1C4).2]
        have hB2s : (B2 \ F).card = 1 := by rw [hB_sdiff_F B2 (mem_filter.mp hB2C4).1, (mem_filter.mp hB2C4).2]
        obtain ⟨u1, hu1eq⟩ := card_eq_one.mp hB1s
        obtain ⟨u2, hu2eq⟩ := card_eq_one.mp hB2s
        have hu12 : u1 ≠ u2 := by
          intro heq
          have hu1m : u1 ∈ B1 \ F := hu1eq ▸ mem_singleton_self u1
          have hu2m : u1 ∈ B2 \ F := heq ▸ hu2eq ▸ mem_singleton_self u2
          have hle1 := hnotF u1 (mem_sdiff.mp hu1m).2
          have hsub2 : ({B1, B2} : Finset Block13) ⊆ C.filter fun b => u1 ∈ b := fun z hz => by
            rcases mem_insert.mp hz with rfl | hz'
            · exact mem_filter.mpr ⟨(mem_filter.mp hB1C4).1, (mem_sdiff.mp hu1m).1⟩
            · rw [mem_singleton.mp hz']; exact mem_filter.mpr ⟨(mem_filter.mp hB2C4).1, (mem_sdiff.mp hu2m).1⟩
          have h2c : 2 ≤ (C.filter fun b => u1 ∈ b).card := by
            have := card_le_card hsub2; rw [card_pair hB12] at this; exact this
          omega
        -- Every D ∈ SE must contain u1 AND u2 (else hitC D <= 4 => avail D >= 3 => U.card >= 3)!
        have hSE_u12 : SE ⊆ E.filter fun D => u1 ∈ D ∧ u2 ∈ D := by
          intro D hD
          obtain ⟨d, hdS, rfl⟩ := mem_image.mp hD
          have hDhit5 : 5 ≤ (hitC d.1).card := by
            have h1 := havail_card d.1
            have h2 : (avail d.1).card ≤ U.card := card_le_card (subset_biUnion_of_mem (fun x : ↑E => avail x.1) hdS)
            omega
          refine mem_filter.mpr ⟨d.2, ?_, ?_⟩
          · by_contra hu1nD
            have hsub1 : hitC d.1 ⊆ (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty) ∪ {B2} := fun B hB => by
              have hBC := (mem_filter.mp hB).1
              obtain ⟨x, hx⟩ := (mem_filter.mp hB).2
              by_cases hxF : x ∈ F
              · exact mem_union_left _ (mem_filter.mpr ⟨hBC, ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_inter.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩⟩⟩)
              · have hBC4 : B ∈ C4 := by
                  have hpos : 0 < (B \ F).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩
                  have hs := hB_sdiff_F B hBC; have hle4 := hb4 B (mem_filter.mp (hCL hBC)).1
                  exact mem_filter.mpr ⟨hBC, by omega⟩
                rw [hC4eq] at hBC4
                rcases mem_insert.mp hBC4 with rfl | hB2'
                · have hxu1 : x = u1 := mem_singleton.mp (hu1eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩)
                  exact absurd (hxu1 ▸ (mem_inter.mp hx).1) hu1nD
                · exact mem_union_right _ hB2'
            have hF_le3 : (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty).card ≤ 3 := by
              by_cases hem : (d.1 ∩ F).Nonempty
              · obtain ⟨x, hx⟩ := hem
                have hxF := (mem_inter.mp hx).2
                have huniq : ∀ y ∈ d.1 ∩ F, y = x := fun y hy => by
                  by_contra hne
                  have h2c : 2 ≤ (d.1 ∩ F).card := by
                    have := card_le_card (insert_subset hy (singleton_subset_iff.mpr hx))
                    rw [card_pair hne] at this; exact this
                  have := hDF1 d.1 (mem_sdiff.mp d.2).1 (mem_sdiff.mp d.2).2; omega
                have hsubx : (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty) ⊆ C.filter fun B => x ∈ B := fun B hB => by
                  obtain ⟨y, hy⟩ := (mem_filter.mp hB).2
                  rw [huniq y (mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_inter.mp (mem_inter.mp hy).2).2⟩)] at hy
                  exact mem_filter.mpr ⟨(mem_filter.mp hB).1, (mem_inter.mp (mem_inter.mp hy).2).1⟩
                exact (card_le_card hsubx).trans (by rw [(mem_filter.mp hxF).2])
              · rw [not_nonempty_iff_eq_empty] at hem
                have hemp : (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty) = ∅ := by
                  ext B; simp only [mem_filter, notMem_empty, iff_false, not_and]
                  rintro _ ⟨y, hy⟩
                  have : y ∈ d.1 ∩ F := mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_inter.mp (mem_inter.mp hy).2).2⟩
                  rw [hem] at this; exact notMem_empty y this
                rw [hemp, card_empty]; omega
            have hle4 : (hitC d.1).card ≤ 4 := (card_le_card hsub1).trans ((card_union_le _ _).trans (by rw [card_singleton]; omega))
            omega
          · by_contra hu2nD
            have hsub2 : hitC d.1 ⊆ (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty) ∪ {B1} := fun B hB => by
              have hBC := (mem_filter.mp hB).1
              obtain ⟨x, hx⟩ := (mem_filter.mp hB).2
              by_cases hxF : x ∈ F
              · exact mem_union_left _ (mem_filter.mpr ⟨hBC, ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_inter.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩⟩⟩)
              · have hBC4 : B ∈ C4 := by
                  have hpos : 0 < (B \ F).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩
                  have hs := hB_sdiff_F B hBC; have hle4 := hb4 B (mem_filter.mp (hCL hBC)).1
                  exact mem_filter.mpr ⟨hBC, by omega⟩
                rw [hC4eq] at hBC4
                rcases mem_insert.mp hBC4 with rfl | hB2'
                · exact mem_union_right _ (mem_singleton_self _)
                · rw [mem_singleton.mp hB2'] at hx
                  have hxu2 : x = u2 := mem_singleton.mp (hu2eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩)
                  exact absurd (hxu2 ▸ (mem_inter.mp hx).1) hu2nD
            have hF_le3 : (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty).card ≤ 3 := by
              by_cases hem : (d.1 ∩ F).Nonempty
              · obtain ⟨x, hx⟩ := hem
                have hxF := (mem_inter.mp hx).2
                have huniq : ∀ y ∈ d.1 ∩ F, y = x := fun y hy => by
                  by_contra hne
                  have h2c : 2 ≤ (d.1 ∩ F).card := by
                    have := card_le_card (insert_subset hy (singleton_subset_iff.mpr hx))
                    rw [card_pair hne] at this; exact this
                  have := hDF1 d.1 (mem_sdiff.mp d.2).1 (mem_sdiff.mp d.2).2; omega
                have hsubx : (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty) ⊆ C.filter fun B => x ∈ B := fun B hB => by
                  obtain ⟨y, hy⟩ := (mem_filter.mp hB).2
                  rw [huniq y (mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_inter.mp (mem_inter.mp hy).2).2⟩)] at hy
                  exact mem_filter.mpr ⟨(mem_filter.mp hB).1, (mem_inter.mp (mem_inter.mp hy).2).1⟩
                exact (card_le_card hsubx).trans (by rw [(mem_filter.mp hxF).2])
              · rw [not_nonempty_iff_eq_empty] at hem
                have hemp : (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty) = ∅ := by
                  ext B; simp only [mem_filter, notMem_empty, iff_false, not_and]
                  rintro _ ⟨y, hy⟩
                  have : y ∈ d.1 ∩ F := mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_inter.mp (mem_inter.mp hy).2).2⟩
                  rw [hem] at this; exact notMem_empty y this
                rw [hemp, card_empty]; omega
            have hle4 : (hitC d.1).card ≤ 4 := (card_le_card hsub2).trans ((card_union_le _ _).trans (by rw [card_singleton]; omega))
            omega
        have hle1 := (card_le_card hSE_u12).trans (hE_pair_le1 u1 u2 hu12)
        omega
      · -- Every c3 ∈ Miss.erase c1 has Bof c3 ∈ C4! Since Miss.card >= 3 and C4.card <= 2:
        -- Miss.card = 3, U.card = 4, S.card = 5, C4.card = 2, and Miss = {c1, c2, c3} with Bof c2, Bof c3 ∈ C4!
        push Not at hex3
        have hMiss_sub : (Miss.erase c1).image Bof ⊆ C4 := fun B hB => by
          obtain ⟨c3, hc3, rfl⟩ := mem_image.mp hB
          exact hex3 c3 (mem_of_mem_erase hc3) (ne_of_mem_erase hc3)
        have hMle3 : Miss.card ≤ 3 := by
          have h1 := card_le_card hMiss_sub
          rw [card_image_of_injective _ hBof_inj, card_erase_of_mem hc1] at h1; omega
        have hMiss3 : Miss.card = 3 := by omega
        have hS5 : S.card = 5 := by omega
        have hU4 : U.card = 4 := by omega
        have hC4_eq2 : C4.card = 2 := by
          have h1 := card_le_card hMiss_sub
          rw [card_image_of_injective _ hBof_inj, card_erase_of_mem hc1] at h1; omega
        obtain ⟨c3, hc3m, hc31, hc32⟩ : ∃ c3 ∈ Miss, c3 ≠ c1 ∧ c3 ≠ c2 := by
          have hpos : 0 < ((Miss.erase c1).erase c2).card := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hc12, hc2⟩), card_erase_of_mem hc1]; omega
          obtain ⟨c3, hc3⟩ := card_pos.mp hpos
          exact ⟨c3, mem_of_mem_erase (mem_of_mem_erase hc3),
            ne_of_mem_erase (mem_of_mem_erase hc3), ne_of_mem_erase hc3⟩
        have hc34 : Bof c3 ∈ C4 := hex3 c3 hc3m hc31
        -- Every D ∈ SE hits Bof c1 (non-C4, <= 3 verts in F), Bof c2 (C4, has u1), AND Bof c3 (C4, has u2)!
        -- Let v12 = Bof c1 ∩ Bof c2 ∈ F and v13 = Bof c1 ∩ Bof c3 ∈ F.
        -- Actually: Bof c1 ⊆ F (3 verts), and D ∈ SE hits Bof c1 in x ∈ Bof c1 (unique point of D ∩ F!).
        -- If x = v12 (= Bof c1 ∩ Bof c2): <= 3 blocks of E through v12!
        -- Wait: if x ≠ v12, D hits Bof c2 ONLY at u1 ∈ Bof c2 \ F!
        --   And if x ≠ v13, D ALSO hits Bof c3 ONLY at u2 ∈ Bof c3 \ F (<= 1 block containing {u1, u2}!).
        --   And if x = v13 (≠ v12): D contains {u1, v13} (<= 1 block by hE_pair_le1!).
        -- Total <= 3 + 1 + 1 = 5 — wait if v12 = v13, then x ≠ v12 forces BOTH u1 and u2 (<= 1), so 3 + 1 = 4 < 5!
        -- And if v12 ≠ v13, can D contain v12 AND hit Bof c3? ONLY at u2 (<= 1 block containing {v12, u2}!)!
        -- SO |SE| <= 1 ({v12, u2}) + 1 ({u1, v13}) + 1 ({u1, u2}) = 3 < 5!!
        obtain ⟨v12, hv12F, hv12_1, hv12_2, hv12u⟩ := hC_inter_F (Bof c1) (hBof_mem c1) (Bof c2) (hBof_mem c2) (fun h => hc12 (hBof_inj h).symm)
        obtain ⟨v13, hv13F, hv13_1, hv13_3, hv13u⟩ := hC_inter_F (Bof c1) (hBof_mem c1) (Bof c3) (hBof_mem c3) (fun h => hc31 (hBof_inj h).symm)
        have hB1F : Bof c1 ⊆ F := fun x hx => by
          by_contra hxF
          have hpos : 0 < (Bof c1 \ F).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hx, hxF⟩⟩
          have hs := hB_sdiff_F (Bof c1) (hBof_mem c1); have hle4 := hb4 (Bof c1) (mem_filter.mp (hCL (hBof_mem c1))).1
          exact hc1n4 (mem_filter.mpr ⟨hBof_mem c1, by omega⟩)
        have hB2s : (Bof c2 \ F).card = 1 := by rw [hB_sdiff_F _ (hBof_mem c2), (mem_filter.mp hc24).2]
        have hB3s : (Bof c3 \ F).card = 1 := by rw [hB_sdiff_F _ (hBof_mem c3), (mem_filter.mp hc34).2]
        obtain ⟨u1, hu1eq⟩ := card_eq_one.mp hB2s
        obtain ⟨u2, hu2eq⟩ := card_eq_one.mp hB3s
        have hu1nF : u1 ∉ F := (mem_sdiff.mp (hu1eq ▸ mem_singleton_self u1)).2
        have hu2nF : u2 ∉ F := (mem_sdiff.mp (hu2eq ▸ mem_singleton_self u2)).2
        have hu12 : u1 ≠ u2 := by
          intro heq
          have hu1m : u1 ∈ Bof c2 \ F := hu1eq ▸ mem_singleton_self u1
          have hu2m : u1 ∈ Bof c3 \ F := heq ▸ hu2eq ▸ mem_singleton_self u2
          have hle1 := hnotF u1 hu1nF
          have hsub2 : ({Bof c2, Bof c3} : Finset Block13) ⊆ C.filter fun b => u1 ∈ b := fun z hz => by
            rcases mem_insert.mp hz with rfl | hz'
            · exact mem_filter.mpr ⟨hBof_mem c2, (mem_sdiff.mp hu1m).1⟩
            · rw [mem_singleton.mp hz']; exact mem_filter.mpr ⟨hBof_mem c3, (mem_sdiff.mp hu2m).1⟩
          have h2c : 2 ≤ (C.filter fun b => u1 ∈ b).card := by
            have := card_le_card hsub2; rw [card_pair (fun h => hc32 (hBof_inj h).symm)] at this; exact this
          omega
        by_cases hv123 : v12 = v13
        · have hsub : SE ⊆ (E.filter fun D => v12 ∈ D) ∪ (E.filter fun D => u1 ∈ D ∧ u2 ∈ D) := by
            intro D hD; obtain ⟨d, hdS, rfl⟩ := mem_image.mp hD
            obtain ⟨x1, hx1⟩ := hMiss_hit c1 hc1 d hdS
            obtain ⟨x2, hx2⟩ := hMiss_hit c2 hc2 d hdS
            obtain ⟨x3, hx3⟩ := hMiss_hit c3 hc3m d hdS
            have hx1F : x1 ∈ F := hB1F (mem_inter.mp hx1).2
            by_cases hx1v : x1 = v12
            · exact mem_union_left _ (mem_filter.mpr ⟨d.2, hx1v ▸ (mem_inter.mp hx1).1⟩)
            · refine mem_union_right _ (mem_filter.mpr ⟨d.2, ?_, ?_⟩)
              · by_cases hx2F : x2 ∈ F
                · have hx12 : x1 = x2 := by
                    by_contra hne
                    have h2c : 2 ≤ (d.1 ∩ F).card := by
                      have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx1).1, hx1F⟩)
                        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hx2).1, hx2F⟩)))
                      rw [card_pair hne] at this; exact this
                    have := hDF1 d.1 (mem_sdiff.mp d.2).1 (mem_sdiff.mp d.2).2; omega
                  exact absurd (hv12u x1 (mem_inter.mp hx1).2 (hx12 ▸ (mem_inter.mp hx2).2)) hx1v
                · have : x2 = u1 := mem_singleton.mp (hu1eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx2).2, hx2F⟩)
                  exact this ▸ (mem_inter.mp hx2).1
              · by_cases hx3F : x3 ∈ F
                · have hx13 : x1 = x3 := by
                    by_contra hne
                    have h2c : 2 ≤ (d.1 ∩ F).card := by
                      have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx1).1, hx1F⟩)
                        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hx3).1, hx3F⟩)))
                      rw [card_pair hne] at this; exact this
                    have := hDF1 d.1 (mem_sdiff.mp d.2).1 (mem_sdiff.mp d.2).2; omega
                  exact absurd ((hv13u x1 (mem_inter.mp hx1).2 (hx13 ▸ (mem_inter.mp hx3).2)).trans hv123.symm) hx1v
                · have : x3 = u2 := mem_singleton.mp (hu2eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx3).2, hx3F⟩)
                  exact this ▸ (mem_inter.mp hx3).1
          have hle4 := (card_le_card hsub).trans ((card_union_le _ _).trans
            (Nat.add_le_add (Fano_deg_E_le3 L hsize hlin hcov C hCL v12 (mem_filter.mp hv12F).2)
              (hE_pair_le1 u1 u2 hu12)))
          omega
        · have hsub : SE ⊆ (E.filter fun D => v12 ∈ D ∧ u2 ∈ D) ∪
              ((E.filter fun D => u1 ∈ D ∧ v13 ∈ D) ∪ (E.filter fun D => u1 ∈ D ∧ u2 ∈ D)) := by
            intro D hD; obtain ⟨d, hdS, rfl⟩ := mem_image.mp hD
            obtain ⟨x1, hx1⟩ := hMiss_hit c1 hc1 d hdS
            obtain ⟨x2, hx2⟩ := hMiss_hit c2 hc2 d hdS
            obtain ⟨x3, hx3⟩ := hMiss_hit c3 hc3m d hdS
            have hx1F : x1 ∈ F := hB1F (mem_inter.mp hx1).2
            have huniqF : ∀ y ∈ d.1, y ∈ F → y = x1 := fun y hyD hyF => by
              by_contra hne
              have h2c : 2 ≤ (d.1 ∩ F).card := by
                have := card_le_card (insert_subset (mem_inter.mpr ⟨hyD, hyF⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hx1).1, hx1F⟩)))
                rw [card_pair hne] at this; exact this
              have := hDF1 d.1 (mem_sdiff.mp d.2).1 (mem_sdiff.mp d.2).2; omega
            by_cases hx1v12 : x1 = v12
            · have hx3u2 : x3 = u2 := by
                by_cases hx3F : x3 ∈ F
                · have hx31 := huniqF x3 (mem_inter.mp hx3).1 hx3F
                  have hx3v := hv13u x3 (hx31 ▸ (mem_inter.mp hx1).2) (mem_inter.mp hx3).2
                  exact absurd (hx1v12.symm.trans (hx31.symm.trans hx3v)) hv123
                · exact mem_singleton.mp (hu2eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx3).2, hx3F⟩)
              exact mem_union_left _ (mem_filter.mpr ⟨d.2, hx1v12 ▸ (mem_inter.mp hx1).1, hx3u2 ▸ (mem_inter.mp hx3).1⟩)
            · have hx2u1 : x2 = u1 := by
                by_cases hx2F : x2 ∈ F
                · have h12 := huniqF x2 (mem_inter.mp hx2).1 hx2F
                  exact absurd (hv12u x1 (mem_inter.mp hx1).2 (h12 ▸ (mem_inter.mp hx2).2)) hx1v12
                · exact mem_singleton.mp (hu1eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx2).2, hx2F⟩)
              by_cases hx1v13 : x1 = v13
              · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨d.2, hx2u1 ▸ (mem_inter.mp hx2).1, hx1v13 ▸ (mem_inter.mp hx1).1⟩))
              · have hx3u2 : x3 = u2 := by
                  by_cases hx3F : x3 ∈ F
                  · have h13 := huniqF x3 (mem_inter.mp hx3).1 hx3F
                    exact absurd (hv13u x1 (mem_inter.mp hx1).2 (h13 ▸ (mem_inter.mp hx3).2)) hx1v13
                  · exact mem_singleton.mp (hu2eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx3).2, hx3F⟩)
                exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨d.2, hx2u1 ▸ (mem_inter.mp hx2).1, hx3u2 ▸ (mem_inter.mp hx3).1⟩))
          have h1 := hE_pair_le1 v12 u2 (fun h => hu2nF (h ▸ hv12F))
          have h2 := hE_pair_le1 u1 v13 (fun h => hu1nF (h ▸ hv13F))
          have h3 := hE_pair_le1 u1 u2 hu12
          have hle3 := (card_le_card hsub).trans ((card_union_le _ _).trans
            (Nat.add_le_add_left (card_union_le _ _) _))
          omega
    · -- Both Bof c1, Bof c2 ∉ C4 => |SE| <= 3 => |S| = 3, U.card = 2, Miss.card = 5 => impossible since C4.card <= 2!
      have hSE_le3 : SE.card ≤ 3 := by
        have hsub : SE ⊆ E.filter fun D => (D ∩ Bof c1).Nonempty ∧ (D ∩ Bof c2).Nonempty := fun D hD => by
          obtain ⟨d, hdS, rfl⟩ := mem_image.mp hD
          exact mem_filter.mpr ⟨d.2, hMiss_hit c1 hc1 d hdS, hMiss_hit c2 hc2 d hdS⟩
        exact (card_le_card hsub).trans (hhit_both_no4 (Bof c1) (hBof_mem c1) (Bof c2) (hBof_mem c2)
          (fun h => hc12 (hBof_inj h).symm) hc1n4 hc24)
      have hS3 : S.card = 3 := by omega
      have hU2 : U.card = 2 := by omega
      have hC4_eq2 : C4.card = 2 := by
        have h1 : (avail D0.1).card ≤ U.card := card_le_card (subset_biUnion_of_mem (fun D : ↑E => avail D.1) hD0S)
        have h2 := havail_card D0.1; have h3 := hhit_le_5 D0.1 D0.2; omega
      obtain ⟨B1, B2, hB12, hC4eq⟩ := card_eq_two.mp hC4_eq2
      have hB1C4 : B1 ∈ C4 := hC4eq ▸ mem_insert_self B1 {B2}
      have hB2C4 : B2 ∈ C4 := hC4eq ▸ mem_insert_of_mem (mem_singleton_self B2)
      have hB1s : (B1 \ F).card = 1 := by rw [hB_sdiff_F B1 (mem_filter.mp hB1C4).1, (mem_filter.mp hB1C4).2]
      have hB2s : (B2 \ F).card = 1 := by rw [hB_sdiff_F B2 (mem_filter.mp hB2C4).1, (mem_filter.mp hB2C4).2]
      obtain ⟨u1, hu1eq⟩ := card_eq_one.mp hB1s
      obtain ⟨u2, hu2eq⟩ := card_eq_one.mp hB2s
      have hu12 : u1 ≠ u2 := by
        intro heq
        have hu1m : u1 ∈ B1 \ F := hu1eq ▸ mem_singleton_self u1
        have hu2m : u1 ∈ B2 \ F := heq ▸ hu2eq ▸ mem_singleton_self u2
        have hle1 := hnotF u1 (mem_sdiff.mp hu1m).2
        have hsub2 : ({B1, B2} : Finset Block13) ⊆ C.filter fun b => u1 ∈ b := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz'
          · exact mem_filter.mpr ⟨(mem_filter.mp hB1C4).1, (mem_sdiff.mp hu1m).1⟩
          · rw [mem_singleton.mp hz']; exact mem_filter.mpr ⟨(mem_filter.mp hB2C4).1, (mem_sdiff.mp hu2m).1⟩
        have h2c : 2 ≤ (C.filter fun b => u1 ∈ b).card := by
          have := card_le_card hsub2; rw [card_pair hB12] at this; exact this
        omega
      -- Same as above: every D ∈ SE has hitC D >= 5 => must contain u1 AND u2, contradicting hE_pair_le1!
      have hSE_u12 : SE ⊆ E.filter fun D => u1 ∈ D ∧ u2 ∈ D := by
        intro D hD; obtain ⟨d, hdS, rfl⟩ := mem_image.mp hD
        have hDhit5 : 5 ≤ (hitC d.1).card := by
          have h1 := havail_card d.1
          have h2 : (avail d.1).card ≤ U.card := card_le_card (subset_biUnion_of_mem (fun x : ↑E => avail x.1) hdS)
          omega
        have hF_le3 : (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty).card ≤ 3 := by
          by_cases hem : (d.1 ∩ F).Nonempty
          · obtain ⟨x, hx⟩ := hem
            have hxF := (mem_inter.mp hx).2
            have huniq : ∀ y ∈ d.1 ∩ F, y = x := fun y hy => by
              by_contra hne
              have h2c : 2 ≤ (d.1 ∩ F).card := by
                have := card_le_card (insert_subset hy (singleton_subset_iff.mpr hx))
                rw [card_pair hne] at this; exact this
              have := hDF1 d.1 (mem_sdiff.mp d.2).1 (mem_sdiff.mp d.2).2; omega
            have hsubx : (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty) ⊆ C.filter fun B => x ∈ B := fun B hB => by
              obtain ⟨y, hy⟩ := (mem_filter.mp hB).2
              rw [huniq y (mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_inter.mp (mem_inter.mp hy).2).2⟩)] at hy
              exact mem_filter.mpr ⟨(mem_filter.mp hB).1, (mem_inter.mp (mem_inter.mp hy).2).1⟩
            exact (card_le_card hsubx).trans (by rw [(mem_filter.mp hxF).2])
          · rw [not_nonempty_iff_eq_empty] at hem
            have hemp : (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty) = ∅ := by
              ext B; simp only [mem_filter, notMem_empty, iff_false, not_and]
              rintro _ ⟨y, hy⟩
              have : y ∈ d.1 ∩ F := mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_inter.mp (mem_inter.mp hy).2).2⟩
              rw [hem] at this; exact notMem_empty y this
            rw [hemp, card_empty]; omega
        refine mem_filter.mpr ⟨d.2, ?_, ?_⟩
        · by_contra hu1nD
          have hsub1 : hitC d.1 ⊆ (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty) ∪ {B2} := fun B hB => by
            have hBC := (mem_filter.mp hB).1; obtain ⟨x, hx⟩ := (mem_filter.mp hB).2
            by_cases hxF : x ∈ F
            · exact mem_union_left _ (mem_filter.mpr ⟨hBC, ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_inter.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩⟩⟩)
            · have hBC4 : B ∈ C4 := by
                have hpos : 0 < (B \ F).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩
                have hs := hB_sdiff_F B hBC; have hle4 := hb4 B (mem_filter.mp (hCL hBC)).1
                exact mem_filter.mpr ⟨hBC, by omega⟩
              rw [hC4eq] at hBC4
              rcases mem_insert.mp hBC4 with rfl | hB2'
              · exact absurd (mem_singleton.mp (hu1eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩) ▸ (mem_inter.mp hx).1) hu1nD
              · exact mem_union_right _ hB2'
          have hle4 : (hitC d.1).card ≤ 4 := (card_le_card hsub1).trans ((card_union_le _ _).trans (by rw [card_singleton]; omega))
          omega
        · by_contra hu2nD
          have hsub2 : hitC d.1 ⊆ (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty) ∪ {B1} := fun B hB => by
            have hBC := (mem_filter.mp hB).1; obtain ⟨x, hx⟩ := (mem_filter.mp hB).2
            by_cases hxF : x ∈ F
            · exact mem_union_left _ (mem_filter.mpr ⟨hBC, ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_inter.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩⟩⟩)
            · have hBC4 : B ∈ C4 := by
                have hpos : 0 < (B \ F).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩
                have hs := hB_sdiff_F B hBC; have hle4 := hb4 B (mem_filter.mp (hCL hBC)).1
                exact mem_filter.mpr ⟨hBC, by omega⟩
              rw [hC4eq] at hBC4
              rcases mem_insert.mp hBC4 with rfl | hB2'
              · exact mem_union_right _ (mem_singleton_self _)
              · rw [mem_singleton.mp hB2'] at hx
                exact absurd (mem_singleton.mp (hu2eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩) ▸ (mem_inter.mp hx).1) hu2nD
          have hle4 : (hitC d.1).card ≤ 4 := (card_le_card hsub2).trans ((card_union_le _ _).trans (by rw [card_singleton]; omega))
          omega
      have hle1 := (card_le_card hSE_u12).trans (hE_pair_le1 u1 u2 hu12)
      omega
  -- NOW: Miss ⊆ {c | Bof c ∈ C4}, so Miss.card <= C4.card <= 2!
  -- Combined with Miss.card >= 2: Miss.card = 2, C4.card = 2, U.card = 5, S.card = 6, E.card = 6, SE = E!
  have hMiss_le2 : Miss.card ≤ 2 := by
    have h1 : Miss.image Bof ⊆ C4 := fun B hB => by obtain ⟨c, hc, rfl⟩ := mem_image.mp hB; exact hMiss_sub_C4 c hc
    have h2 := (card_le_card h1).trans hC4_le2
    rwa [card_image_of_injective _ hBof_inj] at h2
  have hMiss2 : Miss.card = 2 := by omega
  have hC4_eq2 : C4.card = 2 := by
    have h1 : Miss.image Bof ⊆ C4 := fun B hB => by obtain ⟨c, hc, rfl⟩ := mem_image.mp hB; exact hMiss_sub_C4 c hc
    have h2 := card_le_card h1; rw [card_image_of_injective _ hBof_inj] at h2; omega
  have hS6 : S.card = 6 := by omega
  have hE6 : E.card = 6 := by have := card_le_card hSE_sub; omega
  have hSE_eq : SE = E := eq_of_subset_of_card_le hSE_sub (by omega)
  obtain ⟨c1, c2, hc12, hMisseq⟩ := card_eq_two.mp hMiss2
  have hc1M : c1 ∈ Miss := hMisseq ▸ mem_insert_self c1 {c2}
  have hc2M : c2 ∈ Miss := hMisseq ▸ mem_insert_of_mem (mem_singleton_self c2)
  have hB1C4 : Bof c1 ∈ C4 := hMiss_sub_C4 c1 hc1M
  have hB2C4 : Bof c2 ∈ C4 := hMiss_sub_C4 c2 hc2M
  have hE_hit12 : ∀ D ∈ E, (D ∩ Bof c1).Nonempty ∧ (D ∩ Bof c2).Nonempty := fun D hDE => by
    have hDSE : D ∈ SE := hSE_eq ▸ hDE
    obtain ⟨d, hdS, rfl⟩ := mem_image.mp hDSE
    exact ⟨hMiss_hit c1 hc1M d hdS, hMiss_hit c2 hc2M d hdS⟩
  exact ⟨hC4_eq2, hE6, c1, c2, hc12, hB1C4, hB2C4, hE_hit12⟩

set_option maxHeartbeats 2000000 in

private lemma exists_7col_of_K7_c4_le_1 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hC4_le1 : (C.filter fun b => b.card = 4).card ≤ 1)
    (hC7 : C.card = 7)
    (hCint : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) :
    ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let E := L3 \ C
  let eC : ↑C ≃ Fin 7 := C.equivFin.trans (finCongr hC7)
  let avail (D : Block13) : Finset (Fin 7) := Finset.univ.filter fun c : Fin 7 => Disjoint D (eC.symm c).1
  by_cases hHall : ∀ S : Finset ↑E, S.card ≤ (S.biUnion fun D => avail D.1).card
  · obtain ⟨f, hfinj, hfav⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun D : ↑E => avail D.1)).mp hHall
    let c3 : ↑L3 → Fin 7 := fun A => if hA : A.1 ∈ C then eC ⟨A.1, hA⟩ else f ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩
    refine ⟨c3, fun A B hne hinter heq => ?_⟩
    dsimp only [c3] at heq
    split_ifs at heq with hA hB hB
    · exact hne (Subtype.ext (congrArg (Subtype.val : ↑C → Block13) (eC.injective heq)))
    · have hdisj := (mem_filter.mp (hfav ⟨B.1, mem_sdiff.mpr ⟨B.2, hB⟩⟩)).2
      rw [← heq] at hdisj
      have hBeq : (eC.symm (eC ⟨A.1, hA⟩)).1 = A.1 := by simp
      rw [hBeq] at hdisj
      obtain ⟨x, hx⟩ := hinter
      exact disjoint_left.mp hdisj (mem_inter.mp hx).2 (mem_inter.mp hx).1
    · have hdisj := (mem_filter.mp (hfav ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩)).2
      rw [heq] at hdisj
      have hBeq : (eC.symm (eC ⟨B.1, hB⟩)).1 = B.1 := by simp
      rw [hBeq] at hdisj
      obtain ⟨x, hx⟩ := hinter
      exact disjoint_left.mp hdisj (mem_inter.mp hx).1 (mem_inter.mp hx).2
    · exact hne (Subtype.ext (congrArg (Subtype.val : ↑E → Block13) (hfinj heq)))
  · obtain ⟨hC4_eq2, _⟩ :=
      Fano_Hall_fail_c4 L hsize hlin hcov hb4 hL3_le13 C hCL (by omega) hC7 hCint eC hHall
    omega


-- Generic minimal-uncolorable-core engine for the 7 non-(Fano, |C4|<=2) K_7 configs.
-- Included inside namespace E19K7 (with open Finset, open scoped Classical, Block13 := Finset (Fin 13)).

private def maskOf (S : Block13) : ℕ :=
  (List.finRange 13).foldl (fun acc x => if x ∈ S then acc ||| (1 <<< x.1) else acc) 0

private lemma testBit_one_shl (n k : ℕ) : (1 <<< n).testBit k = decide (n = k) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private lemma maskOf_testBit_aux : ∀ (l : List (Fin 13)) (S : Block13) (k : ℕ),
    (l.foldl (fun acc x => if x ∈ S then acc ||| (1 <<< x.1) else acc) 0).testBit k =
      decide (∃ x ∈ l, x ∈ S ∧ x.1 = k) := by
  have hgen : ∀ (l : List (Fin 13)) (S : Block13) (init : ℕ) (k : ℕ),
      (l.foldl (fun acc x => if x ∈ S then acc ||| (1 <<< x.1) else acc) init).testBit k =
        (init.testBit k || decide (∃ x ∈ l, x ∈ S ∧ x.1 = k)) := by
    intro l S init k
    induction l generalizing init with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldl_cons, ih]
      by_cases ha : a ∈ S
      · simp only [ha, ↓reduceIte, Nat.testBit_or, testBit_one_shl]
        cases h1 : init.testBit k <;> by_cases h2 : a.1 = k <;> by_cases h3 : ∃ x ∈ t, x ∈ S ∧ x.1 = k <;>
          simp_all [List.mem_cons]
      · simp only [ha, ↓reduceIte]
        cases h1 : init.testBit k <;> by_cases h3 : ∃ x ∈ t, x ∈ S ∧ x.1 = k <;>
          simp_all [List.mem_cons]
  intro l S k
  rw [hgen l S 0 k, Nat.zero_testBit, Bool.false_or]

private lemma maskOf_testBit (S : Block13) (k : ℕ) :
    (maskOf S).testBit k = decide (∃ h : k < 13, (⟨k, h⟩ : Fin 13) ∈ S) := by
  unfold maskOf
  rw [maskOf_testBit_aux]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨x, _, hxS, rfl⟩; exact ⟨x.2, hxS⟩
  · rintro ⟨hk, hS⟩; exact ⟨⟨k, hk⟩, List.mem_finRange _, hS, rfl⟩

private lemma maskOf_inj : Function.Injective maskOf := by
  intro A B h
  ext x
  have ht := congrArg (fun m => m.testBit x.1) h
  rw [maskOf_testBit, maskOf_testBit] at ht
  have hiff := decide_eq_decide.mp ht
  constructor
  · intro hx; exact (hiff.mp ⟨x.2, hx⟩).2
  · intro hx; exact (hiff.mpr ⟨x.2, hx⟩).2

private def bLin (x y : ℕ) : Bool := let z := x &&& y; (z &&& (z - 1)) == 0
private def bHit1 (x y : ℕ) : Bool := let z := x &&& y; z != 0 && (z &&& (z - 1)) == 0
private def bDisj (x y : ℕ) : Bool := (x &&& y) == 0

private lemma and_sub_one_eq_zero_of_le_one {z : ℕ}
    (h1 : ∀ i j : ℕ, z.testBit i = true → z.testBit j = true → i = j) :
    (z &&& (z - 1)) = 0 := by
  by_cases hz : z = 0
  · subst hz; rfl
  · have hex : ∃ k : ℕ, z.testBit k = true := by
      by_contra hall; push Not at hall
      apply hz; apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (hall k)
    obtain ⟨k, hk⟩ := hex
    have hzeq : z = 2 ^ k := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_two_pow]
      by_cases hik : k = i
      · subst hik; simp [hk]
      · simp only [hik, decide_false]
        exact Bool.eq_false_iff.mpr fun hi => hik (h1 k i hk hi)
    rw [hzeq]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hik : k = i
    · subst hik
      have hlt : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt (Nat.two_pow_pos k) (by omega)
      rw [Nat.testBit_lt_two_pow hlt]; simp
    · simp [hik]

private lemma maskOf_bLin {A B : Block13} (h : (A ∩ B).card ≤ 1) : bLin (maskOf A) (maskOf B) = true := by
  unfold bLin; rw [beq_iff_eq]
  apply and_sub_one_eq_zero_of_le_one
  intro i j hi hj
  rw [Nat.testBit_and, Bool.and_eq_true, maskOf_testBit, maskOf_testBit, decide_eq_true_eq, decide_eq_true_eq] at hi hj
  obtain ⟨⟨hi13, hiA⟩, ⟨_, hiB⟩⟩ := hi
  obtain ⟨⟨hj13, hjA⟩, ⟨_, hjB⟩⟩ := hj
  have hmemi : (⟨i, hi13⟩ : Fin 13) ∈ A ∩ B := mem_inter.mpr ⟨hiA, hiB⟩
  have hmemj : (⟨j, hj13⟩ : Fin 13) ∈ A ∩ B := mem_inter.mpr ⟨hjA, hjB⟩
  exact congrArg Fin.val (card_le_one.mp h ⟨i, hi13⟩ hmemi ⟨j, hj13⟩ hmemj)

private lemma maskOf_bHit1 {A B : Block13} (h : (A ∩ B).card = 1) : bHit1 (maskOf A) (maskOf B) = true := by
  unfold bHit1; rw [Bool.and_eq_true, bne_iff_ne]
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (A ∩ B).card)
    intro h0
    have ht := congrArg (fun m => m.testBit x.1) h0
    rw [Nat.testBit_and, maskOf_testBit, maskOf_testBit, Nat.zero_testBit] at ht
    have hA : (∃ h : x.1 < 13, (⟨x.1, h⟩ : Fin 13) ∈ A) := ⟨x.2, (mem_inter.mp hx).1⟩
    have hB : (∃ h : x.1 < 13, (⟨x.1, h⟩ : Fin 13) ∈ B) := ⟨x.2, (mem_inter.mp hx).2⟩
    simp only [decide_eq_true hA, decide_eq_true hB, Bool.and_true] at ht; cases ht
  · have := maskOf_bLin (by omega : (A ∩ B).card ≤ 1)
    unfold bLin at this; exact this

private lemma maskOf_and_eq_zero_iff (A B : Block13) :
    (maskOf A &&& maskOf B) = 0 ↔ Disjoint A B := by
  constructor
  · intro h0
    refine disjoint_left.mpr fun x hxA hxB => ?_
    have ht := congrArg (fun m => m.testBit x.1) h0
    rw [Nat.testBit_and, maskOf_testBit, maskOf_testBit, Nat.zero_testBit] at ht
    have hA : (∃ h : x.1 < 13, (⟨x.1, h⟩ : Fin 13) ∈ A) := ⟨x.2, hxA⟩
    have hB : (∃ h : x.1 < 13, (⟨x.1, h⟩ : Fin 13) ∈ B) := ⟨x.2, hxB⟩
    simp only [decide_eq_true hA, decide_eq_true hB, Bool.and_true] at ht; cases ht
  · intro hd
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, maskOf_testBit, maskOf_testBit, Nat.zero_testBit]
    by_cases hk : k < 13
    · by_cases hA : (⟨k, hk⟩ : Fin 13) ∈ A
      · have hB : (⟨k, hk⟩ : Fin 13) ∉ B := disjoint_left.mp hd hA
        simp [hk, hA, hB]
      · simp [hk, hA]
    · simp [hk]

private lemma maskOf_bHit1_of_lin {A B : Block13} (hlin : (A ∩ B).card ≤ 1) :
    bHit1 (maskOf A) (maskOf B) = true ↔ (A ∩ B).Nonempty := by
  constructor
  · intro h
    unfold bHit1 at h; rw [Bool.and_eq_true, bne_iff_ne] at h
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    exact h.1 ((maskOf_and_eq_zero_iff A B).mpr (disjoint_iff_inter_eq_empty.mpr hemp))
  · intro hne
    have hpos := card_pos.mpr hne
    exact maskOf_bHit1 (by omega)

private def mk3 (a b c : ℕ) : ℕ := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)
private def mk4 (a b c d : ℕ) : ℕ := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| (1 <<< d)

private lemma maskOf_mk3 (a b c : Fin 13) : maskOf ({a, b, c} : Block13) = mk3 a.1 b.1 c.1 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [maskOf_testBit]; unfold mk3
  rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shl, testBit_one_shl, testBit_one_shl]
  by_cases hk : k < 13
  · simp only [hk, exists_true_left, mem_insert, mem_singleton]
    by_cases h1 : a.1 = k <;> by_cases h2 : b.1 = k <;> by_cases h3 : c.1 = k <;>
      simp [h1, h2, h3, Fin.ext_iff, eq_comm]
  · have ha : a.1 ≠ k := fun h => hk (h ▸ a.2)
    have hb : b.1 ≠ k := fun h => hk (h ▸ b.2)
    have hc : c.1 ≠ k := fun h => hk (h ▸ c.2)
    simp [hk, ha, hb, hc]

private lemma maskOf_mk4 (a b c d : Fin 13) : maskOf ({a, b, c, d} : Block13) = mk4 a.1 b.1 c.1 d.1 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [maskOf_testBit]; unfold mk4
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
    testBit_one_shl, testBit_one_shl, testBit_one_shl, testBit_one_shl]
  by_cases hk : k < 13
  · simp only [hk, exists_true_left, mem_insert, mem_singleton]
    by_cases h1 : a.1 = k <;> by_cases h2 : b.1 = k <;> by_cases h3 : c.1 = k <;> by_cases h4 : d.1 = k <;>
      simp [h1, h2, h3, h4, Fin.ext_iff, eq_comm]
  · have ha : a.1 ≠ k := fun h => hk (h ▸ a.2)
    have hb : b.1 ≠ k := fun h => hk (h ▸ b.2)
    have hc : c.1 ≠ k := fun h => hk (h ▸ c.2)
    have hd : d.1 ≠ k := fun h => hk (h ▸ d.2)
    simp [hk, ha, hb, hc, hd]

private lemma pairwise_lt_sort {α : Type*} [LinearOrder α] (s : Finset α) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((s.pairwise_sort (· ≤ ·)).and (s.sort_nodup (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2

private def allBlocks3 : List ℕ :=
  (List.range 13).flatMap fun a =>
    ((List.range 13).filter fun b => a < b).flatMap fun b =>
      ((List.range 13).filter fun c => b < c).map fun c => mk3 a b c

private lemma mem_allBlocks3_of_card3 (B : Block13) (h3 : B.card = 3) : maskOf B ∈ allBlocks3 := by
  have hlen : (B.sort (· ≤ ·)).length = 3 := by rw [length_sort, h3]
  have hnd : (B.sort (· ≤ ·)).Pairwise (· < ·) := pairwise_lt_sort B
  match hs : B.sort (· ≤ ·) with
  | [a, b, c] =>
    rw [hs] at hnd
    have hab : a.1 < b.1 := List.pairwise_cons.mp hnd |>.1 b (by simp)
    have hbc : b.1 < c.1 := List.pairwise_cons.mp (List.pairwise_cons.mp hnd).2 |>.1 c (by simp)
    have hBeq : B = {a, b, c} := by ext q; rw [← mem_sort (r := (· ≤ ·)), hs]; simp
    rw [hBeq, maskOf_mk3]; unfold allBlocks3
    refine List.mem_flatMap.mpr ⟨a.1, List.mem_range.mpr a.2,
      List.mem_flatMap.mpr ⟨b.1, List.mem_filter.mpr ⟨List.mem_range.mpr b.2, decide_eq_true hab⟩,
        List.mem_map.mpr ⟨c.1, List.mem_filter.mpr ⟨List.mem_range.mpr c.2, decide_eq_true hbc⟩, rfl⟩⟩⟩
  | [] => rw [hs] at hlen; simp at hlen
  | [_] => rw [hs] at hlen; simp at hlen
  | [_, _] => rw [hs] at hlen; simp at hlen
  | _ :: _ :: _ :: _ :: _ => rw [hs] at hlen; simp at hlen

private def cands4Lin (baseMasks : List ℕ) : List ℕ :=
  (List.range 13).flatMap fun a =>
    ((List.range 13).filter fun b => a < b).flatMap fun b =>
      ((List.range 13).filter fun c => b < c).flatMap fun c =>
        (((List.range 13).filter fun d => c < d).map fun d => mk4 a b c d).filter fun m =>
          baseMasks.all fun bm => bLin m bm

private lemma mem_cands4Lin_of_card4 (baseMasks : List ℕ) (B : Block13) (h4 : B.card = 4)
    (hlin : ∀ bm ∈ baseMasks, bLin (maskOf B) bm = true) : maskOf B ∈ cands4Lin baseMasks := by
  have hlen : (B.sort (· ≤ ·)).length = 4 := by rw [length_sort, h4]
  have hnd : (B.sort (· ≤ ·)).Pairwise (· < ·) := pairwise_lt_sort B
  match hs : B.sort (· ≤ ·) with
  | [a, b, c, d] =>
    rw [hs] at hnd
    have hab : a.1 < b.1 := List.pairwise_cons.mp hnd |>.1 b (by simp)
    have hbc : b.1 < c.1 := List.pairwise_cons.mp (List.pairwise_cons.mp hnd).2 |>.1 c (by simp)
    have hcd : c.1 < d.1 := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hnd).2).2 |>.1 d (by simp)
    have hBeq : B = {a, b, c, d} := by ext q; rw [← mem_sort (r := (· ≤ ·)), hs]; simp
    rw [hBeq, maskOf_mk4] at hlin ⊢; unfold cands4Lin
    refine List.mem_flatMap.mpr ⟨a.1, List.mem_range.mpr a.2,
      List.mem_flatMap.mpr ⟨b.1, List.mem_filter.mpr ⟨List.mem_range.mpr b.2, decide_eq_true hab⟩,
        List.mem_flatMap.mpr ⟨c.1, List.mem_filter.mpr ⟨List.mem_range.mpr c.2, decide_eq_true hbc⟩,
          List.mem_filter.mpr ⟨List.mem_map.mpr ⟨d.1, List.mem_filter.mpr ⟨List.mem_range.mpr d.2, decide_eq_true hcd⟩, rfl⟩,
            List.all_eq_true.mpr hlin⟩⟩⟩⟩
  | [] => rw [hs] at hlen; simp at hlen
  | [_] => rw [hs] at hlen; simp at hlen
  | [_, _] => rw [hs] at hlen; simp at hlen
  | [_, _, _] => rw [hs] at hlen; simp at hlen
  | _ :: _ :: _ :: _ :: _ :: _ => rw [hs] at hlen; simp at hlen

private def pop7 (x : ℕ) : ℕ :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1) +
  ((x >>> 4) &&& 1) + ((x >>> 5) &&& 1) + ((x >>> 6) &&& 1)

private lemma pop7_eq_card_filter (x : ℕ) :
    pop7 x = (Finset.univ.filter fun c : Fin 7 => x.testBit c.1 = true).card := by
  rw [card_filter, Fin.sum_univ_seven]
  unfold pop7
  have hb : ∀ k : ℕ, ((x >>> k) &&& 1) = if x.testBit k = true then 1 else 0 := fun k => by
    rw [Nat.testBit, Nat.and_one_is_mod, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (x >>> k) with h | h <;> simp [h]
  have hb0 : (x &&& 1) = if x.testBit 0 = true then 1 else 0 := by simpa using hb 0
  simp only [hb, hb0]; rfl

private def avMaskOf (cm : List ℕ) (m : ℕ) : ℕ :=
  (List.range 7).foldl (fun acc i => if (m &&& cm.getD i 0) == 0 then acc ||| (1 <<< i) else acc) 0

private lemma avMaskOf_testBit (cm : List ℕ) (m : ℕ) (c : Fin 7) :
    (avMaskOf cm m).testBit c.1 = decide ((m &&& cm.getD c.1 0) = 0) := by
  have hgen : ∀ (l : List ℕ) (init : ℕ),
      (l.foldl (fun acc i => if (m &&& cm.getD i 0) == 0 then acc ||| (1 <<< i) else acc) init).testBit c.1 =
        (init.testBit c.1 || decide (∃ i ∈ l, (m &&& cm.getD i 0) = 0 ∧ i = c.1)) := by
    intro l init; induction l generalizing init with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldl_cons, ih]
      by_cases ha : (m &&& cm.getD a 0) = 0
      · have hba : ((m &&& cm.getD a 0) == 0) = true := beq_iff_eq.mpr ha
        rw [if_pos hba, Nat.testBit_or, testBit_one_shl]
        by_cases h2 : a = c.1
        · subst h2; simp only [decide_true, Bool.or_true, Bool.true_or]
          symm; rw [Bool.or_eq_true]; right; rw [decide_eq_true_eq]
          exact ⟨c.1, List.mem_cons_self .., ha, rfl⟩
        · simp only [h2, decide_false, Bool.or_false]
          congr 1; apply decide_eq_decide.mpr
          exact ⟨fun ⟨i, hi, h0, heq⟩ => ⟨i, List.mem_cons_of_mem _ hi, h0, heq⟩,
                 fun ⟨i, hi, h0, heq⟩ => by rcases List.mem_cons.mp hi with rfl | ht; exact absurd heq h2; exact ⟨i, ht, h0, heq⟩⟩
      · have hba : ((m &&& cm.getD a 0) == 0) = false := beq_false_of_ne ha
        rw [if_neg (by rw [hba]; decide)]
        congr 1; apply decide_eq_decide.mpr
        exact ⟨fun ⟨i, hi, h0, heq⟩ => ⟨i, List.mem_cons_of_mem _ hi, h0, heq⟩,
               fun ⟨i, hi, h0, heq⟩ => by rcases List.mem_cons.mp hi with rfl | ht; exact absurd h0 ha; exact ⟨i, ht, h0, heq⟩⟩
  unfold avMaskOf; rw [hgen, Nat.zero_testBit, Bool.false_or]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨i, _, hi0, rfl⟩; exact hi0
  · intro h0; exact ⟨c.1, List.mem_range.mpr c.2, h0, rfl⟩

private def pairIdx (c1 c2 : ℕ) : ℕ :=
  match c1 with
  | 0 => c2 - 1
  | 1 => 6 + (c2 - 2)
  | 2 => 11 + (c2 - 3)
  | 3 => 15 + (c2 - 4)
  | 4 => 18 + (c2 - 5)
  | _ => 20

private def allPairs7 : List (ℕ × ℕ) :=
  (List.range 7).flatMap fun c1 =>
    ((List.range 7).filter fun c2 => c1 < c2).map fun c2 => (c1, c2)

private lemma mem_allPairs7 (c1 c2 : Fin 7) (h : c1.1 < c2.1) : (c1.1, c2.1) ∈ allPairs7 :=
  List.mem_flatMap.mpr ⟨c1.1, List.mem_range.mpr c1.2,
    List.mem_map.mpr ⟨c2.1, List.mem_filter.mpr ⟨List.mem_range.mpr c2.2, decide_eq_true h⟩, rfl⟩⟩

private def candKey (v0 : ℕ) (x : ℕ × ℕ × ℕ × Bool) : ℕ :=
  x.2.2.1 * (1 <<< 28) + (if x.2.2.2 then 1 <<< 27 else 0) + (x.1 &&& ((1 <<< v0) - 1)) * (1 <<< 14) + x.1

private def isSortedByKey (v0 : ℕ) : List (ℕ × ℕ × ℕ × Bool) → Bool
  | [] => true
  | [_] => true
  | a :: b :: tl => Nat.blt (candKey v0 a) (candKey v0 b) && isSortedByKey v0 (b :: tl)

private lemma pairwise_candKey_of_isSorted (v0 : ℕ) :
    ∀ l : List (ℕ × ℕ × ℕ × Bool), isSortedByKey v0 l = true →
      l.Pairwise (fun a b => candKey v0 a < candKey v0 b)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: tl, h => by
    simp only [isSortedByKey, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := pairwise_candKey_of_isSorted v0 (b :: tl) h.2
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxtl
    · exact h.1
    · exact lt_trans h.1 (List.pairwise_cons.mp ih |>.1 x hxtl)

private def checkConfigComplete (cm : List ℕ) (v0 rem4 : ℕ) (all3 c4 : List ℕ)
    (pairs : List (List (ℕ × ℕ × ℕ × Bool))) : Bool :=
  (cm.length == 7) && (cm.toFinset.card == 7) && (pairs.length == 21) &&
  (cm.all fun m => Nat.blt m (1 <<< v0)) &&
  (pairs.all fun sub => isSortedByKey v0 sub) &&
  (all3.all fun m =>
    if cm.all (fun c => bLin m c) then
      let av := avMaskOf cm m
      let avc := pop7 av
      (av != 0) &&
      (if Nat.ble avc 5 then
        allPairs7.all fun p =>
          if (av &&& ((1 <<< p.1) ||| (1 <<< p.2))) == 0 then
            (pairs.getD (pairIdx p.1 p.2) []).contains (m, av, avc, false)
          else true
      else true)
    else true) &&
  (if rem4 == 0 then true
   else c4.all fun m =>
    if cm.all (fun c => bLin m c) then
      let av := avMaskOf cm m
      let avc := pop7 av
      (av != 0) &&
      (if Nat.ble avc 5 then
        allPairs7.all fun p =>
          if (av &&& ((1 <<< p.1) ||| (1 <<< p.2))) == 0 then
            (pairs.getD (pairIdx p.1 p.2) []).contains (m, av, avc, true)
          else true
      else true)
    else true)

private def stepOutLoop (m : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, nxt => some nxt
  | fuel + 1, k, nxt =>
    if (m >>> k) &&& 1 == 1 then
      if Nat.blt k nxt then stepOutLoop m fuel (k + 1) nxt
      else if k == nxt then stepOutLoop m fuel (k + 1) (nxt + 1)
      else none
    else stepOutLoop m fuel (k + 1) nxt

private def stepNextOut (v0 m nxt : ℕ) : Option ℕ := stepOutLoop m (13 - v0) v0 nxt

private lemma stepOutLoop_spec (m : ℕ) :
    ∀ (fuel k nxt : ℕ),
      (∀ u, nxt ≤ u → u < k → m.testBit u = false) →
      (∀ j, k ≤ j → j < k + fuel → m.testBit j = true →
        j < nxt ∨ (∀ u, nxt ≤ u → u < j → m.testBit u = true)) →
      ∃ nxt2, stepOutLoop m fuel k nxt = some nxt2 ∧
        nxt ≤ nxt2 ∧
        (∀ j, k ≤ j → j < k + fuel → m.testBit j = true → j < nxt2) ∧
        (∀ u, nxt ≤ u → u < nxt2 → k ≤ u ∧ u < k + fuel ∧ m.testBit u = true)
  | 0, k, nxt, _, _ => ⟨nxt, rfl, le_refl _, fun _ h1 h2 => by omega, fun _ h1 h2 => by omega⟩
  | fuel + 1, k, nxt, hpre, hok => by
    unfold stepOutLoop
    have hbit : ((m >>> k) &&& 1 == 1) = m.testBit k := by
      rw [Nat.testBit, Nat.and_one_is_mod, Nat.and_comm, Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one (m >>> k) with h | h <;> simp [h]
    rw [hbit]
    by_cases hmk : m.testBit k = true
    · simp only [hmk, ↓reduceIte]
      have hkn : k < nxt ∨ k = nxt := by
        rcases hok k (le_refl k) (by omega) hmk with hlt | hall
        · exact Or.inl hlt
        · by_cases hlt : k < nxt
          · exact Or.inl hlt
          · by_cases heq : k = nxt
            · exact Or.inr heq
            · have hf := hpre nxt (le_refl nxt) (by omega)
              have ht := hall nxt (le_refl nxt) (by omega)
              rw [hf] at ht; cases ht
      rcases hkn with hlt | rfl
      · have hblt : Nat.blt k nxt = true := Nat.blt_eq.mpr hlt
        simp only [hblt, ↓reduceIte]
        have hpre' : ∀ u, nxt ≤ u → u < k + 1 → m.testBit u = false := fun u h1 h2 => by omega
        have hok' : ∀ j, k + 1 ≤ j → j < k + 1 + fuel → m.testBit j = true →
            j < nxt ∨ (∀ u, nxt ≤ u → u < j → m.testBit u = true) :=
          fun j h1 h2 hj => hok j (by omega) (by omega) hj
        obtain ⟨nxt2, hstep, hle, hlt2, hhit⟩ := stepOutLoop_spec m fuel (k + 1) nxt hpre' hok'
        refine ⟨nxt2, hstep, hle, fun j h1 h2 hj => ?_, fun u h1 h2 => ?_⟩
        · by_cases hjk : j = k
          · subst hjk; omega
          · exact hlt2 j (by omega) (by omega) hj
        · obtain ⟨hu1, hu2, hu3⟩ := hhit u h1 h2
          exact ⟨by omega, by omega, hu3⟩
      · have hblt : Nat.blt k k = false := Bool.eq_false_iff.mpr fun h => by have := Nat.blt_eq.mp h; omega
        simp only [hblt, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, ↓reduceIte]
        have hpre' : ∀ u, k + 1 ≤ u → u < k + 1 → m.testBit u = false := fun u h1 h2 => by omega
        have hok' : ∀ j, k + 1 ≤ j → j < k + 1 + fuel → m.testBit j = true →
            j < k + 1 ∨ (∀ u, k + 1 ≤ u → u < j → m.testBit u = true) := fun j h1 h2 hj => by
          rcases hok j (by omega) (by omega) hj with hlt | hall
          · exact Or.inl (by omega)
          · exact Or.inr fun u hu1 hu2 => hall u (by omega) hu2
        obtain ⟨nxt2, hstep, hle, hlt2, hhit⟩ := stepOutLoop_spec m fuel (k + 1) (k + 1) hpre' hok'
        refine ⟨nxt2, hstep, by omega, fun j h1 h2 hj => ?_, fun u h1 h2 => ?_⟩
        · by_cases hjk : j = k
          · subst hjk; omega
          · exact hlt2 j (by omega) (by omega) hj
        · by_cases huk : u = k
          · subst huk; exact ⟨le_refl _, by omega, hmk⟩
          · obtain ⟨hu1, hu2, hu3⟩ := hhit u (by omega) h2
            exact ⟨by omega, by omega, hu3⟩
    · have hmf : m.testBit k = false := Bool.eq_false_iff.mpr hmk
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      have hpre' : ∀ u, nxt ≤ u → u < k + 1 → m.testBit u = false := fun u h1 h2 => by
        by_cases huk : u = k
        · subst huk; exact hmf
        · exact hpre u h1 (by omega)
      have hok' : ∀ j, k + 1 ≤ j → j < k + 1 + fuel → m.testBit j = true →
          j < nxt ∨ (∀ u, nxt ≤ u → u < j → m.testBit u = true) :=
        fun j h1 h2 hj => hok j (by omega) (by omega) hj
      obtain ⟨nxt2, hstep, hle, hlt2, hhit⟩ := stepOutLoop_spec m fuel (k + 1) nxt hpre' hok'
      refine ⟨nxt2, hstep, hle, fun j h1 h2 hj => ?_, fun u h1 h2 => ?_⟩
      · by_cases hjk : j = k
        · subst hjk; rw [hmf] at hj; cases hj
        · exact hlt2 j (by omega) (by omega) hj
      · obtain ⟨hu1, hu2, hu3⟩ := hhit u h1 h2
        exact ⟨by omega, by omega, hu3⟩

private def canColor7Aux (assigned : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ × Bool) → Bool
  | [] => true
  | (m, av, _, _) :: tl =>
    let tryCol (c : ℕ) : Bool :=
      ((av >>> c) &&& 1 == 1) &&
      assigned.all (fun p => p.2 != c || (m &&& p.1) == 0) &&
      canColor7Aux ((m, c) :: assigned) tl
    tryCol 0 || tryCol 1 || tryCol 2 || tryCol 3 || tryCol 4 || tryCol 5 || tryCol 6

private lemma canColor7Aux_sound :
    ∀ (l : List (ℕ × ℕ × ℕ × Bool)) (assigned : List (ℕ × ℕ)),
      canColor7Aux assigned l = true →
      (∀ x ∈ l, ∀ p ∈ assigned, x.1 ≠ p.1) →
      (l.map Prod.fst).Nodup →
      ∃ col : ℕ → Fin 7,
        (∀ x ∈ l, x.2.1.testBit (col x.1).1 = true) ∧
        (∀ x ∈ l, ∀ p ∈ assigned, (x.1 &&& p.1) ≠ 0 → (col x.1).1 ≠ p.2) ∧
        (∀ x ∈ l, ∀ y ∈ l, x.1 ≠ y.1 → (x.1 &&& y.1) ≠ 0 → col x.1 ≠ col y.1) := by
  intro l; induction l with
  | nil =>
    intro assigned _ _ _
    exact ⟨fun _ => 0, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | cons a tl ih =>
    rcases a with ⟨m, av, avc, is4⟩
    intro assigned hchk hfresh hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hm_not_tl : ∀ x ∈ tl, x.1 ≠ m := fun x hx heq => hnd.1 ⟨x, hx, heq⟩
    have hstep : ∀ (c : ℕ), c < 7 →
        (((av >>> c) &&& 1 == 1) && assigned.all (fun p => p.2 != c || (m &&& p.1) == 0) &&
          canColor7Aux ((m, c) :: assigned) tl) = true →
        ∃ col : ℕ → Fin 7,
          (∀ x ∈ (m, av, avc, is4) :: tl, x.2.1.testBit (col x.1).1 = true) ∧
          (∀ x ∈ (m, av, avc, is4) :: tl, ∀ p ∈ assigned, (x.1 &&& p.1) ≠ 0 → (col x.1).1 ≠ p.2) ∧
          (∀ x ∈ (m, av, avc, is4) :: tl, ∀ y ∈ (m, av, avc, is4) :: tl, x.1 ≠ y.1 → (x.1 &&& y.1) ≠ 0 → col x.1 ≠ col y.1) := by
      intro c hc7 hcok
      simp only [Bool.and_eq_true] at hcok
      obtain ⟨⟨havc, hass⟩, htl⟩ := hcok
      have hav_bit : av.testBit c = true := by
        simpa [Nat.testBit, Nat.and_comm] using havc
      have hfresh' : ∀ x ∈ tl, ∀ p ∈ (m, c) :: assigned, x.1 ≠ p.1 := fun x hx p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hm_not_tl x hx
        · exact hfresh x (List.mem_cons_of_mem _ hx) p hp'
      obtain ⟨col', hcol'1, hcol'2, hcol'3⟩ := ih ((m, c) :: assigned) htl hfresh' hnd.2
      let col : ℕ → Fin 7 := fun k => if k = m then ⟨c, hc7⟩ else col' k
      refine ⟨col, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxtl
        · simp only [col, ↓reduceIte]; exact hav_bit
        · simp only [col, if_neg (hm_not_tl x hxtl)]; exact hcol'1 x hxtl
      · intro x hx p hp hint
        rcases List.mem_cons.mp hx with rfl | hxtl
        · simp only [col, ↓reduceIte]
          have hpa := List.all_eq_true.mp hass p hp
          simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hpa
          rcases hpa with hne | h0
          · exact hne.symm
          · exact absurd h0 hint
        · simp only [col, if_neg (hm_not_tl x hxtl)]
          exact hcol'2 x hxtl p (List.mem_cons_of_mem _ hp) hint
      · intro x hx y hy hne hint
        rcases List.mem_cons.mp hx with rfl | hxtl <;> rcases List.mem_cons.mp hy with rfl | hytl
        · exact absurd rfl hne
        · simp only [col, ↓reduceIte, if_neg (hm_not_tl y hytl)]
          intro heq
          have := hcol'2 y hytl (m, c) (List.mem_cons_self ..) (by rwa [Nat.and_comm])
          exact this (congrArg Fin.val heq).symm
        · simp only [col, if_neg (hm_not_tl x hxtl), ↓reduceIte]
          intro heq
          have := hcol'2 x hxtl (m, c) (List.mem_cons_self ..) hint
          exact this (congrArg Fin.val heq)
        · simp only [col, if_neg (hm_not_tl x hxtl), if_neg (hm_not_tl y hytl)]
          exact hcol'3 x hxtl y hytl hne hint
    unfold canColor7Aux at hchk
    simp only [Bool.or_eq_true] at hchk
    rcases hchk with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
    · exact hstep 0 (by omega) h0
    · exact hstep 1 (by omega) h1
    · exact hstep 2 (by omega) h2
    · exact hstep 3 (by omega) h3
    · exact hstep 4 (by omega) h4
    · exact hstep 5 (by omega) h5
    · exact hstep 6 (by omega) h6

private def countHits (m : ℕ) : List (ℕ × ℕ × ℕ × Bool) → ℕ
  | [] => 0
  | (m2, _, _, _) :: tl => (if m2 != m && bHit1 m m2 then 1 else 0) + countHits m tl

private lemma countHits_sublist (m : ℕ) :
    ∀ {s t : List (ℕ × ℕ × ℕ × Bool)}, s.Sublist t → countHits m s ≤ countHits m t := by
  intro s t h; induction h with
  | slnil => exact le_refl _
  | cons a _ ih => rcases a with ⟨m2, _, _, _⟩; simp only [countHits]; omega
  | cons_cons a _ ih => rcases a with ⟨m2, _, _, _⟩; simp only [countHits]; omega

private lemma countHits_le_length (m : ℕ) : ∀ l : List (ℕ × ℕ × ℕ × Bool), countHits m l ≤ l.length
  | [] => le_refl _
  | (m2, _, _, _) :: tl => by
    simp only [countHits, List.length_cons]
    have := countHits_le_length m tl; split_ifs <;> omega

private lemma countHits_append (m : ℕ) :
    ∀ l1 l2 : List (ℕ × ℕ × ℕ × Bool), countHits m (l1 ++ l2) = countHits m l1 + countHits m l2
  | [], l2 => by simp [countHits]
  | (m2, _, _, _) :: tl, l2 => by simp only [List.cons_append, countHits, countHits_append m tl l2]; omega

private def checkPairGoLoop (v0 rem4 : ℕ)
    (step : List (ℕ × ℕ × ℕ × Bool) → List (ℕ × ℕ × ℕ × Bool) → ℕ → ℕ → ℕ → Bool)
    (chosen : List (ℕ × ℕ × ℕ × Bool)) (n4c nxt avu remSlots : ℕ) : List (ℕ × ℕ × ℕ × Bool) → Bool
  | [] => true
  | item :: tl =>
    let (m, av, avc, is4) := item
    let nn4 := n4c + if is4 then 1 else 0
    let brOk :=
      if Nat.blt rem4 nn4 then true
      else match stepNextOut v0 m nxt with
        | none => true
        | some nxt2 =>
          let rest2 := tl.filter fun y => Nat.ble (nn4 + if y.2.2.2 then 1 else 0) rem4 && bLin m y.1
          let dj := countHits m chosen
          let dr := countHits m rest2
          if Nat.ble avc (dj + min (remSlots - 1) dr) then
            step (item :: chosen) rest2 nn4 nxt2 (avu ||| av)
          else true
    brOk && checkPairGoLoop v0 rem4 step chosen n4c nxt avu remSlots tl

private def checkPairGo (v0 rem4 : ℕ) :
    ℕ → List (ℕ × ℕ × ℕ × Bool) → List (ℕ × ℕ × ℕ × Bool) → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | fuel + 1, chosen, rest, n4c, nxt, avu =>
    let k := chosen.length
    let pav := pop7 avu
    let selfOk :=
      if Nat.ble 2 k && Nat.blt pav k then
        if chosen.all (fun x => Nat.ble x.2.2.1 (countHits x.1 chosen)) then
          canColor7Aux [] chosen
        else true
      else true
    if !selfOk then false
    else if k == 6 || rest.isEmpty then true
    else if Nat.ble (min 6 (k + rest.length)) pav then true
    else
      let remSlots := 6 - k
      let chosenReach := chosen.all fun x =>
        let dNow := countHits x.1 chosen
        Nat.ble x.2.2.1 (dNow + remSlots) && Nat.ble x.2.2.1 (dNow + countHits x.1 rest)
      if !chosenReach then true
      else
        checkPairGoLoop v0 rem4 (checkPairGo v0 rem4 fuel) chosen n4c nxt avu remSlots rest

private def listOrAv : List (ℕ × ℕ × ℕ × Bool) → ℕ
  | [] => 0
  | x :: tl => x.2.1 ||| listOrAv tl

private def listN4 : List (ℕ × ℕ × ℕ × Bool) → ℕ
  | [] => 0
  | x :: tl => (if x.2.2.2 then 1 else 0) + listN4 tl

private def isStepCanon (v0 : ℕ) : ℕ → List (ℕ × ℕ × ℕ × Bool) → Prop
  | _, [] => True
  | nxt, item :: tl => ∃ nxt2, stepNextOut v0 item.1 nxt = some nxt2 ∧ isStepCanon v0 nxt2 tl

private lemma pop7_mono_or (a b : ℕ) : pop7 a ≤ pop7 (a ||| b) := by
  rw [pop7_eq_card_filter, pop7_eq_card_filter]
  exact card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _, by rw [Nat.testBit_or, (mem_filter.mp hc).2]; rfl⟩

private lemma checkPairGo_sound (v0 rem4 : ℕ) :
    ∀ (fuel : ℕ) (chosen rest remM : List (ℕ × ℕ × ℕ × Bool)) (n4c nxt avu : ℕ),
      remM.length < fuel →
      checkPairGo v0 rem4 fuel chosen rest n4c nxt avu = true →
      remM.Sublist rest →
      ((chosen ++ remM).map Prod.fst).Nodup →
      n4c = listN4 chosen →
      avu = listOrAv chosen →
      chosen.length + remM.length ≤ 6 →
      2 ≤ chosen.length + remM.length →
      listN4 chosen + listN4 remM ≤ rem4 →
      pop7 (listOrAv chosen ||| listOrAv remM) < chosen.length + remM.length →
      (∀ x ∈ chosen ++ remM, ∀ y ∈ chosen ++ remM, x.1 ≠ y.1 → bLin x.1 y.1 = true) →
      (∀ x ∈ chosen ++ remM, x.2.2.1 ≤ countHits x.1 (chosen ++ remM)) →
      isStepCanon v0 nxt remM →
      ∃ Mperm : List (ℕ × ℕ × ℕ × Bool),
        (∀ x, x ∈ Mperm ↔ x ∈ chosen ++ remM) ∧
        (Mperm.map Prod.fst).Nodup ∧
        canColor7Aux [] Mperm = true := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ hlt; omega
  | succ f ih =>
    intro chosen rest remM n4c nxt avu hfuel hchk hsub hnd hn4eq havueq hle6 hge2 hn4tot hpav hlinAll hdegAll hcanon
    cases remM with
    | nil =>
      refine ⟨chosen, fun x => by simp, by simpa using hnd, ?_⟩
      simp only [List.length_nil, add_zero, listOrAv, Nat.or_zero, List.append_nil] at hle6 hge2 hpav hdegAll
      unfold checkPairGo at hchk; dsimp only at hchk
      have h2k : Nat.ble 2 chosen.length = true := Nat.ble_eq.mpr hge2
      have hpk : Nat.blt (pop7 avu) chosen.length = true := Nat.blt_eq.mpr (havueq ▸ hpav)
      have halld : chosen.all (fun x => Nat.ble x.2.2.1 (countHits x.1 chosen)) = true :=
        List.all_eq_true.mpr fun x hx => Nat.ble_eq.mpr (hdegAll x hx)
      by_cases hcc : canColor7Aux [] chosen = true
      · exact hcc
      · exfalso
        have hcf : canColor7Aux [] chosen = false := Bool.eq_false_iff.mpr hcc
        simp only [h2k, hpk, Bool.and_true, ↓reduceIte, halld, hcf, Bool.not_false] at hchk
        cases hchk
    | cons a tl =>
      have hk_lt6 : chosen.length < 6 := by simp only [List.length_cons] at hle6; omega
      have hrest_ne : rest.isEmpty = false := by
        cases hre : rest with
        | nil => rw [hre] at hsub; cases hsub
        | cons _ _ => rfl
      have hsub_len : tl.length + 1 ≤ rest.length := by
        have := hsub.length_le; simpa using this
      have hpav_lt : pop7 avu < min 6 (chosen.length + rest.length) := by
        have h1 : pop7 avu ≤ pop7 (listOrAv chosen ||| listOrAv (a :: tl)) := havueq ▸ pop7_mono_or _ _
        simp only [List.length_cons] at hpav hle6
        omega
      have hch_reach : (chosen.all fun x =>
          let dNow := countHits x.1 chosen
          Nat.ble x.2.2.1 (dNow + (6 - chosen.length)) && Nat.ble x.2.2.1 (dNow + countHits x.1 rest)) = true := by
        rw [List.all_eq_true]; intro x hx
        have hdx := hdegAll x (List.mem_append_left _ hx)
        rw [countHits_append] at hdx
        have hle_rem : countHits x.1 (a :: tl) ≤ (a :: tl).length := countHits_le_length x.1 _
        have hle_rest : countHits x.1 (a :: tl) ≤ countHits x.1 rest := countHits_sublist x.1 hsub
        simp only [List.length_cons] at hle6 hle_rem
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
        exact ⟨by omega, by omega⟩
      unfold checkPairGo at hchk; dsimp only at hchk
      have hnot_self : ¬ (!if Nat.ble 2 chosen.length && Nat.blt (pop7 avu) chosen.length then
            if chosen.all (fun x => Nat.ble x.2.2.1 (countHits x.1 chosen)) then canColor7Aux [] chosen else true
          else true) = true := by
        intro hbad; rw [if_pos hbad] at hchk; cases hchk
      rw [if_neg hnot_self] at hchk
      have hk6f : (chosen.length == 6 || rest.isEmpty) = false := by
        rw [hrest_ne, Bool.or_false]; exact beq_false_of_ne (by omega)
      simp only [hk6f, Bool.false_eq_true, ↓reduceIte] at hchk
      have hblef : Nat.ble (min 6 (chosen.length + rest.length)) (pop7 avu) = false :=
        Bool.eq_false_iff.mpr fun h => by have := Nat.ble_eq.mp h; omega
      simp only [hblef, Bool.false_eq_true, ↓reduceIte, hch_reach, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      -- Inner induction on rest to find `a`!
      have hloop : ∀ r : List (ℕ × ℕ × ℕ × Bool),
          checkPairGoLoop v0 rem4 (checkPairGo v0 rem4 f) chosen n4c nxt avu (6 - chosen.length) r = true →
          (a :: tl).Sublist r →
          ∃ rtail : List (ℕ × ℕ × ℕ × Bool),
            tl.Sublist rtail ∧
            (let (m, av, avc, is4) := a
             let nn4 := n4c + if is4 then 1 else 0
             if Nat.blt rem4 nn4 then true
             else match stepNextOut v0 m nxt with
               | none => true
               | some nxt2 =>
                 let rest2 := rtail.filter fun y => Nat.ble (nn4 + if y.2.2.2 then 1 else 0) rem4 && bLin m y.1
                 let dj := countHits m chosen
                 let dr := countHits m rest2
                 if Nat.ble avc (dj + min (6 - chosen.length - 1) dr) then
                   checkPairGo v0 rem4 f (a :: chosen) rest2 nn4 nxt2 (avu ||| av)
                 else true) = true := by
        intro r; induction r with
        | nil => intro _ hs; cases hs
        | cons b br ihbr =>
          intro hl hs
          simp only [checkPairGoLoop, Bool.and_eq_true] at hl
          cases hs with
          | cons _ hs' => exact ihbr hl.2 hs'
          | cons_cons _ hs' => exact ⟨br, hs', hl.1⟩
      obtain ⟨rtail, htl_sub, hbr⟩ := hloop rest hchk hsub
      rcases hcanon with ⟨nxt2, hstep2, hcanon2⟩
      have hnn4_le : n4c + (if a.2.2.2 then 1 else 0) ≤ rem4 := by
        simp only [listN4] at hn4tot; omega
      have hblt_f : Nat.blt rem4 (n4c + if a.2.2.2 then 1 else 0) = false :=
        Bool.eq_false_iff.mpr fun h => by have := Nat.blt_eq.mp h; omega
      dsimp only at hbr
      simp only [hblt_f, Bool.false_eq_true, ↓reduceIte, hstep2] at hbr
      have ha_not_tl : ∀ y ∈ tl, a.1 ≠ y.1 := by
        rw [List.map_append, List.nodup_append] at hnd
        have hcons := List.nodup_cons.mp hnd.2.1
        intro y hy heq; exact hcons.1 (List.mem_map.mpr ⟨y, hy, heq.symm⟩)
      let nn4 := n4c + if a.2.2.2 then 1 else 0
      let rest2 := rtail.filter fun y => Nat.ble (nn4 + if y.2.2.2 then 1 else 0) rem4 && bLin a.1 y.1
      have htl_sub2 : tl.Sublist rest2 := by
        have hpred : ∀ y ∈ tl, (Nat.ble (nn4 + if y.2.2.2 then 1 else 0) rem4 && bLin a.1 y.1) = true := by
          intro y hy
          rw [Bool.and_eq_true, Nat.ble_eq]
          refine ⟨?_, ?_⟩
          · have hyn4_gen : ∀ l : List (ℕ × ℕ × ℕ × Bool), y ∈ l → (if y.2.2.2 then 1 else 0) ≤ listN4 l := by
              intro l; induction l with
              | nil => intro h; cases h
              | cons z zs ihz =>
                intro h; simp only [listN4]
                rcases List.mem_cons.mp h with rfl | hyz
                · omega
                · have := ihz hyz; omega
            have hyn4 := hyn4_gen tl hy
            simp only [listN4] at hn4tot; dsimp only [nn4]; omega
          · exact hlinAll a (List.mem_append_right _ (List.mem_cons_self ..))
              y (List.mem_append_right _ (List.mem_cons_of_mem _ hy)) (ha_not_tl y hy)
        have hsub_filt : ∀ {l1 l2 : List (ℕ × ℕ × ℕ × Bool)} (q : (ℕ × ℕ × ℕ × Bool) → Bool),
            l1.Sublist l2 → (∀ y ∈ l1, q y = true) → l1.Sublist (l2.filter q) := by
          intro l1 l2 q hs; induction hs with
          | slnil => intro _; exact List.Sublist.slnil
          | cons b _ ihb =>
            intro hp; rw [List.filter_cons]; split_ifs
            · exact List.Sublist.cons _ (ihb hp)
            · exact ihb hp
          | cons_cons b _ ihb =>
            intro hp; rw [List.filter_cons, if_pos (hp b (List.mem_cons_self ..))]
            exact List.Sublist.cons₂ _ (ihb fun y hy => hp y (List.mem_cons_of_mem _ hy))
        exact hsub_filt _ htl_sub hpred
      have ha_deg : a.2.2.1 ≤ countHits a.1 chosen + min (6 - chosen.length - 1) (countHits a.1 rest2) := by
        have hda := hdegAll a (List.mem_append_right _ (List.mem_cons_self ..))
        rw [countHits_append] at hda
        have ha_self : countHits a.1 (a :: tl) = countHits a.1 tl := by simp [countHits]
        rw [ha_self] at hda
        have h1 : countHits a.1 tl ≤ tl.length := countHits_le_length a.1 tl
        have h2 : countHits a.1 tl ≤ countHits a.1 rest2 := countHits_sublist a.1 htl_sub2
        simp only [List.length_cons] at hle6
        omega
      rw [if_pos (Nat.ble_eq.mpr ha_deg)] at hbr
      have hcomm_or : listOrAv (a :: chosen) ||| listOrAv tl = listOrAv chosen ||| listOrAv (a :: tl) := by
        simp only [listOrAv]
        rw [Nat.or_comm a.2.1 (listOrAv chosen), Nat.or_assoc]
      have hperm_mem : ∀ x, x ∈ (a :: chosen) ++ tl ↔ x ∈ chosen ++ (a :: tl) := fun x => by
        simp only [List.mem_append, List.mem_cons]; tauto
      have hnd_new : (((a :: chosen) ++ tl).map Prod.fst).Nodup := by
        have hp : ((a :: chosen) ++ tl).Perm (chosen ++ (a :: tl)) := by
          rw [List.cons_append]; exact List.perm_middle.symm
        exact (hp.map Prod.fst).nodup_iff.mpr hnd
      have hdeg_new : ∀ x ∈ (a :: chosen) ++ tl, x.2.2.1 ≤ countHits x.1 ((a :: chosen) ++ tl) := by
        intro x hx
        have h1 := hdegAll x ((hperm_mem x).mp hx)
        rw [countHits_append] at h1; rw [countHits_append]
        simp only [countHits] at h1 ⊢; omega
      obtain ⟨Mperm, hMmem, hMnd, hMcol⟩ := ih (a :: chosen) rest2 tl nn4 nxt2 (avu ||| a.2.1)
        (by simp only [List.length_cons] at hfuel; omega) hbr htl_sub2 hnd_new
        (by simp only [nn4, listN4, hn4eq]; omega)
        (by simp only [listOrAv, havueq, Nat.or_comm])
        (by simp only [List.length_cons] at hle6 ⊢; omega)
        (by simp only [List.length_cons] at hge2 ⊢; omega)
        (by simp only [listN4] at hn4tot ⊢; omega)
        (by rw [hcomm_or]; simp only [List.length_cons] at hpav ⊢; omega)
        (fun x hx y hy hxy => hlinAll x ((hperm_mem x).mp hx) y ((hperm_mem y).mp hy) hxy)
        hdeg_new hcanon2
      exact ⟨Mperm, fun x => (hMmem x).trans (hperm_mem x), hMnd, hMcol⟩

-- Base-B lexicographic foldl comparison!
private lemma foldl_base_lt_of_init_lt (B : ℕ) :
    ∀ (l1 l2 : List ℕ) (init1 init2 : ℕ),
      l1.length = l2.length →
      (∀ x ∈ l1, x < B) →
      init1 < init2 →
      l1.foldl (fun acc v => acc * B + v) init1 < l2.foldl (fun acc v => acc * B + v) init2
  | [], [], _, _, _, _, hlt => hlt
  | a :: t1, b :: t2, init1, init2, hlen, hltB, hlt => by
    simp only [List.foldl_cons]
    have ha : a < B := hltB a (List.mem_cons_self ..)
    have hstep : init1 * B + a < init2 * B + b := by
      have h1 : init1 * B + a < (init1 + 1) * B := by rw [Nat.add_mul, one_mul]; omega
      have h2 : (init1 + 1) * B ≤ init2 * B := Nat.mul_le_mul_right B (by omega)
      omega
    exact foldl_base_lt_of_init_lt B t1 t2 (init1 * B + a) (init2 * B + b)
      (by simpa using hlen) (fun x hx => hltB x (List.mem_cons_of_mem _ hx)) hstep
  | [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen

private lemma foldl_base_lt (B : ℕ) :
    ∀ (l1 l2 : List ℕ) (init1 init2 : ℕ) (i : ℕ),
      (hlen : l1.length = l2.length) →
      (∀ x ∈ l1, x < B) →
      init1 ≤ init2 →
      (hi : i < l1.length) →
      (∀ j (hj : j < i), l1[j]'(lt_trans hj hi) ≤ l2[j]'(by omega)) →
      l1[i]'hi < l2[i]'(by omega) →
      l1.foldl (fun acc v => acc * B + v) init1 < l2.foldl (fun acc v => acc * B + v) init2
  | [], [], _, _, _, _, _, _, hi, _, _ => by simp at hi
  | a :: t1, b :: t2, init1, init2, 0, hlen, hltB, hle, _, _, hlt0 => by
    simp only [List.foldl_cons]
    simp only [List.getElem_cons_zero] at hlt0
    have hstep : init1 * B + a < init2 * B + b := by
      have h1 : init1 * B ≤ init2 * B := Nat.mul_le_mul_right B hle
      omega
    exact foldl_base_lt_of_init_lt B t1 t2 (init1 * B + a) (init2 * B + b)
      (by simpa using hlen) (fun x hx => hltB x (List.mem_cons_of_mem _ hx)) hstep
  | a :: t1, b :: t2, init1, init2, i + 1, hlen, hltB, hle, hi, hpre, hlti => by
    simp only [List.foldl_cons]
    have hab : a ≤ b := hpre 0 (by omega)
    have hstep : init1 * B + a ≤ init2 * B + b := by
      have h1 : init1 * B ≤ init2 * B := Nat.mul_le_mul_right B hle
      omega
    exact foldl_base_lt B t1 t2 (init1 * B + a) (init2 * B + b) i
      (by simpa using hlen) (fun x hx => hltB x (List.mem_cons_of_mem _ hx)) hstep
      (by simpa using hi)
      (fun j hj => hpre (j + 1) (by omega))
      hlti
  | [], _ :: _, _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _, _, _, _ => by simp at hlen

private lemma eq_of_pairwise_lt_of_mem_iff :
    ∀ (l1 l2 : List ℕ), l1.Pairwise (· < ·) → l2.Pairwise (· < ·) → (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hiff => absurd ((hiff b).mpr (List.mem_cons_self ..)) List.not_mem_nil
  | a :: _, [], _, _, hiff => absurd ((hiff a).mp (List.mem_cons_self ..)) List.not_mem_nil
  | a :: t1, b :: t2, hp1, hp2, hiff => by
    have h1 := List.pairwise_cons.mp hp1
    have h2 := List.pairwise_cons.mp hp2
    have hab : a = b := by
      rcases List.mem_cons.mp ((hiff a).mp (List.mem_cons_self ..)) with rfl | hat2
      · rfl
      · rcases List.mem_cons.mp ((hiff b).mpr (List.mem_cons_self ..)) with rfl | hbt1
        · rfl
        · have := h1.1 b hbt1; have := h2.1 a hat2; omega
    subst hab
    congr 1
    refine eq_of_pairwise_lt_of_mem_iff t1 t2 h1.2 h2.2 fun x => ?_
    constructor
    · intro hx
      rcases List.mem_cons.mp ((hiff x).mp (List.mem_cons_of_mem _ hx)) with rfl | hxt2
      · exact absurd (h1.1 x hx) (lt_irrefl _)
      · exact hxt2
    · intro hx
      rcases List.mem_cons.mp ((hiff x).mpr (List.mem_cons_of_mem _ hx)) with rfl | hxt1
      · exact absurd (h2.1 x hx) (lt_irrefl _)
      · exact hxt1

private lemma maskOf_lt_pow13 (B : Block13) : maskOf B < 2 ^ 13 := by
  have hle : maskOf B ≤ 2 ^ 13 - 1 := by
    by_contra hgt; push Not at hgt
    have hex : ∃ k, 13 ≤ k ∧ (maskOf B).testBit k = true := by
      by_contra hall; push Not at hall
      have hmask : (maskOf B) &&& (2 ^ 13 - 1) = maskOf B := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and]
        by_cases hk : k < 13
        · have ht : (2 ^ 13 - 1 : ℕ).testBit k = true := by
            have : (⟨k, hk⟩ : Fin 13).1 = k := rfl; rw [← this]; generalize (⟨k, hk⟩ : Fin 13) = q; fin_cases q <;> decide
          rw [ht, Bool.and_true]
        · have hf : (maskOf B).testBit k = false := Bool.eq_false_iff.mpr (hall k (by omega))
          rw [hf, Bool.false_and]
      have hle2 : (maskOf B) &&& (2 ^ 13 - 1) ≤ 2 ^ 13 - 1 := Nat.and_le_right
      omega
    obtain ⟨k, hk13, hkbit⟩ := hex
    rw [maskOf_testBit, decide_eq_true_eq] at hkbit
    obtain ⟨hk13x, _⟩ := hkbit; omega
  omega

private lemma candKey_lt_pow32 (v0 : ℕ) (B : Block13) (cm : List ℕ) :
    candKey v0 (maskOf B, avMaskOf cm (maskOf B), pop7 (avMaskOf cm (maskOf B)), decide (B.card = 4)) < 2 ^ 32 := by
  unfold candKey; dsimp only
  have hpop : pop7 (avMaskOf cm (maskOf B)) ≤ 7 := by
    rw [pop7_eq_card_filter]; exact (card_le_univ _).trans (by rw [Fintype.card_fin])
  have hm : maskOf B < 2 ^ 13 := maskOf_lt_pow13 B
  have hlow : maskOf B &&& ((1 <<< v0) - 1) ≤ maskOf B := Nat.and_le_left
  have h1 : 1 <<< 28 = 2 ^ 28 := by decide
  have h2 : 1 <<< 27 = 2 ^ 27 := by decide
  have h3 : 1 <<< 14 = 2 ^ 14 := by decide
  rw [h1, h2, h3]
  split_ifs <;> omega

private lemma candKey_mod_pow14 (v0 : ℕ) (m av avc : ℕ) (is4 : Bool) (hm : m < 2 ^ 13) :
    candKey v0 (m, av, avc, is4) % 2 ^ 14 = m := by
  unfold candKey; dsimp only
  have h1 : 1 <<< 28 = 2 ^ 14 * 2 ^ 14 := by decide
  have h2 : 1 <<< 27 = 2 ^ 13 * 2 ^ 14 := by decide
  have h3 : 1 <<< 14 = 2 ^ 14 := by decide
  rw [h1, h2, h3]
  split_ifs <;> omega

private lemma maskOf_swap_lt (B : Block13) (u w : Fin 13) (huw : u.1 < w.1) (hu : u ∉ B) (hw : w ∈ B) :
    maskOf (B.image (Equiv.swap u w)) < maskOf B := by
  let B' := B.image (Equiv.swap u w)
  have hB'_bit : ∀ k : ℕ, (maskOf B').testBit k =
      if k = u.1 then true else if k = w.1 then false else (maskOf B).testBit k := by
    intro k
    rw [maskOf_testBit, maskOf_testBit]
    split_ifs with hku hkw
    · subst hku; rw [decide_eq_true_eq]
      exact ⟨u.2, mem_image.mpr ⟨w, hw, Equiv.swap_apply_right u w⟩⟩
    · subst hkw; rw [decide_eq_false_iff_not]; rintro ⟨_, hm⟩
      obtain ⟨x, hxB, hxe⟩ := mem_image.mp hm
      have hxu : x = u := by
        apply (Equiv.swap u w).injective
        rw [hxe, Equiv.swap_apply_left]
      exact hu (hxu ▸ hxB)
    · apply decide_eq_decide.mpr
      constructor
      · rintro ⟨hk13, hm⟩
        obtain ⟨x, hxB, hxe⟩ := mem_image.mp hm
        have hxu : x ≠ u := fun h => hkw (by have h1 := congrArg Fin.val hxe; rw [h, Equiv.swap_apply_left] at h1; exact h1.symm)
        have hxw : x ≠ w := fun h => hku (by have h1 := congrArg Fin.val hxe; rw [h, Equiv.swap_apply_right] at h1; exact h1.symm)
        rw [Equiv.swap_apply_of_ne_of_ne hxu hxw] at hxe
        exact ⟨hk13, hxe ▸ hxB⟩
      · rintro ⟨hk13, hB⟩
        refine ⟨hk13, mem_image.mpr ⟨⟨k, hk13⟩, hB, ?_⟩⟩
        exact Equiv.swap_apply_of_ne_of_ne (fun h => hku (congrArg Fin.val h)) (fun h => hkw (congrArg Fin.val h))
  -- Exact arithmetic: maskOf B' + 2^w = maskOf B + 2^u!
  have hgen_sum : ∀ (S : Block13), maskOf S = ∑ i : Fin 13, if (maskOf S).testBit i.1 then 2 ^ i.1 else 0 := fun S => by
    have hadd_or : ∀ n : ℕ, ∀ a b : ℕ, a + b ≤ n → (a &&& b) = 0 → a + b = a ||| b := by
      intro n; induction n with
      | zero => intro a b hle _; have ha : a = 0 := (by omega); have hb : b = 0 := (by omega); rw [ha, hb]; rfl
      | succ m ih =>
        intro a b hle hab
        by_cases ha0 : a = 0
        · subst ha0; simp
        · by_cases hb0 : b = 0
          · subst hb0; simp
          · have hmod : a % 2 + b % 2 ≤ 1 := by
              have h0 := congrArg (fun x => x.testBit 0) hab
              simp only [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_zero] at h0
              rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb | hb
              · omega
              · omega
              · omega
              · simp [ha, hb] at h0
            have hdiv : (a / 2) &&& (b / 2) = 0 := by
              apply Nat.eq_of_testBit_eq; intro k
              have hk := congrArg (fun x => x.testBit (k + 1)) hab
              rw [Nat.testBit_and, Nat.zero_testBit] at hk
              rw [Nat.testBit_and, Nat.zero_testBit, ← Nat.testBit_succ, ← Nat.testBit_succ]
              exact hk
            have hih := ih (a / 2) (b / 2) (by omega) hdiv
            have hor_div : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
              apply Nat.eq_of_testBit_eq; intro k
              rw [← Nat.testBit_succ, Nat.testBit_or, Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ]
            have hor_mod : (a ||| b) % 2 = a % 2 + b % 2 := by
              have h0 : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := Nat.testBit_or a b 0
              simp only [Nat.testBit_zero] at h0
              rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
                rcases Nat.mod_two_eq_zero_or_one (a ||| b) with hc | hc <;> simp_all
            omega
    have hsum_tb : ∀ (T : Finset (Fin 13)) (k : ℕ), (∑ i ∈ T, 2 ^ i.1).testBit k = decide (∃ h : k < 13, (⟨k, h⟩ : Fin 13) ∈ T) := by
      intro T; induction T using Finset.induction_on with
      | empty => intro k; simp
      | @insert a s has ih =>
        intro k; rw [sum_insert has]
        have hdisj_and : (2 ^ a.1 &&& ∑ i ∈ s, 2 ^ i.1) = 0 := by
          apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_and, Nat.testBit_two_pow, ih j, Nat.zero_testBit]
          by_cases hja : a.1 = j
          · subst hja; simp [a.2, has]
          · simp [hja]
        rw [hadd_or _ _ _ (le_refl _) hdisj_and, Nat.testBit_or, Nat.testBit_two_pow, ih k]
        by_cases hka : a.1 = k
        · subst hka; simp [a.2]
        · simp only [hka, decide_false, Bool.false_or]
          apply decide_eq_decide.mpr
          constructor
          · rintro ⟨hk13, hms⟩; exact ⟨hk13, mem_insert_of_mem hms⟩
          · rintro ⟨hk13, hms⟩
            rcases mem_insert.mp hms with heq | hms'
            · exact absurd (congrArg Fin.val heq).symm hka
            · exact ⟨hk13, hms'⟩
    have hS : maskOf S = ∑ i : Fin 13, if i ∈ S then 2 ^ i.1 else 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [maskOf_testBit, ← sum_filter, hsum_tb]
      apply decide_eq_decide.mpr
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, mem_filter.mpr ⟨mem_univ _, h2⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, (mem_filter.mp h2).2⟩⟩
    conv_lhs => rw [hS]
    refine sum_congr rfl fun i _ => ?_
    have hm : (maskOf S).testBit i.1 = decide (i ∈ S) := by rw [maskOf_testBit]; simp [i.2]
    rw [hm]; split_ifs <;> simp_all
  have hsum_eq : ∀ _n : ℕ, maskOf B' = ∑ i : Fin 13, if (maskOf B').testBit i.1 then 2 ^ i.1 else 0 := fun _ => hgen_sum B'
  have hB_sum : maskOf B = ∑ i : Fin 13, if (maskOf B).testBit i.1 then 2 ^ i.1 else 0 := hgen_sum B
  have hne : u ≠ w := fun h => by subst h; omega
  have hterm_add : ∀ i : Fin 13,
      (if (maskOf B').testBit i.1 then 2 ^ i.1 else 0) + (if i = w then 2 ^ w.1 else 0) =
      (if (maskOf B).testBit i.1 then 2 ^ i.1 else 0) + (if i = u then 2 ^ u.1 else 0) := by
    intro i
    rw [hB'_bit i.1]
    by_cases hiu : i = u
    · rw [hiu]
      have hbu : (maskOf B).testBit u.1 = false := by rw [maskOf_testBit]; simp [u.2, hu]
      simp [hne, hbu]
    · by_cases hiw : i = w
      · rw [hiw]
        have hbw : (maskOf B).testBit w.1 = true := by rw [maskOf_testBit]; simp [w.2, hw]
        have hwu : w.1 ≠ u.1 := fun h => hne (Fin.ext h.symm)
        simp [hwu, hne.symm, hbw]
      · have h1 : i.1 ≠ u.1 := fun h => hiu (Fin.ext h)
        have h2 : i.1 ≠ w.1 := fun h => hiw (Fin.ext h)
        simp [h1, h2, hiu, hiw]
  have htot := sum_congr rfl fun i (_ : i ∈ Finset.univ) => hterm_add i
  rw [sum_add_distrib, sum_add_distrib, ← hsum_eq 0, ← hB_sum] at htot
  simp only [sum_ite_eq', mem_univ, ↓reduceIte] at htot
  have hpow : 2 ^ u.1 < 2 ^ w.1 := Nat.pow_lt_pow_right (by omega) huw
  dsimp only [B'] at htot
  omega

private lemma exists_canon_vout_perm (cm : List ℕ) (v0 : ℕ) (hv0 : v0 ≤ 13)
    (hcm_lt : ∀ m ∈ cm, m < 1 <<< v0)
    (M : Finset Block13) :
    ∃ τ : Equiv.Perm (Fin 13),
      (∀ x : Fin 13, x.1 < v0 → τ x = x) ∧
      ∀ (sub : List (ℕ × ℕ × ℕ × Bool)),
        isSortedByKey v0 sub = true →
        (∀ B ∈ M,
          let m := maskOf (B.image τ)
          (m, avMaskOf cm m, pop7 (avMaskOf cm m), decide (B.card = 4)) ∈ sub) →
        isStepCanon v0 v0 (sub.filter fun x =>
          decide (x ∈ (M.image fun B =>
            let m := maskOf (B.image τ)
            (m, avMaskOf cm m, pop7 (avMaskOf cm m), decide (B.card = 4))))) := by
  let G : Finset (Equiv.Perm (Fin 13)) := Finset.univ.filter fun τ => ∀ x : Fin 13, x.1 < v0 → τ x = x
  have hGne : G.Nonempty := ⟨Equiv.refl _, mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩⟩
  let itemOf (B : Block13) : ℕ × ℕ × ℕ × Bool :=
    (maskOf B, avMaskOf cm (maskOf B), pop7 (avMaskOf cm (maskOf B)), decide (B.card = 4))
  let bKey (B : Block13) : ℕ := candKey v0 (itemOf B)
  have hbKey_inj : Function.Injective bKey := fun A B h => by
    have h1 := congrArg (· % 2 ^ 14) h
    dsimp only [bKey, itemOf] at h1
    rw [candKey_mod_pow14 v0 _ _ _ _ (maskOf_lt_pow13 A),
        candKey_mod_pow14 v0 _ _ _ _ (maskOf_lt_pow13 B)] at h1
    exact maskOf_inj h1
  let keysOf (τ : Equiv.Perm (Fin 13)) : Finset ℕ := (M.image fun B => B.image τ).image bKey
  let score (τ : Equiv.Perm (Fin 13)) : ℕ := ((keysOf τ).sort (· ≤ ·)).foldl (fun acc v => acc * 2 ^ 32 + v) 0
  obtain ⟨τ, hτG, hτmin⟩ := exists_min_image G score hGne
  have hτfix : ∀ x : Fin 13, x.1 < v0 → τ x = x := (mem_filter.mp hτG).2
  refine ⟨τ, hτfix, ?_⟩
  intro sub hsort hsubM
  let M' : Finset Block13 := M.image fun B => B.image τ
  have hitem_eq : (M.image fun B =>
      let m := maskOf (B.image τ)
      (m, avMaskOf cm m, pop7 (avMaskOf cm m), decide (B.card = 4))) = M'.image itemOf := by
    ext x; simp only [M', itemOf, mem_image]
    constructor
    · rintro ⟨B, hBM, rfl⟩
      exact ⟨B.image τ, ⟨B, hBM, rfl⟩, by rw [card_image_of_injective _ τ.injective]⟩
    · rintro ⟨B', ⟨B, hBM, rfl⟩, rfl⟩
      exact ⟨B, hBM, by rw [card_image_of_injective _ τ.injective]⟩
  rw [hitem_eq]
  let remM := sub.filter fun x => decide (x ∈ M'.image itemOf)
  have hremM_mem : ∀ x, x ∈ remM ↔ x ∈ M'.image itemOf := fun x => by
    simp only [remM, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro hx
      refine ⟨?_, hx⟩
      obtain ⟨B', hB'M, rfl⟩ := mem_image.mp hx
      obtain ⟨B, hBM, rfl⟩ := mem_image.mp hB'M
      have hcard := card_image_of_injective B τ.injective
      simpa [itemOf, hcard] using hsubM B hBM
  have hremM_pw : remM.Pairwise (fun a b => candKey v0 a < candKey v0 b) :=
    (pairwise_candKey_of_isSorted v0 sub hsort).filter _
  have hmap_pw : (remM.map (candKey v0)).Pairwise (· < ·) := List.pairwise_map.mpr hremM_pw
  have hmap_eq_sort : remM.map (candKey v0) = (keysOf τ).sort (· ≤ ·) := by
    refine eq_of_pairwise_lt_of_mem_iff _ _ hmap_pw (pairwise_lt_sort (keysOf τ)) fun k => ?_
    simp only [List.mem_map, hremM_mem, mem_sort, keysOf, mem_image, M']
    constructor
    · rintro ⟨_, ⟨B', ⟨B0, hB0, rfl⟩, rfl⟩, rfl⟩; exact ⟨B0.image τ, ⟨B0, hB0, rfl⟩, rfl⟩
    · rintro ⟨B', ⟨B0, hB0, rfl⟩, rfl⟩; exact ⟨itemOf (B0.image τ), ⟨B0.image τ, ⟨B0, hB0, rfl⟩, rfl⟩, rfl⟩
  -- Suppose ¬ isStepCanon v0 v0 remM; find first failure (pref, a, tl, nxt')!
  by_contra hnot
  have hfail : ∀ (pref suff : List (ℕ × ℕ × ℕ × Bool)) (nxt : ℕ),
      remM = pref ++ suff →
      v0 ≤ nxt →
      (∀ x ∈ pref, ∀ j, v0 ≤ j → j < 13 → x.1.testBit j = true → j < nxt) →
      ¬ isStepCanon v0 nxt suff →
      ∃ (p2 : List (ℕ × ℕ × ℕ × Bool)) (a : ℕ × ℕ × ℕ × Bool) (t2 : List (ℕ × ℕ × ℕ × Bool)) (nxt' : ℕ),
        remM = p2 ++ (a :: t2) ∧
        v0 ≤ nxt' ∧
        (∀ x ∈ p2, ∀ j, v0 ≤ j → j < 13 → x.1.testBit j = true → j < nxt') ∧
        stepNextOut v0 a.1 nxt' = none := by
    intro pref suff; induction suff generalizing pref with
    | nil => intro _ _ _ _ hn; exact absurd trivial hn
    | cons a tl ih =>
      intro nxt heq hvn hpre hn
      cases hst : stepNextOut v0 a.1 nxt with
      | none => exact ⟨pref, a, tl, nxt, heq, hvn, hpre, hst⟩
      | some nxt2 =>
        have hnot_tl : ¬ isStepCanon v0 nxt2 tl := fun ht => hn ⟨nxt2, hst, ht⟩
        -- Extract nxt ≤ nxt2 and all bits of a in [v0, 13) are < nxt2 from stepOutLoop!
        have hstep_prop : ∀ (fuel k n0 n1 : ℕ),
            stepOutLoop a.1 fuel k n0 = some n1 →
            n0 ≤ n1 ∧ (∀ j, k ≤ j → j < k + fuel → a.1.testBit j = true → j < n1) := by
          intro fuel; induction fuel with
          | zero =>
            intro k n0 n1 hs; simp only [stepOutLoop, Option.some.injEq] at hs; subst hs
            exact ⟨le_refl _, fun _ h1 h2 => by omega⟩
          | succ fl ihfl =>
            intro k n0 n1 hs
            unfold stepOutLoop at hs
            have hbit : ((a.1 >>> k) &&& 1 == 1) = a.1.testBit k := by
              rw [Nat.testBit, Nat.and_one_is_mod, Nat.and_comm, Nat.and_one_is_mod]
              rcases Nat.mod_two_eq_zero_or_one (a.1 >>> k) with h | h <;> simp [h]
            rw [hbit] at hs
            by_cases hmk : a.1.testBit k = true
            · simp only [hmk, ↓reduceIte] at hs
              by_cases hkn : k < n0
              · rw [if_pos (Nat.blt_eq.mpr hkn)] at hs
                obtain ⟨h1, h2⟩ := ihfl (k + 1) n0 n1 hs
                exact ⟨h1, fun j hj1 hj2 hbj => if hjk : j = k then by omega else h2 j (by omega) (by omega) hbj⟩
              · rw [if_neg (by rw [Nat.blt_eq]; omega)] at hs
                by_cases hkeq : k = n0
                · rw [if_pos (beq_iff_eq.mpr hkeq)] at hs
                  obtain ⟨h1, h2⟩ := ihfl (k + 1) (n0 + 1) n1 hs
                  exact ⟨by omega, fun j hj1 hj2 hbj => if hjk : j = k then by omega else h2 j (by omega) (by omega) hbj⟩
                · rw [if_neg (by rw [beq_iff_eq]; exact hkeq)] at hs; cases hs
            · have hmf : a.1.testBit k = false := Bool.eq_false_iff.mpr hmk
              simp only [hmf, Bool.false_eq_true, ↓reduceIte] at hs
              obtain ⟨h1, h2⟩ := ihfl (k + 1) n0 n1 hs
              refine ⟨h1, fun j hj1 hj2 hbj => ?_⟩
              by_cases hjk : j = k
              · subst hjk; rw [hmf] at hbj; cases hbj
              · exact h2 j (by omega) (by omega) hbj
        obtain ⟨hn_le, ha_lt⟩ := hstep_prop (13 - v0) v0 nxt nxt2 hst
        refine ih (pref ++ [a]) nxt2 (by simp [heq]) (le_trans hvn hn_le) ?_ hnot_tl
        intro x hx j hj1 hj2 hxj
        rcases List.mem_append.mp hx with hxp | hxa
        · exact lt_of_lt_of_le (hpre x hxp j hj1 hj2 hxj) hn_le
        · have hxe := List.mem_singleton.mp hxa; subst hxe; exact ha_lt j hj1 (by omega) hxj
  obtain ⟨p2, a, t2, nxt', hrem_eq, hvn', hp2_lt, hstep_none⟩ :=
    hfail [] remM v0 rfl (le_refl v0) (fun _ h => absurd h List.not_mem_nil) hnot
  -- By contrapositive of stepOutLoop_spec, ∃ j ∈ [nxt', 13) with a.1.testBit j = true and u ∈ [nxt', j) with a.1.testBit u = false!
  have hex_gap : ∃ u j : ℕ, nxt' ≤ u ∧ u < j ∧ j < 13 ∧ a.1.testBit u = false ∧ a.1.testBit j = true := by
    by_contra hno; push Not at hno
    have hok : ∀ j, v0 ≤ j → j < v0 + (13 - v0) → a.1.testBit j = true →
        j < nxt' ∨ (∀ u, nxt' ≤ u → u < j → a.1.testBit u = true) := by
      intro j hj1 hj2 hbj
      by_cases hjn : j < nxt'
      · exact Or.inl hjn
      · right; intro u hu1 hu2
        cases hbu : a.1.testBit u
        · exact absurd hbj (hno u j hu1 hu2 (by omega) hbu)
        · rfl
    obtain ⟨nxt2, hsome, _, _, _⟩ := stepOutLoop_spec a.1 (13 - v0) v0 nxt' (fun _ h1 h2 => by omega) hok
    unfold stepNextOut at hstep_none
    rw [hsome] at hstep_none; cases hstep_none
  obtain ⟨u, j, hnu, huj, hj13, hau_f, haj_t⟩ := hex_gap
  let uF : Fin 13 := ⟨u, by omega⟩
  let jF : Fin 13 := ⟨j, by omega⟩
  let σ : Equiv.Perm (Fin 13) := Equiv.swap uF jF
  have hσfix : ∀ x : Fin 13, x.1 < v0 → σ x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (fun h => by have := congrArg Fin.val h; dsimp only [uF] at this; omega)
      (fun h => by have := congrArg Fin.val h; dsimp only [jF] at this; omega)
  let τ' : Equiv.Perm (Fin 13) := τ.trans σ
  have hτ'G : τ' ∈ G := mem_filter.mpr ⟨mem_univ _, fun x hx => by
    simp only [τ', Equiv.trans_apply, hτfix x hx, hσfix x hx]⟩
  -- Compare keysOf τ' vs keysOf τ: every B' ∈ M' has B'.image σ in M'' := M.image (·.image τ')!
  have himg_comp : ∀ B : Block13, (B.image τ).image σ = B.image τ' := fun B => by
    ext x; simp only [mem_image, τ', Equiv.trans_apply]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨τ y, ⟨y, hy, rfl⟩, rfl⟩
  have hkeys_eq' : keysOf τ' = M'.image (fun B' => bKey (B'.image σ)) := by
    ext k; simp only [keysOf, M', mem_image]
    constructor
    · rintro ⟨_, ⟨B, hBM, rfl⟩, rfl⟩; exact ⟨B.image τ, ⟨B, hBM, rfl⟩, by rw [himg_comp]⟩
    · rintro ⟨_, ⟨B, hBM, rfl⟩, rfl⟩; exact ⟨B.image τ', ⟨B, hBM, rfl⟩, by rw [himg_comp]⟩
  -- For any B' ∈ M' corresponding to x ∈ p2, σ fixes every vertex of B', so B'.image σ = B'!
  have hσ_fix_p2 : ∀ x ∈ p2, candKey v0 x ∈ keysOf τ' := by
    intro x hxp2
    have hxm : x ∈ M'.image itemOf := (hremM_mem x).mp (hrem_eq ▸ List.mem_append_left _ hxp2)
    obtain ⟨B', hB'M, rfl⟩ := mem_image.mp hxm
    have hB'fix : B'.image σ = B' := by
      ext y; simp only [mem_image]
      have hfix_el : ∀ z ∈ B', σ z = z := fun z hz => by
        by_cases hzv : z.1 < v0
        · exact hσfix z hzv
        · have hzt : (maskOf B').testBit z.1 = true := by rw [maskOf_testBit]; simp [z.2, hz]
          have hlt := hp2_lt (itemOf B') hxp2 z.1 (by omega) z.2 hzt
          exact Equiv.swap_apply_of_ne_of_ne (fun h => by have := congrArg Fin.val h; dsimp only [uF] at this; omega)
            (fun h => by have := congrArg Fin.val h; dsimp only [jF] at this; omega)
      constructor
      · rintro ⟨z, hz, rfl⟩; rwa [hfix_el z hz]
      · intro hy; exact ⟨y, hy, hfix_el y hy⟩
    rw [hkeys_eq']; exact mem_image.mpr ⟨B', hB'M, by rw [hB'fix]⟩
  -- For Ba ∈ M' with itemOf Ba = a, bKey (Ba.image σ) < candKey v0 a!
  have ha_mem : a ∈ M'.image itemOf := (hremM_mem a).mp (hrem_eq ▸ List.mem_append_right _ (List.mem_cons_self ..))
  obtain ⟨Ba, hBaM, hBa_eq⟩ := mem_image.mp ha_mem
  have hu_nBa : uF ∉ Ba := fun h => by
    have ht : (maskOf Ba).testBit u = true := by rw [maskOf_testBit, decide_eq_true_eq]; exact ⟨by omega, h⟩
    have hm : a.1 = maskOf Ba := congrArg Prod.fst hBa_eq.symm
    rw [hm, ht] at hau_f; cases hau_f
  have hj_Ba : jF ∈ Ba := by
    have hm : a.1 = maskOf Ba := congrArg Prod.fst hBa_eq.symm
    rw [hm, maskOf_testBit, decide_eq_true_eq] at haj_t
    exact haj_t.2
  have hlow_eq : ∀ B : Block13, (maskOf (B.image σ) &&& ((1 <<< v0) - 1)) = (maskOf B &&& ((1 <<< v0) - 1)) := fun B => by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hk : k < v0
    · rw [maskOf_testBit, maskOf_testBit]
      have hiff : (∃ h : k < 13, (⟨k, h⟩ : Fin 13) ∈ B.image σ) ↔ (∃ h : k < 13, (⟨k, h⟩ : Fin 13) ∈ B) := by
        constructor
        · rintro ⟨h13, hm⟩; obtain ⟨y, hy, hye⟩ := mem_image.mp hm
          have hyk : y = ⟨k, h13⟩ := by apply σ.injective; rw [hye, hσfix ⟨k, h13⟩ hk]
          exact ⟨h13, hyk ▸ hy⟩
        · rintro ⟨h13, hm⟩; exact ⟨h13, mem_image.mpr ⟨⟨k, h13⟩, hm, hσfix ⟨k, h13⟩ hk⟩⟩
      rw [decide_eq_decide.mpr hiff]
    · have h0 : ((1 <<< v0) - 1 : ℕ).testBit k = false := by
        have hlt : (1 <<< v0) - 1 < 2 ^ v0 := by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.sub_lt (Nat.two_pow_pos v0) (by omega)
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h0, Bool.and_false, Bool.and_false]
  have hav_eq : ∀ B : Block13, avMaskOf cm (maskOf (B.image σ)) = avMaskOf cm (maskOf B) := fun B => by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk7 : k < 7
    · have h1 := avMaskOf_testBit cm (maskOf (B.image σ)) ⟨k, hk7⟩
      have h2 := avMaskOf_testBit cm (maskOf B) ⟨k, hk7⟩
      dsimp only at h1 h2; rw [h1, h2]
      have hand_eq : (maskOf (B.image σ) &&& cm.getD k 0) = (maskOf B &&& cm.getD k 0) := by
        apply Nat.eq_of_testBit_eq; intro bit
        rw [Nat.testBit_and, Nat.testBit_and]
        by_cases hbv : bit < v0
        · rw [maskOf_testBit, maskOf_testBit]
          have hiff : (∃ h : bit < 13, (⟨bit, h⟩ : Fin 13) ∈ B.image σ) ↔ (∃ h : bit < 13, (⟨bit, h⟩ : Fin 13) ∈ B) := by
            constructor
            · rintro ⟨h13, hm⟩; obtain ⟨y, hy, hye⟩ := mem_image.mp hm
              have hyb : y = ⟨bit, h13⟩ := by apply σ.injective; rw [hye, hσfix ⟨bit, h13⟩ hbv]
              exact ⟨h13, hyb ▸ hy⟩
            · rintro ⟨h13, hm⟩; exact ⟨h13, mem_image.mpr ⟨⟨bit, h13⟩, hm, hσfix ⟨bit, h13⟩ hbv⟩⟩
          rw [decide_eq_decide.mpr hiff]
        · have hcm0 : (cm.getD k 0).testBit bit = false := by
            by_cases hklen : k < cm.length
            · have hmem : cm.getD k 0 ∈ cm := by rw [List.getD_eq_getElem _ _ hklen]; exact List.getElem_mem hklen
              have hlt := hcm_lt _ hmem; rw [Nat.shiftLeft_eq, one_mul] at hlt
              exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
            · rw [List.getD_eq_default _ _ (by omega)]; simp
          rw [hcm0, Bool.and_false, Bool.and_false]
      rw [hand_eq]
    · have h0 : ∀ m, (avMaskOf cm m).testBit k = false := fun m => by
        have hlt : avMaskOf cm m < 2 ^ 7 := by
          have hgen : ∀ (l : List ℕ) (init : ℕ), (∀ i ∈ l, i < 7) → init < 2 ^ 7 →
              l.foldl (fun acc i => if (m &&& cm.getD i 0) == 0 then acc ||| (1 <<< i) else acc) init < 2 ^ 7 := by
            intro l; induction l with
            | nil => intro init _ hi; exact hi
            | cons d td ihd =>
              intro init hlt7 hi
              simp only [List.foldl_cons]
              apply ihd _ (fun i hi' => hlt7 i (List.mem_cons_of_mem _ hi'))
              split_ifs
              · have hd7 : d < 7 := hlt7 d (List.mem_cons_self ..)
                have hshl : 1 <<< d < 2 ^ 7 := by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) hd7
                exact Nat.or_lt_two_pow hi hshl
              · exact hi
          exact hgen (List.range 7) 0 (fun i hi => List.mem_range.mp hi) (by omega)
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h0, h0]
  have hBa_lt : bKey (Ba.image σ) < candKey v0 a := by
    rw [← hBa_eq]; dsimp only [bKey, itemOf]; unfold candKey; dsimp only
    rw [card_image_of_injective _ σ.injective, hav_eq Ba, hlow_eq Ba]
    have hmlt := maskOf_swap_lt Ba uF jF huj hu_nBa hj_Ba
    exact Nat.add_lt_add_left hmlt _
  -- Now compare l1 = (keysOf τ').sort (· ≤ ·) vs l2 = (keysOf τ).sort (· ≤ ·)!
  let l1 := (keysOf τ').sort (· ≤ ·)
  let l2 := (keysOf τ).sort (· ≤ ·)
  have hcard_eq : (keysOf τ').card = (keysOf τ).card := by
    have h1 : (keysOf τ').card = M.card := by
      rw [card_image_of_injective _ hbKey_inj, card_image_of_injective _ (fun A B h => by
        ext x; have := congrArg (fun S => τ' x ∈ S) h; simpa [mem_image] using this)]
    have h2 : (keysOf τ).card = M.card := by
      rw [card_image_of_injective _ hbKey_inj, card_image_of_injective _ (fun A B h => by
        ext x; have := congrArg (fun S => τ x ∈ S) h; simpa [mem_image] using this)]
    omega
  have hlen_eq : l1.length = l2.length := by rw [length_sort, length_sort, hcard_eq]
  have hl1_ltB : ∀ k ∈ l1, k < 2 ^ 32 := fun k hk => by
    obtain ⟨B', _, rfl⟩ := mem_image.mp ((mem_sort (· ≤ ·)).mp hk)
    exact candKey_lt_pow32 v0 B' cm
  -- Helper: if S ⊆ keysOf τ' has card ≥ r + 1 and ∀ y ∈ S, y ≤ bound (resp < bound), then l1[r] ≤ bound (resp < bound)!
  have hl1_pw : l1.Pairwise (· < ·) := pairwise_lt_sort (keysOf τ')
  have hl1_mono : ∀ (p q : ℕ) (hp : p < l1.length) (hq : q < l1.length), p < q → l1[p]'hp < l1[q]'hq :=
    fun p q hp hq hpq => List.pairwise_iff_getElem.mp hl1_pw p q hp hq hpq
  have hl1_le_of_count : ∀ (r : ℕ) (hr : r < l1.length) (bound : ℕ) (S : Finset ℕ),
      S ⊆ keysOf τ' → r + 1 ≤ S.card → (∀ y ∈ S, y ≤ bound) → l1[r]'hr ≤ bound := by
    intro r hr bound S hS hcard hle
    by_contra hgt; push Not at hgt
    have hsub : S ⊆ ((Finset.range r).image fun t => if h : t < l1.length then l1[t]'h else 0) := by
      intro y hy
      have hyl1 : y ∈ l1 := (mem_sort (· ≤ ·)).mpr (hS hy)
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hyl1
      have hidx_lt : idx < r := by
        by_contra hge
        rcases (by omega : idx = r ∨ r < idx) with rfl | hlt
        · have := hle _ hy; omega
        · have := hl1_mono r idx hr hidx hlt; have := hle _ hy; omega
      exact mem_image.mpr ⟨idx, mem_range.mpr hidx_lt, by simp [hidx]⟩
    have h1 := (card_le_card hsub).trans card_image_le
    rw [card_range] at h1; omega
  have hl1_lt_of_count : ∀ (r : ℕ) (hr : r < l1.length) (bound : ℕ) (S : Finset ℕ),
      S ⊆ keysOf τ' → r + 1 ≤ S.card → (∀ y ∈ S, y < bound) → l1[r]'hr < bound := by
    intro r hr bound S hS hcard hlt
    by_contra hge; push Not at hge
    have hsub : S ⊆ ((Finset.range r).image fun t => if h : t < l1.length then l1[t]'h else 0) := by
      intro y hy
      have hyl1 : y ∈ l1 := (mem_sort (· ≤ ·)).mpr (hS hy)
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hyl1
      have hidx_lt : idx < r := by
        by_contra hge2
        rcases (by omega : idx = r ∨ r < idx) with rfl | hlt2
        · have := hlt _ hy; omega
        · have := hl1_mono r idx hr hidx hlt2; have := hlt _ hy; omega
      exact mem_image.mpr ⟨idx, mem_range.mpr hidx_lt, by simp [hidx]⟩
    have h1 := (card_le_card hsub).trans card_image_le
    rw [card_range] at h1; omega
  have hl2_eq : l2 = p2.map (candKey v0) ++ candKey v0 a :: t2.map (candKey v0) := by
    dsimp only [l2]; rw [← hmap_eq_sort, hrem_eq, List.map_append, List.map_cons]
  have hp2_lt_l1 : p2.length < l1.length := by
    rw [hlen_eq, hl2_eq, List.length_append, List.length_map, List.length_cons]; omega
  have hpre_le : ∀ r (hr : r < p2.length), l1[r]'(lt_trans hr hp2_lt_l1) ≤ l2[r]'(by omega) := by
    intro r hr
    let S : Finset ℕ := (Finset.range (r + 1)).image fun idx =>
      if h : idx < p2.length then candKey v0 (p2[idx]'h) else 0
    have hl2_r : l2[r]'(by omega) = candKey v0 (p2[r]'hr) := by
      simp only [hl2_eq]
      rw [List.getElem_append_left (by simp [hr]), List.getElem_map]
    have hS_sub : S ⊆ keysOf τ' := by
      intro y hy; obtain ⟨idx, hidx, rfl⟩ := mem_image.mp hy
      have hidx_lt : idx < p2.length := by rw [mem_range] at hidx; omega
      simp only [hidx_lt, ↓reduceDIte]
      exact hσ_fix_p2 p2[idx] (List.getElem_mem hidx_lt)
    have hp2_pw : (p2.map (candKey v0)).Pairwise (· < ·) := by
      rw [hrem_eq] at hmap_pw; rw [List.map_append] at hmap_pw
      exact (List.pairwise_append.mp hmap_pw).1
    have hS_card : S.card = r + 1 := by
      rw [card_image_of_injOn, card_range]
      intro i hi j hj heq
      have hi' : i < p2.length := by rw [mem_coe, mem_range] at hi; omega
      have hj' : j < p2.length := by rw [mem_coe, mem_range] at hj; omega
      simp only [hi', hj', ↓reduceDIte] at heq
      by_contra hne
      rcases (by omega : i < j ∨ j < i) with hlt | hlt
      · have := List.pairwise_iff_getElem.mp hp2_pw i j (by simp [hi']) (by simp [hj']) hlt
        simp only [List.getElem_map] at this; omega
      · have := List.pairwise_iff_getElem.mp hp2_pw j i (by simp [hj']) (by simp [hi']) hlt
        simp only [List.getElem_map] at this; omega
    have hS_le : ∀ y ∈ S, y ≤ l2[r]'(by omega) := by
      intro y hy; obtain ⟨idx, hidx, rfl⟩ := mem_image.mp hy
      have hidx_le : idx ≤ r := by rw [mem_range] at hidx; omega
      have hidx_lt : idx < p2.length := by omega
      simp only [hidx_lt, ↓reduceDIte, hl2_r]
      rcases (by omega : idx = r ∨ idx < r) with rfl | hlt
      · exact le_refl _
      · have := List.pairwise_iff_getElem.mp hp2_pw idx r (by simp [hidx_lt]) (by simp [hr]) hlt
        simp only [List.getElem_map] at this; omega
    exact hl1_le_of_count r (lt_trans hr hp2_lt_l1) (l2[r]'(by omega)) S hS_sub (by omega) hS_le
  have hi_lt : l1[p2.length]'hp2_lt_l1 < l2[p2.length]'(by omega) := by
    have hl2_i : l2[p2.length]'(by omega) = candKey v0 a := by
      simp only [hl2_eq]
      rw [List.getElem_append_right (by simp)]
      simp
    let S0 : Finset ℕ := (p2.map (candKey v0)).toFinset
    let S : Finset ℕ := insert (bKey (Ba.image σ)) S0
    have hnot_in : bKey (Ba.image σ) ∉ S0 := by
      intro hm; rw [List.mem_toFinset, List.mem_map] at hm
      obtain ⟨x, hxp2, hxeq⟩ := hm
      have hxm : x ∈ M'.image itemOf := (hremM_mem x).mp (hrem_eq ▸ List.mem_append_left _ hxp2)
      obtain ⟨B', hB'M, rfl⟩ := mem_image.mp hxm
      have hB'eq : Ba.image σ = B' := hbKey_inj hxeq.symm
      -- Every vertex of B' is < nxt' ≤ u, so uF ∉ B' = Ba.image σ, contradicting uF ∈ Ba.image σ!
      have hu_in : uF ∈ B' := hB'eq ▸ mem_image.mpr ⟨jF, hj_Ba, Equiv.swap_apply_right uF jF⟩
      have hut : (maskOf B').testBit u = true := by rw [maskOf_testBit, decide_eq_true_eq]; exact ⟨by omega, hu_in⟩
      have hlt := hp2_lt (itemOf B') hxp2 u (by omega) (by omega) hut
      omega
    have hp2_nd : (p2.map (candKey v0)).Nodup := by
      rw [hrem_eq, List.map_append] at hmap_pw
      exact (List.pairwise_append.mp hmap_pw).1.imp (fun h => ne_of_lt h)
    have hS_card : S.card = p2.length + 1 := by
      rw [card_insert_of_notMem hnot_in, List.toFinset_card_of_nodup hp2_nd, List.length_map]
    have hS_sub : S ⊆ keysOf τ' := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy0
      · rw [hkeys_eq']; exact mem_image.mpr ⟨Ba, hBaM, rfl⟩
      · rw [List.mem_toFinset, List.mem_map] at hy0
        obtain ⟨x, hxp2, rfl⟩ := hy0
        exact hσ_fix_p2 x hxp2
    have hS_lt : ∀ y ∈ S, y < l2[p2.length]'(by omega) := by
      rw [hl2_i]; intro y hy
      rcases mem_insert.mp hy with rfl | hy0
      · exact hBa_lt
      · rw [List.mem_toFinset, List.mem_map] at hy0
        obtain ⟨x, hxp2, rfl⟩ := hy0
        rw [hrem_eq, List.map_append, List.map_cons] at hmap_pw
        exact (List.pairwise_append.mp hmap_pw).2.2 _ (List.mem_map.mpr ⟨x, hxp2, rfl⟩) _ (List.mem_cons_self ..)
    exact hl1_lt_of_count p2.length hp2_lt_l1 (l2[p2.length]'(by omega)) S hS_sub (by omega) hS_lt
  have hscore_lt : score τ' < score τ :=
    foldl_base_lt (2 ^ 32) l1 l2 0 0 p2.length hlen_eq hl1_ltB (le_refl 0) hp2_lt_l1 hpre_le hi_lt
  have hmin := hτmin τ' hτ'G
  omega

-- Dulmage-Mendelsohn minimal non-list-colorable core lemma!
private lemma exists_min_uncol_core (E : Finset Block13) (avSet : Block13 → Finset (Fin 7))
    (hav_ne : ∀ B ∈ E, (avSet B).Nonempty)
    (hE_le6 : E.card ≤ 6)
    (hnot_col : ¬ ∃ col : Block13 → Fin 7,
      (∀ B ∈ E, col B ∈ avSet B) ∧
      (∀ A ∈ E, ∀ B ∈ E, A ≠ B → (A ∩ B).Nonempty → col A ≠ col B)) :
    ∃ M ⊆ E,
      2 ≤ M.card ∧ M.card ≤ 6 ∧
      (M.biUnion avSet).card < M.card ∧
      (∀ B ∈ M, (avSet B).card ≤ (M.filter fun B' => B' ≠ B ∧ (B ∩ B').Nonempty).card) ∧
      (¬ ∃ col : Block13 → Fin 7,
        (∀ B ∈ M, col B ∈ avSet B) ∧
        (∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).Nonempty → col A ≠ col B)) := by
  let isCol (S : Finset Block13) : Prop :=
    ∃ col : Block13 → Fin 7,
      (∀ B ∈ S, col B ∈ avSet B) ∧
      (∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).Nonempty → col A ≠ col B)
  let Bad : Finset (Finset Block13) := E.powerset.filter fun S => ¬ isCol S
  have hBad_ne : Bad.Nonempty := ⟨E, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl E), hnot_col⟩⟩
  obtain ⟨M, hMBad, hMmin⟩ := exists_min_image Bad Finset.card hBad_ne
  have hME : M ⊆ E := mem_powerset.mp (mem_filter.mp hMBad).1
  have hMnot : ¬ isCol M := (mem_filter.mp hMBad).2
  have hM_le6 : M.card ≤ 6 := (card_le_card hME).trans hE_le6
  have hM_ge2 : 2 ≤ M.card := by
    by_contra hlt; push Not at hlt
    rcases (by omega : M.card = 0 ∨ M.card = 1) with h0 | h1
    · rw [card_eq_zero.mp h0] at hMnot
      exact hMnot ⟨fun _ => 0, fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩
    · obtain ⟨B, rfl⟩ := card_eq_one.mp h1
      obtain ⟨c, hc⟩ := hav_ne B (hME (mem_singleton_self B))
      exact hMnot ⟨fun _ => c, fun X hX => (mem_singleton.mp hX) ▸ hc,
        fun A hA B' hB' hne => absurd ((mem_singleton.mp hA).trans (mem_singleton.mp hB').symm) hne⟩
  -- Minimum degree in M: every B ∈ M has (avSet B).card ≤ deg_M(B)!
  have hM_deg : ∀ B ∈ M, (avSet B).card ≤ (M.filter fun B' => B' ≠ B ∧ (B ∩ B').Nonempty).card := by
    intro B hBM; by_contra hlt; push Not at hlt
    have hEsub : M.erase B ⊆ E := (erase_subset B M).trans hME
    have hEcard : (M.erase B).card < M.card := card_erase_lt_of_mem hBM
    have hEcol : isCol (M.erase B) := by
      by_contra hbad
      have hmem : M.erase B ∈ Bad := mem_filter.mpr ⟨mem_powerset.mpr hEsub, hbad⟩
      have := hMmin (M.erase B) hmem; omega
    obtain ⟨col', hcol'av, hcol'prop⟩ := hEcol
    let N := M.filter fun B' => B' ≠ B ∧ (B ∩ B').Nonempty
    have hN_card : (N.image col').card < (avSet B).card := lt_of_le_of_lt card_image_le hlt
    have hdiff_pos : 0 < (avSet B \ N.image col').card := by
      have h1 := card_sdiff_add_card_inter (avSet B) (N.image col')
      have h2 : (avSet B ∩ N.image col').card ≤ (N.image col').card := card_le_card inter_subset_right
      omega
    obtain ⟨cB, hcB⟩ := card_pos.mp hdiff_pos
    have hcB_av : cB ∈ avSet B := (mem_sdiff.mp hcB).1
    have hcB_not : cB ∉ N.image col' := (mem_sdiff.mp hcB).2
    let col (X : Block13) : Fin 7 := if X = B then cB else col' X
    apply hMnot; refine ⟨col, ?_, ?_⟩
    · intro X hXM; dsimp only [col]
      by_cases hXB : X = B
      · subst hXB; simp [hcB_av]
      · simp only [hXB, ↓reduceIte]; exact hcol'av X (mem_erase.mpr ⟨hXB, hXM⟩)
    · intro X hXM Y hYM hne hint; dsimp only [col]
      by_cases hXB : X = B <;> by_cases hYB : Y = B
      · exact absurd (hXB.trans hYB.symm) hne
      · subst hXB; simp only [↓reduceIte, hYB]
        intro heq; apply hcB_not
        exact mem_image.mpr ⟨Y, mem_filter.mpr ⟨hYM, hYB, hint⟩, heq.symm⟩
      · subst hYB; simp only [hXB, ↓reduceIte]
        intro heq; apply hcB_not
        exact mem_image.mpr ⟨X, mem_filter.mpr ⟨hXM, hXB, by rwa [inter_comm]⟩, heq⟩
      · simp only [hXB, hYB, ↓reduceIte]
        exact hcol'prop X (mem_erase.mpr ⟨hXB, hXM⟩) Y (mem_erase.mpr ⟨hYB, hYM⟩) hne hint
  -- Dulmage-Mendelsohn: pick T ⊆ M maximizing (T.card + 7 - (T.biUnion avSet).card)!
  let defic (S : Finset Block13) : ℕ := S.card + 7 - (S.biUnion avSet).card
  have hPne : M.powerset.Nonempty := ⟨∅, mem_powerset.mpr (empty_subset M)⟩
  obtain ⟨T, hTMp, hTmax⟩ := exists_max_image M.powerset defic hPne
  have hTM : T ⊆ M := mem_powerset.mp hTMp
  have hav_le7 : ∀ S : Finset Block13, (S.biUnion avSet).card ≤ 7 := fun S =>
    (card_le_univ _).trans (by rw [Fintype.card_fin])
  have hT_gt : (T.biUnion avSet).card < T.card := by
    by_contra hle; push Not at hle
    have hHall : ∀ S ⊆ M, S.card ≤ (S.biUnion avSet).card := fun S hSM => by
      have h1 := hTmax S (mem_powerset.mpr hSM)
      dsimp only [defic] at h1
      have := hav_le7 T; have := hav_le7 S; omega
    have hHall' : ∀ s : Finset ↑M, s.card ≤ (s.biUnion fun B : ↑M => avSet B.1).card := fun s => by
      have h1 := hHall (s.image Subtype.val) (fun x hx => by obtain ⟨y, _, rfl⟩ := mem_image.mp hx; exact y.2)
      rw [card_image_of_injective s Subtype.val_injective] at h1
      have h2 : (s.image Subtype.val).biUnion avSet = s.biUnion (fun B : ↑M => avSet B.1) := by
        ext c; simp only [mem_biUnion, mem_image]
        exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hc⟩ => ⟨y, hy, hc⟩, fun ⟨y, hy, hc⟩ => ⟨y.1, ⟨y, hy, rfl⟩, hc⟩⟩
      rwa [h2] at h1
    obtain ⟨f, hfinj, hfav⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun B : ↑M => avSet B.1)).mp hHall'
    exact hMnot ⟨fun B => if h : B ∈ M then f ⟨B, h⟩ else 0,
      fun B hB => by simp only [hB, ↓reduceDIte]; exact hfav ⟨B, hB⟩,
      fun A hA B hB hne _ => by simp only [hA, hB, ↓reduceDIte]; exact fun h => hne (congrArg Subtype.val (hfinj h))⟩
  have hTeqM : T = M := by
    by_contra hne
    have hTlt : T.card < M.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTM, hne⟩)
    have hTcol : isCol T := by
      by_contra hbad
      have hmem : T ∈ Bad := mem_filter.mpr ⟨mem_powerset.mpr (hTM.trans hME), hbad⟩
      have := hMmin T hmem; omega
    obtain ⟨colT, hcolTav, hcolTprop⟩ := hTcol
    let U := T.biUnion avSet
    let av' (B : Block13) : Finset (Fin 7) := avSet B \ U
    have hHallR : ∀ S ⊆ M \ T, S.card ≤ (S.biUnion av').card := fun S hSR => by
      have hdisjTS : Disjoint T S := disjoint_left.mpr fun x hxT hxS => (mem_sdiff.mp (hSR hxS)).2 hxT
      have hTSM : T ∪ S ⊆ M := union_subset hTM (hSR.trans sdiff_subset)
      have hmaxS := hTmax (T ∪ S) (mem_powerset.mpr hTSM)
      dsimp only [defic] at hmaxS
      have hcard_u : (T ∪ S).card = T.card + S.card := card_union_of_disjoint hdisjTS
      have hbi_eq : (T ∪ S).biUnion avSet = U ∪ S.biUnion av' := by
        ext c; simp only [U, av', mem_union, mem_biUnion, mem_sdiff]
        constructor
        · rintro ⟨B, hB, hc⟩
          by_cases hcU : ∃ B0 ∈ T, c ∈ avSet B0
          · exact Or.inl hcU
          · rcases hB with hBT | hBS
            · exact absurd ⟨B, hBT, hc⟩ hcU
            · exact Or.inr ⟨B, hBS, hc, hcU⟩
        · rintro (⟨B, hBT, hc⟩ | ⟨B, hBS, hc, _⟩)
          · exact ⟨B, Or.inl hBT, hc⟩
          · exact ⟨B, Or.inr hBS, hc⟩
      have hdisjU : Disjoint U (S.biUnion av') := disjoint_left.mpr fun c hcU hcS => by
        obtain ⟨B, _, hc⟩ := mem_biUnion.mp hcS; exact (mem_sdiff.mp hc).2 hcU
      rw [hcard_u, hbi_eq, card_union_of_disjoint hdisjU] at hmaxS
      have hT7 := hav_le7 T; have hTS7 := hav_le7 (T ∪ S); rw [hbi_eq, card_union_of_disjoint hdisjU] at hTS7
      dsimp only [U] at hmaxS hTS7; omega
    have hHallR' : ∀ s : Finset ↑(M \ T), s.card ≤ (s.biUnion fun B : ↑(M \ T) => av' B.1).card := fun s => by
      have h1 := hHallR (s.image Subtype.val) (fun x hx => by obtain ⟨y, _, rfl⟩ := mem_image.mp hx; exact y.2)
      rw [card_image_of_injective s Subtype.val_injective] at h1
      have h2 : (s.image Subtype.val).biUnion av' = s.biUnion (fun B : ↑(M \ T) => av' B.1) := by
        ext c; simp only [mem_biUnion, mem_image]
        exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hc⟩ => ⟨y, hy, hc⟩, fun ⟨y, hy, hc⟩ => ⟨y.1, ⟨y, hy, rfl⟩, hc⟩⟩
      rwa [h2] at h1
    obtain ⟨fR, hfRinj, hfRav⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun B : ↑(M \ T) => av' B.1)).mp hHallR'
    let col (B : Block13) : Fin 7 := if B ∈ T then colT B else if h : B ∈ M \ T then fR ⟨B, h⟩ else 0
    apply hMnot; refine ⟨col, ?_, ?_⟩
    · intro B hBM; dsimp only [col]
      by_cases hBT : B ∈ T
      · simp only [hBT, ↓reduceIte]; exact hcolTav B hBT
      · have hBR : B ∈ M \ T := mem_sdiff.mpr ⟨hBM, hBT⟩
        simp only [hBT, hBR, ↓reduceIte, ↓reduceDIte]; exact (mem_sdiff.mp (hfRav ⟨B, hBR⟩)).1
    · intro A hAM B hBM hne hint; dsimp only [col]
      by_cases hAT : A ∈ T <;> by_cases hBT : B ∈ T
      · simp only [hAT, hBT, ↓reduceIte]; exact hcolTprop A hAT B hBT hne hint
      · have hBR : B ∈ M \ T := mem_sdiff.mpr ⟨hBM, hBT⟩
        simp only [hAT, hBT, hBR, ↓reduceIte, ↓reduceDIte]
        intro heq
        have h1 : colT A ∈ U := mem_biUnion.mpr ⟨A, hAT, hcolTav A hAT⟩
        have h2 : fR ⟨B, hBR⟩ ∉ U := (mem_sdiff.mp (hfRav ⟨B, hBR⟩)).2
        exact h2 (heq ▸ h1)
      · have hAR : A ∈ M \ T := mem_sdiff.mpr ⟨hAM, hAT⟩
        simp only [hAT, hBT, hAR, ↓reduceIte, ↓reduceDIte]
        intro heq
        have h1 : colT B ∈ U := mem_biUnion.mpr ⟨B, hBT, hcolTav B hBT⟩
        have h2 : fR ⟨A, hAR⟩ ∉ U := (mem_sdiff.mp (hfRav ⟨A, hAR⟩)).2
        exact h2 (heq.symm ▸ h1)
      · have hAR : A ∈ M \ T := mem_sdiff.mpr ⟨hAM, hAT⟩
        have hBR : B ∈ M \ T := mem_sdiff.mpr ⟨hBM, hBT⟩
        simp only [hAT, hBT, hAR, hBR, ↓reduceIte, ↓reduceDIte]
        exact fun h => hne (congrArg Subtype.val (hfRinj h))
  exact ⟨M, hME, hM_ge2, hM_le6, hTeqM ▸ hT_gt, hM_deg, hMnot⟩

set_option maxHeartbeats 1200000 in
private lemma k7_config_7col (cm : List ℕ) (v0 rem4 : ℕ) (hv0 : v0 ≤ 13)
    (pairs : List (List (ℕ × ℕ × ℕ × Bool)))
    (hcomplete : checkConfigComplete cm v0 rem4 allBlocks3 (cands4Lin cm) pairs = true)
    (hpairs_ok : pairs.all (fun sub => checkPairGo v0 rem4 7 [] sub 0 v0 0) = true)
    (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 4)
    (baseC : Finset Block13) (hbaseL : baseC ⊆ L.filter fun b => 3 ≤ b.card)
    (hbase_img : baseC.image maskOf = cm.toFinset)
    (hbase_n4 : 4 - rem4 ≤ (baseC.filter fun b => b.card = 4).card) :
    ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  -- Unpack checkConfigComplete!
  unfold checkConfigComplete at hcomplete
  simp only [Bool.and_eq_true, beq_iff_eq] at hcomplete
  obtain ⟨⟨⟨⟨⟨⟨hcm_len, hcm_card7⟩, hpairs_len⟩, hcm_lt_b⟩, hpairs_sorted_b⟩, hall3_ok⟩, hc4_ok⟩ := hcomplete
  have hcm_lt : ∀ m ∈ cm, m < 1 <<< v0 := fun m hm => Nat.blt_eq.mp (List.all_eq_true.mp hcm_lt_b m hm)
  have hbase_card : baseC.card = 7 := by
    have h1 := card_image_of_injOn (s := baseC) (f := maskOf) (fun a _ b _ h => maskOf_inj h)
    rw [hbase_img, hcm_card7] at h1; exact h1.symm
  let L3 := L.filter fun b => 3 ≤ b.card
  let E := L3 \ baseC
  have hE_le6 : E.card ≤ 6 := by
    have h1 := card_sdiff_add_card_eq_card hbaseL
    dsimp only [E, L3] at *; omega
  have hE_n4 : (E.filter fun b => b.card = 4).card ≤ rem4 := by
    have hdisj : Disjoint (baseC.filter fun b => b.card = 4) (E.filter fun b => b.card = 4) :=
      disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
    have hsub : (baseC.filter fun b => b.card = 4) ∪ (E.filter fun b => b.card = 4) ⊆ L.filter fun b => b.card = 4 := by
      intro x hx; rcases mem_union.mp hx with h1 | h2
      · exact mem_filter.mpr ⟨(mem_filter.mp (hbaseL (mem_filter.mp h1).1)).1, (mem_filter.mp h1).2⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp h2).1).1).1, (mem_filter.mp h2).2⟩
    have hle := (card_le_card hsub).trans hn4
    rw [card_union_of_disjoint hdisj] at hle; omega
  -- Base coloring: unique index i : Fin 7 with cm.getD i.1 0 = maskOf C!
  have hex_colB : ∀ C ∈ baseC, ∃ c : Fin 7, cm[c.1]'(by omega) = maskOf C := fun C hC => by
    have hm : maskOf C ∈ cm := List.mem_toFinset.mp (hbase_img ▸ mem_image.mpr ⟨C, hC, rfl⟩)
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hm
    exact ⟨⟨idx, by omega⟩, hget⟩
  let colB (C : Block13) : Fin 7 := if h : C ∈ baseC then (hex_colB C h).choose else 0
  have hcolB_inj : ∀ A ∈ baseC, ∀ B ∈ baseC, A ≠ B → colB A ≠ colB B := fun A hA B hB hne heq => by
    dsimp only [colB] at heq; simp only [hA, hB, ↓reduceDIte] at heq
    have h1 := (hex_colB A hA).choose_spec; have h2 := (hex_colB B hB).choose_spec
    rw [heq] at h1; exact hne (maskOf_inj (h1.symm.trans h2))
  let avSet (B : Block13) : Finset (Fin 7) :=
    Finset.univ.filter fun c => (avMaskOf cm (maskOf B)).testBit c.1 = true
  have hav_ok : ∀ B ∈ E, ∀ c ∈ avSet B, ∀ C ∈ baseC, (C ∩ B).Nonempty → colB C ≠ c := by
    intro B _ c hc C hC hint heq
    have htb := (mem_filter.mp hc).2
    rw [avMaskOf_testBit, decide_eq_true_eq] at htb
    have hget : cm.getD c.1 0 = maskOf C := by
      rw [← heq]; dsimp only [colB]; simp only [hC, ↓reduceDIte]
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact (hex_colB C hC).choose_spec
    rw [hget] at htb
    have hd : Disjoint B C := (maskOf_and_eq_zero_iff B C).mp htb
    obtain ⟨x, hx⟩ := hint; exact disjoint_left.mp hd (mem_inter.mp hx).2 (mem_inter.mp hx).1
  -- Linearity of every B ∈ E with cm!
  have hE_lin_cm : ∀ B ∈ E, ∀ c ∈ cm, bLin (maskOf B) c = true := by
    intro B hBE c hc
    obtain ⟨C, hCB, hCm⟩ := mem_image.mp (hbase_img.symm ▸ List.mem_toFinset.mpr hc)
    have hne : B ≠ C := fun h => (mem_sdiff.mp hBE).2 (h ▸ hCB)
    rw [← hCm]; exact maskOf_bLin (hlin B (mem_filter.mp (mem_sdiff.mp hBE).1).1 C (mem_filter.mp (hbaseL hCB)).1 hne)
  -- Helper: checkConfigComplete gives av ≠ 0 and pair-list membership for any block B with card 3 or (card 4 ∧ rem4 > 0) linear with cm!
  have hblock_complete : ∀ B : Block13, (B.card = 3 ∨ (B.card = 4 ∧ rem4 ≠ 0)) →
      (∀ c ∈ cm, bLin (maskOf B) c = true) →
      avMaskOf cm (maskOf B) ≠ 0 ∧
      (∀ c1 c2 : Fin 7, c1.1 < c2.1 →
        pop7 (avMaskOf cm (maskOf B)) ≤ 5 →
        (avMaskOf cm (maskOf B) &&& ((1 <<< c1.1) ||| (1 <<< c2.1))) = 0 →
        (maskOf B, avMaskOf cm (maskOf B), pop7 (avMaskOf cm (maskOf B)), decide (B.card = 4)) ∈
          pairs.getD (pairIdx c1.1 c2.1) []) := by
    intro B hcard hlinB
    have hcm_all : (cm.all fun c => bLin (maskOf B) c) = true := List.all_eq_true.mpr hlinB
    rcases hcard with h3 | ⟨h4, hrem_ne⟩
    · have hok := List.all_eq_true.mp hall3_ok (maskOf B) (mem_allBlocks3_of_card3 B h3)
      rw [if_pos hcm_all] at hok
      rw [Bool.and_eq_true, bne_iff_ne] at hok
      refine ⟨hok.1, fun c1 c2 h12 hle5 h0 => ?_⟩
      have h2 := hok.2; rw [if_pos (Nat.ble_eq.mpr hle5)] at h2
      have hp := List.all_eq_true.mp h2 (c1.1, c2.1) (mem_allPairs7 c1 c2 h12)
      dsimp only at hp
      rw [if_pos h0, List.contains_eq_mem, decide_eq_true_eq] at hp
      have hf : decide (B.card = 4) = false := decide_eq_false (by omega)
      rwa [hf]
    · split_ifs at hc4_ok with hrem0
      · exact absurd hrem0 hrem_ne
      have hok := List.all_eq_true.mp hc4_ok (maskOf B) (mem_cands4Lin_of_card4 cm B h4 hlinB)
      rw [if_pos hcm_all] at hok
      rw [Bool.and_eq_true, bne_iff_ne] at hok
      refine ⟨hok.1, fun c1 c2 h12 hle5 h0 => ?_⟩
      have h2 := hok.2; rw [if_pos (Nat.ble_eq.mpr hle5)] at h2
      have hp := List.all_eq_true.mp h2 (c1.1, c2.1) (mem_allPairs7 c1 c2 h12)
      dsimp only at hp
      rw [if_pos h0, List.contains_eq_mem, decide_eq_true_eq] at hp
      have ht : decide (B.card = 4) = true := decide_eq_true h4
      rwa [ht]
  have hE_card_ok : ∀ B ∈ E, B.card = 3 ∨ (B.card = 4 ∧ rem4 ≠ 0) := fun B hBE => by
    have h3 := (mem_filter.mp (mem_sdiff.mp hBE).1).2
    have h4 := hb4 B (mem_filter.mp (mem_sdiff.mp hBE).1).1
    rcases (by omega : B.card = 3 ∨ B.card = 4) with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, fun hr0 => ?_⟩
      have hpos : 0 < (E.filter fun b => b.card = 4).card := card_pos.mpr ⟨B, mem_filter.mpr ⟨hBE, h⟩⟩
      omega
  have hav_ne : ∀ B ∈ E, (avSet B).Nonempty := fun B hBE => by
    have hne0 := (hblock_complete B (hE_card_ok B hBE) (hE_lin_cm B hBE)).1
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    apply hne0; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.zero_testBit]
    by_cases hk7 : k < 7
    · exact Bool.eq_false_iff.mpr fun ht => by
        have : (⟨k, hk7⟩ : Fin 7) ∈ avSet B := mem_filter.mpr ⟨mem_univ _, ht⟩
        rw [hemp] at this; exact notMem_empty _ this
    · have hlt : avMaskOf cm (maskOf B) < 2 ^ 7 := by
        have hgen : ∀ (l : List ℕ) (init : ℕ), (∀ i ∈ l, i < 7) → init < 2 ^ 7 →
            l.foldl (fun acc i => if (maskOf B &&& cm.getD i 0) == 0 then acc ||| (1 <<< i) else acc) init < 2 ^ 7 := by
          intro l; induction l with
          | nil => intro init _ hi; exact hi
          | cons d td ihd =>
            intro init hlt7 hi; simp only [List.foldl_cons]
            apply ihd _ (fun i hi' => hlt7 i (List.mem_cons_of_mem _ hi'))
            split_ifs
            · have hd7 : d < 7 := hlt7 d (List.mem_cons_self ..)
              have hshl : 1 <<< d < 2 ^ 7 := by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) hd7
              exact Nat.or_lt_two_pow hi hshl
            · exact hi
        exact hgen (List.range 7) 0 (fun i hi => List.mem_range.mp hi) (by omega)
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
  -- Assemble coloring of L3 from a list-coloring of E!
  suffices hEcol : ∃ colE : Block13 → Fin 7,
      (∀ B ∈ E, colE B ∈ avSet B) ∧
      (∀ A ∈ E, ∀ B ∈ E, A ≠ B → (A ∩ B).Nonempty → colE A ≠ colE B) by
    obtain ⟨colE, hEav, hEprop⟩ := hEcol
    refine ⟨fun X => if X.1 ∈ baseC then colB X.1 else colE X.1, fun A B hne hint => ?_⟩
    have hne1 : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
    by_cases hA : A.1 ∈ baseC <;> by_cases hB : B.1 ∈ baseC
    · simp only [hA, hB, ↓reduceIte]; exact hcolB_inj A.1 hA B.1 hB hne1
    · simp only [hA, hB, ↓reduceIte]; exact hav_ok B.1 (mem_sdiff.mpr ⟨B.2, hB⟩) (colE B.1) (hEav B.1 (mem_sdiff.mpr ⟨B.2, hB⟩)) A.1 hA hint
    · simp only [hA, hB, ↓reduceIte]; exact (hav_ok A.1 (mem_sdiff.mpr ⟨A.2, hA⟩) (colE A.1) (hEav A.1 (mem_sdiff.mpr ⟨A.2, hA⟩)) B.1 hB (by rwa [inter_comm])).symm
    · simp only [hA, hB, ↓reduceIte]; exact hEprop A.1 (mem_sdiff.mpr ⟨A.2, hA⟩) B.1 (mem_sdiff.mpr ⟨B.2, hB⟩) hne1 hint
  by_contra hnotE
  obtain ⟨M, hME, hM_ge2, hM_le6, hM_hall, hM_deg, hM_notcol⟩ := exists_min_uncol_core E avSet hav_ne hE_le6 hnotE
  -- Since (M.biUnion avSet).card < M.card ≤ 6, there are at least 2 unused colors c1 < c2!
  have hfree_ge2 : 2 ≤ (Finset.univ \ M.biUnion avSet).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  obtain ⟨cA, hcA, cB, hcB, hcAB⟩ := one_lt_card.mp (by omega : 1 < (Finset.univ \ M.biUnion avSet).card)
  have hex_c12 : ∃ c1 c2 : Fin 7, c1.1 < c2.1 ∧ c1 ∉ M.biUnion avSet ∧ c2 ∉ M.biUnion avSet := by
    rcases (by omega : cA.1 < cB.1 ∨ cB.1 < cA.1) with hlt | hlt
    · exact ⟨cA, cB, hlt, (mem_sdiff.mp hcA).2, (mem_sdiff.mp hcB).2⟩
    · exact ⟨cB, cA, hlt, (mem_sdiff.mp hcB).2, (mem_sdiff.mp hcA).2⟩
  obtain ⟨c1, c2, hc12, hc1_not, hc2_not⟩ := hex_c12
  -- Canonicalize V_out on M using exists_canon_vout_perm!
  obtain ⟨τ, hτfix, hτcanon⟩ := exists_canon_vout_perm cm v0 hv0 hcm_lt M
  -- Check that pairIdx c1 c2 < 21 so sub := pairs.getD (pairIdx c1 c2) [] is in pairs!
  have hpidx_lt : pairIdx c1.1 c2.1 < 21 := by
    have h1 : c1.1 < 7 := c1.2; have h2 : c2.1 < 7 := c2.2
    have hlt12 : c1.1 < c2.1 := hc12
    revert hlt12 h1 h2; generalize c1.1 = a; generalize c2.1 = b; intro hab ha hb
    interval_cases a <;> simp only [pairIdx] <;> omega
  let sub := pairs.getD (pairIdx c1.1 c2.1) []
  have hsub_mem : sub ∈ pairs := by
    dsimp only [sub]; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
  have hsub_sorted : isSortedByKey v0 sub = true := List.all_eq_true.mp hpairs_sorted_b sub hsub_mem
  have hsub_ok : checkPairGo v0 rem4 7 [] sub 0 v0 0 = true := List.all_eq_true.mp hpairs_ok sub hsub_mem
  -- For any B ∈ M, τ fixes every vertex < v0, hence preserves intersection with every m ∈ cm (hence bLin and avMaskOf)!
  have hτ_cm_and : ∀ (B : Block13) (m : ℕ), m < 1 <<< v0 → (maskOf (B.image τ) &&& m) = (maskOf B &&& m) := by
    intro B m hm; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hkv : k < v0
    · rw [maskOf_testBit, maskOf_testBit]
      have hiff : (∃ h : k < 13, (⟨k, h⟩ : Fin 13) ∈ B.image τ) ↔ (∃ h : k < 13, (⟨k, h⟩ : Fin 13) ∈ B) := by
        constructor
        · rintro ⟨h13, hB⟩; obtain ⟨y, hy, hye⟩ := mem_image.mp hB
          have hyk : y = ⟨k, h13⟩ := by apply τ.injective; rw [hye, hτfix ⟨k, h13⟩ hkv]
          exact ⟨h13, hyk ▸ hy⟩
        · rintro ⟨h13, hB⟩; exact ⟨h13, mem_image.mpr ⟨⟨k, h13⟩, hB, hτfix ⟨k, h13⟩ hkv⟩⟩
      rw [decide_eq_decide.mpr hiff]
    · rw [Nat.shiftLeft_eq, one_mul] at hm
      have h0 : m.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h0, Bool.and_false, Bool.and_false]
  have hτ_av : ∀ B : Block13, avMaskOf cm (maskOf (B.image τ)) = avMaskOf cm (maskOf B) := fun B => by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk7 : k < 7
    · have h1 := avMaskOf_testBit cm (maskOf (B.image τ)) ⟨k, hk7⟩
      have h2 := avMaskOf_testBit cm (maskOf B) ⟨k, hk7⟩
      dsimp only at h1 h2; rw [h1, h2]
      by_cases hklen : k < cm.length
      · have hmem : cm.getD k 0 ∈ cm := by rw [List.getD_eq_getElem _ _ hklen]; exact List.getElem_mem hklen
        rw [hτ_cm_and B _ (hcm_lt _ hmem)]
      · rw [List.getD_eq_default _ _ (by omega)]; simp
    · have h0 : ∀ m, (avMaskOf cm m).testBit k = false := fun m => by
        have hlt : avMaskOf cm m < 2 ^ 7 := by
          have hgen : ∀ (l : List ℕ) (init : ℕ), (∀ i ∈ l, i < 7) → init < 2 ^ 7 →
              l.foldl (fun acc i => if (m &&& cm.getD i 0) == 0 then acc ||| (1 <<< i) else acc) init < 2 ^ 7 := by
            intro l; induction l with
            | nil => intro init _ hi; exact hi
            | cons d td ihd =>
              intro init hlt7 hi; simp only [List.foldl_cons]
              apply ihd _ (fun i hi' => hlt7 i (List.mem_cons_of_mem _ hi'))
              split_ifs
              · have hd7 : d < 7 := hlt7 d (List.mem_cons_self ..)
                have hshl : 1 <<< d < 2 ^ 7 := by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) hd7
                exact Nat.or_lt_two_pow hi hshl
              · exact hi
          exact hgen (List.range 7) 0 (fun i hi => List.mem_range.mp hi) (by omega)
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h0, h0]
  have hM_in_sub : ∀ B ∈ M,
      let m := maskOf (B.image τ)
      (m, avMaskOf cm m, pop7 (avMaskOf cm m), decide (B.card = 4)) ∈ sub := by
    intro B hBM
    have hlinB' : ∀ c ∈ cm, bLin (maskOf (B.image τ)) c = true := fun c hc => by
      unfold bLin; rw [hτ_cm_and B c (hcm_lt c hc)]; exact hE_lin_cm B (hME hBM) c hc
    have hcardB' : (B.image τ).card = 3 ∨ ((B.image τ).card = 4 ∧ rem4 ≠ 0) := by
      rw [card_image_of_injective _ τ.injective]; exact hE_card_ok B (hME hBM)
    have hpop_le5 : pop7 (avMaskOf cm (maskOf (B.image τ))) ≤ 5 := by
      rw [hτ_av B, pop7_eq_card_filter]
      have hsub_u : avSet B ⊆ M.biUnion avSet := fun c hc => mem_biUnion.mpr ⟨B, hBM, hc⟩
      have hle_u := card_le_card hsub_u; have hMle6 : M.card ≤ 6 := (card_le_card hME).trans hE_le6; have hMav := hM_hall; dsimp only [avSet] at hle_u hMav; omega
    have h0_12 : (avMaskOf cm (maskOf (B.image τ)) &&& ((1 <<< c1.1) ||| (1 <<< c2.1))) = 0 := by
      rw [hτ_av B]; apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.testBit_or, testBit_one_shl, testBit_one_shl, Nat.zero_testBit]
      by_cases h1 : c1.1 = k
      · subst h1
        have hf : (avMaskOf cm (maskOf B)).testBit c1.1 = false := Bool.eq_false_iff.mpr fun ht =>
          hc1_not (mem_biUnion.mpr ⟨B, hBM, mem_filter.mpr ⟨mem_univ _, ht⟩⟩)
        rw [hf, Bool.false_and]
      · by_cases h2 : c2.1 = k
        · subst h2
          have hf : (avMaskOf cm (maskOf B)).testBit c2.1 = false := Bool.eq_false_iff.mpr fun ht =>
            hc2_not (mem_biUnion.mpr ⟨B, hBM, mem_filter.mpr ⟨mem_univ _, ht⟩⟩)
          rw [hf, Bool.false_and]
        · simp [h1, h2]
    have hmem := (hblock_complete (B.image τ) hcardB' hlinB').2 c1 c2 hc12 hpop_le5 h0_12
    rwa [card_image_of_injective _ τ.injective] at hmem
  -- Now build remM and apply checkPairGo_sound!
  let itemOf (B : Block13) : ℕ × ℕ × ℕ × Bool :=
    let m := maskOf (B.image τ)
    (m, avMaskOf cm m, pop7 (avMaskOf cm m), decide (B.card = 4))
  let remM := sub.filter fun x => decide (x ∈ M.image itemOf)
  have hcanon_remM : isStepCanon v0 v0 remM := hτcanon sub hsub_sorted hM_in_sub
  have hremM_sub : remM.Sublist sub := List.filter_sublist
  have hremM_mem : ∀ x, x ∈ remM ↔ x ∈ M.image itemOf := fun x => by
    simp only [remM, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro hx; obtain ⟨B, hBM, rfl⟩ := mem_image.mp hx; exact ⟨hM_in_sub B hBM, hx⟩
  have hremM_pw : remM.Pairwise (fun a b => candKey v0 a < candKey v0 b) :=
    (pairwise_candKey_of_isSorted v0 sub hsub_sorted).filter _
  have hremM_nd : remM.Nodup := hremM_pw.imp fun h heq => by rw [heq] at h; exact lt_irrefl _ h
  have hremM_nd_fst : (remM.map Prod.fst).Nodup := by
    rw [List.nodup_map_iff_inj_on hremM_nd]
    intro x hx y hy hxy
    obtain ⟨A, _, rfl⟩ := mem_image.mp ((hremM_mem x).mp hx)
    obtain ⟨B, _, rfl⟩ := mem_image.mp ((hremM_mem y).mp hy)
    dsimp only [itemOf] at hxy ⊢
    have hAB : A = B := by
      have h1 : A.image τ = B.image τ := maskOf_inj hxy
      ext z; have := congrArg (fun S => τ z ∈ S) h1; simpa [mem_image] using this
    subst hAB; rfl
  have hitem_inj : Function.Injective itemOf := fun A B h => by
    have h1 : A.image τ = B.image τ := maskOf_inj (congrArg Prod.fst h)
    ext z; have := congrArg (fun S => τ z ∈ S) h1; simpa [mem_image] using this
  have hremM_len : remM.length = M.card := by
    have h1 := List.toFinset_card_of_nodup hremM_nd
    have hto : remM.toFinset = M.image itemOf := by ext x; rw [List.mem_toFinset, hremM_mem]
    rw [hto, card_image_of_injective _ hitem_inj] at h1; exact h1.symm
  -- Check listN4 remM ≤ rem4!
  have hremM_n4 : listN4 remM ≤ rem4 := by
    have hsum : ∀ l : List (ℕ × ℕ × ℕ × Bool), l.Nodup → listN4 l = (l.toFinset.filter fun x => x.2.2.2 = true).card := by
      intro l; induction l with
      | nil => intro _; simp [listN4]
      | cons a tl ih =>
        intro hnd; obtain ⟨hnot, hndt⟩ := List.nodup_cons.mp hnd
        simp only [listN4, List.toFinset_cons, filter_insert]
        have hnot' : a ∉ tl.toFinset.filter fun x => x.2.2.2 = true := fun h => hnot (List.mem_toFinset.mp (mem_filter.mp h).1)
        by_cases ha : a.2.2.2 = true
        · rw [if_pos ha, if_pos ha, card_insert_of_notMem hnot', ih hndt]; omega
        · rw [if_neg ha, if_neg ha, ih hndt]; omega
    rw [hsum remM hremM_nd]
    have hto : remM.toFinset.filter (fun x => x.2.2.2 = true) = (M.filter fun B => B.card = 4).image itemOf := by
      ext x; simp only [mem_filter, List.mem_toFinset, hremM_mem, mem_image]
      constructor
      · rintro ⟨⟨B, hBM, rfl⟩, h4⟩; exact ⟨B, ⟨hBM, of_decide_eq_true h4⟩, rfl⟩
      · rintro ⟨B, ⟨hBM, h4⟩, rfl⟩; exact ⟨⟨B, hBM, rfl⟩, decide_eq_true h4⟩
    rw [hto, card_image_of_injective _ hitem_inj]
    exact (card_le_card fun B hB => mem_filter.mpr ⟨hME (mem_filter.mp hB).1, (mem_filter.mp hB).2⟩).trans hE_n4
  -- Check pop7 (listOrAv remM) < remM.length!
  have hremM_or : pop7 (listOrAv remM) = (M.biUnion avSet).card := by
    rw [pop7_eq_card_filter]; congr 1; ext c
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, avSet]
    have htb : ∀ l : List (ℕ × ℕ × ℕ × Bool), (listOrAv l).testBit c.1 = true ↔ ∃ x ∈ l, x.2.1.testBit c.1 = true := by
      intro l; induction l with
      | nil => simp [listOrAv]
      | cons a tl ih => simp only [listOrAv, Nat.testBit_or, Bool.or_eq_true, List.mem_cons, ih]; exact ⟨by rintro (h | ⟨x, hx, h⟩); exact ⟨a, Or.inl rfl, h⟩; exact ⟨x, Or.inr hx, h⟩, by rintro ⟨x, rfl | hx, h⟩; exact Or.inl h; exact Or.inr ⟨x, hx, h⟩⟩
    rw [htb]
    constructor
    · rintro ⟨x, hx, hxt⟩
      obtain ⟨B, hBM, rfl⟩ := mem_image.mp ((hremM_mem x).mp hx)
      dsimp only [itemOf] at hxt; rw [hτ_av B] at hxt
      exact ⟨B, hBM, hxt⟩
    · rintro ⟨B, hBM, hBt⟩
      exact ⟨itemOf B, (hremM_mem _).mpr (mem_image.mpr ⟨B, hBM, rfl⟩), by dsimp only [itemOf]; rwa [hτ_av B]⟩
  -- Pairwise linearity on remM!
  have hremM_lin : ∀ x ∈ remM, ∀ y ∈ remM, x.1 ≠ y.1 → bLin x.1 y.1 = true := by
    intro x hx y hy hxy
    obtain ⟨A, hAM, rfl⟩ := mem_image.mp ((hremM_mem x).mp hx)
    obtain ⟨B, hBM, rfl⟩ := mem_image.mp ((hremM_mem y).mp hy)
    have hAB : A ≠ B := fun h => hxy (by subst h; rfl)
    apply maskOf_bLin
    rw [← image_inter _ _ τ.injective, card_image_of_injective _ τ.injective]
    exact hlin A (mem_filter.mp (mem_sdiff.mp (hME hAM)).1).1 B (mem_filter.mp (mem_sdiff.mp (hME hBM)).1).1 hAB
  -- Degree condition on remM: ∀ x ∈ remM, x.2.2.1 ≤ countHits x.1 remM!
  have hremM_deg : ∀ x ∈ remM, x.2.2.1 ≤ countHits x.1 remM := by
    intro x hx
    obtain ⟨B, hBM, rfl⟩ := mem_image.mp ((hremM_mem x).mp hx)
    have hcnt : ∀ l : List (ℕ × ℕ × ℕ × Bool), l.Nodup →
        countHits (itemOf B).1 l = (l.toFinset.filter fun y => y.1 ≠ (itemOf B).1 ∧ bHit1 (itemOf B).1 y.1 = true).card := by
      intro l; induction l with
      | nil => intro _; simp [countHits]
      | cons y tl ih =>
        intro hnd; obtain ⟨hnot, hndt⟩ := List.nodup_cons.mp hnd
        simp only [countHits, List.toFinset_cons, filter_insert, Bool.and_eq_true, bne_iff_ne]
        have hnot' : y ∉ tl.toFinset.filter fun z => z.1 ≠ (itemOf B).1 ∧ bHit1 (itemOf B).1 z.1 = true :=
          fun h => hnot (List.mem_toFinset.mp (mem_filter.mp h).1)
        by_cases hy : y.1 ≠ (itemOf B).1 ∧ bHit1 (itemOf B).1 y.1 = true
        · rw [if_pos hy, if_pos hy, card_insert_of_notMem hnot', ih hndt]; omega
        · rw [if_neg hy, if_neg hy, ih hndt]; omega
    rw [hcnt remM hremM_nd]
    have hto : remM.toFinset.filter (fun y => y.1 ≠ (itemOf B).1 ∧ bHit1 (itemOf B).1 y.1 = true) =
        (M.filter fun B' => B' ≠ B ∧ (B ∩ B').Nonempty).image itemOf := by
      ext y; simp only [mem_filter, List.mem_toFinset, hremM_mem, mem_image]
      constructor
      · rintro ⟨⟨B', hB'M, rfl⟩, hne, hhit⟩
        have hB'ne : B' ≠ B := fun h => hne (by subst h; rfl)
        have hlinBB' : ((B.image τ) ∩ (B'.image τ)).card ≤ 1 := by
          rw [← image_inter _ _ τ.injective, card_image_of_injective _ τ.injective]
          exact hlin B (mem_filter.mp (mem_sdiff.mp (hME hBM)).1).1 B' (mem_filter.mp (mem_sdiff.mp (hME hB'M)).1).1 hB'ne.symm
        have hint' := (maskOf_bHit1_of_lin hlinBB').mp hhit
        rw [← image_inter _ _ τ.injective] at hint'
        obtain ⟨_, hm⟩ := hint'; obtain ⟨z, hz, _⟩ := mem_image.mp hm
        exact ⟨B', ⟨hB'M, hB'ne, ⟨z, hz⟩⟩, rfl⟩
      · rintro ⟨B', ⟨hB'M, hB'ne, hint⟩, rfl⟩
        refine ⟨⟨B', hB'M, rfl⟩, fun h => hB'ne (by
          have h1 : B'.image τ = B.image τ := maskOf_inj h
          ext z; have := congrArg (fun S => τ z ∈ S) h1; simpa [mem_image] using this), ?_⟩
        have hlinBB' : ((B.image τ) ∩ (B'.image τ)).card ≤ 1 := by
          rw [← image_inter _ _ τ.injective, card_image_of_injective _ τ.injective]
          exact hlin B (mem_filter.mp (mem_sdiff.mp (hME hBM)).1).1 B' (mem_filter.mp (mem_sdiff.mp (hME hB'M)).1).1 hB'ne.symm
        apply (maskOf_bHit1_of_lin hlinBB').mpr
        rw [← image_inter _ _ τ.injective]
        obtain ⟨z, hz⟩ := hint; exact ⟨τ z, mem_image.mpr ⟨z, hz, rfl⟩⟩
    rw [hto, card_image_of_injective _ hitem_inj]
    dsimp only [itemOf]; rw [hτ_av B, pop7_eq_card_filter]
    exact hM_deg B hBM
  -- Run checkPairGo_sound + canColor7Aux_sound to get a valid list-coloring of M!
  obtain ⟨Mperm, hMperm_mem, hMperm_nd, hMperm_col⟩ :=
    checkPairGo_sound v0 rem4 7 [] sub remM 0 v0 0
      (by omega) hsub_ok hremM_sub hremM_nd_fst rfl rfl
      (by simp [hremM_len]; omega) (by simp [hremM_len]; omega)
      (by simp [listN4]; exact hremM_n4)
      (by simp only [listOrAv, Nat.zero_or, List.length_nil, zero_add, hremM_or, hremM_len]; exact hM_hall)
      (by simpa using hremM_lin) (by simpa using hremM_deg) hcanon_remM
  obtain ⟨colM, hcolM_av, _, hcolM_prop⟩ :=
    canColor7Aux_sound Mperm [] hMperm_col (fun _ _ _ h => absurd h List.not_mem_nil) hMperm_nd
  apply hM_notcol
  refine ⟨fun B => colM (maskOf (B.image τ)), ?_, ?_⟩
  · intro B hBM
    have hxm : itemOf B ∈ Mperm := (hMperm_mem _).mpr (by simpa [hremM_mem] using mem_image.mpr ⟨B, hBM, rfl⟩)
    have htb := hcolM_av (itemOf B) hxm
    dsimp only [itemOf] at htb; rw [hτ_av B] at htb
    exact mem_filter.mpr ⟨mem_univ _, htb⟩
  · intro A hAM B hBM hne hint
    have hxA : itemOf A ∈ Mperm := (hMperm_mem _).mpr (by simpa [hremM_mem] using mem_image.mpr ⟨A, hAM, rfl⟩)
    have hxB : itemOf B ∈ Mperm := (hMperm_mem _).mpr (by simpa [hremM_mem] using mem_image.mpr ⟨B, hBM, rfl⟩)
    have hmne : (itemOf A).1 ≠ (itemOf B).1 := fun h => hne (by
      have h1 : A.image τ = B.image τ := maskOf_inj h
      ext z; have := congrArg (fun S => τ z ∈ S) h1; simpa [mem_image] using this)
    have hmand : ((itemOf A).1 &&& (itemOf B).1) ≠ 0 := fun h0 => by
      have hd : Disjoint (A.image τ) (B.image τ) := (maskOf_and_eq_zero_iff _ _).mp h0
      obtain ⟨z, hz⟩ := hint
      exact disjoint_left.mp hd (mem_image.mpr ⟨z, (mem_inter.mp hz).1, rfl⟩) (mem_image.mpr ⟨z, (mem_inter.mp hz).2, rfl⟩)
    exact hcolM_prop (itemOf A) hxA (itemOf B) hxB hmne hmand





private def allBlocks3Lit : List ℕ := [7, 11, 19, 35, 67, 131, 259, 515, 1027, 2051, 4099, 13, 21, 37, 69, 133, 261, 517, 1029, 2053, 4101, 25, 41, 73, 137, 265, 521, 1033, 2057, 4105, 49, 81, 145, 273, 529, 1041, 2065, 4113, 97, 161, 289, 545, 1057, 2081, 4129, 193, 321, 577, 1089, 2113, 4161, 385, 641, 1153, 2177, 4225, 769, 1281, 2305, 4353, 1537, 2561, 4609, 3073, 5121, 6145, 14, 22, 38, 70, 134, 262, 518, 1030, 2054, 4102, 26, 42, 74, 138, 266, 522, 1034, 2058, 4106, 50, 82, 146, 274, 530, 1042, 2066, 4114, 98, 162, 290, 546, 1058, 2082, 4130, 194, 322, 578, 1090, 2114, 4162, 386, 642, 1154, 2178, 4226, 770, 1282, 2306, 4354, 1538, 2562, 4610, 3074, 5122, 6146, 28, 44, 76, 140, 268, 524, 1036, 2060, 4108, 52, 84, 148, 276, 532, 1044, 2068, 4116, 100, 164, 292, 548, 1060, 2084, 4132, 196, 324, 580, 1092, 2116, 4164, 388, 644, 1156, 2180, 4228, 772, 1284, 2308, 4356, 1540, 2564, 4612, 3076, 5124, 6148, 56, 88, 152, 280, 536, 1048, 2072, 4120, 104, 168, 296, 552, 1064, 2088, 4136, 200, 328, 584, 1096, 2120, 4168, 392, 648, 1160, 2184, 4232, 776, 1288, 2312, 4360, 1544, 2568, 4616, 3080, 5128, 6152, 112, 176, 304, 560, 1072, 2096, 4144, 208, 336, 592, 1104, 2128, 4176, 400, 656, 1168, 2192, 4240, 784, 1296, 2320, 4368, 1552, 2576, 4624, 3088, 5136, 6160, 224, 352, 608, 1120, 2144, 4192, 416, 672, 1184, 2208, 4256, 800, 1312, 2336, 4384, 1568, 2592, 4640, 3104, 5152, 6176, 448, 704, 1216, 2240, 4288, 832, 1344, 2368, 4416, 1600, 2624, 4672, 3136, 5184, 6208, 896, 1408, 2432, 4480, 1664, 2688, 4736, 3200, 5248, 6272, 1792, 2816, 4864, 3328, 5376, 6400, 3584, 5632, 6656, 7168]
set_option maxRecDepth 2000 in
private lemma allBlocks3_eq : allBlocks3 = allBlocks3Lit := by decide

private def cmasks_fano2 : List ℕ := [139, 22, 44, 88, 305, 98, 69]
private def pairs_fano2 : List (List (ℕ × ℕ × ℕ × Bool)) := [
  [(388, 40, 2, false), (900, 40, 2, true), (1412, 40, 2, true), (2436, 40, 2, true), (4484, 40, 2, true), (644, 56, 3, false), (1156, 56, 3, false), (2180, 56, 3, false), (4228, 56, 3, false), (656, 100, 3, false), (1168, 100, 3, false), (2192, 100, 3, false), (4240, 100, 3, false), (770, 76, 3, false), (1282, 76, 3, false), (2306, 76, 3, false), (4354, 76, 3, false), (1668, 56, 3, true), (2692, 56, 3, true), (3204, 56, 3, true), (4740, 56, 3, true), (5252, 56, 3, true), (6276, 56, 3, true), (1680, 100, 3, true), (2704, 100, 3, true), (3216, 100, 3, true), (4752, 100, 3, true), (5264, 100, 3, true), (6288, 100, 3, true), (1794, 76, 3, true), (2818, 76, 3, true), (3330, 76, 3, true), (4866, 76, 3, true), (5378, 76, 3, true), (6402, 76, 3, true), (1538, 92, 4, false), (2562, 92, 4, false), (3074, 92, 4, false), (4610, 92, 4, false), (5122, 92, 4, false), (6146, 92, 4, false), (3586, 92, 4, true), (5634, 92, 4, true), (6658, 92, 4, true), (7170, 92, 4, true)],
  [(388, 40, 2, false), (900, 40, 2, true), (1412, 40, 2, true), (2436, 40, 2, true), (4484, 40, 2, true), (644, 56, 3, false), (1156, 56, 3, false), (2180, 56, 3, false), (4228, 56, 3, false), (672, 74, 3, false), (1184, 74, 3, false), (2208, 74, 3, false), (4256, 74, 3, false), (776, 98, 3, false), (1288, 98, 3, false), (2312, 98, 3, false), (4360, 98, 3, false), (1668, 56, 3, true), (2692, 56, 3, true), (3204, 56, 3, true), (4740, 56, 3, true), (5252, 56, 3, true), (6276, 56, 3, true), (1696, 74, 3, true), (2720, 74, 3, true), (3232, 74, 3, true), (4768, 74, 3, true), (5280, 74, 3, true), (6304, 74, 3, true), (1800, 98, 3, true), (2824, 98, 3, true), (3336, 98, 3, true), (4872, 98, 3, true), (5384, 98, 3, true), (6408, 98, 3, true), (1544, 114, 4, false), (2568, 114, 4, false), (3080, 114, 4, false), (4616, 114, 4, false), (5128, 114, 4, false), (6152, 114, 4, false), (3592, 114, 4, true), (5640, 114, 4, true), (6664, 114, 4, true), (7176, 114, 4, true)],
  [(448, 6, 2, false), (960, 6, 2, true), (1472, 6, 2, true), (2496, 6, 2, true), (4544, 6, 2, true), (656, 100, 3, false), (1168, 100, 3, false), (2192, 100, 3, false), (4240, 100, 3, false), (704, 22, 3, false), (1216, 22, 3, false), (2240, 22, 3, false), (4288, 22, 3, false), (776, 98, 3, false), (1288, 98, 3, false), (2312, 98, 3, false), (4360, 98, 3, false), (1680, 100, 3, true), (2704, 100, 3, true), (3216, 100, 3, true), (4752, 100, 3, true), (5264, 100, 3, true), (6288, 100, 3, true), (1728, 22, 3, true), (2752, 22, 3, true), (3264, 22, 3, true), (4800, 22, 3, true), (5312, 22, 3, true), (6336, 22, 3, true), (1800, 98, 3, true), (2824, 98, 3, true), (3336, 98, 3, true), (4872, 98, 3, true), (5384, 98, 3, true), (6408, 98, 3, true), (1544, 114, 4, false), (2568, 114, 4, false), (3080, 114, 4, false), (4616, 114, 4, false), (5128, 114, 4, false), (6152, 114, 4, false), (3592, 114, 4, true), (5640, 114, 4, true), (6664, 114, 4, true), (7176, 114, 4, true)],
  [(388, 40, 2, false), (448, 6, 2, false), (900, 40, 2, true), (1412, 40, 2, true), (2436, 40, 2, true), (4484, 40, 2, true), (960, 6, 2, true), (1472, 6, 2, true), (2496, 6, 2, true), (4544, 6, 2, true), (656, 100, 3, false), (1168, 100, 3, false), (2192, 100, 3, false), (4240, 100, 3, false), (672, 74, 3, false), (1184, 74, 3, false), (2208, 74, 3, false), (4256, 74, 3, false), (770, 76, 3, false), (1282, 76, 3, false), (2306, 76, 3, false), (4354, 76, 3, false), (776, 98, 3, false), (1288, 98, 3, false), (2312, 98, 3, false), (4360, 98, 3, false), (1680, 100, 3, true), (2704, 100, 3, true), (3216, 100, 3, true), (4752, 100, 3, true), (5264, 100, 3, true), (6288, 100, 3, true), (1696, 74, 3, true), (2720, 74, 3, true), (3232, 74, 3, true), (4768, 74, 3, true), (5280, 74, 3, true), (6304, 74, 3, true), (1794, 76, 3, true), (2818, 76, 3, true), (3330, 76, 3, true), (4866, 76, 3, true), (5378, 76, 3, true), (6402, 76, 3, true), (1800, 98, 3, true), (2824, 98, 3, true), (3336, 98, 3, true), (4872, 98, 3, true), (5384, 98, 3, true), (6408, 98, 3, true), (1537, 46, 4, false), (2561, 46, 4, false), (3073, 46, 4, false), (4609, 46, 4, false), (5121, 46, 4, false), (6145, 46, 4, false), (3585, 46, 4, true), (5633, 46, 4, true), (6657, 46, 4, true), (7169, 46, 4, true), (896, 110, 5, false), (1408, 110, 5, false), (2432, 110, 5, false), (4480, 110, 5, false), (1920, 110, 5, true), (2944, 110, 5, true), (3456, 110, 5, true), (4992, 110, 5, true), (5504, 110, 5, true), (6528, 110, 5, true)],
  [(448, 6, 2, false), (960, 6, 2, true), (1472, 6, 2, true), (2496, 6, 2, true), (4544, 6, 2, true), (672, 74, 3, false), (1184, 74, 3, false), (2208, 74, 3, false), (4256, 74, 3, false), (704, 22, 3, false), (1216, 22, 3, false), (2240, 22, 3, false), (4288, 22, 3, false), (770, 76, 3, false), (1282, 76, 3, false), (2306, 76, 3, false), (4354, 76, 3, false), (1696, 74, 3, true), (2720, 74, 3, true), (3232, 74, 3, true), (4768, 74, 3, true), (5280, 74, 3, true), (6304, 74, 3, true), (1728, 22, 3, true), (2752, 22, 3, true), (3264, 22, 3, true), (4800, 22, 3, true), (5312, 22, 3, true), (6336, 22, 3, true), (1794, 76, 3, true), (2818, 76, 3, true), (3330, 76, 3, true), (4866, 76, 3, true), (5378, 76, 3, true), (6402, 76, 3, true), (1538, 92, 4, false), (2562, 92, 4, false), (3074, 92, 4, false), (4610, 92, 4, false), (5122, 92, 4, false), (6146, 92, 4, false), (3586, 92, 4, true), (5634, 92, 4, true), (6658, 92, 4, true), (7170, 92, 4, true)],
  [(388, 40, 2, false), (448, 6, 2, false), (900, 40, 2, true), (1412, 40, 2, true), (2436, 40, 2, true), (4484, 40, 2, true), (960, 6, 2, true), (1472, 6, 2, true), (2496, 6, 2, true), (4544, 6, 2, true), (644, 56, 3, false), (1156, 56, 3, false), (2180, 56, 3, false), (4228, 56, 3, false), (704, 22, 3, false), (1216, 22, 3, false), (2240, 22, 3, false), (4288, 22, 3, false), (1668, 56, 3, true), (2692, 56, 3, true), (3204, 56, 3, true), (4740, 56, 3, true), (5252, 56, 3, true), (6276, 56, 3, true), (1728, 22, 3, true), (2752, 22, 3, true), (3264, 22, 3, true), (4800, 22, 3, true), (5312, 22, 3, true), (6336, 22, 3, true), (1537, 46, 4, false), (2561, 46, 4, false), (3073, 46, 4, false), (4609, 46, 4, false), (5121, 46, 4, false), (6145, 46, 4, false), (3585, 46, 4, true), (5633, 46, 4, true), (6657, 46, 4, true), (7169, 46, 4, true)],
  [(388, 40, 2, false), (900, 40, 2, true), (1412, 40, 2, true), (2436, 40, 2, true), (4484, 40, 2, true), (644, 56, 3, false), (1156, 56, 3, false), (2180, 56, 3, false), (4228, 56, 3, false), (772, 41, 3, false), (1284, 41, 3, false), (2308, 41, 3, false), (4356, 41, 3, false), (1668, 56, 3, true), (2692, 56, 3, true), (3204, 56, 3, true), (4740, 56, 3, true), (5252, 56, 3, true), (6276, 56, 3, true), (1796, 41, 3, true), (2820, 41, 3, true), (3332, 41, 3, true), (4868, 41, 3, true), (5380, 41, 3, true), (6404, 41, 3, true), (1540, 57, 4, false), (2564, 57, 4, false), (3076, 57, 4, false), (4612, 57, 4, false), (5124, 57, 4, false), (6148, 57, 4, false), (3588, 57, 4, true), (5636, 57, 4, true), (6660, 57, 4, true), (7172, 57, 4, true)],
  [(656, 100, 3, false), (1168, 100, 3, false), (2192, 100, 3, false), (4240, 100, 3, false), (1680, 100, 3, true), (2704, 100, 3, true), (3216, 100, 3, true), (4752, 100, 3, true), (5264, 100, 3, true), (6288, 100, 3, true), (1552, 101, 4, false), (2576, 101, 4, false), (3088, 101, 4, false), (4624, 101, 4, false), (5136, 101, 4, false), (6160, 101, 4, false), (3600, 101, 4, true), (5648, 101, 4, true), (6672, 101, 4, true), (7184, 101, 4, true)],
  [(388, 40, 2, false), (900, 40, 2, true), (1412, 40, 2, true), (2436, 40, 2, true), (4484, 40, 2, true), (656, 100, 3, false), (1168, 100, 3, false), (2192, 100, 3, false), (4240, 100, 3, false), (770, 76, 3, false), (1282, 76, 3, false), (2306, 76, 3, false), (4354, 76, 3, false), (772, 41, 3, false), (1284, 41, 3, false), (2308, 41, 3, false), (4356, 41, 3, false), (1680, 100, 3, true), (2704, 100, 3, true), (3216, 100, 3, true), (4752, 100, 3, true), (5264, 100, 3, true), (6288, 100, 3, true), (1794, 76, 3, true), (2818, 76, 3, true), (3330, 76, 3, true), (4866, 76, 3, true), (5378, 76, 3, true), (6402, 76, 3, true), (1796, 41, 3, true), (2820, 41, 3, true), (3332, 41, 3, true), (4868, 41, 3, true), (5380, 41, 3, true), (6404, 41, 3, true), (1552, 101, 4, false), (2576, 101, 4, false), (3088, 101, 4, false), (4624, 101, 4, false), (5136, 101, 4, false), (6160, 101, 4, false), (3600, 101, 4, true), (5648, 101, 4, true), (6672, 101, 4, true), (7184, 101, 4, true)],
  [(770, 76, 3, false), (1282, 76, 3, false), (2306, 76, 3, false), (4354, 76, 3, false), (1794, 76, 3, true), (2818, 76, 3, true), (3330, 76, 3, true), (4866, 76, 3, true), (5378, 76, 3, true), (6402, 76, 3, true), (1538, 92, 4, false), (2562, 92, 4, false), (3074, 92, 4, false), (4610, 92, 4, false), (5122, 92, 4, false), (6146, 92, 4, false), (3586, 92, 4, true), (5634, 92, 4, true), (6658, 92, 4, true), (7170, 92, 4, true)],
  [(388, 40, 2, false), (900, 40, 2, true), (1412, 40, 2, true), (2436, 40, 2, true), (4484, 40, 2, true), (644, 56, 3, false), (1156, 56, 3, false), (2180, 56, 3, false), (4228, 56, 3, false), (772, 41, 3, false), (1284, 41, 3, false), (2308, 41, 3, false), (4356, 41, 3, false), (1668, 56, 3, true), (2692, 56, 3, true), (3204, 56, 3, true), (4740, 56, 3, true), (5252, 56, 3, true), (6276, 56, 3, true), (1796, 41, 3, true), (2820, 41, 3, true), (3332, 41, 3, true), (4868, 41, 3, true), (5380, 41, 3, true), (6404, 41, 3, true), (1540, 57, 4, false), (2564, 57, 4, false), (3076, 57, 4, false), (4612, 57, 4, false), (5124, 57, 4, false), (6148, 57, 4, false), (3588, 57, 4, true), (5636, 57, 4, true), (6660, 57, 4, true), (7172, 57, 4, true)],
  [(776, 98, 3, false), (1288, 98, 3, false), (2312, 98, 3, false), (4360, 98, 3, false), (1800, 98, 3, true), (2824, 98, 3, true), (3336, 98, 3, true), (4872, 98, 3, true), (5384, 98, 3, true), (6408, 98, 3, true), (1544, 114, 4, false), (2568, 114, 4, false), (3080, 114, 4, false), (4616, 114, 4, false), (5128, 114, 4, false), (6152, 114, 4, false), (3592, 114, 4, true), (5640, 114, 4, true), (6664, 114, 4, true), (7176, 114, 4, true)],
  [(388, 40, 2, false), (900, 40, 2, true), (1412, 40, 2, true), (2436, 40, 2, true), (4484, 40, 2, true), (672, 74, 3, false), (1184, 74, 3, false), (2208, 74, 3, false), (4256, 74, 3, false), (772, 41, 3, false), (1284, 41, 3, false), (2308, 41, 3, false), (4356, 41, 3, false), (776, 98, 3, false), (1288, 98, 3, false), (2312, 98, 3, false), (4360, 98, 3, false), (1696, 74, 3, true), (2720, 74, 3, true), (3232, 74, 3, true), (4768, 74, 3, true), (5280, 74, 3, true), (6304, 74, 3, true), (1796, 41, 3, true), (2820, 41, 3, true), (3332, 41, 3, true), (4868, 41, 3, true), (5380, 41, 3, true), (6404, 41, 3, true), (1800, 98, 3, true), (2824, 98, 3, true), (3336, 98, 3, true), (4872, 98, 3, true), (5384, 98, 3, true), (6408, 98, 3, true), (1568, 75, 4, false), (2592, 75, 4, false), (3104, 75, 4, false), (4640, 75, 4, false), (5152, 75, 4, false), (6176, 75, 4, false), (3616, 75, 4, true), (5664, 75, 4, true), (6688, 75, 4, true), (7200, 75, 4, true)],
  [(672, 74, 3, false), (1184, 74, 3, false), (2208, 74, 3, false), (4256, 74, 3, false), (1696, 74, 3, true), (2720, 74, 3, true), (3232, 74, 3, true), (4768, 74, 3, true), (5280, 74, 3, true), (6304, 74, 3, true), (1568, 75, 4, false), (2592, 75, 4, false), (3104, 75, 4, false), (4640, 75, 4, false), (5152, 75, 4, false), (6176, 75, 4, false), (3616, 75, 4, true), (5664, 75, 4, true), (6688, 75, 4, true), (7200, 75, 4, true)],
  [(388, 40, 2, false), (900, 40, 2, true), (1412, 40, 2, true), (2436, 40, 2, true), (4484, 40, 2, true), (644, 56, 3, false), (1156, 56, 3, false), (2180, 56, 3, false), (4228, 56, 3, false), (772, 41, 3, false), (1284, 41, 3, false), (2308, 41, 3, false), (4356, 41, 3, false), (1668, 56, 3, true), (2692, 56, 3, true), (3204, 56, 3, true), (4740, 56, 3, true), (5252, 56, 3, true), (6276, 56, 3, true), (1796, 41, 3, true), (2820, 41, 3, true), (3332, 41, 3, true), (4868, 41, 3, true), (5380, 41, 3, true), (6404, 41, 3, true), (1540, 57, 4, false), (2564, 57, 4, false), (3076, 57, 4, false), (4612, 57, 4, false), (5124, 57, 4, false), (6148, 57, 4, false), (3588, 57, 4, true), (5636, 57, 4, true), (6660, 57, 4, true), (7172, 57, 4, true)],
  [(448, 6, 2, false), (960, 6, 2, true), (1472, 6, 2, true), (2496, 6, 2, true), (4544, 6, 2, true), (656, 100, 3, false), (1168, 100, 3, false), (2192, 100, 3, false), (4240, 100, 3, false), (776, 98, 3, false), (1288, 98, 3, false), (2312, 98, 3, false), (4360, 98, 3, false), (832, 7, 3, false), (1344, 7, 3, false), (2368, 7, 3, false), (4416, 7, 3, false), (1680, 100, 3, true), (2704, 100, 3, true), (3216, 100, 3, true), (4752, 100, 3, true), (5264, 100, 3, true), (6288, 100, 3, true), (1800, 98, 3, true), (2824, 98, 3, true), (3336, 98, 3, true), (4872, 98, 3, true), (5384, 98, 3, true), (6408, 98, 3, true), (1856, 7, 3, true), (2880, 7, 3, true), (3392, 7, 3, true), (4928, 7, 3, true), (5440, 7, 3, true), (6464, 7, 3, true), (1552, 101, 4, false), (2576, 101, 4, false), (3088, 101, 4, false), (4624, 101, 4, false), (5136, 101, 4, false), (6160, 101, 4, false), (3600, 101, 4, true), (5648, 101, 4, true), (6672, 101, 4, true), (7184, 101, 4, true)],
  [(448, 6, 2, false), (960, 6, 2, true), (1472, 6, 2, true), (2496, 6, 2, true), (4544, 6, 2, true), (704, 22, 3, false), (1216, 22, 3, false), (2240, 22, 3, false), (4288, 22, 3, false), (832, 7, 3, false), (1344, 7, 3, false), (2368, 7, 3, false), (4416, 7, 3, false), (1728, 22, 3, true), (2752, 22, 3, true), (3264, 22, 3, true), (4800, 22, 3, true), (5312, 22, 3, true), (6336, 22, 3, true), (1856, 7, 3, true), (2880, 7, 3, true), (3392, 7, 3, true), (4928, 7, 3, true), (5440, 7, 3, true), (6464, 7, 3, true), (1600, 23, 4, false), (2624, 23, 4, false), (3136, 23, 4, false), (4672, 23, 4, false), (5184, 23, 4, false), (6208, 23, 4, false), (3648, 23, 4, true), (5696, 23, 4, true), (6720, 23, 4, true), (7232, 23, 4, true)],
  [(448, 6, 2, false), (960, 6, 2, true), (1472, 6, 2, true), (2496, 6, 2, true), (4544, 6, 2, true), (704, 22, 3, false), (1216, 22, 3, false), (2240, 22, 3, false), (4288, 22, 3, false), (832, 7, 3, false), (1344, 7, 3, false), (2368, 7, 3, false), (4416, 7, 3, false), (1728, 22, 3, true), (2752, 22, 3, true), (3264, 22, 3, true), (4800, 22, 3, true), (5312, 22, 3, true), (6336, 22, 3, true), (1856, 7, 3, true), (2880, 7, 3, true), (3392, 7, 3, true), (4928, 7, 3, true), (5440, 7, 3, true), (6464, 7, 3, true), (1600, 23, 4, false), (2624, 23, 4, false), (3136, 23, 4, false), (4672, 23, 4, false), (5184, 23, 4, false), (6208, 23, 4, false), (3648, 23, 4, true), (5696, 23, 4, true), (6720, 23, 4, true), (7232, 23, 4, true)],
  [(448, 6, 2, false), (960, 6, 2, true), (1472, 6, 2, true), (2496, 6, 2, true), (4544, 6, 2, true), (672, 74, 3, false), (1184, 74, 3, false), (2208, 74, 3, false), (4256, 74, 3, false), (770, 76, 3, false), (1282, 76, 3, false), (2306, 76, 3, false), (4354, 76, 3, false), (832, 7, 3, false), (1344, 7, 3, false), (2368, 7, 3, false), (4416, 7, 3, false), (1696, 74, 3, true), (2720, 74, 3, true), (3232, 74, 3, true), (4768, 74, 3, true), (5280, 74, 3, true), (6304, 74, 3, true), (1794, 76, 3, true), (2818, 76, 3, true), (3330, 76, 3, true), (4866, 76, 3, true), (5378, 76, 3, true), (6402, 76, 3, true), (1856, 7, 3, true), (2880, 7, 3, true), (3392, 7, 3, true), (4928, 7, 3, true), (5440, 7, 3, true), (6464, 7, 3, true), (1568, 75, 4, false), (2592, 75, 4, false), (3104, 75, 4, false), (4640, 75, 4, false), (5152, 75, 4, false), (6176, 75, 4, false), (3616, 75, 4, true), (5664, 75, 4, true), (6688, 75, 4, true), (7200, 75, 4, true)],
  [(388, 40, 2, false), (448, 6, 2, false), (900, 40, 2, true), (1412, 40, 2, true), (2436, 40, 2, true), (4484, 40, 2, true), (960, 6, 2, true), (1472, 6, 2, true), (2496, 6, 2, true), (4544, 6, 2, true), (772, 41, 3, false), (1284, 41, 3, false), (2308, 41, 3, false), (4356, 41, 3, false), (832, 7, 3, false), (1344, 7, 3, false), (2368, 7, 3, false), (4416, 7, 3, false), (1796, 41, 3, true), (2820, 41, 3, true), (3332, 41, 3, true), (4868, 41, 3, true), (5380, 41, 3, true), (6404, 41, 3, true), (1856, 7, 3, true), (2880, 7, 3, true), (3392, 7, 3, true), (4928, 7, 3, true), (5440, 7, 3, true), (6464, 7, 3, true), (1537, 46, 4, false), (2561, 46, 4, false), (3073, 46, 4, false), (4609, 46, 4, false), (5121, 46, 4, false), (6145, 46, 4, false), (3585, 46, 4, true), (5633, 46, 4, true), (6657, 46, 4, true), (7169, 46, 4, true)],
  [(448, 6, 2, false), (960, 6, 2, true), (1472, 6, 2, true), (2496, 6, 2, true), (4544, 6, 2, true), (704, 22, 3, false), (1216, 22, 3, false), (2240, 22, 3, false), (4288, 22, 3, false), (832, 7, 3, false), (1344, 7, 3, false), (2368, 7, 3, false), (4416, 7, 3, false), (1728, 22, 3, true), (2752, 22, 3, true), (3264, 22, 3, true), (4800, 22, 3, true), (5312, 22, 3, true), (6336, 22, 3, true), (1856, 7, 3, true), (2880, 7, 3, true), (3392, 7, 3, true), (4928, 7, 3, true), (5440, 7, 3, true), (6464, 7, 3, true), (1600, 23, 4, false), (2624, 23, 4, false), (3136, 23, 4, false), (4672, 23, 4, false), (5184, 23, 4, false), (6208, 23, 4, false), (3648, 23, 4, true), (5696, 23, 4, true), (6720, 23, 4, true), (7232, 23, 4, true)]
]
private def c4lin_fano2Lit : List ℕ := [3585, 5633, 6657, 7169, 1794, 2818, 4866, 3330, 5378, 6402, 3586, 5634, 6658, 7170, 900, 1412, 2436, 4484, 1668, 2692, 4740, 3204, 5252, 6276, 1796, 2820, 4868, 3332, 5380, 6404, 3588, 5636, 6660, 7172, 1800, 2824, 4872, 3336, 5384, 6408, 3592, 5640, 6664, 7176, 1680, 2704, 4752, 3216, 5264, 6288, 3600, 5648, 6672, 7184, 1696, 2720, 4768, 3232, 5280, 6304, 3616, 5664, 6688, 7200, 960, 1472, 2496, 4544, 1728, 2752, 4800, 3264, 5312, 6336, 1856, 2880, 4928, 3392, 5440, 6464, 3648, 5696, 6720, 7232, 1920, 2944, 4992, 3456, 5504, 6528, 3712, 5760, 6784, 7296, 3840, 5888, 6912, 7424, 7680]
set_option maxRecDepth 2000 in
private lemma c4lin_fano2_eq : cands4Lin cmasks_fano2 = c4lin_fano2Lit := by decide
set_option maxRecDepth 2000 in
private lemma complete_fano2 : checkConfigComplete cmasks_fano2 9 2 allBlocks3Lit c4lin_fano2Lit pairs_fano2 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma ok_fano2 : (pairs_fano2).all (fun sub => checkPairGo 9 2 7 [] sub 0 9 0) = true := by decide

private def cmasks_fano3Conc : List ℕ := [139, 22, 44, 88, 305, 98, 581]
private def pairs_fano3Conc : List (List (ℕ × ℕ × ℕ × Bool)) := [
  [(388, 40, 2, false), (656, 36, 2, false), (770, 12, 2, false), (1412, 40, 2, true), (2436, 40, 2, true), (4484, 40, 2, true), (1680, 36, 2, true), (2704, 36, 2, true), (4752, 36, 2, true), (1794, 12, 2, true), (2818, 12, 2, true), (4866, 12, 2, true), (1156, 56, 3, false), (2180, 56, 3, false), (4228, 56, 3, false), (1168, 100, 3, false), (2192, 100, 3, false), (4240, 100, 3, false), (1282, 76, 3, false), (2306, 76, 3, false), (4354, 76, 3, false), (1538, 28, 3, false), (2562, 28, 3, false), (4610, 28, 3, false), (3204, 56, 3, true), (5252, 56, 3, true), (6276, 56, 3, true), (3216, 100, 3, true), (5264, 100, 3, true), (6288, 100, 3, true), (3330, 76, 3, true), (5378, 76, 3, true), (6402, 76, 3, true), (3586, 28, 3, true), (5634, 28, 3, true), (6658, 28, 3, true), (3074, 92, 4, false), (5122, 92, 4, false), (6146, 92, 4, false), (7170, 92, 4, true)],
  [(388, 40, 2, false), (672, 10, 2, false), (776, 34, 2, false), (1412, 40, 2, true), (2436, 40, 2, true), (4484, 40, 2, true), (1696, 10, 2, true), (2720, 10, 2, true), (4768, 10, 2, true), (1800, 34, 2, true), (2824, 34, 2, true), (4872, 34, 2, true), (1156, 56, 3, false), (2180, 56, 3, false), (4228, 56, 3, false), (1184, 74, 3, false), (2208, 74, 3, false), (4256, 74, 3, false), (1288, 98, 3, false), (2312, 98, 3, false), (4360, 98, 3, false), (1544, 50, 3, false), (2568, 50, 3, false), (4616, 50, 3, false), (3204, 56, 3, true), (5252, 56, 3, true), (6276, 56, 3, true), (3232, 74, 3, true), (5280, 74, 3, true), (6304, 74, 3, true), (3336, 98, 3, true), (5384, 98, 3, true), (6408, 98, 3, true), (3592, 50, 3, true), (5640, 50, 3, true), (6664, 50, 3, true), (3080, 114, 4, false), (5128, 114, 4, false), (6152, 114, 4, false), (7176, 114, 4, true)],
  [(448, 6, 2, false), (656, 36, 2, false), (776, 34, 2, false), (1472, 6, 2, true), (2496, 6, 2, true), (4544, 6, 2, true), (1680, 36, 2, true), (2704, 36, 2, true), (4752, 36, 2, true), (1800, 34, 2, true), (2824, 34, 2, true), (4872, 34, 2, true), (1168, 100, 3, false), (2192, 100, 3, false), (4240, 100, 3, false), (1216, 22, 3, false), (2240, 22, 3, false), (4288, 22, 3, false), (1288, 98, 3, false), (2312, 98, 3, false), (4360, 98, 3, false), (1544, 50, 3, false), (2568, 50, 3, false), (4616, 50, 3, false), (3216, 100, 3, true), (5264, 100, 3, true), (6288, 100, 3, true), (3264, 22, 3, true), (5312, 22, 3, true), (6336, 22, 3, true), (3336, 98, 3, true), (5384, 98, 3, true), (6408, 98, 3, true), (3592, 50, 3, true), (5640, 50, 3, true), (6664, 50, 3, true), (3080, 114, 4, false), (5128, 114, 4, false), (6152, 114, 4, false), (7176, 114, 4, true)],
  [(388, 40, 2, false), (448, 6, 2, false), (656, 36, 2, false), (672, 10, 2, false), (770, 12, 2, false), (776, 34, 2, false), (1412, 40, 2, true), (2436, 40, 2, true), (4484, 40, 2, true), (1472, 6, 2, true), (2496, 6, 2, true), (4544, 6, 2, true), (1680, 36, 2, true), (2704, 36, 2, true), (4752, 36, 2, true), (1696, 10, 2, true), (2720, 10, 2, true), (4768, 10, 2, true), (1794, 12, 2, true), (2818, 12, 2, true), (4866, 12, 2, true), (1800, 34, 2, true), (2824, 34, 2, true), (4872, 34, 2, true), (1168, 100, 3, false), (2192, 100, 3, false), (4240, 100, 3, false), (1184, 74, 3, false), (2208, 74, 3, false), (4256, 74, 3, false), (1282, 76, 3, false), (2306, 76, 3, false), (4354, 76, 3, false), (1288, 98, 3, false), (2312, 98, 3, false), (4360, 98, 3, false), (3216, 100, 3, true), (5264, 100, 3, true), (6288, 100, 3, true), (3232, 74, 3, true), (5280, 74, 3, true), (6304, 74, 3, true), (3330, 76, 3, true), (5378, 76, 3, true), (6402, 76, 3, true), (3336, 98, 3, true), (5384, 98, 3, true), (6408, 98, 3, true), (3073, 46, 4, false), (5121, 46, 4, false), (6145, 46, 4, false), (896, 46, 4, false), (7169, 46, 4, true), (1920, 46, 4, true), (2944, 46, 4, true), (4992, 46, 4, true), (1408, 110, 5, false), (2432, 110, 5, false), (4480, 110, 5, false), (3456, 110, 5, true), (5504, 110, 5, true), (6528, 110, 5, true)],
  [(448, 6, 2, false), (672, 10, 2, false), (770, 12, 2, false), (1472, 6, 2, true), (2496, 6, 2, true), (4544, 6, 2, true), (1696, 10, 2, true), (2720, 10, 2, true), (4768, 10, 2, true), (1794, 12, 2, true), (2818, 12, 2, true), (4866, 12, 2, true), (1184, 74, 3, false), (2208, 74, 3, false), (4256, 74, 3, false), (1216, 22, 3, false), (2240, 22, 3, false), (4288, 22, 3, false), (1282, 76, 3, false), (2306, 76, 3, false), (4354, 76, 3, false), (1538, 28, 3, false), (2562, 28, 3, false), (4610, 28, 3, false), (3232, 74, 3, true), (5280, 74, 3, true), (6304, 74, 3, true), (3264, 22, 3, true), (5312, 22, 3, true), (6336, 22, 3, true), (3330, 76, 3, true), (5378, 76, 3, true), (6402, 76, 3, true), (3586, 28, 3, true), (5634, 28, 3, true), (6658, 28, 3, true), (3074, 92, 4, false), (5122, 92, 4, false), (6146, 92, 4, false), (7170, 92, 4, true)],
  [(388, 40, 2, false), (448, 6, 2, false), (656, 36, 2, false), (672, 10, 2, false), (770, 12, 2, false), (776, 34, 2, false), (1412, 40, 2, true), (2436, 40, 2, true), (4484, 40, 2, true), (1472, 6, 2, true), (2496, 6, 2, true), (4544, 6, 2, true), (1680, 36, 2, true), (2704, 36, 2, true), (4752, 36, 2, true), (1696, 10, 2, true), (2720, 10, 2, true), (4768, 10, 2, true), (1794, 12, 2, true), (2818, 12, 2, true), (4866, 12, 2, true), (1800, 34, 2, true), (2824, 34, 2, true), (4872, 34, 2, true), (1156, 56, 3, false), (2180, 56, 3, false), (4228, 56, 3, false), (1216, 22, 3, false), (2240, 22, 3, false), (4288, 22, 3, false), (1538, 28, 3, false), (2562, 28, 3, false), (4610, 28, 3, false), (1544, 50, 3, false), (2568, 50, 3, false), (4616, 50, 3, false), (3204, 56, 3, true), (5252, 56, 3, true), (6276, 56, 3, true), (3264, 22, 3, true), (5312, 22, 3, true), (6336, 22, 3, true), (3586, 28, 3, true), (5634, 28, 3, true), (6658, 28, 3, true), (3592, 50, 3, true), (5640, 50, 3, true), (6664, 50, 3, true), (3073, 46, 4, false), (5121, 46, 4, false), (6145, 46, 4, false), (896, 46, 4, false), (7169, 46, 4, true), (1920, 46, 4, true), (2944, 46, 4, true), (4992, 46, 4, true), (1664, 62, 5, false), (2688, 62, 5, false), (4736, 62, 5, false), (3712, 62, 5, true), (5760, 62, 5, true), (6784, 62, 5, true)],
  [(388, 40, 2, false), (1412, 40, 2, true), (2436, 40, 2, true), (4484, 40, 2, true), (1156, 56, 3, false), (2180, 56, 3, false), (4228, 56, 3, false), (1284, 41, 3, false), (2308, 41, 3, false), (4356, 41, 3, false), (3204, 56, 3, true), (5252, 56, 3, true), (6276, 56, 3, true), (3332, 41, 3, true), (5380, 41, 3, true), (6404, 41, 3, true), (3076, 57, 4, false), (5124, 57, 4, false), (6148, 57, 4, false), (7172, 57, 4, true)],
  [(656, 36, 2, false), (1680, 36, 2, true), (2704, 36, 2, true), (4752, 36, 2, true), (1168, 100, 3, false), (2192, 100, 3, false), (4240, 100, 3, false), (1552, 37, 3, false), (2576, 37, 3, false), (4624, 37, 3, false), (3216, 100, 3, true), (5264, 100, 3, true), (6288, 100, 3, true), (3600, 37, 3, true), (5648, 37, 3, true), (6672, 37, 3, true), (3088, 101, 4, false), (5136, 101, 4, false), (6160, 101, 4, false), (7184, 101, 4, true)],
  [(388, 40, 2, false), (656, 36, 2, false), (770, 12, 2, false), (1412, 40, 2, true), (2436, 40, 2, true), (4484, 40, 2, true), (1680, 36, 2, true), (2704, 36, 2, true), (4752, 36, 2, true), (1794, 12, 2, true), (2818, 12, 2, true), (4866, 12, 2, true), (1168, 100, 3, false), (2192, 100, 3, false), (4240, 100, 3, false), (1282, 76, 3, false), (2306, 76, 3, false), (4354, 76, 3, false), (1284, 41, 3, false), (2308, 41, 3, false), (4356, 41, 3, false), (1552, 37, 3, false), (2576, 37, 3, false), (4624, 37, 3, false), (3216, 100, 3, true), (5264, 100, 3, true), (6288, 100, 3, true), (3330, 76, 3, true), (5378, 76, 3, true), (6402, 76, 3, true), (3332, 41, 3, true), (5380, 41, 3, true), (6404, 41, 3, true), (3600, 37, 3, true), (5648, 37, 3, true), (6672, 37, 3, true), (3088, 101, 4, false), (5136, 101, 4, false), (6160, 101, 4, false), (7184, 101, 4, true)],
  [(770, 12, 2, false), (1794, 12, 2, true), (2818, 12, 2, true), (4866, 12, 2, true), (1282, 76, 3, false), (2306, 76, 3, false), (4354, 76, 3, false), (1538, 28, 3, false), (2562, 28, 3, false), (4610, 28, 3, false), (3330, 76, 3, true), (5378, 76, 3, true), (6402, 76, 3, true), (3586, 28, 3, true), (5634, 28, 3, true), (6658, 28, 3, true), (3074, 92, 4, false), (5122, 92, 4, false), (6146, 92, 4, false), (7170, 92, 4, true)],
  [(388, 40, 2, false), (656, 36, 2, false), (770, 12, 2, false), (1412, 40, 2, true), (2436, 40, 2, true), (4484, 40, 2, true), (1680, 36, 2, true), (2704, 36, 2, true), (4752, 36, 2, true), (1794, 12, 2, true), (2818, 12, 2, true), (4866, 12, 2, true), (1156, 56, 3, false), (2180, 56, 3, false), (4228, 56, 3, false), (1284, 41, 3, false), (2308, 41, 3, false), (4356, 41, 3, false), (1538, 28, 3, false), (2562, 28, 3, false), (4610, 28, 3, false), (1552, 37, 3, false), (2576, 37, 3, false), (4624, 37, 3, false), (3204, 56, 3, true), (5252, 56, 3, true), (6276, 56, 3, true), (3332, 41, 3, true), (5380, 41, 3, true), (6404, 41, 3, true), (3586, 28, 3, true), (5634, 28, 3, true), (6658, 28, 3, true), (3600, 37, 3, true), (5648, 37, 3, true), (6672, 37, 3, true), (3076, 57, 4, false), (5124, 57, 4, false), (6148, 57, 4, false), (7172, 57, 4, true)],
  [(776, 34, 2, false), (1800, 34, 2, true), (2824, 34, 2, true), (4872, 34, 2, true), (1288, 98, 3, false), (2312, 98, 3, false), (4360, 98, 3, false), (1544, 50, 3, false), (2568, 50, 3, false), (4616, 50, 3, false), (3336, 98, 3, true), (5384, 98, 3, true), (6408, 98, 3, true), (3592, 50, 3, true), (5640, 50, 3, true), (6664, 50, 3, true), (3080, 114, 4, false), (5128, 114, 4, false), (6152, 114, 4, false), (7176, 114, 4, true)],
  [(388, 40, 2, false), (672, 10, 2, false), (776, 34, 2, false), (1412, 40, 2, true), (2436, 40, 2, true), (4484, 40, 2, true), (1696, 10, 2, true), (2720, 10, 2, true), (4768, 10, 2, true), (1800, 34, 2, true), (2824, 34, 2, true), (4872, 34, 2, true), (1184, 74, 3, false), (2208, 74, 3, false), (4256, 74, 3, false), (1284, 41, 3, false), (2308, 41, 3, false), (4356, 41, 3, false), (1288, 98, 3, false), (2312, 98, 3, false), (4360, 98, 3, false), (1568, 11, 3, false), (2592, 11, 3, false), (4640, 11, 3, false), (3232, 74, 3, true), (5280, 74, 3, true), (6304, 74, 3, true), (3332, 41, 3, true), (5380, 41, 3, true), (6404, 41, 3, true), (3336, 98, 3, true), (5384, 98, 3, true), (6408, 98, 3, true), (3616, 11, 3, true), (5664, 11, 3, true), (6688, 11, 3, true), (3104, 75, 4, false), (5152, 75, 4, false), (6176, 75, 4, false), (7200, 75, 4, true)],
  [(672, 10, 2, false), (1696, 10, 2, true), (2720, 10, 2, true), (4768, 10, 2, true), (1184, 74, 3, false), (2208, 74, 3, false), (4256, 74, 3, false), (1568, 11, 3, false), (2592, 11, 3, false), (4640, 11, 3, false), (3232, 74, 3, true), (5280, 74, 3, true), (6304, 74, 3, true), (3616, 11, 3, true), (5664, 11, 3, true), (6688, 11, 3, true), (3104, 75, 4, false), (5152, 75, 4, false), (6176, 75, 4, false), (7200, 75, 4, true)],
  [(388, 40, 2, false), (672, 10, 2, false), (776, 34, 2, false), (1412, 40, 2, true), (2436, 40, 2, true), (4484, 40, 2, true), (1696, 10, 2, true), (2720, 10, 2, true), (4768, 10, 2, true), (1800, 34, 2, true), (2824, 34, 2, true), (4872, 34, 2, true), (1156, 56, 3, false), (2180, 56, 3, false), (4228, 56, 3, false), (1284, 41, 3, false), (2308, 41, 3, false), (4356, 41, 3, false), (1544, 50, 3, false), (2568, 50, 3, false), (4616, 50, 3, false), (1568, 11, 3, false), (2592, 11, 3, false), (4640, 11, 3, false), (3204, 56, 3, true), (5252, 56, 3, true), (6276, 56, 3, true), (3332, 41, 3, true), (5380, 41, 3, true), (6404, 41, 3, true), (3592, 50, 3, true), (5640, 50, 3, true), (6664, 50, 3, true), (3616, 11, 3, true), (5664, 11, 3, true), (6688, 11, 3, true), (3076, 57, 4, false), (5124, 57, 4, false), (6148, 57, 4, false), (7172, 57, 4, true)],
  [(448, 6, 2, false), (656, 36, 2, false), (776, 34, 2, false), (1472, 6, 2, true), (2496, 6, 2, true), (4544, 6, 2, true), (1680, 36, 2, true), (2704, 36, 2, true), (4752, 36, 2, true), (1800, 34, 2, true), (2824, 34, 2, true), (4872, 34, 2, true), (1168, 100, 3, false), (2192, 100, 3, false), (4240, 100, 3, false), (1288, 98, 3, false), (2312, 98, 3, false), (4360, 98, 3, false), (1344, 7, 3, false), (2368, 7, 3, false), (4416, 7, 3, false), (1552, 37, 3, false), (2576, 37, 3, false), (4624, 37, 3, false), (3216, 100, 3, true), (5264, 100, 3, true), (6288, 100, 3, true), (3336, 98, 3, true), (5384, 98, 3, true), (6408, 98, 3, true), (3392, 7, 3, true), (5440, 7, 3, true), (6464, 7, 3, true), (3600, 37, 3, true), (5648, 37, 3, true), (6672, 37, 3, true), (3088, 101, 4, false), (5136, 101, 4, false), (6160, 101, 4, false), (7184, 101, 4, true)],
  [(448, 6, 2, false), (1472, 6, 2, true), (2496, 6, 2, true), (4544, 6, 2, true), (1216, 22, 3, false), (2240, 22, 3, false), (4288, 22, 3, false), (1344, 7, 3, false), (2368, 7, 3, false), (4416, 7, 3, false), (3264, 22, 3, true), (5312, 22, 3, true), (6336, 22, 3, true), (3392, 7, 3, true), (5440, 7, 3, true), (6464, 7, 3, true), (3136, 23, 4, false), (5184, 23, 4, false), (6208, 23, 4, false), (7232, 23, 4, true)],
  [(448, 6, 2, false), (656, 36, 2, false), (776, 34, 2, false), (1472, 6, 2, true), (2496, 6, 2, true), (4544, 6, 2, true), (1680, 36, 2, true), (2704, 36, 2, true), (4752, 36, 2, true), (1800, 34, 2, true), (2824, 34, 2, true), (4872, 34, 2, true), (1216, 22, 3, false), (2240, 22, 3, false), (4288, 22, 3, false), (1344, 7, 3, false), (2368, 7, 3, false), (4416, 7, 3, false), (1544, 50, 3, false), (2568, 50, 3, false), (4616, 50, 3, false), (1552, 37, 3, false), (2576, 37, 3, false), (4624, 37, 3, false), (3264, 22, 3, true), (5312, 22, 3, true), (6336, 22, 3, true), (3392, 7, 3, true), (5440, 7, 3, true), (6464, 7, 3, true), (3592, 50, 3, true), (5640, 50, 3, true), (6664, 50, 3, true), (3600, 37, 3, true), (5648, 37, 3, true), (6672, 37, 3, true), (3136, 23, 4, false), (5184, 23, 4, false), (6208, 23, 4, false), (7232, 23, 4, true)],
  [(448, 6, 2, false), (672, 10, 2, false), (770, 12, 2, false), (1472, 6, 2, true), (2496, 6, 2, true), (4544, 6, 2, true), (1696, 10, 2, true), (2720, 10, 2, true), (4768, 10, 2, true), (1794, 12, 2, true), (2818, 12, 2, true), (4866, 12, 2, true), (1184, 74, 3, false), (2208, 74, 3, false), (4256, 74, 3, false), (1282, 76, 3, false), (2306, 76, 3, false), (4354, 76, 3, false), (1344, 7, 3, false), (2368, 7, 3, false), (4416, 7, 3, false), (1568, 11, 3, false), (2592, 11, 3, false), (4640, 11, 3, false), (3232, 74, 3, true), (5280, 74, 3, true), (6304, 74, 3, true), (3330, 76, 3, true), (5378, 76, 3, true), (6402, 76, 3, true), (3392, 7, 3, true), (5440, 7, 3, true), (6464, 7, 3, true), (3616, 11, 3, true), (5664, 11, 3, true), (6688, 11, 3, true), (3104, 75, 4, false), (5152, 75, 4, false), (6176, 75, 4, false), (7200, 75, 4, true)],
  [(388, 40, 2, false), (448, 6, 2, false), (656, 36, 2, false), (672, 10, 2, false), (770, 12, 2, false), (776, 34, 2, false), (1412, 40, 2, true), (2436, 40, 2, true), (4484, 40, 2, true), (1472, 6, 2, true), (2496, 6, 2, true), (4544, 6, 2, true), (1680, 36, 2, true), (2704, 36, 2, true), (4752, 36, 2, true), (1696, 10, 2, true), (2720, 10, 2, true), (4768, 10, 2, true), (1794, 12, 2, true), (2818, 12, 2, true), (4866, 12, 2, true), (1800, 34, 2, true), (2824, 34, 2, true), (4872, 34, 2, true), (1284, 41, 3, false), (2308, 41, 3, false), (4356, 41, 3, false), (1344, 7, 3, false), (2368, 7, 3, false), (4416, 7, 3, false), (1552, 37, 3, false), (2576, 37, 3, false), (4624, 37, 3, false), (1568, 11, 3, false), (2592, 11, 3, false), (4640, 11, 3, false), (3332, 41, 3, true), (5380, 41, 3, true), (6404, 41, 3, true), (3392, 7, 3, true), (5440, 7, 3, true), (6464, 7, 3, true), (3600, 37, 3, true), (5648, 37, 3, true), (6672, 37, 3, true), (3616, 11, 3, true), (5664, 11, 3, true), (6688, 11, 3, true), (3073, 46, 4, false), (5121, 46, 4, false), (6145, 46, 4, false), (896, 46, 4, false), (7169, 46, 4, true), (1920, 46, 4, true), (2944, 46, 4, true), (4992, 46, 4, true), (1792, 47, 5, false), (2816, 47, 5, false), (4864, 47, 5, false), (3840, 47, 5, true), (5888, 47, 5, true), (6912, 47, 5, true)],
  [(448, 6, 2, false), (672, 10, 2, false), (770, 12, 2, false), (1472, 6, 2, true), (2496, 6, 2, true), (4544, 6, 2, true), (1696, 10, 2, true), (2720, 10, 2, true), (4768, 10, 2, true), (1794, 12, 2, true), (2818, 12, 2, true), (4866, 12, 2, true), (1216, 22, 3, false), (2240, 22, 3, false), (4288, 22, 3, false), (1344, 7, 3, false), (2368, 7, 3, false), (4416, 7, 3, false), (1538, 28, 3, false), (2562, 28, 3, false), (4610, 28, 3, false), (1568, 11, 3, false), (2592, 11, 3, false), (4640, 11, 3, false), (3264, 22, 3, true), (5312, 22, 3, true), (6336, 22, 3, true), (3392, 7, 3, true), (5440, 7, 3, true), (6464, 7, 3, true), (3586, 28, 3, true), (5634, 28, 3, true), (6658, 28, 3, true), (3616, 11, 3, true), (5664, 11, 3, true), (6688, 11, 3, true), (3136, 23, 4, false), (5184, 23, 4, false), (6208, 23, 4, false), (7232, 23, 4, true)]
]
private def c4lin_fano3ConcLit : List ℕ := [7169, 1794, 2818, 4866, 3330, 5378, 6402, 3586, 5634, 6658, 7170, 1412, 2436, 4484, 3204, 5252, 6276, 3332, 5380, 6404, 7172, 1800, 2824, 4872, 3336, 5384, 6408, 3592, 5640, 6664, 7176, 1680, 2704, 4752, 3216, 5264, 6288, 3600, 5648, 6672, 7184, 1696, 2720, 4768, 3232, 5280, 6304, 3616, 5664, 6688, 7200, 1472, 2496, 4544, 3264, 5312, 6336, 3392, 5440, 6464, 7232, 1920, 2944, 4992, 3456, 5504, 6528, 3712, 5760, 6784, 7296, 3840, 5888, 6912, 7424, 7680]
set_option maxRecDepth 2000 in
private lemma c4lin_fano3Conc_eq : cands4Lin cmasks_fano3Conc = c4lin_fano3ConcLit := by decide
set_option maxRecDepth 2000 in
private lemma complete_fano3Conc : checkConfigComplete cmasks_fano3Conc 10 1 allBlocks3Lit c4lin_fano3ConcLit pairs_fano3Conc = true := by decide
set_option maxHeartbeats 2000000 in
private lemma ok_fano3Conc : (pairs_fano3Conc).all (fun sub => checkPairGo 10 1 7 [] sub 0 10 0) = true := by decide

private def cmasks_fano3Tri : List ℕ := [139, 278, 556, 88, 49, 98, 69]
private def pairs_fano3Tri : List (List (ℕ × ℕ × ℕ × Bool)) := [
  [(960, 16, 1, true), (416, 72, 2, false), (448, 20, 2, false), (656, 96, 2, false), (769, 40, 2, false), (1440, 72, 2, true), (2464, 72, 2, true), (4512, 72, 2, true), (1472, 20, 2, true), (2496, 20, 2, true), (4544, 20, 2, true), (1680, 96, 2, true), (2704, 96, 2, true), (4752, 96, 2, true), (1793, 40, 2, true), (2817, 40, 2, true), (4865, 40, 2, true), (1156, 56, 3, false), (2180, 56, 3, false), (4228, 56, 3, false), (1168, 100, 3, false), (2192, 100, 3, false), (4240, 100, 3, false), (1281, 44, 3, false), (2305, 44, 3, false), (4353, 44, 3, false), (1288, 112, 3, false), (2312, 112, 3, false), (4360, 112, 3, false), (1538, 88, 3, false), (2562, 88, 3, false), (4610, 88, 3, false), (3204, 56, 3, true), (5252, 56, 3, true), (6276, 56, 3, true), (3216, 100, 3, true), (5264, 100, 3, true), (6288, 100, 3, true), (3329, 44, 3, true), (5377, 44, 3, true), (6401, 44, 3, true), (3336, 112, 3, true), (5384, 112, 3, true), (6408, 112, 3, true), (3586, 88, 3, true), (5634, 88, 3, true), (6658, 88, 3, true), (3074, 92, 4, false), (5122, 92, 4, false), (6146, 92, 4, false), (896, 120, 4, false), (7170, 92, 4, true), (1920, 120, 4, true), (2944, 120, 4, true), (4992, 120, 4, true), (1408, 124, 5, false), (2432, 124, 5, false), (4480, 124, 5, false), (3456, 124, 5, true), (5504, 124, 5, true), (6528, 124, 5, true)],
  [(960, 16, 1, true), (416, 72, 2, false), (656, 96, 2, false), (704, 18, 2, false), (769, 40, 2, false), (1440, 72, 2, true), (2464, 72, 2, true), (4512, 72, 2, true), (1680, 96, 2, true), (2704, 96, 2, true), (4752, 96, 2, true), (1728, 18, 2, true), (2752, 18, 2, true), (4800, 18, 2, true), (1793, 40, 2, true), (2817, 40, 2, true), (4865, 40, 2, true), (1156, 56, 3, false), (2180, 56, 3, false), (4228, 56, 3, false), (1184, 74, 3, false), (2208, 74, 3, false), (4256, 74, 3, false), (1288, 112, 3, false), (2312, 112, 3, false), (4360, 112, 3, false), (1537, 42, 3, false), (2561, 42, 3, false), (4609, 42, 3, false), (1538, 88, 3, false), (2562, 88, 3, false), (4610, 88, 3, false), (3204, 56, 3, true), (5252, 56, 3, true), (6276, 56, 3, true), (3232, 74, 3, true), (5280, 74, 3, true), (6304, 74, 3, true), (3336, 112, 3, true), (5384, 112, 3, true), (6408, 112, 3, true), (3585, 42, 3, true), (5633, 42, 3, true), (6657, 42, 3, true), (3586, 88, 3, true), (5634, 88, 3, true), (6658, 88, 3, true), (3080, 114, 4, false), (5128, 114, 4, false), (6152, 114, 4, false), (896, 120, 4, false), (7176, 114, 4, true), (1920, 120, 4, true), (2944, 120, 4, true), (4992, 120, 4, true), (1664, 122, 5, false), (2688, 122, 5, false), (4736, 122, 5, false), (3712, 122, 5, true), (5760, 122, 5, true), (6784, 122, 5, true)],
  [(960, 16, 1, true), (448, 20, 2, false), (656, 96, 2, false), (704, 18, 2, false), (1472, 20, 2, true), (2496, 20, 2, true), (4544, 20, 2, true), (1680, 96, 2, true), (2704, 96, 2, true), (4752, 96, 2, true), (1728, 18, 2, true), (2752, 18, 2, true), (4800, 18, 2, true), (1168, 100, 3, false), (2192, 100, 3, false), (4240, 100, 3, false), (1216, 22, 3, false), (2240, 22, 3, false), (4288, 22, 3, false), (1288, 112, 3, false), (2312, 112, 3, false), (4360, 112, 3, false), (3216, 100, 3, true), (5264, 100, 3, true), (6288, 100, 3, true), (3264, 22, 3, true), (5312, 22, 3, true), (6336, 22, 3, true), (3336, 112, 3, true), (5384, 112, 3, true), (6408, 112, 3, true), (3080, 114, 4, false), (5128, 114, 4, false), (6152, 114, 4, false), (7176, 114, 4, true)],
  [(416, 72, 2, false), (656, 96, 2, false), (769, 40, 2, false), (1440, 72, 2, true), (2464, 72, 2, true), (4512, 72, 2, true), (1680, 96, 2, true), (2704, 96, 2, true), (4752, 96, 2, true), (1793, 40, 2, true), (2817, 40, 2, true), (4865, 40, 2, true), (1168, 100, 3, false), (2192, 100, 3, false), (4240, 100, 3, false), (1184, 74, 3, false), (2208, 74, 3, false), (4256, 74, 3, false), (1281, 44, 3, false), (2305, 44, 3, false), (4353, 44, 3, false), (1537, 42, 3, false), (2561, 42, 3, false), (4609, 42, 3, false), (3216, 100, 3, true), (5264, 100, 3, true), (6288, 100, 3, true), (3232, 74, 3, true), (5280, 74, 3, true), (6304, 74, 3, true), (3329, 44, 3, true), (5377, 44, 3, true), (6401, 44, 3, true), (3585, 42, 3, true), (5633, 42, 3, true), (6657, 42, 3, true), (3073, 46, 4, false), (5121, 46, 4, false), (6145, 46, 4, false), (7169, 46, 4, true)],
  [(960, 16, 1, true), (416, 72, 2, false), (448, 20, 2, false), (704, 18, 2, false), (1440, 72, 2, true), (2464, 72, 2, true), (4512, 72, 2, true), (1472, 20, 2, true), (2496, 20, 2, true), (4544, 20, 2, true), (1728, 18, 2, true), (2752, 18, 2, true), (4800, 18, 2, true), (1184, 74, 3, false), (2208, 74, 3, false), (4256, 74, 3, false), (1216, 22, 3, false), (2240, 22, 3, false), (4288, 22, 3, false), (1538, 88, 3, false), (2562, 88, 3, false), (4610, 88, 3, false), (3232, 74, 3, true), (5280, 74, 3, true), (6304, 74, 3, true), (3264, 22, 3, true), (5312, 22, 3, true), (6336, 22, 3, true), (3586, 88, 3, true), (5634, 88, 3, true), (6658, 88, 3, true), (3074, 92, 4, false), (5122, 92, 4, false), (6146, 92, 4, false), (7170, 92, 4, true)],
  [(960, 16, 1, true), (448, 20, 2, false), (704, 18, 2, false), (769, 40, 2, false), (1472, 20, 2, true), (2496, 20, 2, true), (4544, 20, 2, true), (1728, 18, 2, true), (2752, 18, 2, true), (4800, 18, 2, true), (1793, 40, 2, true), (2817, 40, 2, true), (4865, 40, 2, true), (1156, 56, 3, false), (2180, 56, 3, false), (4228, 56, 3, false), (1216, 22, 3, false), (2240, 22, 3, false), (4288, 22, 3, false), (1281, 44, 3, false), (2305, 44, 3, false), (4353, 44, 3, false), (1537, 42, 3, false), (2561, 42, 3, false), (4609, 42, 3, false), (3204, 56, 3, true), (5252, 56, 3, true), (6276, 56, 3, true), (3264, 22, 3, true), (5312, 22, 3, true), (6336, 22, 3, true), (3329, 44, 3, true), (5377, 44, 3, true), (6401, 44, 3, true), (3585, 42, 3, true), (5633, 42, 3, true), (6657, 42, 3, true), (3073, 46, 4, false), (5121, 46, 4, false), (6145, 46, 4, false), (7169, 46, 4, true)],
  [(960, 16, 1, true), (416, 72, 2, false), (656, 96, 2, false), (769, 40, 2, false), (832, 17, 2, false), (1440, 72, 2, true), (2464, 72, 2, true), (4512, 72, 2, true), (1680, 96, 2, true), (2704, 96, 2, true), (4752, 96, 2, true), (1793, 40, 2, true), (2817, 40, 2, true), (4865, 40, 2, true), (1856, 17, 2, true), (2880, 17, 2, true), (4928, 17, 2, true), (1156, 56, 3, false), (2180, 56, 3, false), (4228, 56, 3, false), (1288, 112, 3, false), (2312, 112, 3, false), (4360, 112, 3, false), (1312, 73, 3, false), (2336, 73, 3, false), (4384, 73, 3, false), (1538, 88, 3, false), (2562, 88, 3, false), (4610, 88, 3, false), (1552, 97, 3, false), (2576, 97, 3, false), (4624, 97, 3, false), (3204, 56, 3, true), (5252, 56, 3, true), (6276, 56, 3, true), (3336, 112, 3, true), (5384, 112, 3, true), (6408, 112, 3, true), (3360, 73, 3, true), (5408, 73, 3, true), (6432, 73, 3, true), (3586, 88, 3, true), (5634, 88, 3, true), (6658, 88, 3, true), (3600, 97, 3, true), (5648, 97, 3, true), (6672, 97, 3, true), (3076, 57, 4, false), (5124, 57, 4, false), (6148, 57, 4, false), (896, 120, 4, false), (7172, 57, 4, true), (1920, 120, 4, true), (2944, 120, 4, true), (4992, 120, 4, true), (1792, 121, 5, false), (2816, 121, 5, false), (4864, 121, 5, false), (3840, 121, 5, true), (5888, 121, 5, true), (6912, 121, 5, true)],
  [(960, 16, 1, true), (448, 20, 2, false), (656, 96, 2, false), (832, 17, 2, false), (1472, 20, 2, true), (2496, 20, 2, true), (4544, 20, 2, true), (1680, 96, 2, true), (2704, 96, 2, true), (4752, 96, 2, true), (1856, 17, 2, true), (2880, 17, 2, true), (4928, 17, 2, true), (1168, 100, 3, false), (2192, 100, 3, false), (4240, 100, 3, false), (1288, 112, 3, false), (2312, 112, 3, false), (4360, 112, 3, false), (1344, 21, 3, false), (2368, 21, 3, false), (4416, 21, 3, false), (1552, 97, 3, false), (2576, 97, 3, false), (4624, 97, 3, false), (3216, 100, 3, true), (5264, 100, 3, true), (6288, 100, 3, true), (3336, 112, 3, true), (5384, 112, 3, true), (6408, 112, 3, true), (3392, 21, 3, true), (5440, 21, 3, true), (6464, 21, 3, true), (3600, 97, 3, true), (5648, 97, 3, true), (6672, 97, 3, true), (3088, 101, 4, false), (5136, 101, 4, false), (6160, 101, 4, false), (7184, 101, 4, true)],
  [(416, 72, 2, false), (656, 96, 2, false), (769, 40, 2, false), (1440, 72, 2, true), (2464, 72, 2, true), (4512, 72, 2, true), (1680, 96, 2, true), (2704, 96, 2, true), (4752, 96, 2, true), (1793, 40, 2, true), (2817, 40, 2, true), (4865, 40, 2, true), (1168, 100, 3, false), (2192, 100, 3, false), (4240, 100, 3, false), (1281, 44, 3, false), (2305, 44, 3, false), (4353, 44, 3, false), (1312, 73, 3, false), (2336, 73, 3, false), (4384, 73, 3, false), (1552, 97, 3, false), (2576, 97, 3, false), (4624, 97, 3, false), (3216, 100, 3, true), (5264, 100, 3, true), (6288, 100, 3, true), (3329, 44, 3, true), (5377, 44, 3, true), (6401, 44, 3, true), (3360, 73, 3, true), (5408, 73, 3, true), (6432, 73, 3, true), (3600, 97, 3, true), (5648, 97, 3, true), (6672, 97, 3, true), (3088, 101, 4, false), (5136, 101, 4, false), (6160, 101, 4, false), (7184, 101, 4, true)],
  [(960, 16, 1, true), (416, 72, 2, false), (448, 20, 2, false), (832, 17, 2, false), (1440, 72, 2, true), (2464, 72, 2, true), (4512, 72, 2, true), (1472, 20, 2, true), (2496, 20, 2, true), (4544, 20, 2, true), (1856, 17, 2, true), (2880, 17, 2, true), (4928, 17, 2, true), (1312, 73, 3, false), (2336, 73, 3, false), (4384, 73, 3, false), (1344, 21, 3, false), (2368, 21, 3, false), (4416, 21, 3, false), (1538, 88, 3, false), (2562, 88, 3, false), (4610, 88, 3, false), (3360, 73, 3, true), (5408, 73, 3, true), (6432, 73, 3, true), (3392, 21, 3, true), (5440, 21, 3, true), (6464, 21, 3, true), (3586, 88, 3, true), (5634, 88, 3, true), (6658, 88, 3, true), (3074, 92, 4, false), (5122, 92, 4, false), (6146, 92, 4, false), (7170, 92, 4, true)],
  [(960, 16, 1, true), (448, 20, 2, false), (769, 40, 2, false), (832, 17, 2, false), (1472, 20, 2, true), (2496, 20, 2, true), (4544, 20, 2, true), (1793, 40, 2, true), (2817, 40, 2, true), (4865, 40, 2, true), (1856, 17, 2, true), (2880, 17, 2, true), (4928, 17, 2, true), (1156, 56, 3, false), (2180, 56, 3, false), (4228, 56, 3, false), (1281, 44, 3, false), (2305, 44, 3, false), (4353, 44, 3, false), (1344, 21, 3, false), (2368, 21, 3, false), (4416, 21, 3, false), (3204, 56, 3, true), (5252, 56, 3, true), (6276, 56, 3, true), (3329, 44, 3, true), (5377, 44, 3, true), (6401, 44, 3, true), (3392, 21, 3, true), (5440, 21, 3, true), (6464, 21, 3, true), (3076, 57, 4, false), (5124, 57, 4, false), (6148, 57, 4, false), (7172, 57, 4, true)],
  [(960, 16, 1, true), (656, 96, 2, false), (704, 18, 2, false), (832, 17, 2, false), (1680, 96, 2, true), (2704, 96, 2, true), (4752, 96, 2, true), (1728, 18, 2, true), (2752, 18, 2, true), (4800, 18, 2, true), (1856, 17, 2, true), (2880, 17, 2, true), (4928, 17, 2, true), (1288, 112, 3, false), (2312, 112, 3, false), (4360, 112, 3, false), (1552, 97, 3, false), (2576, 97, 3, false), (4624, 97, 3, false), (1600, 19, 3, false), (2624, 19, 3, false), (4672, 19, 3, false), (3336, 112, 3, true), (5384, 112, 3, true), (6408, 112, 3, true), (3600, 97, 3, true), (5648, 97, 3, true), (6672, 97, 3, true), (3648, 19, 3, true), (5696, 19, 3, true), (6720, 19, 3, true), (3080, 114, 4, false), (5128, 114, 4, false), (6152, 114, 4, false), (7176, 114, 4, true)],
  [(416, 72, 2, false), (656, 96, 2, false), (769, 40, 2, false), (1440, 72, 2, true), (2464, 72, 2, true), (4512, 72, 2, true), (1680, 96, 2, true), (2704, 96, 2, true), (4752, 96, 2, true), (1793, 40, 2, true), (2817, 40, 2, true), (4865, 40, 2, true), (1184, 74, 3, false), (2208, 74, 3, false), (4256, 74, 3, false), (1312, 73, 3, false), (2336, 73, 3, false), (4384, 73, 3, false), (1537, 42, 3, false), (2561, 42, 3, false), (4609, 42, 3, false), (1552, 97, 3, false), (2576, 97, 3, false), (4624, 97, 3, false), (3232, 74, 3, true), (5280, 74, 3, true), (6304, 74, 3, true), (3360, 73, 3, true), (5408, 73, 3, true), (6432, 73, 3, true), (3585, 42, 3, true), (5633, 42, 3, true), (6657, 42, 3, true), (3600, 97, 3, true), (5648, 97, 3, true), (6672, 97, 3, true), (3104, 75, 4, false), (5152, 75, 4, false), (6176, 75, 4, false), (7200, 75, 4, true)],
  [(960, 16, 1, true), (416, 72, 2, false), (704, 18, 2, false), (832, 17, 2, false), (1440, 72, 2, true), (2464, 72, 2, true), (4512, 72, 2, true), (1728, 18, 2, true), (2752, 18, 2, true), (4800, 18, 2, true), (1856, 17, 2, true), (2880, 17, 2, true), (4928, 17, 2, true), (1184, 74, 3, false), (2208, 74, 3, false), (4256, 74, 3, false), (1312, 73, 3, false), (2336, 73, 3, false), (4384, 73, 3, false), (1538, 88, 3, false), (2562, 88, 3, false), (4610, 88, 3, false), (1600, 19, 3, false), (2624, 19, 3, false), (4672, 19, 3, false), (3232, 74, 3, true), (5280, 74, 3, true), (6304, 74, 3, true), (3360, 73, 3, true), (5408, 73, 3, true), (6432, 73, 3, true), (3586, 88, 3, true), (5634, 88, 3, true), (6658, 88, 3, true), (3648, 19, 3, true), (5696, 19, 3, true), (6720, 19, 3, true), (3104, 75, 4, false), (5152, 75, 4, false), (6176, 75, 4, false), (7200, 75, 4, true)],
  [(960, 16, 1, true), (704, 18, 2, false), (769, 40, 2, false), (832, 17, 2, false), (1728, 18, 2, true), (2752, 18, 2, true), (4800, 18, 2, true), (1793, 40, 2, true), (2817, 40, 2, true), (4865, 40, 2, true), (1856, 17, 2, true), (2880, 17, 2, true), (4928, 17, 2, true), (1156, 56, 3, false), (2180, 56, 3, false), (4228, 56, 3, false), (1537, 42, 3, false), (2561, 42, 3, false), (4609, 42, 3, false), (1600, 19, 3, false), (2624, 19, 3, false), (4672, 19, 3, false), (3204, 56, 3, true), (5252, 56, 3, true), (6276, 56, 3, true), (3585, 42, 3, true), (5633, 42, 3, true), (6657, 42, 3, true), (3648, 19, 3, true), (5696, 19, 3, true), (6720, 19, 3, true), (3076, 57, 4, false), (5124, 57, 4, false), (6148, 57, 4, false), (7172, 57, 4, true)],
  [(656, 96, 2, false), (1680, 96, 2, true), (2704, 96, 2, true), (4752, 96, 2, true), (1168, 100, 3, false), (2192, 100, 3, false), (4240, 100, 3, false), (1552, 97, 3, false), (2576, 97, 3, false), (4624, 97, 3, false), (3216, 100, 3, true), (5264, 100, 3, true), (6288, 100, 3, true), (3600, 97, 3, true), (5648, 97, 3, true), (6672, 97, 3, true), (3088, 101, 4, false), (5136, 101, 4, false), (6160, 101, 4, false), (7184, 101, 4, true)],
  [(960, 16, 1, true), (448, 20, 2, false), (704, 18, 2, false), (832, 17, 2, false), (1472, 20, 2, true), (2496, 20, 2, true), (4544, 20, 2, true), (1728, 18, 2, true), (2752, 18, 2, true), (4800, 18, 2, true), (1856, 17, 2, true), (2880, 17, 2, true), (4928, 17, 2, true), (1216, 22, 3, false), (2240, 22, 3, false), (4288, 22, 3, false), (1344, 21, 3, false), (2368, 21, 3, false), (4416, 21, 3, false), (1600, 19, 3, false), (2624, 19, 3, false), (4672, 19, 3, false), (3264, 22, 3, true), (5312, 22, 3, true), (6336, 22, 3, true), (3392, 21, 3, true), (5440, 21, 3, true), (6464, 21, 3, true), (3648, 19, 3, true), (5696, 19, 3, true), (6720, 19, 3, true), (3136, 23, 4, false), (5184, 23, 4, false), (6208, 23, 4, false), (7232, 23, 4, true)],
  [(960, 16, 1, true), (448, 20, 2, false), (704, 18, 2, false), (832, 17, 2, false), (1472, 20, 2, true), (2496, 20, 2, true), (4544, 20, 2, true), (1728, 18, 2, true), (2752, 18, 2, true), (4800, 18, 2, true), (1856, 17, 2, true), (2880, 17, 2, true), (4928, 17, 2, true), (1216, 22, 3, false), (2240, 22, 3, false), (4288, 22, 3, false), (1344, 21, 3, false), (2368, 21, 3, false), (4416, 21, 3, false), (1600, 19, 3, false), (2624, 19, 3, false), (4672, 19, 3, false), (3264, 22, 3, true), (5312, 22, 3, true), (6336, 22, 3, true), (3392, 21, 3, true), (5440, 21, 3, true), (6464, 21, 3, true), (3648, 19, 3, true), (5696, 19, 3, true), (6720, 19, 3, true), (3136, 23, 4, false), (5184, 23, 4, false), (6208, 23, 4, false), (7232, 23, 4, true)],
  [(416, 72, 2, false), (1440, 72, 2, true), (2464, 72, 2, true), (4512, 72, 2, true), (1184, 74, 3, false), (2208, 74, 3, false), (4256, 74, 3, false), (1312, 73, 3, false), (2336, 73, 3, false), (4384, 73, 3, false), (3232, 74, 3, true), (5280, 74, 3, true), (6304, 74, 3, true), (3360, 73, 3, true), (5408, 73, 3, true), (6432, 73, 3, true), (3104, 75, 4, false), (5152, 75, 4, false), (6176, 75, 4, false), (7200, 75, 4, true)],
  [(769, 40, 2, false), (1793, 40, 2, true), (2817, 40, 2, true), (4865, 40, 2, true), (1281, 44, 3, false), (2305, 44, 3, false), (4353, 44, 3, false), (1537, 42, 3, false), (2561, 42, 3, false), (4609, 42, 3, false), (3329, 44, 3, true), (5377, 44, 3, true), (6401, 44, 3, true), (3585, 42, 3, true), (5633, 42, 3, true), (6657, 42, 3, true), (3073, 46, 4, false), (5121, 46, 4, false), (6145, 46, 4, false), (7169, 46, 4, true)],
  [(960, 16, 1, true), (448, 20, 2, false), (704, 18, 2, false), (832, 17, 2, false), (1472, 20, 2, true), (2496, 20, 2, true), (4544, 20, 2, true), (1728, 18, 2, true), (2752, 18, 2, true), (4800, 18, 2, true), (1856, 17, 2, true), (2880, 17, 2, true), (4928, 17, 2, true), (1216, 22, 3, false), (2240, 22, 3, false), (4288, 22, 3, false), (1344, 21, 3, false), (2368, 21, 3, false), (4416, 21, 3, false), (1600, 19, 3, false), (2624, 19, 3, false), (4672, 19, 3, false), (3264, 22, 3, true), (5312, 22, 3, true), (6336, 22, 3, true), (3392, 21, 3, true), (5440, 21, 3, true), (6464, 21, 3, true), (3648, 19, 3, true), (5696, 19, 3, true), (6720, 19, 3, true), (3136, 23, 4, false), (5184, 23, 4, false), (6208, 23, 4, false), (7232, 23, 4, true)]
]
private def c4lin_fano3TriLit : List ℕ := [1793, 2817, 4865, 3329, 5377, 6401, 3585, 5633, 6657, 7169, 3586, 5634, 6658, 7170, 3204, 5252, 6276, 7172, 3336, 5384, 6408, 7176, 1680, 2704, 4752, 3216, 5264, 6288, 3600, 5648, 6672, 7184, 1440, 2464, 4512, 3232, 5280, 6304, 3360, 5408, 6432, 7200, 960, 1472, 2496, 4544, 1728, 2752, 4800, 3264, 5312, 6336, 1856, 2880, 4928, 3392, 5440, 6464, 3648, 5696, 6720, 7232, 1920, 2944, 4992, 3456, 5504, 6528, 3712, 5760, 6784, 7296, 3840, 5888, 6912, 7424, 7680]
set_option maxRecDepth 2000 in
private lemma c4lin_fano3Tri_eq : cands4Lin cmasks_fano3Tri = c4lin_fano3TriLit := by decide
set_option maxRecDepth 2000 in
private lemma complete_fano3Tri : checkConfigComplete cmasks_fano3Tri 10 1 allBlocks3Lit c4lin_fano3TriLit pairs_fano3Tri = true := by decide
set_option maxHeartbeats 2000000 in
private lemma ok_fano3Tri : (pairs_fano3Tri).all (fun sub => checkPairGo 10 1 7 [] sub 0 10 0) = true := by decide

private def cmasks_fano4Conc : List ℕ := [139, 1046, 44, 88, 305, 98, 581]
private def pairs_fano4Conc : List (List (ℕ × ℕ × ℕ × Bool)) := [
  [(388, 40, 2, false), (656, 36, 2, false), (770, 12, 2, false), (1184, 72, 2, false), (1216, 20, 2, false), (1288, 96, 2, false), (1544, 48, 2, false), (2180, 56, 3, false), (4228, 56, 3, false), (2192, 100, 3, false), (4240, 100, 3, false), (2306, 76, 3, false), (4354, 76, 3, false), (2562, 28, 3, false), (4610, 28, 3, false), (3073, 44, 3, false), (5121, 44, 3, false), (3080, 112, 3, false), (5128, 112, 3, false), (6146, 92, 4, false), (1408, 108, 4, false), (1664, 60, 4, false), (3200, 124, 5, false), (5248, 124, 5, false)],
  [(388, 40, 2, false), (672, 10, 2, false), (776, 34, 2, false), (1184, 72, 2, false), (1288, 96, 2, false), (1544, 48, 2, false), (2180, 56, 3, false), (4228, 56, 3, false), (2208, 74, 3, false), (4256, 74, 3, false), (2312, 98, 3, false), (4360, 98, 3, false), (2568, 50, 3, false), (4616, 50, 3, false), (3080, 112, 3, false), (5128, 112, 3, false), (6152, 114, 4, false)],
  [(448, 6, 2, false), (656, 36, 2, false), (776, 34, 2, false), (1216, 20, 2, false), (1288, 96, 2, false), (1544, 48, 2, false), (2192, 100, 3, false), (4240, 100, 3, false), (2240, 22, 3, false), (4288, 22, 3, false), (2312, 98, 3, false), (4360, 98, 3, false), (2568, 50, 3, false), (4616, 50, 3, false), (3080, 112, 3, false), (5128, 112, 3, false), (6152, 114, 4, false)],
  [(388, 40, 2, false), (448, 6, 2, false), (656, 36, 2, false), (672, 10, 2, false), (770, 12, 2, false), (776, 34, 2, false), (1184, 72, 2, false), (1288, 96, 2, false), (2192, 100, 3, false), (4240, 100, 3, false), (2208, 74, 3, false), (4256, 74, 3, false), (2306, 76, 3, false), (4354, 76, 3, false), (2312, 98, 3, false), (4360, 98, 3, false), (3073, 44, 3, false), (5121, 44, 3, false), (6145, 46, 4, false), (896, 46, 4, false), (1408, 108, 4, false), (2432, 110, 5, false), (4480, 110, 5, false)],
  [(448, 6, 2, false), (672, 10, 2, false), (770, 12, 2, false), (1184, 72, 2, false), (1216, 20, 2, false), (2208, 74, 3, false), (4256, 74, 3, false), (2240, 22, 3, false), (4288, 22, 3, false), (2306, 76, 3, false), (4354, 76, 3, false), (2562, 28, 3, false), (4610, 28, 3, false), (6146, 92, 4, false)],
  [(388, 40, 2, false), (448, 6, 2, false), (656, 36, 2, false), (672, 10, 2, false), (770, 12, 2, false), (776, 34, 2, false), (1216, 20, 2, false), (1544, 48, 2, false), (2180, 56, 3, false), (4228, 56, 3, false), (2240, 22, 3, false), (4288, 22, 3, false), (2562, 28, 3, false), (4610, 28, 3, false), (2568, 50, 3, false), (4616, 50, 3, false), (3073, 44, 3, false), (5121, 44, 3, false), (6145, 46, 4, false), (896, 46, 4, false), (1664, 60, 4, false), (2688, 62, 5, false), (4736, 62, 5, false)],
  [(388, 40, 2, false), (1184, 72, 2, false), (1288, 96, 2, false), (1544, 48, 2, false), (1568, 9, 2, false), (2180, 56, 3, false), (4228, 56, 3, false), (2308, 41, 3, false), (4356, 41, 3, false), (3080, 112, 3, false), (5128, 112, 3, false), (3104, 73, 3, false), (5152, 73, 3, false), (6148, 57, 4, false)],
  [(656, 36, 2, false), (1216, 20, 2, false), (1288, 96, 2, false), (1344, 5, 2, false), (1544, 48, 2, false), (2192, 100, 3, false), (4240, 100, 3, false), (2576, 37, 3, false), (4624, 37, 3, false), (3080, 112, 3, false), (5128, 112, 3, false), (3136, 21, 3, false), (5184, 21, 3, false), (6160, 101, 4, false)],
  [(388, 40, 2, false), (656, 36, 2, false), (770, 12, 2, false), (1184, 72, 2, false), (1288, 96, 2, false), (1344, 5, 2, false), (1568, 9, 2, false), (2192, 100, 3, false), (4240, 100, 3, false), (2306, 76, 3, false), (4354, 76, 3, false), (2308, 41, 3, false), (4356, 41, 3, false), (2576, 37, 3, false), (4624, 37, 3, false), (3073, 44, 3, false), (5121, 44, 3, false), (3104, 73, 3, false), (5152, 73, 3, false), (6160, 101, 4, false), (1408, 108, 4, false), (1792, 45, 4, false), (3328, 109, 5, false), (5376, 109, 5, false)],
  [(770, 12, 2, false), (1184, 72, 2, false), (1216, 20, 2, false), (1344, 5, 2, false), (1568, 9, 2, false), (2306, 76, 3, false), (4354, 76, 3, false), (2562, 28, 3, false), (4610, 28, 3, false), (3104, 73, 3, false), (5152, 73, 3, false), (3136, 21, 3, false), (5184, 21, 3, false), (6146, 92, 4, false)],
  [(388, 40, 2, false), (656, 36, 2, false), (770, 12, 2, false), (1216, 20, 2, false), (1344, 5, 2, false), (1544, 48, 2, false), (1568, 9, 2, false), (2180, 56, 3, false), (4228, 56, 3, false), (2308, 41, 3, false), (4356, 41, 3, false), (2562, 28, 3, false), (4610, 28, 3, false), (2576, 37, 3, false), (4624, 37, 3, false), (3073, 44, 3, false), (5121, 44, 3, false), (3136, 21, 3, false), (5184, 21, 3, false), (6148, 57, 4, false), (1664, 60, 4, false), (1792, 45, 4, false), (3584, 61, 5, false), (5632, 61, 5, false)],
  [(776, 34, 2, false), (1288, 96, 2, false), (1544, 48, 2, false), (2312, 98, 3, false), (4360, 98, 3, false), (2568, 50, 3, false), (4616, 50, 3, false), (3080, 112, 3, false), (5128, 112, 3, false), (6152, 114, 4, false)],
  [(388, 40, 2, false), (672, 10, 2, false), (776, 34, 2, false), (1184, 72, 2, false), (1288, 96, 2, false), (1568, 9, 2, false), (2208, 74, 3, false), (4256, 74, 3, false), (2308, 41, 3, false), (4356, 41, 3, false), (2312, 98, 3, false), (4360, 98, 3, false), (2592, 11, 3, false), (4640, 11, 3, false), (3104, 73, 3, false), (5152, 73, 3, false), (6176, 75, 4, false)],
  [(672, 10, 2, false), (1184, 72, 2, false), (1568, 9, 2, false), (2208, 74, 3, false), (4256, 74, 3, false), (2592, 11, 3, false), (4640, 11, 3, false), (3104, 73, 3, false), (5152, 73, 3, false), (6176, 75, 4, false)],
  [(388, 40, 2, false), (672, 10, 2, false), (776, 34, 2, false), (1544, 48, 2, false), (1568, 9, 2, false), (2180, 56, 3, false), (4228, 56, 3, false), (2308, 41, 3, false), (4356, 41, 3, false), (2568, 50, 3, false), (4616, 50, 3, false), (2592, 11, 3, false), (4640, 11, 3, false), (6148, 57, 4, false)],
  [(448, 6, 2, false), (656, 36, 2, false), (776, 34, 2, false), (1288, 96, 2, false), (1344, 5, 2, false), (2192, 100, 3, false), (4240, 100, 3, false), (2312, 98, 3, false), (4360, 98, 3, false), (2368, 7, 3, false), (4416, 7, 3, false), (2576, 37, 3, false), (4624, 37, 3, false), (6160, 101, 4, false)],
  [(448, 6, 2, false), (1216, 20, 2, false), (1344, 5, 2, false), (2240, 22, 3, false), (4288, 22, 3, false), (2368, 7, 3, false), (4416, 7, 3, false), (3136, 21, 3, false), (5184, 21, 3, false), (6208, 23, 4, false)],
  [(448, 6, 2, false), (656, 36, 2, false), (776, 34, 2, false), (1216, 20, 2, false), (1344, 5, 2, false), (1544, 48, 2, false), (2240, 22, 3, false), (4288, 22, 3, false), (2368, 7, 3, false), (4416, 7, 3, false), (2568, 50, 3, false), (4616, 50, 3, false), (2576, 37, 3, false), (4624, 37, 3, false), (3136, 21, 3, false), (5184, 21, 3, false), (6208, 23, 4, false)],
  [(448, 6, 2, false), (672, 10, 2, false), (770, 12, 2, false), (1184, 72, 2, false), (1344, 5, 2, false), (1568, 9, 2, false), (2208, 74, 3, false), (4256, 74, 3, false), (2306, 76, 3, false), (4354, 76, 3, false), (2368, 7, 3, false), (4416, 7, 3, false), (2592, 11, 3, false), (4640, 11, 3, false), (3104, 73, 3, false), (5152, 73, 3, false), (6176, 75, 4, false)],
  [(388, 40, 2, false), (448, 6, 2, false), (656, 36, 2, false), (672, 10, 2, false), (770, 12, 2, false), (776, 34, 2, false), (1344, 5, 2, false), (1568, 9, 2, false), (2308, 41, 3, false), (4356, 41, 3, false), (2368, 7, 3, false), (4416, 7, 3, false), (2576, 37, 3, false), (4624, 37, 3, false), (2592, 11, 3, false), (4640, 11, 3, false), (3073, 44, 3, false), (5121, 44, 3, false), (6145, 46, 4, false), (896, 46, 4, false), (1792, 45, 4, false), (2816, 47, 5, false), (4864, 47, 5, false)],
  [(448, 6, 2, false), (672, 10, 2, false), (770, 12, 2, false), (1216, 20, 2, false), (1344, 5, 2, false), (1568, 9, 2, false), (2240, 22, 3, false), (4288, 22, 3, false), (2368, 7, 3, false), (4416, 7, 3, false), (2562, 28, 3, false), (4610, 28, 3, false), (2592, 11, 3, false), (4640, 11, 3, false), (3136, 21, 3, false), (5184, 21, 3, false), (6208, 23, 4, false)]
]
set_option maxRecDepth 2000 in
private lemma complete_fano4Conc : checkConfigComplete cmasks_fano4Conc 11 0 allBlocks3Lit [] pairs_fano4Conc = true := by decide
set_option maxHeartbeats 2000000 in
private lemma ok_fano4Conc : (pairs_fano4Conc).all (fun sub => checkPairGo 11 0 7 [] sub 0 11 0) = true := by decide

private def cmasks_fano4Oval : List ℕ := [11, 150, 300, 600, 49, 1122, 69]
private def pairs_fano4Oval : List (List (ℕ × ℕ × ℕ × Bool)) := [
  [(385, 40, 2, false), (641, 36, 2, false), (770, 80, 2, false), (1153, 12, 2, false), (1160, 80, 2, false), (2177, 44, 3, false), (4225, 44, 3, false), (2184, 112, 3, false), (4232, 112, 3, false), (2306, 88, 3, false), (4354, 88, 3, false), (2562, 84, 3, false), (4610, 84, 3, false), (6146, 92, 4, false)],
  [(385, 40, 2, false), (769, 34, 2, false), (770, 80, 2, false), (1160, 80, 2, false), (1281, 10, 2, false), (2184, 112, 3, false), (4232, 112, 3, false), (2305, 42, 3, false), (4353, 42, 3, false), (2306, 88, 3, false), (4354, 88, 3, false), (3080, 82, 3, false), (5128, 82, 3, false), (6152, 114, 4, false)],
  [(641, 36, 2, false), (769, 34, 2, false), (770, 80, 2, false), (1160, 80, 2, false), (1537, 6, 2, false), (2184, 112, 3, false), (4232, 112, 3, false), (2561, 38, 3, false), (4609, 38, 3, false), (2562, 84, 3, false), (4610, 84, 3, false), (3080, 82, 3, false), (5128, 82, 3, false), (6152, 114, 4, false)],
  [(385, 40, 2, false), (641, 36, 2, false), (769, 34, 2, false), (1153, 12, 2, false), (1281, 10, 2, false), (1537, 6, 2, false), (2177, 44, 3, false), (4225, 44, 3, false), (2305, 42, 3, false), (4353, 42, 3, false), (2561, 38, 3, false), (4609, 38, 3, false), (3073, 14, 3, false), (5121, 14, 3, false), (6145, 46, 4, false)],
  [(770, 80, 2, false), (1153, 12, 2, false), (1160, 80, 2, false), (1281, 10, 2, false), (1537, 6, 2, false), (2306, 88, 3, false), (4354, 88, 3, false), (2562, 84, 3, false), (4610, 84, 3, false), (3073, 14, 3, false), (5121, 14, 3, false), (3080, 82, 3, false), (5128, 82, 3, false), (6146, 92, 4, false)],
  [(385, 40, 2, false), (641, 36, 2, false), (769, 34, 2, false), (1153, 12, 2, false), (1281, 10, 2, false), (1537, 6, 2, false), (2177, 44, 3, false), (4225, 44, 3, false), (2305, 42, 3, false), (4353, 42, 3, false), (2561, 38, 3, false), (4609, 38, 3, false), (3073, 14, 3, false), (5121, 14, 3, false), (6145, 46, 4, false)],
  [(385, 40, 2, false), (448, 17, 2, false), (672, 65, 2, false), (770, 80, 2, false), (1160, 80, 2, false), (1296, 65, 2, false), (1540, 17, 2, false), (2184, 112, 3, false), (4232, 112, 3, false), (2208, 73, 3, false), (4256, 73, 3, false), (2306, 88, 3, false), (4354, 88, 3, false), (2320, 97, 3, false), (4368, 97, 3, false), (2564, 49, 3, false), (4612, 49, 3, false), (3076, 25, 3, false), (5124, 25, 3, false), (6148, 57, 4, false), (896, 113, 4, false), (1408, 89, 4, false), (2432, 121, 5, false), (4480, 121, 5, false)],
  [(448, 17, 2, false), (641, 36, 2, false), (672, 65, 2, false), (770, 80, 2, false), (1160, 80, 2, false), (1296, 65, 2, false), (1540, 17, 2, false), (2184, 112, 3, false), (4232, 112, 3, false), (2240, 21, 3, false), (4288, 21, 3, false), (2320, 97, 3, false), (4368, 97, 3, false), (2562, 84, 3, false), (4610, 84, 3, false), (2564, 49, 3, false), (4612, 49, 3, false), (3088, 69, 3, false), (5136, 69, 3, false), (6160, 101, 4, false), (896, 113, 4, false), (1664, 85, 4, false), (2688, 117, 5, false), (4736, 117, 5, false)],
  [(385, 40, 2, false), (641, 36, 2, false), (672, 65, 2, false), (1153, 12, 2, false), (1296, 65, 2, false), (2177, 44, 3, false), (4225, 44, 3, false), (2208, 73, 3, false), (4256, 73, 3, false), (2320, 97, 3, false), (4368, 97, 3, false), (3088, 69, 3, false), (5136, 69, 3, false), (6160, 101, 4, false)],
  [(448, 17, 2, false), (672, 65, 2, false), (770, 80, 2, false), (1153, 12, 2, false), (1160, 80, 2, false), (1296, 65, 2, false), (1540, 17, 2, false), (2208, 73, 3, false), (4256, 73, 3, false), (2240, 21, 3, false), (4288, 21, 3, false), (2306, 88, 3, false), (4354, 88, 3, false), (2562, 84, 3, false), (4610, 84, 3, false), (3076, 25, 3, false), (5124, 25, 3, false), (3088, 69, 3, false), (5136, 69, 3, false), (6146, 92, 4, false), (1408, 89, 4, false), (1664, 85, 4, false), (3200, 93, 5, false), (5248, 93, 5, false)],
  [(385, 40, 2, false), (448, 17, 2, false), (641, 36, 2, false), (1153, 12, 2, false), (1540, 17, 2, false), (2177, 44, 3, false), (4225, 44, 3, false), (2240, 21, 3, false), (4288, 21, 3, false), (2564, 49, 3, false), (4612, 49, 3, false), (3076, 25, 3, false), (5124, 25, 3, false), (6148, 57, 4, false)],
  [(448, 17, 2, false), (672, 65, 2, false), (769, 34, 2, false), (770, 80, 2, false), (1160, 80, 2, false), (1296, 65, 2, false), (1540, 17, 2, false), (2184, 112, 3, false), (4232, 112, 3, false), (2320, 97, 3, false), (4368, 97, 3, false), (2368, 19, 3, false), (4416, 19, 3, false), (2564, 49, 3, false), (4612, 49, 3, false), (2592, 67, 3, false), (4640, 67, 3, false), (3080, 82, 3, false), (5128, 82, 3, false), (6152, 114, 4, false), (896, 113, 4, false), (1792, 83, 4, false), (2816, 115, 5, false), (4864, 115, 5, false)],
  [(385, 40, 2, false), (672, 65, 2, false), (769, 34, 2, false), (1281, 10, 2, false), (1296, 65, 2, false), (2208, 73, 3, false), (4256, 73, 3, false), (2305, 42, 3, false), (4353, 42, 3, false), (2320, 97, 3, false), (4368, 97, 3, false), (2592, 67, 3, false), (4640, 67, 3, false), (6176, 75, 4, false)],
  [(448, 17, 2, false), (672, 65, 2, false), (770, 80, 2, false), (1160, 80, 2, false), (1281, 10, 2, false), (1296, 65, 2, false), (1540, 17, 2, false), (2208, 73, 3, false), (4256, 73, 3, false), (2306, 88, 3, false), (4354, 88, 3, false), (2368, 19, 3, false), (4416, 19, 3, false), (2592, 67, 3, false), (4640, 67, 3, false), (3076, 25, 3, false), (5124, 25, 3, false), (3080, 82, 3, false), (5128, 82, 3, false), (6176, 75, 4, false), (1408, 89, 4, false), (1792, 83, 4, false), (3328, 91, 5, false), (5376, 91, 5, false)],
  [(385, 40, 2, false), (448, 17, 2, false), (769, 34, 2, false), (1281, 10, 2, false), (1540, 17, 2, false), (2305, 42, 3, false), (4353, 42, 3, false), (2368, 19, 3, false), (4416, 19, 3, false), (2564, 49, 3, false), (4612, 49, 3, false), (3076, 25, 3, false), (5124, 25, 3, false), (6148, 57, 4, false)],
  [(641, 36, 2, false), (672, 65, 2, false), (769, 34, 2, false), (1296, 65, 2, false), (1537, 6, 2, false), (2320, 97, 3, false), (4368, 97, 3, false), (2561, 38, 3, false), (4609, 38, 3, false), (2592, 67, 3, false), (4640, 67, 3, false), (3088, 69, 3, false), (5136, 69, 3, false), (6160, 101, 4, false)],
  [(448, 17, 2, false), (672, 65, 2, false), (770, 80, 2, false), (1160, 80, 2, false), (1296, 65, 2, false), (1537, 6, 2, false), (1540, 17, 2, false), (2240, 21, 3, false), (4288, 21, 3, false), (2368, 19, 3, false), (4416, 19, 3, false), (2562, 84, 3, false), (4610, 84, 3, false), (2592, 67, 3, false), (4640, 67, 3, false), (3080, 82, 3, false), (5128, 82, 3, false), (3088, 69, 3, false), (5136, 69, 3, false), (6208, 23, 4, false), (1664, 85, 4, false), (1792, 83, 4, false), (3584, 87, 5, false), (5632, 87, 5, false)],
  [(448, 17, 2, false), (641, 36, 2, false), (769, 34, 2, false), (1537, 6, 2, false), (1540, 17, 2, false), (2240, 21, 3, false), (4288, 21, 3, false), (2368, 19, 3, false), (4416, 19, 3, false), (2561, 38, 3, false), (4609, 38, 3, false), (2564, 49, 3, false), (4612, 49, 3, false), (6208, 23, 4, false)],
  [(672, 65, 2, false), (1153, 12, 2, false), (1281, 10, 2, false), (1296, 65, 2, false), (1537, 6, 2, false), (2208, 73, 3, false), (4256, 73, 3, false), (2592, 67, 3, false), (4640, 67, 3, false), (3073, 14, 3, false), (5121, 14, 3, false), (3088, 69, 3, false), (5136, 69, 3, false), (6176, 75, 4, false)],
  [(385, 40, 2, false), (641, 36, 2, false), (769, 34, 2, false), (1153, 12, 2, false), (1281, 10, 2, false), (1537, 6, 2, false), (2177, 44, 3, false), (4225, 44, 3, false), (2305, 42, 3, false), (4353, 42, 3, false), (2561, 38, 3, false), (4609, 38, 3, false), (3073, 14, 3, false), (5121, 14, 3, false), (6145, 46, 4, false)],
  [(448, 17, 2, false), (1153, 12, 2, false), (1281, 10, 2, false), (1537, 6, 2, false), (1540, 17, 2, false), (2240, 21, 3, false), (4288, 21, 3, false), (2368, 19, 3, false), (4416, 19, 3, false), (3073, 14, 3, false), (5121, 14, 3, false), (3076, 25, 3, false), (5124, 25, 3, false), (6208, 23, 4, false)]
]
set_option maxRecDepth 2000 in
private lemma complete_fano4Oval : checkConfigComplete cmasks_fano4Oval 11 0 allBlocks3Lit [] pairs_fano4Oval = true := by decide
set_option maxHeartbeats 2000000 in
private lemma ok_fano4Oval : (pairs_fano4Oval).all (fun sub => checkPairGo 11 0 7 [] sub 0 11 0) = true := by decide

private def cmasks_k7N36_3 : List ℕ := [195, 332, 432, 21, 41, 38, 26]
private def pairs_k7N36_3 : List (List (ℕ × ℕ × ℕ × Bool)) := [
  [(592, 48, 2, false), (1104, 48, 2, false), (2128, 48, 2, false), (4176, 48, 2, false), (608, 72, 2, false), (1120, 72, 2, false), (2144, 72, 2, false), (4192, 72, 2, false), (644, 80, 2, false), (1156, 80, 2, false), (2180, 80, 2, false), (4228, 80, 2, false), (648, 40, 2, false), (1160, 40, 2, false), (2184, 40, 2, false), (4232, 40, 2, false), (769, 96, 2, false), (1281, 96, 2, false), (2305, 96, 2, false), (4353, 96, 2, false), (770, 24, 2, false), (1282, 24, 2, false), (2306, 24, 2, false), (4354, 24, 2, false), (1616, 48, 2, true), (2640, 48, 2, true), (3152, 48, 2, true), (4688, 48, 2, true), (5200, 48, 2, true), (6224, 48, 2, true), (1632, 72, 2, true), (2656, 72, 2, true), (3168, 72, 2, true), (4704, 72, 2, true), (5216, 72, 2, true), (6240, 72, 2, true), (1668, 80, 2, true), (2692, 80, 2, true), (3204, 80, 2, true), (4740, 80, 2, true), (5252, 80, 2, true), (6276, 80, 2, true), (1672, 40, 2, true), (2696, 40, 2, true), (3208, 40, 2, true), (4744, 40, 2, true), (5256, 40, 2, true), (6280, 40, 2, true), (1793, 96, 2, true), (2817, 96, 2, true), (3329, 96, 2, true), (4865, 96, 2, true), (5377, 96, 2, true), (6401, 96, 2, true), (1794, 24, 2, true), (2818, 24, 2, true), (3330, 24, 2, true), (4866, 24, 2, true), (5378, 24, 2, true), (6402, 24, 2, true), (1600, 124, 5, false), (2624, 124, 5, false), (3136, 124, 5, false), (4672, 124, 5, false), (5184, 124, 5, false), (6208, 124, 5, false), (3648, 124, 5, true), (5696, 124, 5, true), (6720, 124, 5, true), (7232, 124, 5, true)],
  [(592, 48, 2, false), (1104, 48, 2, false), (2128, 48, 2, false), (4176, 48, 2, false), (608, 72, 2, false), (1120, 72, 2, false), (2144, 72, 2, false), (4192, 72, 2, false), (644, 80, 2, false), (1156, 80, 2, false), (2180, 80, 2, false), (4228, 80, 2, false), (648, 40, 2, false), (1160, 40, 2, false), (2184, 40, 2, false), (4232, 40, 2, false), (769, 96, 2, false), (1281, 96, 2, false), (2305, 96, 2, false), (4353, 96, 2, false), (770, 24, 2, false), (1282, 24, 2, false), (2306, 24, 2, false), (4354, 24, 2, false), (1616, 48, 2, true), (2640, 48, 2, true), (3152, 48, 2, true), (4688, 48, 2, true), (5200, 48, 2, true), (6224, 48, 2, true), (1632, 72, 2, true), (2656, 72, 2, true), (3168, 72, 2, true), (4704, 72, 2, true), (5216, 72, 2, true), (6240, 72, 2, true), (1668, 80, 2, true), (2692, 80, 2, true), (3204, 80, 2, true), (4740, 80, 2, true), (5252, 80, 2, true), (6276, 80, 2, true), (1672, 40, 2, true), (2696, 40, 2, true), (3208, 40, 2, true), (4744, 40, 2, true), (5256, 40, 2, true), (6280, 40, 2, true), (1793, 96, 2, true), (2817, 96, 2, true), (3329, 96, 2, true), (4865, 96, 2, true), (5377, 96, 2, true), (6401, 96, 2, true), (1794, 24, 2, true), (2818, 24, 2, true), (3330, 24, 2, true), (4866, 24, 2, true), (5378, 24, 2, true), (6402, 24, 2, true), (1664, 122, 5, false), (2688, 122, 5, false), (3200, 122, 5, false), (4736, 122, 5, false), (5248, 122, 5, false), (6272, 122, 5, false), (3712, 122, 5, true), (5760, 122, 5, true), (6784, 122, 5, true), (7296, 122, 5, true)],
  [(592, 48, 2, false), (1104, 48, 2, false), (2128, 48, 2, false), (4176, 48, 2, false), (644, 80, 2, false), (1156, 80, 2, false), (2180, 80, 2, false), (4228, 80, 2, false), (769, 96, 2, false), (1281, 96, 2, false), (2305, 96, 2, false), (4353, 96, 2, false), (1616, 48, 2, true), (2640, 48, 2, true), (3152, 48, 2, true), (4688, 48, 2, true), (5200, 48, 2, true), (6224, 48, 2, true), (1668, 80, 2, true), (2692, 80, 2, true), (3204, 80, 2, true), (4740, 80, 2, true), (5252, 80, 2, true), (6276, 80, 2, true), (1793, 96, 2, true), (2817, 96, 2, true), (3329, 96, 2, true), (4865, 96, 2, true), (5377, 96, 2, true), (6401, 96, 2, true), (1537, 102, 4, false), (2561, 102, 4, false), (3073, 102, 4, false), (4609, 102, 4, false), (5121, 102, 4, false), (6145, 102, 4, false), (3585, 102, 4, true), (5633, 102, 4, true), (6657, 102, 4, true), (7169, 102, 4, true)],
  [(608, 72, 2, false), (1120, 72, 2, false), (2144, 72, 2, false), (4192, 72, 2, false), (648, 40, 2, false), (1160, 40, 2, false), (2184, 40, 2, false), (4232, 40, 2, false), (769, 96, 2, false), (1281, 96, 2, false), (2305, 96, 2, false), (4353, 96, 2, false), (1632, 72, 2, true), (2656, 72, 2, true), (3168, 72, 2, true), (4704, 72, 2, true), (5216, 72, 2, true), (6240, 72, 2, true), (1672, 40, 2, true), (2696, 40, 2, true), (3208, 40, 2, true), (4744, 40, 2, true), (5256, 40, 2, true), (6280, 40, 2, true), (1793, 96, 2, true), (2817, 96, 2, true), (3329, 96, 2, true), (4865, 96, 2, true), (5377, 96, 2, true), (6401, 96, 2, true), (1537, 102, 4, false), (2561, 102, 4, false), (3073, 102, 4, false), (4609, 102, 4, false), (5121, 102, 4, false), (6145, 102, 4, false), (3585, 102, 4, true), (5633, 102, 4, true), (6657, 102, 4, true), (7169, 102, 4, true)],
  [(608, 72, 2, false), (1120, 72, 2, false), (2144, 72, 2, false), (4192, 72, 2, false), (644, 80, 2, false), (1156, 80, 2, false), (2180, 80, 2, false), (4228, 80, 2, false), (770, 24, 2, false), (1282, 24, 2, false), (2306, 24, 2, false), (4354, 24, 2, false), (1632, 72, 2, true), (2656, 72, 2, true), (3168, 72, 2, true), (4704, 72, 2, true), (5216, 72, 2, true), (6240, 72, 2, true), (1668, 80, 2, true), (2692, 80, 2, true), (3204, 80, 2, true), (4740, 80, 2, true), (5252, 80, 2, true), (6276, 80, 2, true), (1794, 24, 2, true), (2818, 24, 2, true), (3330, 24, 2, true), (4866, 24, 2, true), (5378, 24, 2, true), (6402, 24, 2, true), (1538, 30, 4, false), (2562, 30, 4, false), (3074, 30, 4, false), (4610, 30, 4, false), (5122, 30, 4, false), (6146, 30, 4, false), (3586, 30, 4, true), (5634, 30, 4, true), (6658, 30, 4, true), (7170, 30, 4, true)],
  [(592, 48, 2, false), (1104, 48, 2, false), (2128, 48, 2, false), (4176, 48, 2, false), (648, 40, 2, false), (1160, 40, 2, false), (2184, 40, 2, false), (4232, 40, 2, false), (770, 24, 2, false), (1282, 24, 2, false), (2306, 24, 2, false), (4354, 24, 2, false), (1616, 48, 2, true), (2640, 48, 2, true), (3152, 48, 2, true), (4688, 48, 2, true), (5200, 48, 2, true), (6224, 48, 2, true), (1672, 40, 2, true), (2696, 40, 2, true), (3208, 40, 2, true), (4744, 40, 2, true), (5256, 40, 2, true), (6280, 40, 2, true), (1794, 24, 2, true), (2818, 24, 2, true), (3330, 24, 2, true), (4866, 24, 2, true), (5378, 24, 2, true), (6402, 24, 2, true), (1538, 30, 4, false), (2562, 30, 4, false), (3074, 30, 4, false), (4610, 30, 4, false), (5122, 30, 4, false), (6146, 30, 4, false), (3586, 30, 4, true), (5634, 30, 4, true), (6658, 30, 4, true), (7170, 30, 4, true)],
  [(592, 48, 2, false), (1104, 48, 2, false), (2128, 48, 2, false), (4176, 48, 2, false), (608, 72, 2, false), (1120, 72, 2, false), (2144, 72, 2, false), (4192, 72, 2, false), (644, 80, 2, false), (1156, 80, 2, false), (2180, 80, 2, false), (4228, 80, 2, false), (648, 40, 2, false), (1160, 40, 2, false), (2184, 40, 2, false), (4232, 40, 2, false), (769, 96, 2, false), (1281, 96, 2, false), (2305, 96, 2, false), (4353, 96, 2, false), (770, 24, 2, false), (1282, 24, 2, false), (2306, 24, 2, false), (4354, 24, 2, false), (1616, 48, 2, true), (2640, 48, 2, true), (3152, 48, 2, true), (4688, 48, 2, true), (5200, 48, 2, true), (6224, 48, 2, true), (1632, 72, 2, true), (2656, 72, 2, true), (3168, 72, 2, true), (4704, 72, 2, true), (5216, 72, 2, true), (6240, 72, 2, true), (1668, 80, 2, true), (2692, 80, 2, true), (3204, 80, 2, true), (4740, 80, 2, true), (5252, 80, 2, true), (6276, 80, 2, true), (1672, 40, 2, true), (2696, 40, 2, true), (3208, 40, 2, true), (4744, 40, 2, true), (5256, 40, 2, true), (6280, 40, 2, true), (1793, 96, 2, true), (2817, 96, 2, true), (3329, 96, 2, true), (4865, 96, 2, true), (5377, 96, 2, true), (6401, 96, 2, true), (1794, 24, 2, true), (2818, 24, 2, true), (3330, 24, 2, true), (4866, 24, 2, true), (5378, 24, 2, true), (6402, 24, 2, true), (1792, 121, 5, false), (2816, 121, 5, false), (3328, 121, 5, false), (4864, 121, 5, false), (5376, 121, 5, false), (6400, 121, 5, false), (3840, 121, 5, true), (5888, 121, 5, true), (6912, 121, 5, true), (7424, 121, 5, true)],
  [(592, 48, 2, false), (1104, 48, 2, false), (2128, 48, 2, false), (4176, 48, 2, false), (644, 80, 2, false), (1156, 80, 2, false), (2180, 80, 2, false), (4228, 80, 2, false), (769, 96, 2, false), (1281, 96, 2, false), (2305, 96, 2, false), (4353, 96, 2, false), (1616, 48, 2, true), (2640, 48, 2, true), (3152, 48, 2, true), (4688, 48, 2, true), (5200, 48, 2, true), (6224, 48, 2, true), (1668, 80, 2, true), (2692, 80, 2, true), (3204, 80, 2, true), (4740, 80, 2, true), (5252, 80, 2, true), (6276, 80, 2, true), (1793, 96, 2, true), (2817, 96, 2, true), (3329, 96, 2, true), (4865, 96, 2, true), (5377, 96, 2, true), (6401, 96, 2, true), (1540, 85, 4, false), (2564, 85, 4, false), (3076, 85, 4, false), (4612, 85, 4, false), (5124, 85, 4, false), (6148, 85, 4, false), (3588, 85, 4, true), (5636, 85, 4, true), (6660, 85, 4, true), (7172, 85, 4, true)],
  [(608, 72, 2, false), (1120, 72, 2, false), (2144, 72, 2, false), (4192, 72, 2, false), (648, 40, 2, false), (1160, 40, 2, false), (2184, 40, 2, false), (4232, 40, 2, false), (769, 96, 2, false), (1281, 96, 2, false), (2305, 96, 2, false), (4353, 96, 2, false), (1632, 72, 2, true), (2656, 72, 2, true), (3168, 72, 2, true), (4704, 72, 2, true), (5216, 72, 2, true), (6240, 72, 2, true), (1672, 40, 2, true), (2696, 40, 2, true), (3208, 40, 2, true), (4744, 40, 2, true), (5256, 40, 2, true), (6280, 40, 2, true), (1793, 96, 2, true), (2817, 96, 2, true), (3329, 96, 2, true), (4865, 96, 2, true), (5377, 96, 2, true), (6401, 96, 2, true), (1544, 45, 4, false), (2568, 45, 4, false), (3080, 45, 4, false), (4616, 45, 4, false), (5128, 45, 4, false), (6152, 45, 4, false), (3592, 45, 4, true), (5640, 45, 4, true), (6664, 45, 4, true), (7176, 45, 4, true)],
  [(608, 72, 2, false), (1120, 72, 2, false), (2144, 72, 2, false), (4192, 72, 2, false), (644, 80, 2, false), (1156, 80, 2, false), (2180, 80, 2, false), (4228, 80, 2, false), (770, 24, 2, false), (1282, 24, 2, false), (2306, 24, 2, false), (4354, 24, 2, false), (1632, 72, 2, true), (2656, 72, 2, true), (3168, 72, 2, true), (4704, 72, 2, true), (5216, 72, 2, true), (6240, 72, 2, true), (1668, 80, 2, true), (2692, 80, 2, true), (3204, 80, 2, true), (4740, 80, 2, true), (5252, 80, 2, true), (6276, 80, 2, true), (1794, 24, 2, true), (2818, 24, 2, true), (3330, 24, 2, true), (4866, 24, 2, true), (5378, 24, 2, true), (6402, 24, 2, true), (1540, 85, 4, false), (2564, 85, 4, false), (3076, 85, 4, false), (4612, 85, 4, false), (5124, 85, 4, false), (6148, 85, 4, false), (3588, 85, 4, true), (5636, 85, 4, true), (6660, 85, 4, true), (7172, 85, 4, true)],
  [(592, 48, 2, false), (1104, 48, 2, false), (2128, 48, 2, false), (4176, 48, 2, false), (648, 40, 2, false), (1160, 40, 2, false), (2184, 40, 2, false), (4232, 40, 2, false), (770, 24, 2, false), (1282, 24, 2, false), (2306, 24, 2, false), (4354, 24, 2, false), (1616, 48, 2, true), (2640, 48, 2, true), (3152, 48, 2, true), (4688, 48, 2, true), (5200, 48, 2, true), (6224, 48, 2, true), (1672, 40, 2, true), (2696, 40, 2, true), (3208, 40, 2, true), (4744, 40, 2, true), (5256, 40, 2, true), (6280, 40, 2, true), (1794, 24, 2, true), (2818, 24, 2, true), (3330, 24, 2, true), (4866, 24, 2, true), (5378, 24, 2, true), (6402, 24, 2, true), (1544, 45, 4, false), (2568, 45, 4, false), (3080, 45, 4, false), (4616, 45, 4, false), (5128, 45, 4, false), (6152, 45, 4, false), (3592, 45, 4, true), (5640, 45, 4, true), (6664, 45, 4, true), (7176, 45, 4, true)],
  [(592, 48, 2, false), (1104, 48, 2, false), (2128, 48, 2, false), (4176, 48, 2, false), (644, 80, 2, false), (1156, 80, 2, false), (2180, 80, 2, false), (4228, 80, 2, false), (769, 96, 2, false), (1281, 96, 2, false), (2305, 96, 2, false), (4353, 96, 2, false), (1616, 48, 2, true), (2640, 48, 2, true), (3152, 48, 2, true), (4688, 48, 2, true), (5200, 48, 2, true), (6224, 48, 2, true), (1668, 80, 2, true), (2692, 80, 2, true), (3204, 80, 2, true), (4740, 80, 2, true), (5252, 80, 2, true), (6276, 80, 2, true), (1793, 96, 2, true), (2817, 96, 2, true), (3329, 96, 2, true), (4865, 96, 2, true), (5377, 96, 2, true), (6401, 96, 2, true), (1552, 51, 4, false), (2576, 51, 4, false), (3088, 51, 4, false), (4624, 51, 4, false), (5136, 51, 4, false), (6160, 51, 4, false), (3600, 51, 4, true), (5648, 51, 4, true), (6672, 51, 4, true), (7184, 51, 4, true)],
  [(608, 72, 2, false), (1120, 72, 2, false), (2144, 72, 2, false), (4192, 72, 2, false), (648, 40, 2, false), (1160, 40, 2, false), (2184, 40, 2, false), (4232, 40, 2, false), (769, 96, 2, false), (1281, 96, 2, false), (2305, 96, 2, false), (4353, 96, 2, false), (1632, 72, 2, true), (2656, 72, 2, true), (3168, 72, 2, true), (4704, 72, 2, true), (5216, 72, 2, true), (6240, 72, 2, true), (1672, 40, 2, true), (2696, 40, 2, true), (3208, 40, 2, true), (4744, 40, 2, true), (5256, 40, 2, true), (6280, 40, 2, true), (1793, 96, 2, true), (2817, 96, 2, true), (3329, 96, 2, true), (4865, 96, 2, true), (5377, 96, 2, true), (6401, 96, 2, true), (1568, 75, 4, false), (2592, 75, 4, false), (3104, 75, 4, false), (4640, 75, 4, false), (5152, 75, 4, false), (6176, 75, 4, false), (3616, 75, 4, true), (5664, 75, 4, true), (6688, 75, 4, true), (7200, 75, 4, true)],
  [(608, 72, 2, false), (1120, 72, 2, false), (2144, 72, 2, false), (4192, 72, 2, false), (644, 80, 2, false), (1156, 80, 2, false), (2180, 80, 2, false), (4228, 80, 2, false), (770, 24, 2, false), (1282, 24, 2, false), (2306, 24, 2, false), (4354, 24, 2, false), (1632, 72, 2, true), (2656, 72, 2, true), (3168, 72, 2, true), (4704, 72, 2, true), (5216, 72, 2, true), (6240, 72, 2, true), (1668, 80, 2, true), (2692, 80, 2, true), (3204, 80, 2, true), (4740, 80, 2, true), (5252, 80, 2, true), (6276, 80, 2, true), (1794, 24, 2, true), (2818, 24, 2, true), (3330, 24, 2, true), (4866, 24, 2, true), (5378, 24, 2, true), (6402, 24, 2, true), (1568, 75, 4, false), (2592, 75, 4, false), (3104, 75, 4, false), (4640, 75, 4, false), (5152, 75, 4, false), (6176, 75, 4, false), (3616, 75, 4, true), (5664, 75, 4, true), (6688, 75, 4, true), (7200, 75, 4, true)],
  [(592, 48, 2, false), (1104, 48, 2, false), (2128, 48, 2, false), (4176, 48, 2, false), (648, 40, 2, false), (1160, 40, 2, false), (2184, 40, 2, false), (4232, 40, 2, false), (770, 24, 2, false), (1282, 24, 2, false), (2306, 24, 2, false), (4354, 24, 2, false), (1616, 48, 2, true), (2640, 48, 2, true), (3152, 48, 2, true), (4688, 48, 2, true), (5200, 48, 2, true), (6224, 48, 2, true), (1672, 40, 2, true), (2696, 40, 2, true), (3208, 40, 2, true), (4744, 40, 2, true), (5256, 40, 2, true), (6280, 40, 2, true), (1794, 24, 2, true), (2818, 24, 2, true), (3330, 24, 2, true), (4866, 24, 2, true), (5378, 24, 2, true), (6402, 24, 2, true), (1552, 51, 4, false), (2576, 51, 4, false), (3088, 51, 4, false), (4624, 51, 4, false), (5136, 51, 4, false), (6160, 51, 4, false), (3600, 51, 4, true), (5648, 51, 4, true), (6672, 51, 4, true), (7184, 51, 4, true)],
  [(769, 96, 2, false), (1281, 96, 2, false), (2305, 96, 2, false), (4353, 96, 2, false), (1793, 96, 2, true), (2817, 96, 2, true), (3329, 96, 2, true), (4865, 96, 2, true), (5377, 96, 2, true), (6401, 96, 2, true), (1537, 102, 4, false), (2561, 102, 4, false), (3073, 102, 4, false), (4609, 102, 4, false), (5121, 102, 4, false), (6145, 102, 4, false), (3585, 102, 4, true), (5633, 102, 4, true), (6657, 102, 4, true), (7169, 102, 4, true)],
  [(644, 80, 2, false), (1156, 80, 2, false), (2180, 80, 2, false), (4228, 80, 2, false), (1668, 80, 2, true), (2692, 80, 2, true), (3204, 80, 2, true), (4740, 80, 2, true), (5252, 80, 2, true), (6276, 80, 2, true), (1540, 85, 4, false), (2564, 85, 4, false), (3076, 85, 4, false), (4612, 85, 4, false), (5124, 85, 4, false), (6148, 85, 4, false), (3588, 85, 4, true), (5636, 85, 4, true), (6660, 85, 4, true), (7172, 85, 4, true)],
  [(592, 48, 2, false), (1104, 48, 2, false), (2128, 48, 2, false), (4176, 48, 2, false), (1616, 48, 2, true), (2640, 48, 2, true), (3152, 48, 2, true), (4688, 48, 2, true), (5200, 48, 2, true), (6224, 48, 2, true), (1552, 51, 4, false), (2576, 51, 4, false), (3088, 51, 4, false), (4624, 51, 4, false), (5136, 51, 4, false), (6160, 51, 4, false), (3600, 51, 4, true), (5648, 51, 4, true), (6672, 51, 4, true), (7184, 51, 4, true)],
  [(608, 72, 2, false), (1120, 72, 2, false), (2144, 72, 2, false), (4192, 72, 2, false), (1632, 72, 2, true), (2656, 72, 2, true), (3168, 72, 2, true), (4704, 72, 2, true), (5216, 72, 2, true), (6240, 72, 2, true), (1568, 75, 4, false), (2592, 75, 4, false), (3104, 75, 4, false), (4640, 75, 4, false), (5152, 75, 4, false), (6176, 75, 4, false), (3616, 75, 4, true), (5664, 75, 4, true), (6688, 75, 4, true), (7200, 75, 4, true)],
  [(648, 40, 2, false), (1160, 40, 2, false), (2184, 40, 2, false), (4232, 40, 2, false), (1672, 40, 2, true), (2696, 40, 2, true), (3208, 40, 2, true), (4744, 40, 2, true), (5256, 40, 2, true), (6280, 40, 2, true), (1544, 45, 4, false), (2568, 45, 4, false), (3080, 45, 4, false), (4616, 45, 4, false), (5128, 45, 4, false), (6152, 45, 4, false), (3592, 45, 4, true), (5640, 45, 4, true), (6664, 45, 4, true), (7176, 45, 4, true)],
  [(770, 24, 2, false), (1282, 24, 2, false), (2306, 24, 2, false), (4354, 24, 2, false), (1794, 24, 2, true), (2818, 24, 2, true), (3330, 24, 2, true), (4866, 24, 2, true), (5378, 24, 2, true), (6402, 24, 2, true), (1538, 30, 4, false), (2562, 30, 4, false), (3074, 30, 4, false), (4610, 30, 4, false), (5122, 30, 4, false), (6146, 30, 4, false), (3586, 30, 4, true), (5634, 30, 4, true), (6658, 30, 4, true), (7170, 30, 4, true)]
]
private def c4lin_k7N36_3Lit : List ℕ := [1793, 2817, 4865, 3329, 5377, 6401, 3585, 5633, 6657, 7169, 1794, 2818, 4866, 3330, 5378, 6402, 3586, 5634, 6658, 7170, 1668, 2692, 4740, 3204, 5252, 6276, 3588, 5636, 6660, 7172, 1672, 2696, 4744, 3208, 5256, 6280, 3592, 5640, 6664, 7176, 1616, 2640, 4688, 3152, 5200, 6224, 3600, 5648, 6672, 7184, 1632, 2656, 4704, 3168, 5216, 6240, 3616, 5664, 6688, 7200, 3648, 5696, 6720, 7232, 3712, 5760, 6784, 7296, 3840, 5888, 6912, 7424, 7680]
set_option maxRecDepth 2000 in
private lemma c4lin_k7N36_3_eq : cands4Lin cmasks_k7N36_3 = c4lin_k7N36_3Lit := by decide
set_option maxRecDepth 2000 in
private lemma complete_k7N36_3 : checkConfigComplete cmasks_k7N36_3 9 1 allBlocks3Lit c4lin_k7N36_3Lit pairs_k7N36_3 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma ok_k7N36_3 : (pairs_k7N36_3).all (fun sub => checkPairGo 9 1 7 [] sub 0 9 0) = true := by decide

private def cmasks_k7N36_4 : List ℕ := [195, 332, 432, 533, 41, 38, 26]
private def pairs_k7N36_4 : List (List (ℕ × ℕ × ℕ × Bool)) := [
  [(608, 64, 1, false), (648, 32, 1, false), (770, 16, 1, false), (1104, 48, 2, false), (2128, 48, 2, false), (4176, 48, 2, false), (1120, 72, 2, false), (2144, 72, 2, false), (4192, 72, 2, false), (1156, 80, 2, false), (2180, 80, 2, false), (4228, 80, 2, false), (1160, 40, 2, false), (2184, 40, 2, false), (4232, 40, 2, false), (1281, 96, 2, false), (2305, 96, 2, false), (4353, 96, 2, false), (1282, 24, 2, false), (2306, 24, 2, false), (4354, 24, 2, false), (1600, 116, 4, false), (2624, 116, 4, false), (4672, 116, 4, false), (3136, 124, 5, false), (5184, 124, 5, false), (6208, 124, 5, false)],
  [(608, 64, 1, false), (648, 32, 1, false), (770, 16, 1, false), (1104, 48, 2, false), (2128, 48, 2, false), (4176, 48, 2, false), (1120, 72, 2, false), (2144, 72, 2, false), (4192, 72, 2, false), (1156, 80, 2, false), (2180, 80, 2, false), (4228, 80, 2, false), (1160, 40, 2, false), (2184, 40, 2, false), (4232, 40, 2, false), (1281, 96, 2, false), (2305, 96, 2, false), (4353, 96, 2, false), (1282, 24, 2, false), (2306, 24, 2, false), (4354, 24, 2, false), (1664, 114, 4, false), (2688, 114, 4, false), (4736, 114, 4, false), (3200, 122, 5, false), (5248, 122, 5, false), (6272, 122, 5, false)],
  [(608, 64, 1, false), (648, 32, 1, false), (770, 16, 1, false), (1104, 48, 2, false), (2128, 48, 2, false), (4176, 48, 2, false), (1156, 80, 2, false), (2180, 80, 2, false), (4228, 80, 2, false), (1281, 96, 2, false), (2305, 96, 2, false), (4353, 96, 2, false), (1538, 22, 3, false), (2562, 22, 3, false), (4610, 22, 3, false), (3073, 102, 4, false), (5121, 102, 4, false), (6145, 102, 4, false), (1600, 116, 4, false), (2624, 116, 4, false), (4672, 116, 4, false), (1664, 114, 4, false), (2688, 114, 4, false), (4736, 114, 4, false)],
  [(608, 64, 1, false), (648, 32, 1, false), (1120, 72, 2, false), (2144, 72, 2, false), (4192, 72, 2, false), (1160, 40, 2, false), (2184, 40, 2, false), (4232, 40, 2, false), (1281, 96, 2, false), (2305, 96, 2, false), (4353, 96, 2, false), (3073, 102, 4, false), (5121, 102, 4, false), (6145, 102, 4, false)],
  [(608, 64, 1, false), (770, 16, 1, false), (1120, 72, 2, false), (2144, 72, 2, false), (4192, 72, 2, false), (1156, 80, 2, false), (2180, 80, 2, false), (4228, 80, 2, false), (1282, 24, 2, false), (2306, 24, 2, false), (4354, 24, 2, false), (1538, 22, 3, false), (2562, 22, 3, false), (4610, 22, 3, false), (3074, 30, 4, false), (5122, 30, 4, false), (6146, 30, 4, false)],
  [(648, 32, 1, false), (770, 16, 1, false), (1104, 48, 2, false), (2128, 48, 2, false), (4176, 48, 2, false), (1160, 40, 2, false), (2184, 40, 2, false), (4232, 40, 2, false), (1282, 24, 2, false), (2306, 24, 2, false), (4354, 24, 2, false), (1538, 22, 3, false), (2562, 22, 3, false), (4610, 22, 3, false), (3074, 30, 4, false), (5122, 30, 4, false), (6146, 30, 4, false)],
  [(608, 64, 1, false), (648, 32, 1, false), (770, 16, 1, false), (1104, 48, 2, false), (2128, 48, 2, false), (4176, 48, 2, false), (1120, 72, 2, false), (2144, 72, 2, false), (4192, 72, 2, false), (1156, 80, 2, false), (2180, 80, 2, false), (4228, 80, 2, false), (1160, 40, 2, false), (2184, 40, 2, false), (4232, 40, 2, false), (1281, 96, 2, false), (2305, 96, 2, false), (4353, 96, 2, false), (1282, 24, 2, false), (2306, 24, 2, false), (4354, 24, 2, false), (1792, 113, 4, false), (2816, 113, 4, false), (4864, 113, 4, false), (3328, 121, 5, false), (5376, 121, 5, false), (6400, 121, 5, false)],
  [(608, 64, 1, false), (648, 32, 1, false), (770, 16, 1, false), (1104, 48, 2, false), (2128, 48, 2, false), (4176, 48, 2, false), (1156, 80, 2, false), (2180, 80, 2, false), (4228, 80, 2, false), (1281, 96, 2, false), (2305, 96, 2, false), (4353, 96, 2, false), (1544, 37, 3, false), (2568, 37, 3, false), (4616, 37, 3, false), (3076, 85, 4, false), (5124, 85, 4, false), (6148, 85, 4, false), (1600, 116, 4, false), (2624, 116, 4, false), (4672, 116, 4, false), (1792, 113, 4, false), (2816, 113, 4, false), (4864, 113, 4, false)],
  [(608, 64, 1, false), (648, 32, 1, false), (1120, 72, 2, false), (2144, 72, 2, false), (4192, 72, 2, false), (1160, 40, 2, false), (2184, 40, 2, false), (4232, 40, 2, false), (1281, 96, 2, false), (2305, 96, 2, false), (4353, 96, 2, false), (1544, 37, 3, false), (2568, 37, 3, false), (4616, 37, 3, false), (3080, 45, 4, false), (5128, 45, 4, false), (6152, 45, 4, false)],
  [(608, 64, 1, false), (770, 16, 1, false), (1120, 72, 2, false), (2144, 72, 2, false), (4192, 72, 2, false), (1156, 80, 2, false), (2180, 80, 2, false), (4228, 80, 2, false), (1282, 24, 2, false), (2306, 24, 2, false), (4354, 24, 2, false), (3076, 85, 4, false), (5124, 85, 4, false), (6148, 85, 4, false)],
  [(648, 32, 1, false), (770, 16, 1, false), (1104, 48, 2, false), (2128, 48, 2, false), (4176, 48, 2, false), (1160, 40, 2, false), (2184, 40, 2, false), (4232, 40, 2, false), (1282, 24, 2, false), (2306, 24, 2, false), (4354, 24, 2, false), (1544, 37, 3, false), (2568, 37, 3, false), (4616, 37, 3, false), (3080, 45, 4, false), (5128, 45, 4, false), (6152, 45, 4, false)],
  [(608, 64, 1, false), (648, 32, 1, false), (770, 16, 1, false), (1104, 48, 2, false), (2128, 48, 2, false), (4176, 48, 2, false), (1156, 80, 2, false), (2180, 80, 2, false), (4228, 80, 2, false), (1281, 96, 2, false), (2305, 96, 2, false), (4353, 96, 2, false), (1568, 67, 3, false), (2592, 67, 3, false), (4640, 67, 3, false), (3088, 51, 4, false), (5136, 51, 4, false), (6160, 51, 4, false), (1664, 114, 4, false), (2688, 114, 4, false), (4736, 114, 4, false), (1792, 113, 4, false), (2816, 113, 4, false), (4864, 113, 4, false)],
  [(608, 64, 1, false), (648, 32, 1, false), (1120, 72, 2, false), (2144, 72, 2, false), (4192, 72, 2, false), (1160, 40, 2, false), (2184, 40, 2, false), (4232, 40, 2, false), (1281, 96, 2, false), (2305, 96, 2, false), (4353, 96, 2, false), (1568, 67, 3, false), (2592, 67, 3, false), (4640, 67, 3, false), (3104, 75, 4, false), (5152, 75, 4, false), (6176, 75, 4, false)],
  [(608, 64, 1, false), (770, 16, 1, false), (1120, 72, 2, false), (2144, 72, 2, false), (4192, 72, 2, false), (1156, 80, 2, false), (2180, 80, 2, false), (4228, 80, 2, false), (1282, 24, 2, false), (2306, 24, 2, false), (4354, 24, 2, false), (1568, 67, 3, false), (2592, 67, 3, false), (4640, 67, 3, false), (3104, 75, 4, false), (5152, 75, 4, false), (6176, 75, 4, false)],
  [(648, 32, 1, false), (770, 16, 1, false), (1104, 48, 2, false), (2128, 48, 2, false), (4176, 48, 2, false), (1160, 40, 2, false), (2184, 40, 2, false), (4232, 40, 2, false), (1282, 24, 2, false), (2306, 24, 2, false), (4354, 24, 2, false), (3088, 51, 4, false), (5136, 51, 4, false), (6160, 51, 4, false)],
  [(608, 64, 1, false), (648, 32, 1, false), (1281, 96, 2, false), (2305, 96, 2, false), (4353, 96, 2, false), (1544, 37, 3, false), (2568, 37, 3, false), (4616, 37, 3, false), (1568, 67, 3, false), (2592, 67, 3, false), (4640, 67, 3, false), (3073, 102, 4, false), (5121, 102, 4, false), (6145, 102, 4, false)],
  [(608, 64, 1, false), (770, 16, 1, false), (1156, 80, 2, false), (2180, 80, 2, false), (4228, 80, 2, false), (1538, 22, 3, false), (2562, 22, 3, false), (4610, 22, 3, false), (1568, 67, 3, false), (2592, 67, 3, false), (4640, 67, 3, false), (3076, 85, 4, false), (5124, 85, 4, false), (6148, 85, 4, false)],
  [(648, 32, 1, false), (770, 16, 1, false), (1104, 48, 2, false), (2128, 48, 2, false), (4176, 48, 2, false), (1538, 22, 3, false), (2562, 22, 3, false), (4610, 22, 3, false), (1544, 37, 3, false), (2568, 37, 3, false), (4616, 37, 3, false), (3088, 51, 4, false), (5136, 51, 4, false), (6160, 51, 4, false)],
  [(608, 64, 1, false), (1120, 72, 2, false), (2144, 72, 2, false), (4192, 72, 2, false), (1568, 67, 3, false), (2592, 67, 3, false), (4640, 67, 3, false), (3104, 75, 4, false), (5152, 75, 4, false), (6176, 75, 4, false)],
  [(648, 32, 1, false), (1160, 40, 2, false), (2184, 40, 2, false), (4232, 40, 2, false), (1544, 37, 3, false), (2568, 37, 3, false), (4616, 37, 3, false), (3080, 45, 4, false), (5128, 45, 4, false), (6152, 45, 4, false)],
  [(770, 16, 1, false), (1282, 24, 2, false), (2306, 24, 2, false), (4354, 24, 2, false), (1538, 22, 3, false), (2562, 22, 3, false), (4610, 22, 3, false), (3074, 30, 4, false), (5122, 30, 4, false), (6146, 30, 4, false)]
]
set_option maxRecDepth 2000 in
private lemma complete_k7N36_4 : checkConfigComplete cmasks_k7N36_4 10 0 allBlocks3Lit [] pairs_k7N36_4 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma ok_k7N36_4 : (pairs_k7N36_4).all (fun sub => checkPairGo 10 0 7 [] sub 0 10 0) = true := by decide

private def cmasks_k7D4 : List ℕ := [19, 37, 73, 897, 156, 298, 582]
private def pairs_k7D4 : List (List (ℕ × ℕ × ℕ × Bool)) := [
  [(112, 8, 1, false), (560, 4, 1, false), (3073, 112, 3, false), (5121, 112, 3, false), (6145, 112, 3, false), (1072, 76, 3, false), (2096, 76, 3, false), (4144, 76, 3, false)],
  [(112, 8, 1, false), (336, 2, 1, false), (3073, 112, 3, false), (5121, 112, 3, false), (6145, 112, 3, false), (1104, 42, 3, false), (2128, 42, 3, false), (4176, 42, 3, false)],
  [(336, 2, 1, false), (560, 4, 1, false), (1154, 6, 2, false), (2178, 6, 2, false), (4226, 6, 2, false), (3073, 112, 3, false), (5121, 112, 3, false), (6145, 112, 3, false), (1296, 70, 3, false), (2320, 70, 3, false), (4368, 70, 3, false), (1552, 38, 3, false), (2576, 38, 3, false), (4624, 38, 3, false)],
  [(112, 8, 1, false), (336, 2, 1, false), (560, 4, 1, false), (1154, 6, 2, false), (2178, 6, 2, false), (4226, 6, 2, false), (1072, 76, 3, false), (2096, 76, 3, false), (4144, 76, 3, false), (1104, 42, 3, false), (2128, 42, 3, false), (4176, 42, 3, false), (1296, 70, 3, false), (2320, 70, 3, false), (4368, 70, 3, false), (1552, 38, 3, false), (2576, 38, 3, false), (4624, 38, 3, false), (3088, 110, 5, false), (5136, 110, 5, false), (6160, 110, 5, false)],
  [(112, 8, 1, false), (336, 2, 1, false), (560, 4, 1, false), (1154, 6, 2, false), (2178, 6, 2, false), (4226, 6, 2, false), (1072, 76, 3, false), (2096, 76, 3, false), (4144, 76, 3, false), (1296, 70, 3, false), (2320, 70, 3, false), (4368, 70, 3, false), (3074, 30, 4, false), (5122, 30, 4, false), (6146, 30, 4, false)],
  [(112, 8, 1, false), (336, 2, 1, false), (560, 4, 1, false), (1154, 6, 2, false), (2178, 6, 2, false), (4226, 6, 2, false), (1104, 42, 3, false), (2128, 42, 3, false), (4176, 42, 3, false), (1552, 38, 3, false), (2576, 38, 3, false), (4624, 38, 3, false), (3074, 30, 4, false), (5122, 30, 4, false), (6146, 30, 4, false)],
  [(112, 8, 1, false), (224, 1, 1, false), (3073, 112, 3, false), (5121, 112, 3, false), (6145, 112, 3, false), (1120, 25, 3, false), (2144, 25, 3, false), (4192, 25, 3, false)],
  [(224, 1, 1, false), (560, 4, 1, false), (1284, 5, 2, false), (2308, 5, 2, false), (4356, 5, 2, false), (3073, 112, 3, false), (5121, 112, 3, false), (6145, 112, 3, false), (1184, 69, 3, false), (2208, 69, 3, false), (4256, 69, 3, false), (1568, 21, 3, false), (2592, 21, 3, false), (4640, 21, 3, false)],
  [(112, 8, 1, false), (224, 1, 1, false), (560, 4, 1, false), (1284, 5, 2, false), (2308, 5, 2, false), (4356, 5, 2, false), (1072, 76, 3, false), (2096, 76, 3, false), (4144, 76, 3, false), (1184, 69, 3, false), (2208, 69, 3, false), (4256, 69, 3, false), (3076, 45, 4, false), (5124, 45, 4, false), (6148, 45, 4, false)],
  [(112, 8, 1, false), (224, 1, 1, false), (560, 4, 1, false), (1284, 5, 2, false), (2308, 5, 2, false), (4356, 5, 2, false), (1072, 76, 3, false), (2096, 76, 3, false), (4144, 76, 3, false), (1120, 25, 3, false), (2144, 25, 3, false), (4192, 25, 3, false), (1184, 69, 3, false), (2208, 69, 3, false), (4256, 69, 3, false), (1568, 21, 3, false), (2592, 21, 3, false), (4640, 21, 3, false), (3104, 93, 5, false), (5152, 93, 5, false), (6176, 93, 5, false)],
  [(112, 8, 1, false), (224, 1, 1, false), (560, 4, 1, false), (1284, 5, 2, false), (2308, 5, 2, false), (4356, 5, 2, false), (1120, 25, 3, false), (2144, 25, 3, false), (4192, 25, 3, false), (1568, 21, 3, false), (2592, 21, 3, false), (4640, 21, 3, false), (3076, 45, 4, false), (5124, 45, 4, false), (6148, 45, 4, false)],
  [(224, 1, 1, false), (336, 2, 1, false), (1544, 3, 2, false), (2568, 3, 2, false), (4616, 3, 2, false), (3073, 112, 3, false), (5121, 112, 3, false), (6145, 112, 3, false), (1216, 35, 3, false), (2240, 35, 3, false), (4288, 35, 3, false), (1344, 19, 3, false), (2368, 19, 3, false), (4416, 19, 3, false)],
  [(112, 8, 1, false), (224, 1, 1, false), (336, 2, 1, false), (1544, 3, 2, false), (2568, 3, 2, false), (4616, 3, 2, false), (1104, 42, 3, false), (2128, 42, 3, false), (4176, 42, 3, false), (1216, 35, 3, false), (2240, 35, 3, false), (4288, 35, 3, false), (3080, 75, 4, false), (5128, 75, 4, false), (6152, 75, 4, false)],
  [(112, 8, 1, false), (224, 1, 1, false), (336, 2, 1, false), (1544, 3, 2, false), (2568, 3, 2, false), (4616, 3, 2, false), (1120, 25, 3, false), (2144, 25, 3, false), (4192, 25, 3, false), (1344, 19, 3, false), (2368, 19, 3, false), (4416, 19, 3, false), (3080, 75, 4, false), (5128, 75, 4, false), (6152, 75, 4, false)],
  [(112, 8, 1, false), (224, 1, 1, false), (336, 2, 1, false), (1544, 3, 2, false), (2568, 3, 2, false), (4616, 3, 2, false), (1104, 42, 3, false), (2128, 42, 3, false), (4176, 42, 3, false), (1120, 25, 3, false), (2144, 25, 3, false), (4192, 25, 3, false), (1216, 35, 3, false), (2240, 35, 3, false), (4288, 35, 3, false), (1344, 19, 3, false), (2368, 19, 3, false), (4416, 19, 3, false), (3136, 59, 5, false), (5184, 59, 5, false), (6208, 59, 5, false)],
  [(224, 1, 1, false), (336, 2, 1, false), (560, 4, 1, false), (1154, 6, 2, false), (2178, 6, 2, false), (4226, 6, 2, false), (1284, 5, 2, false), (2308, 5, 2, false), (4356, 5, 2, false), (1544, 3, 2, false), (2568, 3, 2, false), (4616, 3, 2, false), (1184, 69, 3, false), (2208, 69, 3, false), (4256, 69, 3, false), (1216, 35, 3, false), (2240, 35, 3, false), (4288, 35, 3, false), (1296, 70, 3, false), (2320, 70, 3, false), (4368, 70, 3, false), (1552, 38, 3, false), (2576, 38, 3, false), (4624, 38, 3, false), (3200, 103, 5, false), (5248, 103, 5, false), (6272, 103, 5, false)],
  [(224, 1, 1, false), (336, 2, 1, false), (560, 4, 1, false), (1154, 6, 2, false), (2178, 6, 2, false), (4226, 6, 2, false), (1284, 5, 2, false), (2308, 5, 2, false), (4356, 5, 2, false), (1544, 3, 2, false), (2568, 3, 2, false), (4616, 3, 2, false), (1184, 69, 3, false), (2208, 69, 3, false), (4256, 69, 3, false), (1296, 70, 3, false), (2320, 70, 3, false), (4368, 70, 3, false), (1344, 19, 3, false), (2368, 19, 3, false), (4416, 19, 3, false), (1568, 21, 3, false), (2592, 21, 3, false), (4640, 21, 3, false), (3328, 87, 5, false), (5376, 87, 5, false), (6400, 87, 5, false)],
  [(224, 1, 1, false), (336, 2, 1, false), (560, 4, 1, false), (1154, 6, 2, false), (2178, 6, 2, false), (4226, 6, 2, false), (1284, 5, 2, false), (2308, 5, 2, false), (4356, 5, 2, false), (1544, 3, 2, false), (2568, 3, 2, false), (4616, 3, 2, false), (1216, 35, 3, false), (2240, 35, 3, false), (4288, 35, 3, false), (1344, 19, 3, false), (2368, 19, 3, false), (4416, 19, 3, false), (1552, 38, 3, false), (2576, 38, 3, false), (4624, 38, 3, false), (1568, 21, 3, false), (2592, 21, 3, false), (4640, 21, 3, false), (3584, 55, 5, false), (5632, 55, 5, false), (6656, 55, 5, false)],
  [(112, 8, 1, false), (224, 1, 1, false), (336, 2, 1, false), (560, 4, 1, false), (1154, 6, 2, false), (2178, 6, 2, false), (4226, 6, 2, false), (1284, 5, 2, false), (2308, 5, 2, false), (4356, 5, 2, false), (1544, 3, 2, false), (2568, 3, 2, false), (4616, 3, 2, false), (1072, 76, 3, false), (2096, 76, 3, false), (4144, 76, 3, false), (1184, 69, 3, false), (2208, 69, 3, false), (4256, 69, 3, false), (1296, 70, 3, false), (2320, 70, 3, false), (4368, 70, 3, false), (3080, 75, 4, false), (5128, 75, 4, false), (6152, 75, 4, false)],
  [(112, 8, 1, false), (224, 1, 1, false), (336, 2, 1, false), (560, 4, 1, false), (1154, 6, 2, false), (2178, 6, 2, false), (4226, 6, 2, false), (1284, 5, 2, false), (2308, 5, 2, false), (4356, 5, 2, false), (1544, 3, 2, false), (2568, 3, 2, false), (4616, 3, 2, false), (1104, 42, 3, false), (2128, 42, 3, false), (4176, 42, 3, false), (1216, 35, 3, false), (2240, 35, 3, false), (4288, 35, 3, false), (1552, 38, 3, false), (2576, 38, 3, false), (4624, 38, 3, false), (3076, 45, 4, false), (5124, 45, 4, false), (6148, 45, 4, false)],
  [(112, 8, 1, false), (224, 1, 1, false), (336, 2, 1, false), (560, 4, 1, false), (1154, 6, 2, false), (2178, 6, 2, false), (4226, 6, 2, false), (1284, 5, 2, false), (2308, 5, 2, false), (4356, 5, 2, false), (1544, 3, 2, false), (2568, 3, 2, false), (4616, 3, 2, false), (1120, 25, 3, false), (2144, 25, 3, false), (4192, 25, 3, false), (1344, 19, 3, false), (2368, 19, 3, false), (4416, 19, 3, false), (1568, 21, 3, false), (2592, 21, 3, false), (4640, 21, 3, false), (3074, 30, 4, false), (5122, 30, 4, false), (6146, 30, 4, false)]
]
set_option maxRecDepth 2000 in
private lemma complete_k7D4 : checkConfigComplete cmasks_k7D4 10 0 allBlocks3Lit [] pairs_k7D4 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma ok_k7D4 : (pairs_k7D4).all (fun sub => checkPairGo 10 0 7 [] sub 0 10 0) = true := by decide


-- Classification of K_7 with |C4| in {3, 4} into the 7 canonical configs
-- (k7D4, fano3Conc, fano3Tri, fano4Conc, fano4Oval, k7N36_3, k7N36_4)
-- and master lemma K7_7col_of_n4_le_4.

private lemma exists_perm_of_inj {k : ℕ} (hk : k ≤ 13) (v : Fin k → Fin 13) (hv : Function.Injective v) :
    ∃ σ : Fin 13 ≃ Fin 13, ∀ i : Fin k, σ ⟨i.1, lt_of_lt_of_le i.2 hk⟩ = v i := by
  let S : Block13 := Finset.univ.image v
  let rest : List (Fin 13) := (List.finRange 13).filter fun x => !decide (x ∈ S)
  have hS_card : S.card = k := by rw [card_image_of_injective _ hv, card_univ, Fintype.card_fin]
  have hrest_nd : rest.Nodup := (List.nodup_finRange 13).filter _
  have hrest_len : rest.length = 13 - k := by
    have hto : rest.toFinset = Finset.univ \ S := by
      ext x; simp only [rest, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Bool.not_eq_true', decide_eq_false_iff_not, mem_sdiff, mem_univ]
    have h1 := List.toFinset_card_of_nodup hrest_nd
    rw [hto, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hS_card] at h1
    omega
  let f : Fin 13 → Fin 13 := fun x =>
    if h : x.1 < k then v ⟨x.1, h⟩
    else rest[x.1 - k]'(by omega)
  have hf_inj : Function.Injective f := by
    intro x y hxy; apply Fin.ext
    dsimp only [f] at hxy
    by_cases hx : x.1 < k <;> by_cases hy : y.1 < k
    · simp only [hx, hy, ↓reduceDIte] at hxy; exact congrArg (fun z : Fin k => z.1) (hv hxy)
    · simp only [hx, hy, ↓reduceDIte] at hxy
      exfalso
      have hm : rest[y.1 - k]'(by omega) ∈ rest := List.getElem_mem _
      have hnotS := (List.mem_filter.mp hm).2
      rw [← hxy] at hnotS
      have hinS : v ⟨x.1, hx⟩ ∈ S := mem_image.mpr ⟨⟨x.1, hx⟩, mem_univ _, rfl⟩
      simp [hinS] at hnotS
    · simp only [hx, hy, ↓reduceDIte] at hxy
      exfalso
      have hm : rest[x.1 - k]'(by omega) ∈ rest := List.getElem_mem _
      have hnotS := (List.mem_filter.mp hm).2
      rw [hxy] at hnotS
      have hinS : v ⟨y.1, hy⟩ ∈ S := mem_image.mpr ⟨⟨y.1, hy⟩, mem_univ _, rfl⟩
      simp [hinS] at hnotS
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have heq := (List.Nodup.getElem_inj_iff hrest_nd).mp hxy
      omega
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun i => ?_⟩
  simp [Equiv.ofBijective_apply, f, i.2]

private lemma exists_perm_of_list (vs : List (Fin 13)) (hlen : vs.length ≤ 13) (hnd : vs.Nodup) :
    ∃ σ : Fin 13 ≃ Fin 13, ∀ (i : ℕ) (hi : i < vs.length), σ.symm vs[i] = ⟨i, lt_of_lt_of_le hi hlen⟩ := by
  let v : Fin vs.length → Fin 13 := fun i => vs[i.1]
  have hv : Function.Injective v := fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)
  obtain ⟨σ, hσ⟩ := exists_perm_of_inj hlen v hv
  refine ⟨σ, fun i hi => ?_⟩
  apply σ.injective; rw [σ.apply_symm_apply]; exact (hσ ⟨i, hi⟩).symm

private lemma transport_7col (P Q : Finset Block13) (σ : Fin 13 ≃ Fin 13)
    (hQ : ∀ b ∈ P, b.image σ.symm ∈ Q)
    (hcol : ∃ c3 : ↑Q → Fin 7, ∀ A B : ↑Q, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ c3 : ↑P → Fin 7, ∀ A B : ↑P, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  obtain ⟨c3, hc3⟩ := hcol
  refine ⟨fun X => c3 ⟨X.1.image σ.symm, hQ X.1 X.2⟩, fun A B hne hint => ?_⟩
  refine hc3 ⟨A.1.image σ.symm, hQ A.1 A.2⟩ ⟨B.1.image σ.symm, hQ B.1 B.2⟩ ?_ ?_
  · intro heq; apply hne; apply Subtype.ext
    have h1 := congrArg Subtype.val heq; dsimp only at h1
    ext x
    constructor
    · intro hx
      have : σ.symm x ∈ B.1.image σ.symm := h1 ▸ mem_image.mpr ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := mem_image.mp this; rwa [σ.symm.injective hyx] at hy
    · intro hx
      have : σ.symm x ∈ A.1.image σ.symm := h1.symm ▸ mem_image.mpr ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := mem_image.mp this; rwa [σ.symm.injective hyx] at hy
  · obtain ⟨x, hx⟩ := hint
    exact ⟨σ.symm x, mem_inter.mpr ⟨mem_image.mpr ⟨x, (mem_inter.mp hx).1, rfl⟩,
      mem_image.mpr ⟨x, (mem_inter.mp hx).2, rfl⟩⟩⟩

private lemma checkConfigComplete_rem0 (cm : List ℕ) (v0 : ℕ) (all3 c4 : List ℕ)
    (pairs : List (List (ℕ × ℕ × ℕ × Bool))) :
    checkConfigComplete cm v0 0 all3 c4 pairs = checkConfigComplete cm v0 0 all3 [] pairs := rfl

set_option maxHeartbeats 800000 in
private lemma k7_apply_config (cm : List ℕ) (v0 rem4 : ℕ) (hv0 : v0 ≤ 13)
    (pairs : List (List (ℕ × ℕ × ℕ × Bool)))
    (hcomplete : checkConfigComplete cm v0 rem4 allBlocks3 (cands4Lin cm) pairs = true)
    (hpairs_ok : pairs.all (fun sub => checkPairGo v0 rem4 7 [] sub 0 v0 0) = true)
    (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 4)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card) (hC7 : C.card = 7)
    (hC4 : 4 - rem4 ≤ (C.filter fun b => b.card = 4).card)
    (σ : Fin 13 ≃ Fin 13)
    (himg : ∀ m ∈ cm, ∃ B ∈ C, maskOf (B.image σ.symm) = m) :
    ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  let pull (b : Block13) : Block13 := b.image σ.symm
  let L' := L.image pull
  let baseC := C.image pull
  have hpull_inj : Function.Injective pull := fun x y h => by
    dsimp only [pull] at h; ext z; constructor <;> intro hz
    · have : σ.symm z ∈ y.image σ.symm := h ▸ mem_image.mpr ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hwz⟩ := mem_image.mp this; rwa [σ.symm.injective hwz] at hw
    · have : σ.symm z ∈ x.image σ.symm := h.symm ▸ mem_image.mpr ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hwz⟩ := mem_image.mp this; rwa [σ.symm.injective hwz] at hw
  have hpull_card : ∀ b : Block13, (pull b).card = b.card := fun b => card_image_of_injective b σ.symm.injective
  have hlin' : ∀ a ∈ L', ∀ b ∈ L', a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb hne => by
    obtain ⟨a0, ha0, rfl⟩ := mem_image.mp ha; obtain ⟨b0, hb0, rfl⟩ := mem_image.mp hb
    rw [← image_inter _ _ σ.symm.injective, hpull_card]
    exact hlin a0 ha0 b0 hb0 (fun h => hne (congrArg pull h))
  have hL'3_le13 : (L'.filter fun b => 3 ≤ b.card).card ≤ 13 := by
    have heq : L'.filter (fun b => 3 ≤ b.card) = (L.filter fun b => 3 ≤ b.card).image pull := by
      ext b; simp only [L', mem_filter, mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, h3⟩; exact ⟨x, ⟨hx, by rwa [hpull_card] at h3⟩, rfl⟩
      · rintro ⟨x, ⟨hx, h3⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by rwa [hpull_card]⟩
    rw [heq, card_image_of_injective _ hpull_inj]; exact hL3_le13
  have hb4' : ∀ b ∈ L', b.card ≤ 4 := fun b hb => by obtain ⟨x, hx, rfl⟩ := mem_image.mp hb; rw [hpull_card]; exact hb4 x hx
  have hn4' : (L'.filter fun b => b.card = 4).card ≤ 4 := by
    have heq : L'.filter (fun b => b.card = 4) = (L.filter fun b => b.card = 4).image pull := by
      ext b; simp only [L', mem_filter, mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, h4⟩; exact ⟨x, ⟨hx, by rwa [hpull_card] at h4⟩, rfl⟩
      · rintro ⟨x, ⟨hx, h4⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by rwa [hpull_card]⟩
    rw [heq, card_image_of_injective _ hpull_inj]; exact hn4
  have hbaseL : baseC ⊆ L'.filter fun b => 3 ≤ b.card := fun b hb => by
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hb
    exact mem_filter.mpr ⟨mem_image.mpr ⟨B, (mem_filter.mp (hCL hB)).1, rfl⟩,
      by rw [hpull_card]; exact (mem_filter.mp (hCL hB)).2⟩
  have hcm7 : cm.toFinset.card = 7 := by
    unfold checkConfigComplete at hcomplete
    simp only [Bool.and_eq_true, beq_iff_eq] at hcomplete
    exact hcomplete.1.1.1.1.1.2
  have hbase_img : baseC.image maskOf = cm.toFinset := by
    symm
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injOn (fun a _ b _ h => maskOf_inj h), card_image_of_injective _ hpull_inj, hC7, hcm7])
    intro m hm; obtain ⟨B, hBC, hBm⟩ := himg m (List.mem_toFinset.mp hm)
    exact mem_image.mpr ⟨pull B, mem_image.mpr ⟨B, hBC, rfl⟩, hBm⟩
  have hbase_n4 : 4 - rem4 ≤ (baseC.filter fun b => b.card = 4).card := by
    have heq : baseC.filter (fun b => b.card = 4) = (C.filter fun b => b.card = 4).image pull := by
      ext b; simp only [baseC, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, h4⟩; exact ⟨x, ⟨hx, by rwa [hpull_card] at h4⟩, rfl⟩
      · rintro ⟨x, ⟨hx, h4⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by rwa [hpull_card]⟩
    rw [heq, card_image_of_injective _ hpull_inj]; exact hC4
  apply transport_7col (L.filter fun b => 3 ≤ b.card) (L'.filter fun b => 3 ≤ b.card) σ
    (fun b hb => mem_filter.mpr ⟨mem_image.mpr ⟨b, (mem_filter.mp hb).1, rfl⟩,
      by rw [hpull_card]; exact (mem_filter.mp hb).2⟩)
  exact k7_config_7col cm v0 rem4 hv0 pairs hcomplete hpairs_ok L' hlin' hL'3_le13 hb4' hn4' baseC hbaseL hbase_img hbase_n4

-- Branch A: max degree in C is 4 => unique K7_d4 configuration!
set_option maxHeartbeats 1200000 in
private lemma k7_d4_7col (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 4)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hC7 : C.card = 7) (hCint : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty)
    (v0 : Fin 13) (hd4 : (C.filter fun b => v0 ∈ b).card = 4) :
    ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  let S0 := C.filter fun b => v0 ∈ b
  let Out := C \ S0
  have hOut_card : Out.card = 3 := by
    have h1 := card_sdiff_add_card_eq_card (filter_subset (fun b => v0 ∈ b) C)
    dsimp only [Out, S0] at *; omega
  have hS0_disj : ∀ A ∈ S0, ∀ B ∈ S0, A ≠ B → Disjoint (A.erase v0) (B.erase v0) := fun A hA B hB hne => by
    rw [disjoint_left]; intro w hwA hwB
    have h2c : 2 ≤ (A ∩ B).card := by
      have := card_le_card (insert_subset (mem_inter.mpr ⟨mem_of_mem_erase hwA, mem_of_mem_erase hwB⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩)))
      rw [card_pair (ne_of_mem_erase hwA)] at this; exact this
    have := hlin A (mem_filter.mp (hCL (mem_filter.mp hA).1)).1 B (mem_filter.mp (hCL (mem_filter.mp hB).1)).1 hne; omega
  -- Every B ∈ Out avoids v0, hits every A ∈ S0 in a unique vertex of A.erase v0, hence B.card = 4!
  have hOut_card4 : ∀ B ∈ Out, B.card = 4 ∧ ∀ A ∈ S0, (B ∩ A.erase v0).card = 1 := by
    intro B hBO
    have hBC := (mem_sdiff.mp hBO).1
    have hv0B : v0 ∉ B := fun h => (mem_sdiff.mp hBO).2 (mem_filter.mpr ⟨hBC, h⟩)
    have hhit : ∀ A ∈ S0, (B ∩ A.erase v0).card = 1 := fun A hA => by
      have hAC := (mem_filter.mp hA).1
      have hne : B ≠ A := fun h => hv0B (h ▸ (mem_filter.mp hA).2)
      obtain ⟨w, hw⟩ := hCint B hBC A hAC hne
      have hwB := (mem_inter.mp hw).1; have hwA := (mem_inter.mp hw).2
      have hwv : w ≠ v0 := fun h => hv0B (h ▸ hwB)
      have hge : 1 ≤ (B ∩ A.erase v0).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨hwB, mem_erase.mpr ⟨hwv, hwA⟩⟩⟩
      have hle : (B ∩ A.erase v0).card ≤ 1 := (card_le_card (fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_of_mem_erase (mem_inter.mp hx).2⟩)).trans
        (hlin B (mem_filter.mp (hCL hBC)).1 A (mem_filter.mp (hCL hAC)).1 hne)
      omega
    have hsub : S0.biUnion (fun A => B ∩ A.erase v0) ⊆ B := biUnion_subset.mpr fun _ _ => inter_subset_left
    have hpw : Set.PairwiseDisjoint (↑S0) (fun A : Block13 => B ∩ A.erase v0) := fun A hA A' hA' hne =>
      (hS0_disj A (mem_coe.mp hA) A' (mem_coe.mp hA') hne).mono inter_subset_right inter_subset_right
    have hge4 : 4 ≤ B.card := by
      have h1 := card_le_card hsub
      rw [card_biUnion hpw, sum_congr rfl hhit, sum_const, smul_eq_mul, mul_one, hd4] at h1; exact h1
    have hle4 := hb4 B (mem_filter.mp (hCL hBC)).1
    exact ⟨by omega, hhit⟩
  -- Since Out ⊆ C4 has card 3 and C4.card ≤ 4, at most 1 block in S0 has card 4, so at least 3 blocks in S0 have card 3!
  have hS0_3_ge3 : 3 ≤ (S0.filter fun A => A.card = 3).card := by
    have hdisj : Disjoint Out (S0.filter fun A => A.card = 4) :=
      disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h1).2 (mem_filter.mp h2).1
    have hsub : Out ∪ (S0.filter fun A => A.card = 4) ⊆ L.filter fun b => b.card = 4 := by
      intro x hx; rcases mem_union.mp hx with h1 | h2
      · exact mem_filter.mpr ⟨(mem_filter.mp (hCL (mem_sdiff.mp h1).1)).1, (hOut_card4 x h1).1⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp (hCL (mem_filter.mp (mem_filter.mp h2).1).1)).1, (mem_filter.mp h2).2⟩
    have hle4 := (card_le_card hsub).trans hn4
    rw [card_union_of_disjoint hdisj, hOut_card] at hle4
    have hpart : (S0.filter fun A => A.card = 3).card + (S0.filter fun A => A.card = 4).card = S0.card := by
      have hd : Disjoint (S0.filter fun A => A.card = 3) (S0.filter fun A => A.card = 4) :=
        disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hu : (S0.filter fun A => A.card = 3) ∪ (S0.filter fun A => A.card = 4) = S0 := by
        ext x; simp only [mem_union, mem_filter]
        exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h,
               fun hx => by have h3 := (mem_filter.mp (hCL (mem_filter.mp hx).1)).2
                            have h4 := hb4 x (mem_filter.mp (hCL (mem_filter.mp hx).1)).1
                            rcases (by omega : x.card = 3 ∨ x.card = 4) with h | h <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩]⟩
      rw [← card_union_of_disjoint hd, hu]
    have hS04 : S0.card = 4 := hd4; omega
  obtain ⟨S3, hS3sub, hS3card⟩ := exists_subset_card_eq hS0_3_ge3
  obtain ⟨A1, A2, A3, hA12, hA13, hA23, hS3eq⟩ := card_eq_three.mp hS3card
  have hS3_S0 : S3 ⊆ S0 := hS3sub.trans (filter_subset _ S0)
  have hA1S : A1 ∈ S0 := hS3_S0 (hS3eq ▸ by simp)
  have hA2S : A2 ∈ S0 := hS3_S0 (hS3eq ▸ by simp)
  have hA3S : A3 ∈ S0 := hS3_S0 (hS3eq ▸ by simp)
  have hA1_3 : A1.card = 3 := (mem_filter.mp (hS3sub (hS3eq ▸ by simp))).2
  have hA2_3 : A2.card = 3 := (mem_filter.mp (hS3sub (hS3eq ▸ by simp))).2
  have hA3_3 : A3.card = 3 := (mem_filter.mp (hS3sub (hS3eq ▸ by simp))).2
  have hA4_card : (S0 \ S3).card = 1 := by
    have h1 := card_sdiff_add_card_eq_card hS3_S0; have hS04 : S0.card = 4 := hd4; omega
  obtain ⟨A4, hA4_eq⟩ := card_eq_one.mp hA4_card
  have hA4S : A4 ∈ S0 := (mem_sdiff.mp (hA4_eq ▸ mem_singleton_self A4)).1
  have hA4_nS3 : A4 ∉ S3 := (mem_sdiff.mp (hA4_eq ▸ mem_singleton_self A4)).2
  have hA4_ne1 : A4 ≠ A1 := fun h => hA4_nS3 (h ▸ hS3eq ▸ by simp)
  have hA4_ne2 : A4 ≠ A2 := fun h => hA4_nS3 (h ▸ hS3eq ▸ by simp)
  have hA4_ne3 : A4 ≠ A3 := fun h => hA4_nS3 (h ▸ hS3eq ▸ by simp)
  obtain ⟨B0, B1, B2, hB01, hB02, hB12, hOuteq⟩ := card_eq_three.mp hOut_card
  have hB0O : B0 ∈ Out := hOuteq ▸ by simp
  have hB1O : B1 ∈ Out := hOuteq ▸ by simp
  have hB2O : B2 ∈ Out := hOuteq ▸ by simp
  -- On each card-3 block A ∈ {A1, A2, A3}, (A.erase v0).card = 2, and B0, B1, B2 each hit A.erase v0!
  -- By pigeonhole, some pair among {B0, B1, B2} shares a vertex in A.erase v0!
  have hpair_in_A : ∀ A ∈ S0, A.card = 3 →
      ∃ x ∈ A.erase v0, (x ∈ B0 ∧ x ∈ B1) ∨ (x ∈ B0 ∧ x ∈ B2) ∨ (x ∈ B1 ∧ x ∈ B2) := by
    intro A hAS hA3
    obtain ⟨w0, hw0⟩ := card_pos.mp (by rw [(hOut_card4 B0 hB0O).2 A hAS]; omega)
    obtain ⟨w1, hw1⟩ := card_pos.mp (by rw [(hOut_card4 B1 hB1O).2 A hAS]; omega)
    obtain ⟨w2, hw2⟩ := card_pos.mp (by rw [(hOut_card4 B2 hB2O).2 A hAS]; omega)
    have hcard2 : (A.erase v0).card = 2 := by rw [card_erase_of_mem (mem_filter.mp hAS).2, hA3]
    by_cases h01 : w0 = w1
    · exact ⟨w0, (mem_inter.mp hw0).2, Or.inl ⟨(mem_inter.mp hw0).1, h01 ▸ (mem_inter.mp hw1).1⟩⟩
    · by_cases h02 : w0 = w2
      · exact ⟨w0, (mem_inter.mp hw0).2, Or.inr (Or.inl ⟨(mem_inter.mp hw0).1, h02 ▸ (mem_inter.mp hw2).1⟩)⟩
      · by_cases h12 : w1 = w2
        · exact ⟨w1, (mem_inter.mp hw1).2, Or.inr (Or.inr ⟨(mem_inter.mp hw1).1, h12 ▸ (mem_inter.mp hw2).1⟩)⟩
        · exfalso
          have hsub : ({w0, w1, w2} : Block13) ⊆ A.erase v0 :=
            insert_subset (mem_inter.mp hw0).2 (insert_subset (mem_inter.mp hw1).2 (singleton_subset_iff.mpr (mem_inter.mp hw2).2))
          have h3 := card_le_card hsub
          rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12, hcard2] at h3; omega
  -- Helper: two distinct blocks in Out CANNOT share vertices in two different blocks of S0!
  have hpair_uniq_S0 : ∀ (P Q : Block13), P ∈ Out → Q ∈ Out → P ≠ Q →
      ∀ (U V : Block13), U ∈ S0 → V ∈ S0 → U ≠ V →
      ∀ x ∈ U.erase v0, x ∈ P → x ∈ Q → ∀ y ∈ V.erase v0, y ∈ P → y ∈ Q → False := by
    intro P Q hPO hQO hPQ U V hUS hVS hUV x hxU hxP hxQ y hyV hyP hyQ
    have hxy : x ≠ y := fun h => disjoint_left.mp (hS0_disj U hUS V hVS hUV) hxU (h ▸ hyV)
    have h2c : 2 ≤ (P ∩ Q).card := by
      have := card_le_card (insert_subset (mem_inter.mpr ⟨hxP, hxQ⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyP, hyQ⟩)))
      rw [card_pair hxy] at this; exact this
    have := hlin P (mem_filter.mp (hCL (mem_sdiff.mp hPO).1)).1 Q (mem_filter.mp (hCL (mem_sdiff.mp hQO).1)).1 hPQ; omega
  -- Helper: given an ordering (P0, P1, P2) of Out and (U1, U2, U3) of {A1, A2, A3} with
  -- x1 ∈ U1.erase v0 ∩ P1 ∩ P2, x2 ∈ U2.erase v0 ∩ P0 ∩ P2, x3 ∈ U3.erase v0 ∩ P0 ∩ P1, finish via k7_apply_config!
  have hfinish_d4 : ∀ (P0 P1 P2 U1 U2 U3 : Block13),
      ({P0, P1, P2} : Finset Block13) = Out → ({U1, U2, U3} : Finset Block13) = S3 →
      P0 ≠ P1 → P0 ≠ P2 → P1 ≠ P2 → U1 ≠ U2 → U1 ≠ U3 → U2 ≠ U3 →
      ∀ x1 ∈ U1.erase v0, x1 ∈ P1 → x1 ∈ P2 →
      ∀ x2 ∈ U2.erase v0, x2 ∈ P0 → x2 ∈ P2 →
      ∀ x3 ∈ U3.erase v0, x3 ∈ P0 → x3 ∈ P1 →
      ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
        ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
    intro P0 P1 P2 U1 U2 U3 hPeq hUeq hP01 hP02 hP12 hU12 hU13 hU23 x1 hx1U hx1P1 hx1P2 x2 hx2U hx2P0 hx2P2 x3 hx3U hx3P0 hx3P1
    have hP0O : P0 ∈ Out := hPeq ▸ by simp
    have hP1O : P1 ∈ Out := hPeq ▸ by simp
    have hP2O : P2 ∈ Out := hPeq ▸ by simp
    have hU1S : U1 ∈ S0 := hS3_S0 (hUeq ▸ by simp)
    have hU2S : U2 ∈ S0 := hS3_S0 (hUeq ▸ by simp)
    have hU3S : U3 ∈ S0 := hS3_S0 (hUeq ▸ by simp)
    have hU1_3 : U1.card = 3 := (mem_filter.mp (hS3sub (hUeq ▸ by simp))).2
    have hU2_3 : U2.card = 3 := (mem_filter.mp (hS3sub (hUeq ▸ by simp))).2
    have hU3_3 : U3.card = 3 := (mem_filter.mp (hS3sub (hUeq ▸ by simp))).2
    have hA4_U1 : A4 ≠ U1 := fun h => hA4_nS3 (h ▸ hUeq ▸ by simp)
    have hA4_U2 : A4 ≠ U2 := fun h => hA4_nS3 (h ▸ hUeq ▸ by simp)
    have hA4_U3 : A4 ≠ U3 := fun h => hA4_nS3 (h ▸ hUeq ▸ by simp)
    -- Unique vertices y1 ∈ P0 ∩ U1.erase v0, y2 ∈ P1 ∩ U2.erase v0, y3 ∈ P2 ∩ U3.erase v0!
    obtain ⟨y1, hy1⟩ := card_pos.mp (by rw [(hOut_card4 P0 hP0O).2 U1 hU1S]; omega)
    obtain ⟨y2, hy2⟩ := card_pos.mp (by rw [(hOut_card4 P1 hP1O).2 U2 hU2S]; omega)
    obtain ⟨y3, hy3⟩ := card_pos.mp (by rw [(hOut_card4 P2 hP2O).2 U3 hU3S]; omega)
    have hy1P0 := (mem_inter.mp hy1).1; have hy1U1 := (mem_inter.mp hy1).2
    have hy2P1 := (mem_inter.mp hy2).1; have hy2U2 := (mem_inter.mp hy2).2
    have hy3P2 := (mem_inter.mp hy3).1; have hy3U3 := (mem_inter.mp hy3).2
    -- y1 ≠ x1 (else x1 ∈ P0 ∩ P1, contradicting x3 ∈ U3 ∩ P0 ∩ P1!), etc.!
    have hxy1 : x1 ≠ y1 := fun h => hpair_uniq_S0 P0 P1 hP0O hP1O hP01 U1 U3 hU1S hU3S hU13 x1 hx1U (h ▸ hy1P0) hx1P1 x3 hx3U hx3P0 hx3P1
    have hxy2 : x2 ≠ y2 := fun h => hpair_uniq_S0 P0 P1 hP0O hP1O hP01 U2 U3 hU2S hU3S hU23 x2 hx2U hx2P0 (h ▸ hy2P1) x3 hx3U hx3P0 hx3P1
    have hxy3 : x3 ≠ y3 := fun h => hpair_uniq_S0 P0 P2 hP0O hP2O hP02 U3 U2 hU3S hU2S hU23.symm x3 hx3U hx3P0 (h ▸ hy3P2) x2 hx2U hx2P0 hx2P2
    -- Unique vertices z0 ∈ P0 ∩ A4.erase v0, z1 ∈ P1 ∩ A4.erase v0, z2 ∈ P2 ∩ A4.erase v0 (all distinct!)
    obtain ⟨z0, hz0⟩ := card_pos.mp (by rw [(hOut_card4 P0 hP0O).2 A4 hA4S]; omega)
    obtain ⟨z1, hz1⟩ := card_pos.mp (by rw [(hOut_card4 P1 hP1O).2 A4 hA4S]; omega)
    obtain ⟨z2, hz2⟩ := card_pos.mp (by rw [(hOut_card4 P2 hP2O).2 A4 hA4S]; omega)
    have hz0P0 := (mem_inter.mp hz0).1; have hz0A4 := (mem_inter.mp hz0).2
    have hz1P1 := (mem_inter.mp hz1).1; have hz1A4 := (mem_inter.mp hz1).2
    have hz2P2 := (mem_inter.mp hz2).1; have hz2A4 := (mem_inter.mp hz2).2
    have hz01 : z0 ≠ z1 := fun h => hpair_uniq_S0 P0 P1 hP0O hP1O hP01 A4 U3 hA4S hU3S hA4_U3 z0 hz0A4 hz0P0 (h ▸ hz1P1) x3 hx3U hx3P0 hx3P1
    have hz02 : z0 ≠ z2 := fun h => hpair_uniq_S0 P0 P2 hP0O hP2O hP02 A4 U2 hA4S hU2S hA4_U2 z0 hz0A4 hz0P0 (h ▸ hz2P2) x2 hx2U hx2P0 hx2P2
    have hz12 : z1 ≠ z2 := fun h => hpair_uniq_S0 P1 P2 hP1O hP2O hP12 A4 U1 hA4S hU1S hA4_U1 z1 hz1A4 hz1P1 (h ▸ hz2P2) x1 hx1U hx1P1 hx1P2
    -- Therefore A4 = {v0, z0, z1, z2} (card 4), U1 = {v0, x1, y1}, U2 = {v0, x2, y2}, U3 = {v0, x3, y3},
    -- P0 = {x2, x3, y1, z0}, P1 = {x1, x3, y2, z1}, P2 = {x1, x2, y3, z2}!
    have hvs_nd : [v0, x1, x2, x3, y1, y2, y3, z0, z1, z2].Nodup := by
      have hd_of : ∀ (U V : Block13) (hU : U ∈ S0) (hV : V ∈ S0) (hUV : U ≠ V) (a b : Fin 13),
          a ∈ U.erase v0 → b ∈ V.erase v0 → a ≠ b := fun U V hU hV hUV a b ha hb heq =>
        disjoint_left.mp (hS0_disj U hU V hV hUV) ha (heq ▸ hb)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨(ne_of_mem_erase hx1U).symm, (ne_of_mem_erase hx2U).symm, (ne_of_mem_erase hx3U).symm,
               (ne_of_mem_erase hy1U1).symm, (ne_of_mem_erase hy2U2).symm, (ne_of_mem_erase hy3U3).symm,
               (ne_of_mem_erase hz0A4).symm, (ne_of_mem_erase hz1A4).symm, (ne_of_mem_erase hz2A4).symm⟩,
        ⟨hd_of U1 U2 hU1S hU2S hU12 x1 x2 hx1U hx2U, hd_of U1 U3 hU1S hU3S hU13 x1 x3 hx1U hx3U, hxy1,
         hd_of U1 U2 hU1S hU2S hU12 x1 y2 hx1U hy2U2, hd_of U1 U3 hU1S hU3S hU13 x1 y3 hx1U hy3U3,
         hd_of U1 A4 hU1S hA4S hA4_U1.symm x1 z0 hx1U hz0A4, hd_of U1 A4 hU1S hA4S hA4_U1.symm x1 z1 hx1U hz1A4,
         hd_of U1 A4 hU1S hA4S hA4_U1.symm x1 z2 hx1U hz2A4⟩,
        ⟨hd_of U2 U3 hU2S hU3S hU23 x2 x3 hx2U hx3U, hd_of U2 U1 hU2S hU1S hU12.symm x2 y1 hx2U hy1U1, hxy2,
         hd_of U2 U3 hU2S hU3S hU23 x2 y3 hx2U hy3U3, hd_of U2 A4 hU2S hA4S hA4_U2.symm x2 z0 hx2U hz0A4,
         hd_of U2 A4 hU2S hA4S hA4_U2.symm x2 z1 hx2U hz1A4, hd_of U2 A4 hU2S hA4S hA4_U2.symm x2 z2 hx2U hz2A4⟩,
        ⟨hd_of U3 U1 hU3S hU1S hU13.symm x3 y1 hx3U hy1U1, hd_of U3 U2 hU3S hU2S hU23.symm x3 y2 hx3U hy2U2, hxy3,
         hd_of U3 A4 hU3S hA4S hA4_U3.symm x3 z0 hx3U hz0A4, hd_of U3 A4 hU3S hA4S hA4_U3.symm x3 z1 hx3U hz1A4,
         hd_of U3 A4 hU3S hA4S hA4_U3.symm x3 z2 hx3U hz2A4⟩,
        ⟨hd_of U1 U2 hU1S hU2S hU12 y1 y2 hy1U1 hy2U2, hd_of U1 U3 hU1S hU3S hU13 y1 y3 hy1U1 hy3U3,
         hd_of U1 A4 hU1S hA4S hA4_U1.symm y1 z0 hy1U1 hz0A4, hd_of U1 A4 hU1S hA4S hA4_U1.symm y1 z1 hy1U1 hz1A4,
         hd_of U1 A4 hU1S hA4S hA4_U1.symm y1 z2 hy1U1 hz2A4⟩,
        ⟨hd_of U2 U3 hU2S hU3S hU23 y2 y3 hy2U2 hy3U3, hd_of U2 A4 hU2S hA4S hA4_U2.symm y2 z0 hy2U2 hz0A4,
         hd_of U2 A4 hU2S hA4S hA4_U2.symm y2 z1 hy2U2 hz1A4, hd_of U2 A4 hU2S hA4S hA4_U2.symm y2 z2 hy2U2 hz2A4⟩,
        ⟨hd_of U3 A4 hU3S hA4S hA4_U3.symm y3 z0 hy3U3 hz0A4, hd_of U3 A4 hU3S hA4S hA4_U3.symm y3 z1 hy3U3 hz1A4,
         hd_of U3 A4 hU3S hA4S hA4_U3.symm y3 z2 hy3U3 hz2A4⟩,
        ⟨hz01, hz02⟩, hz12⟩
    obtain ⟨σ, hσ⟩ := exists_perm_of_list [v0, x1, x2, x3, y1, y2, y3, z0, z1, z2] (by simp) hvs_nd
    have h0 : σ.symm v0 = 0 := hσ 0 (by simp)
    have h1 : σ.symm x1 = 1 := hσ 1 (by simp)
    have h2 : σ.symm x2 = 2 := hσ 2 (by simp)
    have h3 : σ.symm x3 = 3 := hσ 3 (by simp)
    have h4 : σ.symm y1 = 4 := hσ 4 (by simp)
    have h5 : σ.symm y2 = 5 := hσ 5 (by simp)
    have h6 : σ.symm y3 = 6 := hσ 6 (by simp)
    have h7 : σ.symm z0 = 7 := hσ 7 (by simp)
    have h8 : σ.symm z1 = 8 := hσ 8 (by simp)
    have h9 : σ.symm z2 = 9 := hσ 9 (by simp)
    have hA4_4 : A4.card = 4 := by
      have hsub : ({v0, z0, z1, z2} : Block13) ⊆ A4 :=
        insert_subset (mem_filter.mp hA4S).2 (insert_subset (mem_of_mem_erase hz0A4)
          (insert_subset (mem_of_mem_erase hz1A4) (singleton_subset_iff.mpr (mem_of_mem_erase hz2A4))))
      have hge := card_le_card hsub
      rw [card_insert_of_notMem (by simp [(ne_of_mem_erase hz0A4).symm, (ne_of_mem_erase hz1A4).symm, (ne_of_mem_erase hz2A4).symm]),
          card_insert_of_notMem (by simp [hz01, hz02]), card_pair hz12] at hge
      have hle := hb4 A4 (mem_filter.mp (hCL (mem_filter.mp hA4S).1)).1; omega
    have hC4_eq4 : 4 - 0 ≤ (C.filter fun b => b.card = 4).card := by
      have hsub : ({A4, P0, P1, P2} : Finset Block13) ⊆ C.filter fun b => b.card = 4 := by
        intro b hb; simp only [mem_insert, mem_singleton] at hb
        rcases hb with h | h | h | h
        · rw [h]; exact mem_filter.mpr ⟨(mem_filter.mp hA4S).1, hA4_4⟩
        · rw [h]; exact mem_filter.mpr ⟨(mem_sdiff.mp hP0O).1, (hOut_card4 P0 hP0O).1⟩
        · rw [h]; exact mem_filter.mpr ⟨(mem_sdiff.mp hP1O).1, (hOut_card4 P1 hP1O).1⟩
        · rw [h]; exact mem_filter.mpr ⟨(mem_sdiff.mp hP2O).1, (hOut_card4 P2 hP2O).1⟩
      have hne40 : A4 ≠ P0 := fun h => (mem_sdiff.mp hP0O).2 (h ▸ hA4S)
      have hne41 : A4 ≠ P1 := fun h => (mem_sdiff.mp hP1O).2 (h ▸ hA4S)
      have hne42 : A4 ≠ P2 := fun h => (mem_sdiff.mp hP2O).2 (h ▸ hA4S)
      have hge := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hne40, hne41, hne42]),
          card_insert_of_notMem (by simp [hP01, hP02]), card_pair hP12] at hge; omega
    have hmk3_eq : ∀ (B : Block13) (a b c : Fin 13), B.card = 3 → a ∈ B → b ∈ B → c ∈ B →
        a ≠ b → a ≠ c → b ≠ c → B = {a, b, c} := fun B a b c h3 ha hb hc hab hac hbc =>
      (eq_of_subset_of_card_le (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)))
        (by rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, h3])).symm
    have hmk4_eq : ∀ (B : Block13) (a b c d : Fin 13), B.card = 4 → a ∈ B → b ∈ B → c ∈ B → d ∈ B →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → B = {a, b, c, d} :=
      fun B a b c d h4 ha hb hc hd hab hac had hbc hbd hcd =>
      (eq_of_subset_of_card_le (insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd))))
        (by rw [card_insert_of_notMem (by simp [hab, hac, had]), card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd, h4])).symm
    have hne_σ : ∀ a b : Fin 13, σ.symm a ≠ σ.symm b → a ≠ b := fun a b h heq => h (congrArg σ.symm heq)
    have hU1eq : U1 = {v0, x1, y1} := hmk3_eq U1 v0 x1 y1 hU1_3 (mem_filter.mp hU1S).2 (mem_of_mem_erase hx1U) (mem_of_mem_erase hy1U1)
      (hne_σ _ _ (by rw [h0, h1]; decide)) (hne_σ _ _ (by rw [h0, h4]; decide)) (hne_σ _ _ (by rw [h1, h4]; decide))
    have hU2eq : U2 = {v0, x2, y2} := hmk3_eq U2 v0 x2 y2 hU2_3 (mem_filter.mp hU2S).2 (mem_of_mem_erase hx2U) (mem_of_mem_erase hy2U2)
      (hne_σ _ _ (by rw [h0, h2]; decide)) (hne_σ _ _ (by rw [h0, h5]; decide)) (hne_σ _ _ (by rw [h2, h5]; decide))
    have hU3eq : U3 = {v0, x3, y3} := hmk3_eq U3 v0 x3 y3 hU3_3 (mem_filter.mp hU3S).2 (mem_of_mem_erase hx3U) (mem_of_mem_erase hy3U3)
      (hne_σ _ _ (by rw [h0, h3]; decide)) (hne_σ _ _ (by rw [h0, h6]; decide)) (hne_σ _ _ (by rw [h3, h6]; decide))
    have hA4eq : A4 = {v0, z0, z1, z2} := hmk4_eq A4 v0 z0 z1 z2 hA4_4 (mem_filter.mp hA4S).2 (mem_of_mem_erase hz0A4) (mem_of_mem_erase hz1A4) (mem_of_mem_erase hz2A4)
      (hne_σ _ _ (by rw [h0, h7]; decide)) (hne_σ _ _ (by rw [h0, h8]; decide)) (hne_σ _ _ (by rw [h0, h9]; decide))
      (hne_σ _ _ (by rw [h7, h8]; decide)) (hne_σ _ _ (by rw [h7, h9]; decide)) (hne_σ _ _ (by rw [h8, h9]; decide))
    have hP0eq : P0 = {x2, x3, y1, z0} := hmk4_eq P0 x2 x3 y1 z0 (hOut_card4 P0 hP0O).1 hx2P0 hx3P0 hy1P0 hz0P0
      (hne_σ _ _ (by rw [h2, h3]; decide)) (hne_σ _ _ (by rw [h2, h4]; decide)) (hne_σ _ _ (by rw [h2, h7]; decide))
      (hne_σ _ _ (by rw [h3, h4]; decide)) (hne_σ _ _ (by rw [h3, h7]; decide)) (hne_σ _ _ (by rw [h4, h7]; decide))
    have hP1eq : P1 = {x1, x3, y2, z1} := hmk4_eq P1 x1 x3 y2 z1 (hOut_card4 P1 hP1O).1 hx1P1 hx3P1 hy2P1 hz1P1
      (hne_σ _ _ (by rw [h1, h3]; decide)) (hne_σ _ _ (by rw [h1, h5]; decide)) (hne_σ _ _ (by rw [h1, h8]; decide))
      (hne_σ _ _ (by rw [h3, h5]; decide)) (hne_σ _ _ (by rw [h3, h8]; decide)) (hne_σ _ _ (by rw [h5, h8]; decide))
    have hP2eq : P2 = {x1, x2, y3, z2} := hmk4_eq P2 x1 x2 y3 z2 (hOut_card4 P2 hP2O).1 hx1P2 hx2P2 hy3P2 hz2P2
      (hne_σ _ _ (by rw [h1, h2]; decide)) (hne_σ _ _ (by rw [h1, h6]; decide)) (hne_σ _ _ (by rw [h1, h9]; decide))
      (hne_σ _ _ (by rw [h2, h6]; decide)) (hne_σ _ _ (by rw [h2, h9]; decide)) (hne_σ _ _ (by rw [h6, h9]; decide))
    refine k7_apply_config cmasks_k7D4 10 0 (by omega) pairs_k7D4
      (by rw [allBlocks3_eq, checkConfigComplete_rem0]; exact complete_k7D4) ok_k7D4
      L hlin hL3_le13 hb4 hn4 C hCL hC7 hC4_eq4 σ ?_
    intro m hm; unfold cmasks_k7D4 at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨U1, (mem_filter.mp hU1S).1, by rw [hU1eq]; simp only [image_insert, image_singleton, h0, h1, h4]; rw [maskOf_mk3]; decide⟩
    · exact ⟨U2, (mem_filter.mp hU2S).1, by rw [hU2eq]; simp only [image_insert, image_singleton, h0, h2, h5]; rw [maskOf_mk3]; decide⟩
    · exact ⟨U3, (mem_filter.mp hU3S).1, by rw [hU3eq]; simp only [image_insert, image_singleton, h0, h3, h6]; rw [maskOf_mk3]; decide⟩
    · exact ⟨A4, (mem_filter.mp hA4S).1, by rw [hA4eq]; simp only [image_insert, image_singleton, h0, h7, h8, h9]; rw [maskOf_mk4]; decide⟩
    · exact ⟨P0, (mem_sdiff.mp hP0O).1, by rw [hP0eq]; simp only [image_insert, image_singleton, h2, h3, h4, h7]; rw [maskOf_mk4]; decide⟩
    · exact ⟨P1, (mem_sdiff.mp hP1O).1, by rw [hP1eq]; simp only [image_insert, image_singleton, h1, h3, h5, h8]; rw [maskOf_mk4]; decide⟩
    · exact ⟨P2, (mem_sdiff.mp hP2O).1, by rw [hP2eq]; simp only [image_insert, image_singleton, h1, h2, h6, h9]; rw [maskOf_mk4]; decide⟩
  -- Match the 3 pairs on A1, A2, A3 (6 permutations -> hfinish_d4)!
  obtain ⟨u1, hu1A, hu1p⟩ := hpair_in_A A1 hA1S hA1_3
  obtain ⟨u2, hu2A, hu2p⟩ := hpair_in_A A2 hA2S hA2_3
  obtain ⟨u3, hu3A, hu3p⟩ := hpair_in_A A3 hA3S hA3_3
  rcases hu1p with ⟨h10, h11⟩ | ⟨h10, h12⟩ | ⟨h11, h12⟩ <;>
  rcases hu2p with ⟨h20, h21⟩ | ⟨h20, h22⟩ | ⟨h21, h22⟩ <;>
  rcases hu3p with ⟨h30, h31⟩ | ⟨h30, h32⟩ | ⟨h31, h32⟩
  · exact absurd (hpair_uniq_S0 B0 B1 hB0O hB1O hB01 A1 A2 hA1S hA2S hA12 u1 hu1A h10 h11 u2 hu2A h20 h21) id
  · exact absurd (hpair_uniq_S0 B0 B1 hB0O hB1O hB01 A1 A2 hA1S hA2S hA12 u1 hu1A h10 h11 u2 hu2A h20 h21) id
  · exact absurd (hpair_uniq_S0 B0 B1 hB0O hB1O hB01 A1 A2 hA1S hA2S hA12 u1 hu1A h10 h11 u2 hu2A h20 h21) id
  · exact absurd (hpair_uniq_S0 B0 B1 hB0O hB1O hB01 A1 A3 hA1S hA3S hA13 u1 hu1A h10 h11 u3 hu3A h30 h31) id
  · exact absurd (hpair_uniq_S0 B0 B2 hB0O hB2O hB02 A2 A3 hA2S hA3S hA23 u2 hu2A h20 h22 u3 hu3A h30 h32) id
  · exact hfinish_d4 B0 B1 B2 A3 A2 A1 hOuteq.symm (by rw [hS3eq]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩) hB01 hB02 hB12 hA23.symm hA13.symm hA12.symm u3 hu3A h31 h32 u2 hu2A h20 h22 u1 hu1A h10 h11
  · exact absurd (hpair_uniq_S0 B0 B1 hB0O hB1O hB01 A1 A3 hA1S hA3S hA13 u1 hu1A h10 h11 u3 hu3A h30 h31) id
  · exact hfinish_d4 B0 B1 B2 A2 A3 A1 hOuteq.symm (by rw [hS3eq]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩) hB01 hB02 hB12 hA23 hA12.symm hA13.symm u2 hu2A h21 h22 u3 hu3A h30 h32 u1 hu1A h10 h11
  · exact absurd (hpair_uniq_S0 B1 B2 hB1O hB2O hB12 A2 A3 hA2S hA3S hA23 u2 hu2A h21 h22 u3 hu3A h31 h32) id
  · exact absurd (hpair_uniq_S0 B0 B1 hB0O hB1O hB01 A2 A3 hA2S hA3S hA23 u2 hu2A h20 h21 u3 hu3A h30 h31) id
  · exact absurd (hpair_uniq_S0 B0 B2 hB0O hB2O hB02 A1 A3 hA1S hA3S hA13 u1 hu1A h10 h12 u3 hu3A h30 h32) id
  · exact hfinish_d4 B0 B1 B2 A3 A1 A2 hOuteq.symm (by rw [hS3eq]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩) hB01 hB02 hB12 hA13.symm hA23.symm hA12 u3 hu3A h31 h32 u1 hu1A h10 h12 u2 hu2A h20 h21
  · exact absurd (hpair_uniq_S0 B0 B2 hB0O hB2O hB02 A1 A2 hA1S hA2S hA12 u1 hu1A h10 h12 u2 hu2A h20 h22) id
  · exact absurd (hpair_uniq_S0 B0 B2 hB0O hB2O hB02 A1 A2 hA1S hA2S hA12 u1 hu1A h10 h12 u2 hu2A h20 h22) id
  · exact absurd (hpair_uniq_S0 B0 B2 hB0O hB2O hB02 A1 A2 hA1S hA2S hA12 u1 hu1A h10 h12 u2 hu2A h20 h22) id
  · exact hfinish_d4 B0 B1 B2 A2 A1 A3 hOuteq.symm (by rw [hS3eq]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩) hB01 hB02 hB12 hA12.symm hA23 hA13 u2 hu2A h21 h22 u1 hu1A h10 h12 u3 hu3A h30 h31
  · exact absurd (hpair_uniq_S0 B0 B2 hB0O hB2O hB02 A1 A3 hA1S hA3S hA13 u1 hu1A h10 h12 u3 hu3A h30 h32) id
  · exact absurd (hpair_uniq_S0 B1 B2 hB1O hB2O hB12 A2 A3 hA2S hA3S hA23 u2 hu2A h21 h22 u3 hu3A h31 h32) id
  · exact absurd (hpair_uniq_S0 B0 B1 hB0O hB1O hB01 A2 A3 hA2S hA3S hA23 u2 hu2A h20 h21 u3 hu3A h30 h31) id
  · exact hfinish_d4 B0 B1 B2 A1 A3 A2 hOuteq.symm (by rw [hS3eq]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩) hB01 hB02 hB12 hA13 hA12 hA23.symm u1 hu1A h11 h12 u3 hu3A h30 h32 u2 hu2A h20 h21
  · exact absurd (hpair_uniq_S0 B1 B2 hB1O hB2O hB12 A1 A3 hA1S hA3S hA13 u1 hu1A h11 h12 u3 hu3A h31 h32) id
  · exact hfinish_d4 B0 B1 B2 A1 A2 A3 hOuteq.symm hS3eq.symm hB01 hB02 hB12 hA12 hA13 hA23 u1 hu1A h11 h12 u2 hu2A h20 h22 u3 hu3A h30 h31
  · exact absurd (hpair_uniq_S0 B0 B2 hB0O hB2O hB02 A2 A3 hA2S hA3S hA23 u2 hu2A h20 h22 u3 hu3A h30 h32) id
  · exact absurd (hpair_uniq_S0 B1 B2 hB1O hB2O hB12 A1 A3 hA1S hA3S hA13 u1 hu1A h11 h12 u3 hu3A h31 h32) id
  · exact absurd (hpair_uniq_S0 B1 B2 hB1O hB2O hB12 A1 A2 hA1S hA2S hA12 u1 hu1A h11 h12 u2 hu2A h21 h22) id
  · exact absurd (hpair_uniq_S0 B1 B2 hB1O hB2O hB12 A1 A2 hA1S hA2S hA12 u1 hu1A h11 h12 u2 hu2A h21 h22) id
  · exact absurd (hpair_uniq_S0 B1 B2 hB1O hB2O hB12 A1 A2 hA1S hA2S hA12 u1 hu1A h11 h12 u2 hu2A h21 h22) id

-- Branch B1: Fano plane with |C4| ∈ {3, 4} => fano3Conc, fano3Tri, fano4Conc, fano4Oval!
set_option maxHeartbeats 1600000 in
private lemma k7_fano_7col (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 4)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hC7 : C.card = 7) (hCint : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty)
    (hC4_ge2 : 2 ≤ (C.filter fun b => b.card = 4).card)
    (V3 : Finset (Fin 13)) (hV3_def : V3 = Finset.univ.filter fun v => (C.filter fun b => v ∈ b).card = 3)
    (hV3_card : V3.card = 7)
    (hno2 : ∀ v : Fin 13, v ∉ V3 → (C.filter fun b => v ∈ b).card ≤ 1) :
    ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  -- Every pair of distinct blocks in C intersects at a unique vertex in V3!
  have hinter_V3 : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → ∃ v ∈ V3, A ∩ B = {v} := by
    intro A hA B hB hne
    obtain ⟨v, hv⟩ := hCint A hA B hB hne
    have hvA := (mem_inter.mp hv).1; have hvB := (mem_inter.mp hv).2
    have h1 : (A ∩ B).card = 1 := le_antisymm (hlin A (mem_filter.mp (hCL hA)).1 B (mem_filter.mp (hCL hB)).1 hne) (card_pos.mpr ⟨v, hv⟩)
    have hAB : A ∩ B = {v} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv) (by rw [card_singleton, h1])).symm
    have hvV : v ∈ V3 := by
      by_contra hnv
      have h2c : 2 ≤ (C.filter fun b => v ∈ b).card := by
        have hsub2 : ({A, B} : Finset Block13) ⊆ C.filter fun b => v ∈ b := insert_subset (mem_filter.mpr ⟨hA, hvA⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hB, hvB⟩))
        have := card_le_card hsub2
        rw [card_pair hne] at this; exact this
      have := hno2 v hnv; omega
    exact ⟨v, hvV, hAB⟩
  -- Every block B ∈ C has (B ∩ V3).card = 3!
  have hB_V3_card : ∀ B ∈ C, (B ∩ V3).card = 3 := by
    intro B hB
    have hsum : ∑ v ∈ B ∩ V3, ((C.erase B).filter fun A => v ∈ A).card = 6 := by
      have h1 : ∑ v ∈ B ∩ V3, ((C.erase B).filter fun A => v ∈ A).card =
          ∑ A ∈ C.erase B, ((B ∩ V3) ∩ A).card := by
        simp only [card_filter, sum_comm (s := B ∩ V3) (t := C.erase B)]
        refine sum_congr rfl fun A _ => ?_
        rw [← card_filter]; congr 1
      rw [h1]
      have h2 : ∀ A ∈ C.erase B, ((B ∩ V3) ∩ A).card = 1 := fun A hA => by
        obtain ⟨v, hvV, hvAB⟩ := hinter_V3 B hB A (mem_of_mem_erase hA) (ne_of_mem_erase hA).symm
        have heq : (B ∩ V3) ∩ A = {v} := by
          ext x; simp only [mem_inter, mem_singleton]
          constructor
          · rintro ⟨⟨hxB, _⟩, hxA⟩; exact mem_singleton.mp (hvAB ▸ mem_inter.mpr ⟨hxB, hxA⟩)
          · rintro rfl; have hm : x ∈ B ∩ A := hvAB.symm ▸ mem_singleton_self x; exact ⟨⟨(mem_inter.mp hm).1, hvV⟩, (mem_inter.mp hm).2⟩
        rw [heq, card_singleton]
      rw [sum_congr rfl h2, sum_const, card_erase_of_mem hB, hC7, smul_eq_mul, mul_one]
    have hterm : ∀ v ∈ B ∩ V3, ((C.erase B).filter fun A => v ∈ A).card = 2 := fun v hv => by
      have hvV := (mem_inter.mp hv).2; have hvB := (mem_inter.mp hv).1
      rw [hV3_def] at hvV; have h3 := (mem_filter.mp hvV).2
      have heq : (C.erase B).filter (fun A => v ∈ A) = (C.filter fun A => v ∈ A).erase B := by
        ext A; simp only [mem_filter, mem_erase]; exact ⟨by rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩, by rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩⟩
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hB, hvB⟩), h3]
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul] at hsum; omega
  -- Every block B ∈ C with B.card = 3 has B ⊆ V3; if B.card = 4 then ∃! p ∉ V3, B = insert p (B ∩ V3), and p is private to B!
  have hB3_eq : ∀ B ∈ C, B.card = 3 → B = B ∩ V3 := fun B hB h3 =>
    (eq_of_subset_of_card_le inter_subset_left (by rw [hB_V3_card B hB, h3])).symm
  have hB4_priv : ∀ B ∈ C, B.card = 4 → ∃ p : Fin 13, p ∉ V3 ∧ p ∈ B ∧ B = insert p (B ∩ V3) ∧ ∀ A ∈ C, p ∈ A → A = B := by
    intro B hB h4
    have h1 : (B \ V3).card = 1 := by have := card_sdiff_add_card_inter B V3; rw [hB_V3_card B hB, h4] at this; omega
    obtain ⟨p, hp⟩ := card_eq_one.mp h1
    have hpB : p ∈ B := (mem_sdiff.mp (hp ▸ mem_singleton_self p)).1
    have hpnV : p ∉ V3 := (mem_sdiff.mp (hp ▸ mem_singleton_self p)).2
    refine ⟨p, hpnV, hpB, ?_, ?_⟩
    · ext x; simp only [mem_insert, mem_inter]
      constructor
      · intro hx; by_cases hxV : x ∈ V3
        · exact Or.inr ⟨hx, hxV⟩
        · exact Or.inl (mem_singleton.mp (hp ▸ mem_sdiff.mpr ⟨hx, hxV⟩))
      · rintro (rfl | ⟨hx, _⟩); exact hpB; exact hx
    · intro A hA hpA; by_contra hne
      have h2c : 2 ≤ (C.filter fun b => p ∈ b).card := by
        have hsub2 : ({A, B} : Finset Block13) ⊆ C.filter fun b => p ∈ b := insert_subset (mem_filter.mpr ⟨hA, hpA⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hB, hpB⟩))
        have := card_le_card hsub2; rw [card_pair hne] at this; exact this
      have := hno2 p hpnV; omega
  -- Fano frame lemma: given 3 concurrent lines L0, L4, L6 through p0 ∈ V3 and a 4th line L1 NOT through p0,
  -- build the exact Fano labeling p0..p6 ∈ V3 and L0..L6 = C with L0={p0,p1,p3}, L1={p1,p2,p4},
  -- L2={p2,p3,p5}, L3={p3,p4,p6}, L4={p4,p5,p0}, L5={p5,p6,p1}, L6={p6,p0,p2} (modulo private vertices)!
  have hfano_frame : ∀ (L0 L4 L6 L1 : Block13) (p0 : Fin 13),
      L0 ∈ C → L4 ∈ C → L6 ∈ C → L1 ∈ C →
      L0 ≠ L4 → L0 ≠ L6 → L4 ≠ L6 →
      p0 ∈ L0 → p0 ∈ L4 → p0 ∈ L6 → p0 ∉ L1 →
      ∃ (p1 p2 p3 p4 p5 p6 : Fin 13) (L2 L3 L5 : Block13),
        L2 ∈ C ∧ L3 ∈ C ∧ L5 ∈ C ∧
        [p0, p1, p2, p3, p4, p5, p6].Nodup ∧
        ({p0, p1, p2, p3, p4, p5, p6} : Block13) = V3 ∧
        L0 ∩ V3 = {p0, p1, p3} ∧ L1 ∩ V3 = {p1, p2, p4} ∧ L2 ∩ V3 = {p2, p3, p5} ∧
        L3 ∩ V3 = {p3, p4, p6} ∧ L4 ∩ V3 = {p4, p5, p0} ∧ L5 ∩ V3 = {p5, p6, p1} ∧ L6 ∩ V3 = {p6, p0, p2} ∧
        ({L0, L1, L2, L3, L4, L5, L6} : Finset Block13) = C := by
    intro L0 L4 L6 L1 p0 hL0 hL4 hL6 hL1 h04 h06 h46 hp0_0 hp0_4 hp0_6 hp0_n1
    have hp0V : p0 ∈ V3 := by
      rw [hV3_def]; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hge3 : 3 ≤ (C.filter fun b => p0 ∈ b).card := by
        have hsub3 : ({L0, L4, L6} : Finset Block13) ⊆ C.filter fun b => p0 ∈ b := insert_subset (mem_filter.mpr ⟨hL0, hp0_0⟩) (insert_subset (mem_filter.mpr ⟨hL4, hp0_4⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hL6, hp0_6⟩)))
        have := card_le_card hsub3; rw [card_insert_of_notMem (by simp [h04, h06]), card_pair h46] at this; exact this
      by_contra hne3
      have hle1 := hno2 p0 (by rw [hV3_def]; simp [hne3]); omega
    have hL1_ne0 : L1 ≠ L0 := fun h => hp0_n1 (h ▸ hp0_0)
    have hL1_ne4 : L1 ≠ L4 := fun h => hp0_n1 (h ▸ hp0_4)
    have hL1_ne6 : L1 ≠ L6 := fun h => hp0_n1 (h ▸ hp0_6)
    obtain ⟨p1, hp1V, hL01⟩ := hinter_V3 L0 hL0 L1 hL1 hL1_ne0.symm
    obtain ⟨p4, hp4V, hL41⟩ := hinter_V3 L4 hL4 L1 hL1 hL1_ne4.symm
    obtain ⟨p2, hp2V, hL61⟩ := hinter_V3 L6 hL6 L1 hL1 hL1_ne6.symm
    have hp1_0 : p1 ∈ L0 := (mem_inter.mp (hL01.symm ▸ mem_singleton_self p1)).1
    have hp1_1 : p1 ∈ L1 := (mem_inter.mp (hL01.symm ▸ mem_singleton_self p1)).2
    have hp4_4 : p4 ∈ L4 := (mem_inter.mp (hL41.symm ▸ mem_singleton_self p4)).1
    have hp4_1 : p4 ∈ L1 := (mem_inter.mp (hL41.symm ▸ mem_singleton_self p4)).2
    have hp2_6 : p2 ∈ L6 := (mem_inter.mp (hL61.symm ▸ mem_singleton_self p2)).1
    have hp2_1 : p2 ∈ L1 := (mem_inter.mp (hL61.symm ▸ mem_singleton_self p2)).2
    have huniq_pt : ∀ (A B : Block13), A ∈ C → B ∈ C → A ≠ B → ∀ x y, x ∈ A → x ∈ B → y ∈ A → y ∈ B → x = y := by
      intro A B hA hB hne x y hxA hxB hyA hyB
      obtain ⟨v, _, hv⟩ := hinter_V3 A hA B hB hne
      exact (mem_singleton.mp (hv ▸ mem_inter.mpr ⟨hxA, hxB⟩)).trans (mem_singleton.mp (hv ▸ mem_inter.mpr ⟨hyA, hyB⟩)).symm
    have hp01 : p0 ≠ p1 := fun h => hp0_n1 (h ▸ hp1_1)
    have hp02 : p0 ≠ p2 := fun h => hp0_n1 (h ▸ hp2_1)
    have hp04 : p0 ≠ p4 := fun h => hp0_n1 (h ▸ hp4_1)
    have hp14 : p1 ≠ p4 := fun h => hp01 (huniq_pt L0 L4 hL0 hL4 h04 p0 p1 hp0_0 hp0_4 hp1_0 (h ▸ hp4_4))
    have hp12 : p1 ≠ p2 := fun h => hp01 (huniq_pt L0 L6 hL0 hL6 h06 p0 p1 hp0_0 hp0_6 hp1_0 (h ▸ hp2_6))
    have hp24 : p2 ≠ p4 := fun h => hp02 (huniq_pt L6 L4 hL6 hL4 h46.symm p0 p2 hp0_6 hp0_4 hp2_6 (h ▸ hp4_4))
    -- 3rd points p3 of L0∩V3, p5 of L4∩V3, p6 of L6∩V3!
    have h3_of : ∀ (A : Block13) (hA : A ∈ C) (u v : Fin 13), u ∈ A ∩ V3 → v ∈ A ∩ V3 → u ≠ v →
        ∃ w ∈ A ∩ V3, w ≠ u ∧ w ≠ v ∧ A ∩ V3 = {u, v, w} := fun A hA u v hu hv huv => by
      have hc : ((A ∩ V3).erase u |>.erase v).card = 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hv⟩), card_erase_of_mem hu, hB_V3_card A hA]
      obtain ⟨w, hw⟩ := card_eq_one.mp hc
      have hwm := hw ▸ mem_singleton_self w
      have hwv := ne_of_mem_erase hwm; have hwu := ne_of_mem_erase (mem_of_mem_erase hwm)
      have hwA := mem_of_mem_erase (mem_of_mem_erase hwm)
      refine ⟨w, hwA, hwu, hwv, (eq_of_subset_of_card_le (insert_subset hu (insert_subset hv (singleton_subset_iff.mpr hwA))) ?_).symm⟩
      rw [card_insert_of_notMem (by simp [huv, hwu.symm]), card_pair hwv.symm, hB_V3_card A hA]
    obtain ⟨p3, hp3m, hp30, hp31, hL0V⟩ := h3_of L0 hL0 p0 p1 (mem_inter.mpr ⟨hp0_0, hp0V⟩) (mem_inter.mpr ⟨hp1_0, hp1V⟩) hp01
    obtain ⟨p5, hp5m, hp50, hp54, hL4V⟩ := h3_of L4 hL4 p0 p4 (mem_inter.mpr ⟨hp0_4, hp0V⟩) (mem_inter.mpr ⟨hp4_4, hp4V⟩) hp04
    obtain ⟨p6, hp6m, hp60, hp62, hL6V⟩ := h3_of L6 hL6 p0 p2 (mem_inter.mpr ⟨hp0_6, hp0V⟩) (mem_inter.mpr ⟨hp2_6, hp2V⟩) hp02
    have hp3_0 := (mem_inter.mp hp3m).1; have hp3V := (mem_inter.mp hp3m).2
    have hp5_4 := (mem_inter.mp hp5m).1; have hp5V := (mem_inter.mp hp5m).2
    have hp6_6 := (mem_inter.mp hp6m).1; have hp6V := (mem_inter.mp hp6m).2
    have hL1V : L1 ∩ V3 = {p1, p2, p4} := (eq_of_subset_of_card_le
      (insert_subset (mem_inter.mpr ⟨hp1_1, hp1V⟩) (insert_subset (mem_inter.mpr ⟨hp2_1, hp2V⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp4_1, hp4V⟩))))
      (by rw [card_insert_of_notMem (by simp [hp12, hp14]), card_pair hp24, hB_V3_card L1 hL1])).symm
    -- All 7 points p0..p6 are distinct!
    have hp32 : p3 ≠ p2 := fun h => hp30 (huniq_pt L0 L6 hL0 hL6 h06 p3 p0 hp3_0 (h ▸ hp2_6) hp0_0 hp0_6)
    have hp34 : p3 ≠ p4 := fun h => hp30 (huniq_pt L0 L4 hL0 hL4 h04 p3 p0 hp3_0 (h ▸ hp4_4) hp0_0 hp0_4)
    have hp35 : p3 ≠ p5 := fun h => hp30 (huniq_pt L0 L4 hL0 hL4 h04 p3 p0 hp3_0 (h ▸ hp5_4) hp0_0 hp0_4)
    have hp36 : p3 ≠ p6 := fun h => hp30 (huniq_pt L0 L6 hL0 hL6 h06 p3 p0 hp3_0 (h ▸ hp6_6) hp0_0 hp0_6)
    have hp51 : p5 ≠ p1 := fun h => hp50 (huniq_pt L4 L0 hL4 hL0 h04.symm p5 p0 hp5_4 (h ▸ hp1_0) hp0_4 hp0_0)
    have hp52 : p5 ≠ p2 := fun h => hp50 (huniq_pt L4 L6 hL4 hL6 h46 p5 p0 hp5_4 (h ▸ hp2_6) hp0_4 hp0_6)
    have hp56 : p5 ≠ p6 := fun h => hp50 (huniq_pt L4 L6 hL4 hL6 h46 p5 p0 hp5_4 (h ▸ hp6_6) hp0_4 hp0_6)
    have hp61 : p6 ≠ p1 := fun h => hp60 (huniq_pt L6 L0 hL6 hL0 h06.symm p6 p0 hp6_6 (h ▸ hp1_0) hp0_6 hp0_0)
    have hp64 : p6 ≠ p4 := fun h => hp60 (huniq_pt L6 L4 hL6 hL4 h46.symm p6 p0 hp6_6 (h ▸ hp4_4) hp0_6 hp0_4)
    have hnd7 : [p0, p1, p2, p3, p4, p5, p6].Nodup := by
      simp [hp01, hp02, hp30.symm, hp04, hp50.symm, hp60.symm, hp12, hp31.symm, hp14, hp51.symm, hp61.symm,
        hp32.symm, hp24, hp52.symm, hp62.symm, hp34, hp35, hp36, hp54.symm, hp64.symm, hp56]
    have hV3eq : ({p0, p1, p2, p3, p4, p5, p6} : Block13) = V3 := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · have h1 := List.toFinset_card_of_nodup hnd7
        have hto : [p0, p1, p2, p3, p4, p5, p6].toFinset = {p0, p1, p2, p3, p4, p5, p6} := by ext x; simp
        rw [hto] at h1; simp only [List.length_cons, List.length_nil] at h1; omega
    -- Each of p1, p2, p4 lies in 3 blocks of C: 2 of {L0, L1, L4, L6} and 1 UNIQUE block of C \ {L0, L1, L4, L6}!
    let Rem := C \ {L0, L1, L4, L6}
    have hRem_card : Rem.card = 3 := by
      have hsub4 : ({L0, L1, L4, L6} : Finset Block13) ⊆ C :=
        insert_subset hL0 (insert_subset hL1 (insert_subset hL4 (singleton_subset_iff.mpr hL6)))
      have hc4 : ({L0, L1, L4, L6} : Finset Block13).card = 4 := by
        rw [card_insert_of_notMem (by simp [hL1_ne0.symm, h04, h06]),
            card_insert_of_notMem (by simp [hL1_ne4, hL1_ne6]), card_pair h46]
      have h1 := card_sdiff_add_card_eq_card hsub4; dsimp only [Rem] at *; omega
    -- No block in Rem contains p0 (since p0 already lies in 3 blocks L0, L4, L6)!
    have hRem_no0 : ∀ R ∈ Rem, p0 ∉ R := fun R hR hp0R => by
      have hRC := (mem_sdiff.mp hR).1; have hRn := (mem_sdiff.mp hR).2
      have hge4 : 4 ≤ (C.filter fun b => p0 ∈ b).card := by
        have hsub : ({R, L0, L4, L6} : Finset Block13) ⊆ C.filter fun b => p0 ∈ b :=
          insert_subset (mem_filter.mpr ⟨hRC, hp0R⟩) (insert_subset (mem_filter.mpr ⟨hL0, hp0_0⟩)
            (insert_subset (mem_filter.mpr ⟨hL4, hp0_4⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hL6, hp0_6⟩))))
        have h1 := card_le_card hsub
        have hR0 : R ≠ L0 := fun h => hRn (by simp [h])
        have hR4 : R ≠ L4 := fun h => hRn (by simp [h])
        have hR6 : R ≠ L6 := fun h => hRn (by simp [h])
        rw [card_insert_of_notMem (by simp [hR0, hR4, hR6]), card_insert_of_notMem (by simp [h04, h06]), card_pair h46] at h1; exact h1
      rw [hV3_def] at hp0V; have := (mem_filter.mp hp0V).2; omega
    -- For each of p1, p2, p4, there is a unique block in Rem containing it (L5, L2, L3 respectively)!
    have hex_rem : ∀ (x : Fin 13) (A B : Block13), x ∈ V3 → A ∈ ({L0, L1, L4, L6} : Finset Block13) →
        B ∈ ({L0, L1, L4, L6} : Finset Block13) → A ≠ B → x ∈ A → x ∈ B →
        (∀ D ∈ ({L0, L1, L4, L6} : Finset Block13), D ≠ A → D ≠ B → x ∉ D) →
        ∃ R ∈ Rem, x ∈ R := by
      intro x A B hxV hA4 hB4 hAB hxA hxB hother
      rw [hV3_def] at hxV; have h3 := (mem_filter.mp hxV).2
      have hsub : (C.filter fun b => x ∈ b) \ {A, B} ⊆ Rem := fun R hR => by
        have hRC := (mem_filter.mp (mem_sdiff.mp hR).1).1; have hxR := (mem_filter.mp (mem_sdiff.mp hR).1).2
        have hRn := (mem_sdiff.mp hR).2; simp only [mem_insert, mem_singleton, not_or] at hRn
        exact mem_sdiff.mpr ⟨hRC, fun h4 => hother R h4 hRn.1 hRn.2 hxR⟩
      have hpos : 0 < ((C.filter fun b => x ∈ b) \ {A, B}).card := by
        have h2sub : ({A, B} : Finset Block13) ⊆ C.filter fun b => x ∈ b := by
          have hsub4 : ({L0, L1, L4, L6} : Finset Block13) ⊆ C :=
            insert_subset hL0 (insert_subset hL1 (insert_subset hL4 (singleton_subset_iff.mpr hL6)))
          exact insert_subset (mem_filter.mpr ⟨hsub4 hA4, hxA⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hsub4 hB4, hxB⟩))
        have h1 := card_sdiff_add_card_eq_card h2sub; rw [card_pair hAB, h3] at h1; omega
      obtain ⟨R, hR⟩ := card_pos.mp hpos
      exact ⟨R, hsub hR, (mem_filter.mp (mem_sdiff.mp hR).1).2⟩
    have hnot_in : ∀ (x : Fin 13) (A : Block13), x ∈ V3 → A ∈ C → x ∉ A ∩ V3 → x ∉ A := fun x A hxV _ h hxA => h (mem_inter.mpr ⟨hxA, hxV⟩)
    obtain ⟨L5, hL5R, hp1_5⟩ := hex_rem p1 L0 L1 hp1V (by simp) (by simp) hL1_ne0.symm hp1_0 hp1_1 (fun D hD h0 h1 => by
      simp only [mem_insert, mem_singleton] at hD; rcases hD with h | h | h | h
      · exact absurd h h0
      · exact absurd h h1
      · rw [h]; exact hnot_in p1 L4 hp1V hL4 (by rw [hL4V]; simp [hp01.symm, hp14, hp51.symm])
      · rw [h]; exact hnot_in p1 L6 hp1V hL6 (by rw [hL6V]; simp [hp01.symm, hp12, hp61.symm]))
    obtain ⟨L2, hL2R, hp2_2⟩ := hex_rem p2 L1 L6 hp2V (by simp) (by simp) hL1_ne6 hp2_1 hp2_6 (fun D hD h1 h6 => by
      simp only [mem_insert, mem_singleton] at hD; rcases hD with h | h | h | h
      · rw [h]; exact hnot_in p2 L0 hp2V hL0 (by rw [hL0V]; simp [hp02.symm, hp12.symm, hp32.symm])
      · exact absurd h h1
      · rw [h]; exact hnot_in p2 L4 hp2V hL4 (by rw [hL4V]; simp [hp02.symm, hp24, hp52.symm])
      · exact absurd h h6)
    obtain ⟨L3, hL3R, hp4_3⟩ := hex_rem p4 L1 L4 hp4V (by simp) (by simp) hL1_ne4 hp4_1 hp4_4 (fun D hD h1 h4 => by
      simp only [mem_insert, mem_singleton] at hD; rcases hD with h | h | h | h
      · rw [h]; exact hnot_in p4 L0 hp4V hL0 (by rw [hL0V]; simp [hp04.symm, hp14.symm, hp34.symm])
      · exact absurd h h1
      · exact absurd h h4
      · rw [h]; exact hnot_in p4 L6 hp4V hL6 (by rw [hL6V]; simp [hp04.symm, hp24.symm, hp64.symm]))
    have hL5C := (mem_sdiff.mp hL5R).1; have hL2C := (mem_sdiff.mp hL2R).1; have hL3C := (mem_sdiff.mp hL3R).1
    have hL5_ne0 : L5 ≠ L0 := fun h => (mem_sdiff.mp hL5R).2 (by simp [h])
    have hL5_ne1 : L5 ≠ L1 := fun h => (mem_sdiff.mp hL5R).2 (by simp [h])
    have hL5_ne4 : L5 ≠ L4 := fun h => (mem_sdiff.mp hL5R).2 (by simp [h])
    have hL5_ne6 : L5 ≠ L6 := fun h => (mem_sdiff.mp hL5R).2 (by simp [h])
    have hL2_ne0 : L2 ≠ L0 := fun h => (mem_sdiff.mp hL2R).2 (by simp [h])
    have hL2_ne1 : L2 ≠ L1 := fun h => (mem_sdiff.mp hL2R).2 (by simp [h])
    have hL2_ne4 : L2 ≠ L4 := fun h => (mem_sdiff.mp hL2R).2 (by simp [h])
    have hL2_ne6 : L2 ≠ L6 := fun h => (mem_sdiff.mp hL2R).2 (by simp [h])
    have hL3_ne0 : L3 ≠ L0 := fun h => (mem_sdiff.mp hL3R).2 (by simp [h])
    have hL3_ne1 : L3 ≠ L1 := fun h => (mem_sdiff.mp hL3R).2 (by simp [h])
    have hL3_ne4 : L3 ≠ L4 := fun h => (mem_sdiff.mp hL3R).2 (by simp [h])
    have hL3_ne6 : L3 ≠ L6 := fun h => (mem_sdiff.mp hL3R).2 (by simp [h])
    -- L5, L2, L3 are distinct (since L5 ∩ L1 = {p1}, L2 ∩ L1 = {p2}, L3 ∩ L1 = {p4})!
    have h52 : L5 ≠ L2 := fun h => hp12 (huniq_pt L5 L1 hL5C hL1 hL5_ne1 p1 p2 hp1_5 hp1_1 (h ▸ hp2_2) hp2_1)
    have h53 : L5 ≠ L3 := fun h => hp14 (huniq_pt L5 L1 hL5C hL1 hL5_ne1 p1 p4 hp1_5 hp1_1 (h ▸ hp4_3) hp4_1)
    have h23 : L2 ≠ L3 := fun h => hp24 (huniq_pt L2 L1 hL2C hL1 hL2_ne1 p2 p4 hp2_2 hp2_1 (h ▸ hp4_3) hp4_1)
    -- Every R ∈ {L5, L2, L3} hits L0, L4, L6 outside {p0} and outside {p1, p2, p4} except its own vertex in L1!
    have hhit_3rd : ∀ (R A : Block13) (hRC : R ∈ C) (hAC : A ∈ C) (hRA : R ≠ A) (u v w : Fin 13),
        A ∩ V3 = {u, v, w} → u ∉ R → v ∉ R → w ∈ R := by
      intro R A hRC hAC hRA u v w hAV huR hvR
      obtain ⟨z, hzV, hzEq⟩ := hinter_V3 R hRC A hAC hRA
      have hzR := (mem_inter.mp (hzEq.symm ▸ mem_singleton_self z)).1
      have hzA := (mem_inter.mp (hzEq.symm ▸ mem_singleton_self z)).2
      have hzAV : z ∈ ({u, v, w} : Block13) := hAV ▸ mem_inter.mpr ⟨hzA, hzV⟩
      simp only [mem_insert, mem_singleton] at hzAV
      rcases hzAV with rfl | rfl | rfl
      · exact absurd hzR huR
      · exact absurd hzR hvR
      · exact hzR
    have hp4_n5 : p4 ∉ L5 := fun h => hp14 (huniq_pt L5 L1 hL5C hL1 hL5_ne1 p1 p4 hp1_5 hp1_1 h hp4_1)
    have hp2_n5 : p2 ∉ L5 := fun h => hp12 (huniq_pt L5 L1 hL5C hL1 hL5_ne1 p1 p2 hp1_5 hp1_1 h hp2_1)
    have hp1_n2 : p1 ∉ L2 := fun h => hp12 (huniq_pt L2 L1 hL2C hL1 hL2_ne1 p1 p2 h hp1_1 hp2_2 hp2_1)
    have hp4_n2 : p4 ∉ L2 := fun h => hp24 (huniq_pt L2 L1 hL2C hL1 hL2_ne1 p2 p4 hp2_2 hp2_1 h hp4_1)
    have hp1_n3 : p1 ∉ L3 := fun h => hp14 (huniq_pt L3 L1 hL3C hL1 hL3_ne1 p1 p4 h hp1_1 hp4_3 hp4_1)
    have hp2_n3 : p2 ∉ L3 := fun h => hp24 (huniq_pt L3 L1 hL3C hL1 hL3_ne1 p2 p4 h hp2_1 hp4_3 hp4_1)
    have hp5_5 : p5 ∈ L5 := hhit_3rd L5 L4 hL5C hL4 hL5_ne4 p0 p4 p5 hL4V (hRem_no0 L5 hL5R) hp4_n5
    have hp6_5 : p6 ∈ L5 := hhit_3rd L5 L6 hL5C hL6 hL5_ne6 p0 p2 p6 hL6V (hRem_no0 L5 hL5R) hp2_n5
    have hp3_2 : p3 ∈ L2 := hhit_3rd L2 L0 hL2C hL0 hL2_ne0 p0 p1 p3 hL0V (hRem_no0 L2 hL2R) hp1_n2
    have hp5_2 : p5 ∈ L2 := hhit_3rd L2 L4 hL2C hL4 hL2_ne4 p0 p4 p5 hL4V (hRem_no0 L2 hL2R) hp4_n2
    have hp3_3 : p3 ∈ L3 := hhit_3rd L3 L0 hL3C hL0 hL3_ne0 p0 p1 p3 hL0V (hRem_no0 L3 hL3R) hp1_n3
    have hp6_3 : p6 ∈ L3 := hhit_3rd L3 L6 hL3C hL6 hL3_ne6 p0 p2 p6 hL6V (hRem_no0 L3 hL3R) hp2_n3
    have hL2V : L2 ∩ V3 = {p2, p3, p5} := (eq_of_subset_of_card_le
      (insert_subset (mem_inter.mpr ⟨hp2_2, hp2V⟩) (insert_subset (mem_inter.mpr ⟨hp3_2, hp3V⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp5_2, hp5V⟩))))
      (by rw [card_insert_of_notMem (by simp [hp32.symm, hp52.symm]), card_pair hp35, hB_V3_card L2 hL2C])).symm
    have hL3V : L3 ∩ V3 = {p3, p4, p6} := (eq_of_subset_of_card_le
      (insert_subset (mem_inter.mpr ⟨hp3_3, hp3V⟩) (insert_subset (mem_inter.mpr ⟨hp4_3, hp4V⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp6_3, hp6V⟩))))
      (by rw [card_insert_of_notMem (by simp [hp34, hp36]), card_pair hp64.symm, hB_V3_card L3 hL3C])).symm
    have hL5V : L5 ∩ V3 = {p5, p6, p1} := (eq_of_subset_of_card_le
      (insert_subset (mem_inter.mpr ⟨hp5_5, hp5V⟩) (insert_subset (mem_inter.mpr ⟨hp6_5, hp6V⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp1_5, hp1V⟩))))
      (by rw [card_insert_of_notMem (by simp [hp56, hp51]), card_pair hp61, hB_V3_card L5 hL5C])).symm
    have hCeq : ({L0, L1, L2, L3, L4, L5, L6} : Finset Block13) = C := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro b hb; simp only [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · rw [card_insert_of_notMem (by simp [hL1_ne0.symm, hL2_ne0.symm, hL3_ne0.symm, h04, hL5_ne0.symm, h06]),
            card_insert_of_notMem (by simp [hL2_ne1.symm, hL3_ne1.symm, hL1_ne4, hL5_ne1.symm, hL1_ne6]),
            card_insert_of_notMem (by simp [h23, hL2_ne4, h52.symm, hL2_ne6]),
            card_insert_of_notMem (by simp [hL3_ne4, h53.symm, hL3_ne6]),
            card_insert_of_notMem (by simp [hL5_ne4.symm, h46]), card_pair hL5_ne6, hC7]
    exact ⟨p1, p2, p3, p4, p5, p6, L2, L3, L5, hL2C, hL3C, hL5C, hnd7, hV3eq,
      hL0V, hL1V, hL2V, hL3V, by rw [hL4V]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩, hL5V, by rw [hL6V]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩, hCeq⟩
  -- Helper: given a Fano frame (p0..p6, L0..L6), finish any of the 4 Fano configs!
  let C4 := C.filter fun b => b.card = 4
  have hC4_le4 : C4.card ≤ 4 := (card_le_card fun b hb => mem_filter.mpr ⟨(mem_filter.mp (hCL (mem_filter.mp hb).1)).1, (mem_filter.mp hb).2⟩).trans hn4
  have hblock3_mask : ∀ (σ : Fin 13 ≃ Fin 13) (B : Block13) (u v w : Fin 13),
      B ∈ C → B.card = 3 → B ∩ V3 = {u, v, w} →
      maskOf (B.image σ.symm) = mk3 (σ.symm u).1 (σ.symm v).1 (σ.symm w).1 := fun σ B u v w hB h3 hBV => by
    rw [hB3_eq B hB h3, hBV]; simp only [image_insert, image_singleton]; rw [maskOf_mk3]
  have hblock4_mask : ∀ (σ : Fin 13 ≃ Fin 13) (B : Block13) (u v w q : Fin 13),
      B = insert q {u, v, w} →
      maskOf (B.image σ.symm) = mk4 (σ.symm u).1 (σ.symm v).1 (σ.symm w).1 (σ.symm q).1 := fun σ B u v w q hB => by
    have hBeq : B = {u, v, w, q} := by rw [hB]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
    rw [hBeq]; simp only [image_insert, image_singleton]; rw [maskOf_mk4]
  have hcard3_of_nC4 : ∀ B ∈ C, B ∉ C4 → B.card = 3 := fun B hB hnot => by
    have h3 := (mem_filter.mp (hCL hB)).2; have h4 := hb4 B (mem_filter.mp (hCL hB)).1
    have hne : B.card ≠ 4 := fun h => hnot (mem_filter.mpr ⟨hB, h⟩); omega
  have hC4_ge2' : 2 ≤ C4.card := hC4_ge2
  rcases (by omega : C4.card = 2 ∨ C4.card = 3 ∨ C4.card = 4) with h2c | h3c | h4c
  · -- |C4| = 2: unique Fano config fano2 (L0 = Q0, L4 = Q1, intersecting at p0)!
    obtain ⟨Q0, Q1, h01, hC4eq⟩ := card_eq_two.mp h2c
    have hQ0C : Q0 ∈ C := (mem_filter.mp (by rw [hC4eq]; simp : Q0 ∈ C4)).1
    have hQ1C : Q1 ∈ C := (mem_filter.mp (by rw [hC4eq]; simp : Q1 ∈ C4)).1
    have hQ0_4 : Q0.card = 4 := (mem_filter.mp (by rw [hC4eq]; simp : Q0 ∈ C4)).2
    have hQ1_4 : Q1.card = 4 := (mem_filter.mp (by rw [hC4eq]; simp : Q1 ∈ C4)).2
    obtain ⟨p0, hp0V, hQ01⟩ := hinter_V3 Q0 hQ0C Q1 hQ1C h01
    have hp0_0 := (mem_inter.mp (hQ01.symm ▸ mem_singleton_self p0)).1
    have hp0_1 := (mem_inter.mp (hQ01.symm ▸ mem_singleton_self p0)).2
    -- Third line Q2 through p0!
    have hp0_deg : (C.filter fun b => p0 ∈ b).card = 3 := by rw [hV3_def] at hp0V; exact (mem_filter.mp hp0V).2
    have hrem_p0 : ((C.filter fun b => p0 ∈ b) \ {Q0, Q1}).card = 1 := by
      have hsub : ({Q0, Q1} : Finset Block13) ⊆ C.filter fun b => p0 ∈ b :=
        insert_subset (mem_filter.mpr ⟨hQ0C, hp0_0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hQ1C, hp0_1⟩))
      have h1 := card_sdiff_add_card_eq_card hsub; rw [card_pair h01] at h1; omega
    obtain ⟨Q2, hQ2eq⟩ := card_eq_one.mp hrem_p0
    have hQ2m : Q2 ∈ (C.filter fun b => p0 ∈ b) \ {Q0, Q1} := hQ2eq ▸ mem_singleton_self Q2
    have hQ2C : Q2 ∈ C := (mem_filter.mp (mem_sdiff.mp hQ2m).1).1
    have hp0_2 : p0 ∈ Q2 := (mem_filter.mp (mem_sdiff.mp hQ2m).1).2
    have h02 : Q0 ≠ Q2 := fun h => (mem_sdiff.mp hQ2m).2 (h ▸ by simp)
    have h12 : Q1 ≠ Q2 := fun h => (mem_sdiff.mp hQ2m).2 (h ▸ by simp)
    -- Pick any line L1 ∈ C not containing p0!
    have hexL1 : (C \ (C.filter fun b => p0 ∈ b)).Nonempty := by
      have h1 := card_sdiff_add_card_eq_card (filter_subset (fun b => p0 ∈ b) C)
      exact card_pos.mp (by omega)
    obtain ⟨L1, hL1s⟩ := hexL1
    have hL1C := (mem_sdiff.mp hL1s).1
    have hp0_n1 : p0 ∉ L1 := fun hp => (mem_sdiff.mp hL1s).2 (mem_filter.mpr ⟨hL1C, hp⟩)
    obtain ⟨p1, p2, p3, p4, p5, p6, L2, L3, L5, hL2C, hL3C, hL5C, hnd7, hV3eq,
      hL0V, hL1V, hL2V, hL3V, hL4V, hL5V, hL6V, _⟩ := hfano_frame Q0 Q1 Q2 L1 p0 hQ0C hQ1C hQ2C hL1C h01 h02 h12 hp0_0 hp0_1 hp0_2 hp0_n1
    obtain ⟨q7, hq7nV, hq7m, hQ0eq, hq7u⟩ := hB4_priv Q0 hQ0C hQ0_4
    obtain ⟨q8, hq8nV, hq8m, hQ1eq, hq8u⟩ := hB4_priv Q1 hQ1C hQ1_4
    have hnd9 : ([p0, p1, p2, p3, p4, p5, p6] ++ [q7, q8]).Nodup := by
      refine List.nodup_append.mpr ⟨hnd7, ?_, fun x hx y hy heq => by
        subst heq
        have hxV : x ∈ V3 := hV3eq ▸ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl; exact hq7nV hxV; exact hq8nV hxV⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact fun h => h01 (hq7u Q1 hQ1C (h ▸ hq8m)).symm
    obtain ⟨σ, hσ⟩ := exists_perm_of_list ([p0, p1, p2, p3, p4, p5, p6] ++ [q7, q8]) (by simp) hnd9
    have h0 : σ.symm p0 = 0 := hσ 0 (by simp); have h1 : σ.symm p1 = 1 := hσ 1 (by simp)
    have h2 : σ.symm p2 = 2 := hσ 2 (by simp); have h3 : σ.symm p3 = 3 := hσ 3 (by simp)
    have h4 : σ.symm p4 = 4 := hσ 4 (by simp); have h5 : σ.symm p5 = 5 := hσ 5 (by simp)
    have h6 : σ.symm p6 = 6 := hσ 6 (by simp); have h7 : σ.symm q7 = 7 := hσ 7 (by simp)
    have h8 : σ.symm q8 = 8 := hσ 8 (by simp)
    have hQ2_3 : Q2.card = 3 := hcard3_of_nC4 Q2 hQ2C fun h => by rw [hC4eq] at h; simp [h02.symm, h12.symm] at h
    have hL1_3 : L1.card = 3 := hcard3_of_nC4 L1 hL1C fun h => by rw [hC4eq] at h; simp only [mem_insert, mem_singleton] at h; rcases h with rfl | rfl; exact hp0_n1 hp0_0; exact hp0_n1 hp0_1
    have hL2_3 : L2.card = 3 := hcard3_of_nC4 L2 hL2C fun h => by
      rw [hC4eq] at h; simp only [mem_insert, mem_singleton] at h
      have hnot2 : p0 ∉ L2 := fun hp => by
        have : p0 ∈ L2 ∩ V3 := mem_inter.mpr ⟨hp, hp0V⟩; rw [hL2V] at this
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd7
        simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
        · exact hnd7.1.2.1 h'
        · exact hnd7.1.2.2.1 h'
        · exact hnd7.1.2.2.2.2.1 h'
      rcases h with rfl | rfl; exact hnot2 hp0_0; exact hnot2 hp0_1
    have hL3_3 : L3.card = 3 := hcard3_of_nC4 L3 hL3C fun h => by
      rw [hC4eq] at h; simp only [mem_insert, mem_singleton] at h
      have hnot3 : p0 ∉ L3 := fun hp => by
        have : p0 ∈ L3 ∩ V3 := mem_inter.mpr ⟨hp, hp0V⟩; rw [hL3V] at this
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd7
        simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
        · exact hnd7.1.2.2.1 h'
        · exact hnd7.1.2.2.2.1 h'
        · exact hnd7.1.2.2.2.2.2 h'
      rcases h with rfl | rfl; exact hnot3 hp0_0; exact hnot3 hp0_1
    have hL5_3 : L5.card = 3 := hcard3_of_nC4 L5 hL5C fun h => by
      rw [hC4eq] at h; simp only [mem_insert, mem_singleton] at h
      have hnot5 : p0 ∉ L5 := fun hp => by
        have : p0 ∈ L5 ∩ V3 := mem_inter.mpr ⟨hp, hp0V⟩; rw [hL5V] at this
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd7
        simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
        · exact hnd7.1.2.2.2.2.1 h'
        · exact hnd7.1.2.2.2.2.2 h'
        · exact hnd7.1.1 h'
      rcases h with rfl | rfl; exact hnot5 hp0_0; exact hnot5 hp0_1
    refine k7_apply_config cmasks_fano2 9 2 (by omega) pairs_fano2
      (by rw [allBlocks3_eq, c4lin_fano2_eq]; exact complete_fano2) ok_fano2
      L hlin hL3_le13 hb4 hn4 C hCL hC7 (by dsimp only [C4] at h2c; omega) σ ?_
    intro m hm; unfold cmasks_fano2 at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Q0, hQ0C, by rw [hblock4_mask σ Q0 p0 p1 p3 q7 (hL0V ▸ hQ0eq), h0, h1, h3, h7]; decide⟩
    · exact ⟨L1, hL1C, by rw [hblock3_mask σ L1 p1 p2 p4 hL1C hL1_3 hL1V, h1, h2, h4]; decide⟩
    · exact ⟨L2, hL2C, by rw [hblock3_mask σ L2 p2 p3 p5 hL2C hL2_3 hL2V, h2, h3, h5]; decide⟩
    · exact ⟨L3, hL3C, by rw [hblock3_mask σ L3 p3 p4 p6 hL3C hL3_3 hL3V, h3, h4, h6]; decide⟩
    · exact ⟨Q1, hQ1C, by rw [hblock4_mask σ Q1 p4 p5 p0 q8 (hL4V ▸ hQ1eq), h4, h5, h0, h8]; decide⟩
    · exact ⟨L5, hL5C, by rw [hblock3_mask σ L5 p5 p6 p1 hL5C hL5_3 hL5V, h5, h6, h1]; decide⟩
    · exact ⟨Q2, hQ2C, by rw [hblock3_mask σ Q2 p6 p0 p2 hQ2C hQ2_3 hL6V, h6, h0, h2]; decide⟩
  · -- |C4| = 3: concurrent (fano3Conc) vs triangle (fano3Tri)!
    obtain ⟨Q0, Q1, Q2, h01, h02, h12, hC4eq⟩ := card_eq_three.mp h3c
    have hQ0C : Q0 ∈ C := (mem_filter.mp (by rw [hC4eq]; simp : Q0 ∈ C4)).1
    have hQ1C : Q1 ∈ C := (mem_filter.mp (by rw [hC4eq]; simp : Q1 ∈ C4)).1
    have hQ2C : Q2 ∈ C := (mem_filter.mp (by rw [hC4eq]; simp : Q2 ∈ C4)).1
    have hQ0_4 : Q0.card = 4 := (mem_filter.mp (by rw [hC4eq]; simp : Q0 ∈ C4)).2
    have hQ1_4 : Q1.card = 4 := (mem_filter.mp (by rw [hC4eq]; simp : Q1 ∈ C4)).2
    have hQ2_4 : Q2.card = 4 := (mem_filter.mp (by rw [hC4eq]; simp : Q2 ∈ C4)).2
    obtain ⟨p0, hp0V, hQ01⟩ := hinter_V3 Q0 hQ0C Q1 hQ1C h01
    have hp0_0 := (mem_inter.mp (hQ01.symm ▸ mem_singleton_self p0)).1
    have hp0_1 := (mem_inter.mp (hQ01.symm ▸ mem_singleton_self p0)).2
    by_cases hp0_2 : p0 ∈ Q2
    · -- CONCURRENT: L0 = Q0, L4 = Q1, L6 = Q2! Pick any L1 ∈ C \ C4 (does not contain p0)!
      have hpos : 0 < (C \ C4).card := by have := card_sdiff_add_card_eq_card (filter_subset (fun b => b.card = 4) C); dsimp only [C4] at *; omega
      obtain ⟨L1, hL1s⟩ := card_pos.mp hpos
      have hL1C := (mem_sdiff.mp hL1s).1; have hL1n4 := (mem_sdiff.mp hL1s).2
      have hp0_n1 : p0 ∉ L1 := fun hp0L1 => by
        have hsub : ({L1, Q0, Q1, Q2} : Finset Block13) ⊆ C.filter fun b => p0 ∈ b :=
          insert_subset (mem_filter.mpr ⟨hL1C, hp0L1⟩)
            (insert_subset (mem_filter.mpr ⟨hQ0C, hp0_0⟩) (insert_subset (mem_filter.mpr ⟨hQ1C, hp0_1⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨hQ2C, hp0_2⟩))))
        have h4 := card_le_card hsub
        have h10 : L1 ≠ Q0 := fun h => hL1n4 (h ▸ hC4eq ▸ by simp)
        have h11 : L1 ≠ Q1 := fun h => hL1n4 (h ▸ hC4eq ▸ by simp)
        have h12' : L1 ≠ Q2 := fun h => hL1n4 (h ▸ hC4eq ▸ by simp)
        rw [card_insert_of_notMem (by simp [h10, h11, h12']), card_insert_of_notMem (by simp [h01, h02]), card_pair h12] at h4
        rw [hV3_def] at hp0V; have := (mem_filter.mp hp0V).2; omega
      obtain ⟨p1, p2, p3, p4, p5, p6, L2, L3, L5, hL2C, hL3C, hL5C, hnd7, hV3eq,
        hL0V, hL1V, hL2V, hL3V, hL4V, hL5V, hL6V, _⟩ := hfano_frame Q0 Q1 Q2 L1 p0 hQ0C hQ1C hQ2C hL1C h01 h02 h12 hp0_0 hp0_1 hp0_2 hp0_n1
      obtain ⟨q7, hq7nV, hq7m, hQ0eq, hq7u⟩ := hB4_priv Q0 hQ0C hQ0_4
      obtain ⟨q8, hq8nV, hq8m, hQ1eq, hq8u⟩ := hB4_priv Q1 hQ1C hQ1_4
      obtain ⟨q9, hq9nV, hq9m, hQ2eq, hq9u⟩ := hB4_priv Q2 hQ2C hQ2_4
      have hnd10 : ([p0, p1, p2, p3, p4, p5, p6] ++ [q7, q8, q9]).Nodup := by
        refine List.nodup_append.mpr ⟨hnd7, ?_, fun x hx y hy heq => by
          subst heq
          have hxV : x ∈ V3 := hV3eq ▸ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl; exact hq7nV hxV; exact hq8nV hxV; exact hq9nV hxV⟩
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨fun h => h01 (hq7u Q1 hQ1C (h ▸ hq8m)).symm, fun h => h02 (hq7u Q2 hQ2C (h ▸ hq9m)).symm⟩,
               fun h => h12 (hq8u Q2 hQ2C (h ▸ hq9m)).symm⟩
      obtain ⟨σ, hσ⟩ := exists_perm_of_list ([p0, p1, p2, p3, p4, p5, p6] ++ [q7, q8, q9]) (by simp) hnd10
      have h0 : σ.symm p0 = 0 := hσ 0 (by simp); have h1 : σ.symm p1 = 1 := hσ 1 (by simp)
      have h2 : σ.symm p2 = 2 := hσ 2 (by simp); have h3 : σ.symm p3 = 3 := hσ 3 (by simp)
      have h4 : σ.symm p4 = 4 := hσ 4 (by simp); have h5 : σ.symm p5 = 5 := hσ 5 (by simp)
      have h6 : σ.symm p6 = 6 := hσ 6 (by simp); have h7 : σ.symm q7 = 7 := hσ 7 (by simp)
      have h8 : σ.symm q8 = 8 := hσ 8 (by simp); have h9 : σ.symm q9 = 9 := hσ 9 (by simp)
      have hL1_3 : L1.card = 3 := hcard3_of_nC4 L1 hL1C hL1n4
      have hL2_3 : L2.card = 3 := hcard3_of_nC4 L2 hL2C fun h => by
        rw [hC4eq] at h; simp only [mem_insert, mem_singleton] at h
        have hnot2 : p0 ∉ L2 := fun hp => by
          have : p0 ∈ L2 ∩ V3 := mem_inter.mpr ⟨hp, hp0V⟩; rw [hL2V] at this
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd7
          simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
          · exact hnd7.1.2.1 h'
          · exact hnd7.1.2.2.1 h'
          · exact hnd7.1.2.2.2.2.1 h'
        rcases h with rfl | rfl | rfl; exact hnot2 hp0_0; exact hnot2 hp0_1; exact hnot2 hp0_2
      have hL3_3 : L3.card = 3 := hcard3_of_nC4 L3 hL3C fun h => by
        rw [hC4eq] at h; simp only [mem_insert, mem_singleton] at h
        have hnot3 : p0 ∉ L3 := fun hp => by
          have : p0 ∈ L3 ∩ V3 := mem_inter.mpr ⟨hp, hp0V⟩; rw [hL3V] at this
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd7
          simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
          · exact hnd7.1.2.2.1 h'
          · exact hnd7.1.2.2.2.1 h'
          · exact hnd7.1.2.2.2.2.2 h'
        rcases h with rfl | rfl | rfl; exact hnot3 hp0_0; exact hnot3 hp0_1; exact hnot3 hp0_2
      have hL5_3 : L5.card = 3 := hcard3_of_nC4 L5 hL5C fun h => by
        rw [hC4eq] at h; simp only [mem_insert, mem_singleton] at h
        have hnot5 : p0 ∉ L5 := fun hp => by
          have : p0 ∈ L5 ∩ V3 := mem_inter.mpr ⟨hp, hp0V⟩; rw [hL5V] at this
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd7
          simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
          · exact hnd7.1.2.2.2.2.1 h'
          · exact hnd7.1.2.2.2.2.2 h'
          · exact hnd7.1.1 h'
        rcases h with rfl | rfl | rfl; exact hnot5 hp0_0; exact hnot5 hp0_1; exact hnot5 hp0_2
      refine k7_apply_config cmasks_fano3Conc 10 1 (by omega) pairs_fano3Conc
        (by rw [allBlocks3_eq, c4lin_fano3Conc_eq]; exact complete_fano3Conc) ok_fano3Conc
        L hlin hL3_le13 hb4 hn4 C hCL hC7 (by dsimp only [C4] at h3c; omega) σ ?_
      intro m hm; unfold cmasks_fano3Conc at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨Q0, hQ0C, by rw [hblock4_mask σ Q0 p0 p1 p3 q7 (hL0V ▸ hQ0eq), h0, h1, h3, h7]; decide⟩
      · exact ⟨L1, hL1C, by rw [hblock3_mask σ L1 p1 p2 p4 hL1C hL1_3 hL1V, h1, h2, h4]; decide⟩
      · exact ⟨L2, hL2C, by rw [hblock3_mask σ L2 p2 p3 p5 hL2C hL2_3 hL2V, h2, h3, h5]; decide⟩
      · exact ⟨L3, hL3C, by rw [hblock3_mask σ L3 p3 p4 p6 hL3C hL3_3 hL3V, h3, h4, h6]; decide⟩
      · exact ⟨Q1, hQ1C, by rw [hblock4_mask σ Q1 p4 p5 p0 q8 (hL4V ▸ hQ1eq), h4, h5, h0, h8]; decide⟩
      · exact ⟨L5, hL5C, by rw [hblock3_mask σ L5 p5 p6 p1 hL5C hL5_3 hL5V, h5, h6, h1]; decide⟩
      · exact ⟨Q2, hQ2C, by rw [hblock4_mask σ Q2 p6 p0 p2 q9 (hL6V ▸ hQ2eq), h6, h0, h2, h9]; decide⟩
    · -- TRIANGLE: p0 = Q0 ∩ Q1 ∉ Q2! Wait: in fano3Tri, C4 = {L0, L1, L2} with L0∩L1 = p1, L1∩L2 = p2, L0∩L2 = p3!
      -- Pick a point w0 ∈ Q0 ∩ V3 outside {Q0∩Q1, Q0∩Q2}, and take the 3 lines through w0 as L0 (=Q0), L4, L6, with L1 = Q1!
      -- Wait: then Q2 hits L0 at p3 (since p3 ≠ p0 and p3 ≠ p1) and hits L1 at p2 (since Q2 ≠ L0, L1, L4, L6), so Q2 IS L2!!
      obtain ⟨p3', hp3'V, hQ02⟩ := hinter_V3 Q0 hQ0C Q2 hQ2C h02
      have hp3'_0 := (mem_inter.mp (hQ02.symm ▸ mem_singleton_self p3')).1
      have hp3'_2 := (mem_inter.mp (hQ02.symm ▸ mem_singleton_self p3')).2
      have hp0_ne_p3' : p0 ≠ p3' := fun h => hp0_2 (h ▸ hp3'_2)
      have hc1 : (((Q0 ∩ V3).erase p0).erase p3').card = 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hp0_ne_p3'.symm, mem_inter.mpr ⟨hp3'_0, hp3'V⟩⟩),
            card_erase_of_mem (mem_inter.mpr ⟨hp0_0, hp0V⟩), hB_V3_card Q0 hQ0C]
      obtain ⟨w0, hw0⟩ := card_eq_one.mp hc1
      have hw0m := hw0 ▸ mem_singleton_self w0
      have hw0_ne3 := ne_of_mem_erase hw0m
      have hw0_ne0 := ne_of_mem_erase (mem_of_mem_erase hw0m)
      have hw0_Q0 := (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hw0m))).1
      have hw0V := (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hw0m))).2
      have hw0_nQ1 : w0 ∉ Q1 := fun h => hw0_ne0 (mem_singleton.mp (hQ01 ▸ mem_inter.mpr ⟨hw0_Q0, h⟩))
      have hw0_nQ2 : w0 ∉ Q2 := fun h => hw0_ne3 (mem_singleton.mp (hQ02 ▸ mem_inter.mpr ⟨hw0_Q0, h⟩))
      -- The 2 other blocks through w0 are L4 and L6 (neither is Q0, Q1, or Q2)!
      have hcw0 : ((C.filter fun b => w0 ∈ b).erase Q0).card = 2 := by
        rw [hV3_def] at hw0V
        rw [card_erase_of_mem (mem_filter.mpr ⟨hQ0C, hw0_Q0⟩), (mem_filter.mp hw0V).2]
      obtain ⟨L4, L6, hL46, hL46eq⟩ := card_eq_two.mp hcw0
      have hL4m := hL46eq ▸ mem_insert_self L4 {L6}
      have hL6m := hL46eq ▸ mem_insert_of_mem (mem_singleton_self L6)
      have hL4C := (mem_filter.mp (mem_of_mem_erase hL4m)).1; have hw0_4 := (mem_filter.mp (mem_of_mem_erase hL4m)).2
      have hL6C := (mem_filter.mp (mem_of_mem_erase hL6m)).1; have hw0_6 := (mem_filter.mp (mem_of_mem_erase hL6m)).2
      have hQ0_L4 : Q0 ≠ L4 := (ne_of_mem_erase hL4m).symm
      have hQ0_L6 : Q0 ≠ L6 := (ne_of_mem_erase hL6m).symm
      obtain ⟨p1, p2, p3, p4, p5, p6, L2, L3, L5, hL2C, hL3C, hL5C, hnd7, hV3eq,
        hL0V, hL1V, hL2V, hL3V, hL4V, hL5V, hL6V, hCeq⟩ :=
        hfano_frame Q0 L4 L6 Q1 w0 hQ0C hL4C hL6C hQ1C hQ0_L4 hQ0_L6 hL46 hw0_Q0 hw0_4 hw0_6 hw0_nQ1
      -- Q2 does NOT contain w0, and Q2 ≠ Q1, so Q2 ∈ {L2, L3, L5}; also Q2 hits Q0 at p3 (since Q2 ∩ Q0 ∉ {w0, p1}),
      -- so Q2 ∈ {L2, L3}! If Q2 = L2 done; if Q2 = L3, swap L4 and L6 to make Q2 = L2!
      have hQ2_or : Q2 = L2 ∨ Q2 = L3 := by
        have hQ2m : Q2 ∈ ({Q0, Q1, L2, L3, L4, L5, L6} : Finset Block13) := hCeq.symm ▸ hQ2C
        simp only [mem_insert, mem_singleton] at hQ2m
        rcases hQ2m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl h02
        · exact absurd rfl h12
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hw0_4 hw0_nQ2
        · exfalso
          -- L5 hits Q0 at p1, which is in Q1! But Q0 ∩ Q1 = {p0} and p0 ∉ Q2!
          have hp1_in0 : p1 ∈ Q0 := (mem_inter.mp (hL0V.symm ▸ (by simp : p1 ∈ ({w0, p1, p3} : Block13)))).1
          have hp1_in1 : p1 ∈ Q1 := (mem_inter.mp (hL1V.symm ▸ (by simp : p1 ∈ ({p1, p2, p4} : Block13)))).1
          have hp1_in5 : p1 ∈ Q2 := (mem_inter.mp (hL5V.symm ▸ (by simp : p1 ∈ ({p5, p6, p1} : Block13)))).1
          have hp1eq : p1 = p0 := mem_singleton.mp (hQ01 ▸ mem_inter.mpr ⟨hp1_in0, hp1_in1⟩)
          exact hp0_2 (hp1eq ▸ hp1_in5)
        · exact absurd hw0_6 hw0_nQ2
      -- Helper to finish fano3Tri given a Fano frame where C4 = {L0, L1, L2}!
      have hfinish_tri : ∀ (L4' L6' L2' L3' L5' : Block13) (p1' p2' p3' p4' p5' p6' : Fin 13),
          L4' ∈ C → L6' ∈ C → L2' ∈ C → L3' ∈ C → L5' ∈ C →
          Q2 = L2' →
          [w0, p1', p2', p3', p4', p5', p6'].Nodup →
          ({w0, p1', p2', p3', p4', p5', p6'} : Block13) = V3 →
          Q0 ∩ V3 = {w0, p1', p3'} → Q1 ∩ V3 = {p1', p2', p4'} → L2' ∩ V3 = {p2', p3', p5'} →
          L3' ∩ V3 = {p3', p4', p6'} → L4' ∩ V3 = {p4', p5', w0} → L5' ∩ V3 = {p5', p6', p1'} → L6' ∩ V3 = {p6', w0, p2'} →
          ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
            ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
        intro L4' L6' L2' L3' L5' p1' p2' p3' p4' p5' p6' hL4' hL6' hL2' hL3' hL5' hQ2eq hnd7' hV3eq'
          h0V' h1V' h2V' h3V' h4V' h5V' h6V'
        subst hQ2eq
        obtain ⟨q7, hq7nV, hq7m, hQ0eq, hq7u⟩ := hB4_priv Q0 hQ0C hQ0_4
        obtain ⟨q8, hq8nV, hq8m, hQ1eq, hq8u⟩ := hB4_priv Q1 hQ1C hQ1_4
        obtain ⟨q9, hq9nV, hq9m, hQ2eq', hq9u⟩ := hB4_priv Q2 hQ2C hQ2_4
        have hnd10 : ([w0, p1', p2', p3', p4', p5', p6'] ++ [q7, q8, q9]).Nodup := by
          refine List.nodup_append.mpr ⟨hnd7', ?_, fun x hx y hy heq => by
            subst heq
            have hxV : x ∈ V3 := hV3eq' ▸ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl; exact hq7nV hxV; exact hq8nV hxV; exact hq9nV hxV⟩
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨fun h => h01 (hq7u Q1 hQ1C (h ▸ hq8m)).symm, fun h => h02 (hq7u Q2 hQ2C (h ▸ hq9m)).symm⟩,
                 fun h => h12 (hq8u Q2 hQ2C (h ▸ hq9m)).symm⟩
        obtain ⟨σ, hσ⟩ := exists_perm_of_list ([w0, p1', p2', p3', p4', p5', p6'] ++ [q7, q8, q9]) (by simp) hnd10
        have h0 : σ.symm w0 = 0 := hσ 0 (by simp); have h1 : σ.symm p1' = 1 := hσ 1 (by simp)
        have h2 : σ.symm p2' = 2 := hσ 2 (by simp); have h3 : σ.symm p3' = 3 := hσ 3 (by simp)
        have h4 : σ.symm p4' = 4 := hσ 4 (by simp); have h5 : σ.symm p5' = 5 := hσ 5 (by simp)
        have h6 : σ.symm p6' = 6 := hσ 6 (by simp); have h7 : σ.symm q7 = 7 := hσ 7 (by simp)
        have h8 : σ.symm q8 = 8 := hσ 8 (by simp); have h9 : σ.symm q9 = 9 := hσ 9 (by simp)
        have hne_V : ∀ (B : Block13) (a b c : Fin 13), B ∈ C → B ∩ V3 = {a, b, c} →
            B ≠ Q0 → B ≠ Q1 → B ≠ Q2 → B.card = 3 := fun B _ _ _ hB _ hne0 hne1 hne2 =>
          hcard3_of_nC4 B hB fun hm => by rw [hC4eq] at hm; simp [hne0, hne1, hne2] at hm
        have hdiff_V : ∀ A B : Block13, A ∩ V3 ≠ B ∩ V3 → A ≠ B := fun A B h heq => h (congrArg (· ∩ V3) heq)
        have h3ne : ∀ (B : Block13) (u v w : Fin 13) (mB : ℕ), B ∈ C → B ∩ V3 = {u, v, w} →
            maskOf ((B ∩ V3).image σ.symm) = mB → mB ≠ mk3 0 1 3 → mB ≠ mk3 1 2 4 → mB ≠ mk3 2 3 5 → B.card = 3 := by
          intro B u v w mB hB hBV hmB h0' h1' h2'
          refine hne_V B u v w hB hBV ?_ ?_ ?_
          · intro h; apply h0'; rw [← hmB, h, h0V']; simp only [image_insert, image_singleton, h0, h1, h3]; rw [maskOf_mk3]; decide
          · intro h; apply h1'; rw [← hmB, h, h1V']; simp only [image_insert, image_singleton, h1, h2, h4]; rw [maskOf_mk3]; decide
          · intro h; apply h2'; rw [← hmB, h, h2V']; simp only [image_insert, image_singleton, h2, h3, h5]; rw [maskOf_mk3]; decide
        have hL3_3 : L3'.card = 3 := h3ne L3' p3' p4' p6' (mk3 3 4 6) hL3' h3V'
          (by rw [h3V']; simp only [image_insert, image_singleton, h3, h4, h6]; rw [maskOf_mk3]; decide) (by decide) (by decide) (by decide)
        have hL4_3 : L4'.card = 3 := h3ne L4' p4' p5' w0 (mk3 4 5 0) hL4' h4V'
          (by rw [h4V']; simp only [image_insert, image_singleton, h4, h5, h0]; rw [maskOf_mk3]; decide) (by decide) (by decide) (by decide)
        have hL5_3 : L5'.card = 3 := h3ne L5' p5' p6' p1' (mk3 5 6 1) hL5' h5V'
          (by rw [h5V']; simp only [image_insert, image_singleton, h5, h6, h1]; rw [maskOf_mk3]; decide) (by decide) (by decide) (by decide)
        have hL6_3 : L6'.card = 3 := h3ne L6' p6' w0 p2' (mk3 6 0 2) hL6' h6V'
          (by rw [h6V']; simp only [image_insert, image_singleton, h6, h0, h2]; rw [maskOf_mk3]; decide) (by decide) (by decide) (by decide)
        refine k7_apply_config cmasks_fano3Tri 10 1 (by omega) pairs_fano3Tri
          (by rw [allBlocks3_eq, c4lin_fano3Tri_eq]; exact complete_fano3Tri) ok_fano3Tri
          L hlin hL3_le13 hb4 hn4 C hCL hC7 (by dsimp only [C4] at h3c; omega) σ ?_
        intro m hm; unfold cmasks_fano3Tri at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨Q0, hQ0C, by rw [hblock4_mask σ Q0 w0 p1' p3' q7 (h0V' ▸ hQ0eq), h0, h1, h3, h7]; decide⟩
        · exact ⟨Q1, hQ1C, by rw [hblock4_mask σ Q1 p1' p2' p4' q8 (h1V' ▸ hQ1eq), h1, h2, h4, h8]; decide⟩
        · exact ⟨Q2, hQ2C, by rw [hblock4_mask σ Q2 p2' p3' p5' q9 (h2V' ▸ hQ2eq'), h2, h3, h5, h9]; decide⟩
        · exact ⟨L3', hL3', by rw [hblock3_mask σ L3' p3' p4' p6' hL3' hL3_3 h3V', h3, h4, h6]; decide⟩
        · exact ⟨L4', hL4', by rw [hblock3_mask σ L4' p4' p5' w0 hL4' hL4_3 h4V', h4, h5, h0]; decide⟩
        · exact ⟨L5', hL5', by rw [hblock3_mask σ L5' p5' p6' p1' hL5' hL5_3 h5V', h5, h6, h1]; decide⟩
        · exact ⟨L6', hL6', by rw [hblock3_mask σ L6' p6' w0 p2' hL6' hL6_3 h6V', h6, h0, h2]; decide⟩
      rcases hQ2_or with h2 | h3
      · exact hfinish_tri L4 L6 L2 L3 L5 p1 p2 p3 p4 p5 p6 hL4C hL6C hL2C hL3C hL5C h2 hnd7 hV3eq hL0V hL1V hL2V hL3V hL4V hL5V hL6V
      · -- Swap (L4, L6) => swaps (p2, p4), (p5, p6), (L2, L3)!
        have hnd7s : [w0, p1, p4, p3, p2, p6, p5].Nodup := by
          have hp1 : [p4, p3, p2, p6, p5].Perm [p2, p3, p4, p5, p6] :=
            ((List.Perm.swap p3 p4 [p2, p6, p5]).trans (List.Perm.cons p3 (List.Perm.swap p2 p4 [p6, p5]))).trans
              ((List.Perm.swap p2 p3 [p4, p6, p5]).trans (List.Perm.cons p2 (List.Perm.cons p3 (List.Perm.cons p4 (List.Perm.swap p5 p6 [])))))
          exact (List.Perm.cons w0 (List.Perm.cons p1 hp1)).nodup_iff.mpr hnd7
        have hV3s : ({w0, p1, p4, p3, p2, p6, p5} : Block13) = V3 := by
          rw [← hV3eq]; ext x; simp only [mem_insert, mem_singleton]
          exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp⟩
        have h3eq : ∀ {S : Block13} {x y z a b c : Fin 13}, S = {a, b, c} → (a = x ∨ a = y ∨ a = z) → (b = x ∨ b = y ∨ b = z) → (c = x ∨ c = y ∨ c = z) →
            (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) → (z = a ∨ z = b ∨ z = c) → S = {x, y, z} := by
          rintro S x y z a b c rfl h1 h2 h3 h4 h5 h6
          ext q; simp only [mem_insert, mem_singleton]
          exact ⟨by rintro (rfl|rfl|rfl); exact h1; exact h2; exact h3, by rintro (rfl|rfl|rfl); exact h4; exact h5; exact h6⟩
        exact hfinish_tri L6 L4 L3 L2 L5 p1 p4 p3 p2 p6 p5 hL6C hL4C hL3C hL2C hL5C h3 hnd7s hV3s
          hL0V (by rw [hL1V]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩)
          (by rw [hL3V]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩)
          (by rw [hL2V]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩)
          (by rw [hL6V]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩)
          (by rw [hL5V]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩)
          (by rw [hL4V]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩)
  · -- |C4| = 4: concurrent 3-in-C4 (fano4Conc) vs oval (fano4Oval, where C\C4 is concurrent)!
    by_cases hconc : ∃ p0 ∈ V3, 3 ≤ (C4.filter fun b => p0 ∈ b).card
    · -- fano4Conc: 3 lines of C4 pass through p0, 4th line L1 of C4 avoids p0!
      obtain ⟨p0, hp0V, hge3⟩ := hconc
      have hle3 : (C4.filter fun b => p0 ∈ b).card ≤ 3 := by
        have hsub : C4.filter (fun b => p0 ∈ b) ⊆ C.filter (fun b => p0 ∈ b) := fun b hb =>
          mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1, (mem_filter.mp hb).2⟩
        rw [hV3_def] at hp0V; exact (card_le_card hsub).trans (mem_filter.mp hp0V).2.le
      have heq3 : (C4.filter fun b => p0 ∈ b).card = 3 := by omega
      obtain ⟨Q0, Q1, Q2, h01, h02, h12, hQeq⟩ := card_eq_three.mp heq3
      have hQ0m := hQeq ▸ mem_insert_self Q0 {Q1, Q2}
      have hQ1m := hQeq ▸ mem_insert_of_mem (mem_insert_self Q1 {Q2})
      have hQ2m := hQeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self Q2))
      have hQ0C4 := (mem_filter.mp hQ0m).1; have hp0_0 := (mem_filter.mp hQ0m).2
      have hQ1C4 := (mem_filter.mp hQ1m).1; have hp0_1 := (mem_filter.mp hQ1m).2
      have hQ2C4 := (mem_filter.mp hQ2m).1; have hp0_2 := (mem_filter.mp hQ2m).2
      have hQ0C := (mem_filter.mp hQ0C4).1; have hQ0_4 := (mem_filter.mp hQ0C4).2
      have hQ1C := (mem_filter.mp hQ1C4).1; have hQ1_4 := (mem_filter.mp hQ1C4).2
      have hQ2C := (mem_filter.mp hQ2C4).1; have hQ2_4 := (mem_filter.mp hQ2C4).2
      have hrem1 : (C4 \ (C4.filter fun b => p0 ∈ b)).card = 1 := by
        have := card_sdiff_add_card_eq_card (filter_subset (fun b => p0 ∈ b) C4); omega
      obtain ⟨L1, hL1eq⟩ := card_eq_one.mp hrem1
      have hL1m := hL1eq ▸ mem_singleton_self L1
      have hL1C4 := (mem_sdiff.mp hL1m).1
      have hL1C := (mem_filter.mp hL1C4).1; have hL1_4 := (mem_filter.mp hL1C4).2
      have hp0_n1 : p0 ∉ L1 := fun h => (mem_sdiff.mp hL1m).2 (mem_filter.mpr ⟨hL1C4, h⟩)
      have hL1_ne0 : L1 ≠ Q0 := fun h => hp0_n1 (h ▸ hp0_0)
      have hL1_ne1 : L1 ≠ Q1 := fun h => hp0_n1 (h ▸ hp0_1)
      have hL1_ne2 : L1 ≠ Q2 := fun h => hp0_n1 (h ▸ hp0_2)
      obtain ⟨p1, p2, p3, p4, p5, p6, L2, L3, L5, hL2C, hL3C, hL5C, hnd7, hV3eq,
        hL0V, hL1V, hL2V, hL3V, hL4V, hL5V, hL6V, _⟩ := hfano_frame Q0 Q1 Q2 L1 p0 hQ0C hQ1C hQ2C hL1C h01 h02 h12 hp0_0 hp0_1 hp0_2 hp0_n1
      obtain ⟨q7, hq7nV, hq7m, hQ0eq, hq7u⟩ := hB4_priv Q0 hQ0C hQ0_4
      obtain ⟨q8, hq8nV, hq8m, hQ1eq, hq8u⟩ := hB4_priv Q1 hQ1C hQ1_4
      obtain ⟨q9, hq9nV, hq9m, hQ2eq, hq9u⟩ := hB4_priv Q2 hQ2C hQ2_4
      obtain ⟨q10, hq10nV, hq10m, hL1eq', hq10u⟩ := hB4_priv L1 hL1C hL1_4
      have hnd11 : ([p0, p1, p2, p3, p4, p5, p6] ++ [q7, q8, q9, q10]).Nodup := by
        refine List.nodup_append.mpr ⟨hnd7, ?_, fun x hx y hy heq => by
          subst heq
          have hxV : x ∈ V3 := hV3eq ▸ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl; exact hq7nV hxV; exact hq8nV hxV; exact hq9nV hxV; exact hq10nV hxV⟩
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨fun h => h01 (hq7u Q1 hQ1C (h ▸ hq8m)).symm, fun h => h02 (hq7u Q2 hQ2C (h ▸ hq9m)).symm, fun h => hL1_ne0 (hq7u L1 hL1C (h ▸ hq10m))⟩,
               ⟨fun h => h12 (hq8u Q2 hQ2C (h ▸ hq9m)).symm, fun h => hL1_ne1 (hq8u L1 hL1C (h ▸ hq10m))⟩,
               fun h => hL1_ne2 (hq9u L1 hL1C (h.symm ▸ hq10m))⟩
      obtain ⟨σ, hσ⟩ := exists_perm_of_list ([p0, p1, p2, p3, p4, p5, p6] ++ [q7, q8, q9, q10]) (by simp) hnd11
      have h0 : σ.symm p0 = 0 := hσ 0 (by simp); have h1 : σ.symm p1 = 1 := hσ 1 (by simp)
      have h2 : σ.symm p2 = 2 := hσ 2 (by simp); have h3 : σ.symm p3 = 3 := hσ 3 (by simp)
      have h4 : σ.symm p4 = 4 := hσ 4 (by simp); have h5 : σ.symm p5 = 5 := hσ 5 (by simp)
      have h6 : σ.symm p6 = 6 := hσ 6 (by simp); have h7 : σ.symm q7 = 7 := hσ 7 (by simp)
      have h8 : σ.symm q8 = 8 := hσ 8 (by simp); have h9 : σ.symm q9 = 9 := hσ 9 (by simp)
      have h10 : σ.symm q10 = 10 := hσ 10 (by simp)
      have hC4eq : C4 = {Q0, Q1, Q2, L1} := (eq_of_subset_of_card_le
        (insert_subset hQ0C4 (insert_subset hQ1C4 (insert_subset hQ2C4 (singleton_subset_iff.mpr hL1C4))))
        (by rw [card_insert_of_notMem (by simp [h01, h02, hL1_ne0.symm]), card_insert_of_notMem (by simp [h12, hL1_ne1.symm]), card_pair hL1_ne2.symm, h4c])).symm
      have h3ne : ∀ (B : Block13) (u v w : Fin 13) (mB : ℕ), B ∈ C → B ∩ V3 = {u, v, w} →
          maskOf ((B ∩ V3).image σ.symm) = mB → mB ≠ mk3 0 1 3 → mB ≠ mk3 4 5 0 → mB ≠ mk3 6 0 2 → mB ≠ mk3 1 2 4 → B.card = 3 := by
        intro B u v w mB hB hBV hmB h0' h4' h6' h1'
        refine hcard3_of_nC4 B hB fun hm => ?_
        rw [hC4eq] at hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · apply h0'; rw [← hmB, hL0V]; simp only [image_insert, image_singleton, h0, h1, h3]; rw [maskOf_mk3]; decide
        · apply h4'; rw [← hmB, hL4V]; simp only [image_insert, image_singleton, h4, h5, h0]; rw [maskOf_mk3]; decide
        · apply h6'; rw [← hmB, hL6V]; simp only [image_insert, image_singleton, h6, h0, h2]; rw [maskOf_mk3]; decide
        · apply h1'; rw [← hmB, hL1V]; simp only [image_insert, image_singleton, h1, h2, h4]; rw [maskOf_mk3]; decide
      have hL2_3 : L2.card = 3 := h3ne L2 p2 p3 p5 (mk3 2 3 5) hL2C hL2V
        (by rw [hL2V]; simp only [image_insert, image_singleton, h2, h3, h5]; rw [maskOf_mk3]; decide) (by decide) (by decide) (by decide) (by decide)
      have hL3_3 : L3.card = 3 := h3ne L3 p3 p4 p6 (mk3 3 4 6) hL3C hL3V
        (by rw [hL3V]; simp only [image_insert, image_singleton, h3, h4, h6]; rw [maskOf_mk3]; decide) (by decide) (by decide) (by decide) (by decide)
      have hL5_3 : L5.card = 3 := h3ne L5 p5 p6 p1 (mk3 5 6 1) hL5C hL5V
        (by rw [hL5V]; simp only [image_insert, image_singleton, h5, h6, h1]; rw [maskOf_mk3]; decide) (by decide) (by decide) (by decide) (by decide)
      refine k7_apply_config cmasks_fano4Conc 11 0 (by omega) pairs_fano4Conc
        (by rw [allBlocks3_eq, checkConfigComplete_rem0]; exact complete_fano4Conc) ok_fano4Conc
        L hlin hL3_le13 hb4 hn4 C hCL hC7 (by dsimp only [C4] at h4c; omega) σ ?_
      intro m hm; unfold cmasks_fano4Conc at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨Q0, hQ0C, by rw [hblock4_mask σ Q0 p0 p1 p3 q7 (hL0V ▸ hQ0eq), h0, h1, h3, h7]; decide⟩
      · exact ⟨L1, hL1C, by rw [hblock4_mask σ L1 p1 p2 p4 q10 (hL1V ▸ hL1eq'), h1, h2, h4, h10]; decide⟩
      · exact ⟨L2, hL2C, by rw [hblock3_mask σ L2 p2 p3 p5 hL2C hL2_3 hL2V, h2, h3, h5]; decide⟩
      · exact ⟨L3, hL3C, by rw [hblock3_mask σ L3 p3 p4 p6 hL3C hL3_3 hL3V, h3, h4, h6]; decide⟩
      · exact ⟨Q1, hQ1C, by rw [hblock4_mask σ Q1 p4 p5 p0 q8 (hL4V ▸ hQ1eq), h4, h5, h0, h8]; decide⟩
      · exact ⟨L5, hL5C, by rw [hblock3_mask σ L5 p5 p6 p1 hL5C hL5_3 hL5V, h5, h6, h1]; decide⟩
      · exact ⟨Q2, hQ2C, by rw [hblock4_mask σ Q2 p6 p0 p2 q9 (hL6V ▸ hQ2eq), h6, h0, h2, h9]; decide⟩
    · -- fano4Oval: no 3 lines of C4 are concurrent => ∃ p0 ∈ V3 with 0 lines of C4, so all 3 lines of C \ C4 pass through p0!
      push Not at hconc
      have hdeg2 : ∀ v ∈ V3, (C4.filter fun b => v ∈ b).card ≤ 2 := fun v hv => by have := hconc v hv; omega
      -- Sum of d_{C4}(v) over v ∈ V3 is 4 * 3 = 12, and sum of d_{C4}(v)*(d_{C4}(v)-1) = 4 * 3 = 12!
      -- Therefore EVERY v ∈ V3 has d_{C4}(v) ∈ {0, 2}, and #{v | d_{C4}(v) = 2} = 6, so ∃ p0 ∈ V3 with d_{C4}(p0) = 0!
      have hsum1 : ∑ v ∈ V3, (C4.filter fun b => v ∈ b).card = 12 := by
        have h1 : ∑ v ∈ V3, (C4.filter fun b => v ∈ b).card = ∑ b ∈ C4, (b ∩ V3).card := by
          simp only [card_filter, sum_comm (s := V3) (t := C4)]
          refine sum_congr rfl fun b _ => ?_; rw [← card_filter]; congr 1; ext v; simp [mem_inter, and_comm]
        rw [h1, sum_congr rfl fun b hb => hB_V3_card b (mem_filter.mp hb).1, sum_const, smul_eq_mul, h4c]
      have hsum2 : ∑ v ∈ V3, (C4.filter fun b => v ∈ b).card * ((C4.filter fun b => v ∈ b).card - 1) = 12 := by
        have hpair : ∑ v ∈ V3, (C4.filter fun b => v ∈ b).card * ((C4.filter fun b => v ∈ b).card - 1) =
            ∑ A ∈ C4, ∑ B ∈ C4.erase A, ((A ∩ B) ∩ V3).card := by
          have hstep : ∀ v ∈ V3, (C4.filter fun b => v ∈ b).card * ((C4.filter fun b => v ∈ b).card - 1) =
              ∑ A ∈ C4, ∑ B ∈ C4.erase A, if v ∈ (A ∩ B) ∩ V3 then 1 else 0 := fun v hv => by
            have h1 : ∑ A ∈ C4, ∑ B ∈ C4.erase A, (if v ∈ (A ∩ B) ∩ V3 then 1 else 0) =
                ∑ A ∈ C4.filter (fun b => v ∈ b), ((C4.filter fun b => v ∈ b).erase A).card := by
              rw [← sum_filter_add_sum_filter_not C4 (fun b => v ∈ b)]
              have hzero : ∑ A ∈ C4.filter (fun b => ¬ v ∈ b), ∑ B ∈ C4.erase A, (if v ∈ (A ∩ B) ∩ V3 then 1 else 0) = 0 :=
                sum_eq_zero fun A hA => sum_eq_zero fun B _ => if_neg fun hm => (mem_filter.mp hA).2 (mem_inter.mp (mem_inter.mp hm).1).1
              rw [hzero, add_zero]
              refine sum_congr rfl fun A hA => ?_
              have hA' := (mem_filter.mp hA).2
              rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext B
              simp only [mem_filter, mem_erase, mem_inter]; exact ⟨fun ⟨⟨hne, hB⟩, ⟨_, hvB⟩, _⟩ => ⟨hne, hB, hvB⟩, fun ⟨hne, hB, hvB⟩ => ⟨⟨hne, hB⟩, ⟨hA', hvB⟩, hv⟩⟩
            rw [h1, sum_congr rfl fun A hA => card_erase_of_mem hA, sum_const, smul_eq_mul]
          rw [sum_congr rfl hstep, sum_comm]
          refine sum_congr rfl fun A _ => ?_
          rw [sum_comm]; refine sum_congr rfl fun B _ => ?_; rw [← card_filter]; congr 1; ext v; simp [mem_inter]
        rw [hpair]
        have h1 : ∀ A ∈ C4, ∀ B ∈ C4.erase A, ((A ∩ B) ∩ V3).card = 1 := fun A hA B hB => by
          obtain ⟨v, hvV, hvAB⟩ := hinter_V3 A (mem_filter.mp hA).1 B (mem_filter.mp (mem_of_mem_erase hB)).1 (ne_of_mem_erase hB).symm
          rw [hvAB, inter_eq_left.mpr (singleton_subset_iff.mpr hvV), card_singleton]
        rw [sum_congr rfl fun A hA => by rw [sum_congr rfl (h1 A hA), sum_const, card_erase_of_mem hA, h4c, smul_eq_mul, mul_one],
            sum_const, h4c, smul_eq_mul]
      -- Since d*(d-1) ≤ d for d ≤ 2 with equality iff d ∈ {0, 2}, and ∑ d = 12 = ∑ d*(d-1), we get d ∈ {0, 2} for all v ∈ V3!
      have hex_p0 : ∃ p0 ∈ V3, (C4.filter fun b => p0 ∈ b).card = 0 := by
        by_contra hall; push Not at hall
        have h2all : ∀ v ∈ V3, (C4.filter fun b => v ∈ b).card = 2 := by
          have hno1 : ∀ v ∈ V3, (C4.filter fun b => v ∈ b).card * ((C4.filter fun b => v ∈ b).card - 1) = (C4.filter fun b => v ∈ b).card := by
            have hle : ∀ v ∈ V3, (C4.filter fun b => v ∈ b).card * ((C4.filter fun b => v ∈ b).card - 1) ≤ (C4.filter fun b => v ∈ b).card := fun v hv => by
              have := hdeg2 v hv; rcases (by omega : (C4.filter fun b => v ∈ b).card = 0 ∨ (C4.filter fun b => v ∈ b).card = 1 ∨ (C4.filter fun b => v ∈ b).card = 2) with h | h | h <;> rw [h] <;> decide
            intro v hv; by_contra hne
            have hlt : (C4.filter fun b => v ∈ b).card * ((C4.filter fun b => v ∈ b).card - 1) < (C4.filter fun b => v ∈ b).card := lt_of_le_of_ne (hle v hv) hne
            have hlt_sum := sum_lt_sum hle ⟨v, hv, hlt⟩; omega
          intro v hv; have h0 := hall v hv; have h2 := hdeg2 v hv; have heq := hno1 v hv
          rcases (by omega : (C4.filter fun b => v ∈ b).card = 1 ∨ (C4.filter fun b => v ∈ b).card = 2) with h | h
          · rw [h] at heq; omega
          · exact h
        have h14 := sum_congr rfl h2all; rw [hsum1, sum_const, smul_eq_mul, hV3_card] at h14; omega
      obtain ⟨p0, hp0V, hp0_C4⟩ := hex_p0
      -- All 3 blocks of C containing p0 lie in C \ C4!
      have h3_p0 : (C.filter fun b => p0 ∈ b).card = 3 := by rw [hV3_def] at hp0V; exact (mem_filter.mp hp0V).2
      obtain ⟨L0, L4, L6, h04, h06, h46, hp0eq⟩ := card_eq_three.mp h3_p0
      have hL0m := hp0eq ▸ mem_insert_self L0 {L4, L6}
      have hL4m := hp0eq ▸ mem_insert_of_mem (mem_insert_self L4 {L6})
      have hL6m := hp0eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self L6))
      have hL0C := (mem_filter.mp hL0m).1; have hp0_0 := (mem_filter.mp hL0m).2
      have hL4C := (mem_filter.mp hL4m).1; have hp0_4 := (mem_filter.mp hL4m).2
      have hL6C := (mem_filter.mp hL6m).1; have hp0_6 := (mem_filter.mp hL6m).2
      have hp0_not_C4 : ∀ B ∈ C4, p0 ∉ B := fun B hB hp => by
        have : 0 < (C4.filter fun b => p0 ∈ b).card := card_pos.mpr ⟨B, mem_filter.mpr ⟨hB, hp⟩⟩; omega
      obtain ⟨L1, hL1C4⟩ := card_pos.mp (by omega : 0 < C4.card)
      have hL1C := (mem_filter.mp hL1C4).1
      obtain ⟨p1, p2, p3, p4, p5, p6, L2, L3, L5, hL2C, hL3C, hL5C, hnd7, hV3eq,
        hL0V, hL1V, hL2V, hL3V, hL4V, hL5V, hL6V, hCeq⟩ :=
        hfano_frame L0 L4 L6 L1 p0 hL0C hL4C hL6C hL1C h04 h06 h46 hp0_0 hp0_4 hp0_6 (hp0_not_C4 L1 hL1C4)
      -- L0, L4, L6 ∉ C4 (since p0 ∈ them), so L0, L4, L6 have card 3 and L1, L2, L3, L5 are ALL in C4 (card 4)!
      have hL0n4 : L0 ∉ C4 := fun h => hp0_not_C4 L0 h hp0_0
      have hL4n4 : L4 ∉ C4 := fun h => hp0_not_C4 L4 h hp0_4
      have hL6n4 : L6 ∉ C4 := fun h => hp0_not_C4 L6 h hp0_6
      have hL0_3 := hcard3_of_nC4 L0 hL0C hL0n4
      have hL4_3 := hcard3_of_nC4 L4 hL4C hL4n4
      have hL6_3 := hcard3_of_nC4 L6 hL6C hL6n4
      have hC4eq : C4 = {L1, L2, L3, L5} := by
        have hsub : C4 ⊆ {L1, L2, L3, L5} := fun B hB => by
          have hm : B ∈ ({L0, L1, L2, L3, L4, L5, L6} : Finset Block13) := hCeq.symm ▸ (mem_filter.mp hB).1
          simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hB hL0n4
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact absurd hB hL4n4
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact absurd hB hL6n4
        exact eq_of_subset_of_card_le hsub (by rw [h4c]; exact (card_insert_le _ _).trans (by have := card_insert_le L2 {L3, L5}; have := card_insert_le L3 {L5}; rw [card_singleton] at this; omega))
      have hL1_4 : L1.card = 4 := (mem_filter.mp (by rw [hC4eq]; simp : L1 ∈ C4)).2
      have hL2_4 : L2.card = 4 := (mem_filter.mp (by rw [hC4eq]; simp : L2 ∈ C4)).2
      have hL3_4 : L3.card = 4 := (mem_filter.mp (by rw [hC4eq]; simp : L3 ∈ C4)).2
      have hL5_4 : L5.card = 4 := (mem_filter.mp (by rw [hC4eq]; simp : L5 ∈ C4)).2
      have hL12 : L1 ≠ L2 := fun h => by
        have : p1 ∈ L2 ∩ V3 := h ▸ (hL1V.symm ▸ by simp); rw [hL2V] at this
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd7
        simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
        · exact hnd7.2.1.1 h'
        · exact hnd7.2.1.2.1 h'
        · exact hnd7.2.1.2.2.2.1 h'
      have hL13 : L1 ≠ L3 := fun h => by
        have : p1 ∈ L3 ∩ V3 := h ▸ (hL1V.symm ▸ by simp); rw [hL3V] at this
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd7
        simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
        · exact hnd7.2.1.2.1 h'
        · exact hnd7.2.1.2.2.1 h'
        · exact hnd7.2.1.2.2.2.2 h'
      have hL15 : L1 ≠ L5 := fun h => by
        have : p2 ∈ L5 ∩ V3 := h ▸ (hL1V.symm ▸ by simp); rw [hL5V] at this
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd7
        simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
        · exact hnd7.2.2.1.2.2.1 h'
        · exact hnd7.2.2.1.2.2.2 h'
        · exact hnd7.2.1.1 h'.symm
      have hL23 : L2 ≠ L3 := fun h => by
        have : p2 ∈ L3 ∩ V3 := h ▸ (hL2V.symm ▸ by simp); rw [hL3V] at this
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd7
        simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
        · exact hnd7.2.2.1.1 h'
        · exact hnd7.2.2.1.2.1 h'
        · exact hnd7.2.2.1.2.2.2 h'
      have hL25 : L2 ≠ L5 := fun h => by
        have : p2 ∈ L5 ∩ V3 := h ▸ (hL2V.symm ▸ by simp); rw [hL5V] at this
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd7
        simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
        · exact hnd7.2.2.1.2.2.1 h'
        · exact hnd7.2.2.1.2.2.2 h'
        · exact hnd7.2.1.1 h'.symm
      have hL35 : L3 ≠ L5 := fun h => by
        have : p3 ∈ L5 ∩ V3 := h ▸ (hL3V.symm ▸ by simp); rw [hL5V] at this
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd7
        simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
        · exact hnd7.2.2.2.1.2.1 h'
        · exact hnd7.2.2.2.1.2.2 h'
        · exact hnd7.2.1.2.1 h'.symm
      obtain ⟨q7, hq7nV, hq7m, hL1eq, hq7u⟩ := hB4_priv L1 hL1C hL1_4
      obtain ⟨q8, hq8nV, hq8m, hL2eq, hq8u⟩ := hB4_priv L2 hL2C hL2_4
      obtain ⟨q9, hq9nV, hq9m, hL3eq, hq9u⟩ := hB4_priv L3 hL3C hL3_4
      obtain ⟨q10, hq10nV, hq10m, hL5eq, hq10u⟩ := hB4_priv L5 hL5C hL5_4
      have hnd11 : ([p0, p1, p2, p3, p4, p5, p6] ++ [q7, q8, q9, q10]).Nodup := by
        refine List.nodup_append.mpr ⟨hnd7, ?_, fun x hx y hy heq => by
          subst heq
          have hxV : x ∈ V3 := hV3eq ▸ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl; exact hq7nV hxV; exact hq8nV hxV; exact hq9nV hxV; exact hq10nV hxV⟩
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨fun h => hL12 (hq7u L2 hL2C (h ▸ hq8m)).symm, fun h => hL13 (hq7u L3 hL3C (h ▸ hq9m)).symm, fun h => hL15 (hq7u L5 hL5C (h ▸ hq10m)).symm⟩,
               ⟨fun h => hL23 (hq8u L3 hL3C (h ▸ hq9m)).symm, fun h => hL25 (hq8u L5 hL5C (h ▸ hq10m)).symm⟩,
               fun h => hL35 (hq9u L5 hL5C (h ▸ hq10m)).symm⟩
      obtain ⟨σ, hσ⟩ := exists_perm_of_list ([p0, p1, p2, p3, p4, p5, p6] ++ [q7, q8, q9, q10]) (by simp) hnd11
      have h0 : σ.symm p0 = 0 := hσ 0 (by simp); have h1 : σ.symm p1 = 1 := hσ 1 (by simp)
      have h2 : σ.symm p2 = 2 := hσ 2 (by simp); have h3 : σ.symm p3 = 3 := hσ 3 (by simp)
      have h4 : σ.symm p4 = 4 := hσ 4 (by simp); have h5 : σ.symm p5 = 5 := hσ 5 (by simp)
      have h6 : σ.symm p6 = 6 := hσ 6 (by simp); have h7 : σ.symm q7 = 7 := hσ 7 (by simp)
      have h8 : σ.symm q8 = 8 := hσ 8 (by simp); have h9 : σ.symm q9 = 9 := hσ 9 (by simp)
      have h10 : σ.symm q10 = 10 := hσ 10 (by simp)
      refine k7_apply_config cmasks_fano4Oval 11 0 (by omega) pairs_fano4Oval
        (by rw [allBlocks3_eq, checkConfigComplete_rem0]; exact complete_fano4Oval) ok_fano4Oval
        L hlin hL3_le13 hb4 hn4 C hCL hC7 (by dsimp only [C4] at h4c; omega) σ ?_
      intro m hm; unfold cmasks_fano4Oval at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨L0, hL0C, by rw [hblock3_mask σ L0 p0 p1 p3 hL0C hL0_3 hL0V, h0, h1, h3]; decide⟩
      · exact ⟨L1, hL1C, by rw [hblock4_mask σ L1 p1 p2 p4 q7 (hL1V ▸ hL1eq), h1, h2, h4, h7]; decide⟩
      · exact ⟨L2, hL2C, by rw [hblock4_mask σ L2 p2 p3 p5 q8 (hL2V ▸ hL2eq), h2, h3, h5, h8]; decide⟩
      · exact ⟨L3, hL3C, by rw [hblock4_mask σ L3 p3 p4 p6 q9 (hL3V ▸ hL3eq), h3, h4, h6, h9]; decide⟩
      · exact ⟨L4, hL4C, by rw [hblock3_mask σ L4 p4 p5 p0 hL4C hL4_3 hL4V, h4, h5, h0]; decide⟩
      · exact ⟨L5, hL5C, by rw [hblock4_mask σ L5 p5 p6 p1 q10 (hL5V ▸ hL5eq), h5, h6, h1, h10]; decide⟩
      · exact ⟨L6, hL6C, by rw [hblock3_mask σ L6 p6 p0 p2 hL6C hL6_3 hL6V, h6, h0, h2]; decide⟩

-- Branch B2: (F = 6, G2 = 3) => k7N36_3 (|C4| = 3) and k7N36_4 (|C4| = 4)!
set_option maxHeartbeats 1600000 in
private lemma k7_n36_7col (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 4)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hC7 : C.card = 7) (hCint : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty)
    (V3 V2 : Finset (Fin 13))
    (hV3_def : V3 = Finset.univ.filter fun v => (C.filter fun b => v ∈ b).card = 3)
    (hV2_def : V2 = Finset.univ.filter fun v => (C.filter fun b => v ∈ b).card = 2)
    (hV3_card : V3.card = 6) (hV2_card : V2.card = 3)
    (hmax3 : ∀ v : Fin 13, (C.filter fun b => v ∈ b).card ≤ 3) :
    ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  have hdisj32 : Disjoint V3 V2 := disjoint_left.mpr fun v h3 h2 => by
    rw [hV3_def] at h3; rw [hV2_def] at h2; have := (mem_filter.mp h3).2; have := (mem_filter.mp h2).2; omega
  -- For every B ∈ C, 2 * (B ∩ V3).card + (B ∩ V2).card = 6 and (B ∩ V3).card + (B ∩ V2).card ≤ B.card ≤ 4!
  have hB_eq6 : ∀ B ∈ C, 2 * (B ∩ V3).card + (B ∩ V2).card = 6 ∧
      (((B ∩ V3).card = 3 ∧ (B ∩ V2).card = 0) ∨ ((B ∩ V3).card = 2 ∧ (B ∩ V2).card = 2 ∧ B.card = 4)) := by
    intro B hB
    have hsum : ∑ v ∈ B, ((C.erase B).filter fun A => v ∈ A).card = 6 := by
      have h1 : ∑ v ∈ B, ((C.erase B).filter fun A => v ∈ A).card = ∑ A ∈ C.erase B, (B ∩ A).card := by
        simp only [card_filter, sum_comm (s := B) (t := C.erase B)]
        refine sum_congr rfl fun A _ => ?_; rw [← card_filter]; congr 1
      rw [h1]
      have h2 : ∀ A ∈ C.erase B, (B ∩ A).card = 1 := fun A hA =>
        le_antisymm (hlin B (mem_filter.mp (hCL hB)).1 A (mem_filter.mp (hCL (mem_of_mem_erase hA))).1 (ne_of_mem_erase hA).symm)
          (card_pos.mpr (hCint B hB A (mem_of_mem_erase hA) (ne_of_mem_erase hA).symm))
      rw [sum_congr rfl h2, sum_const, card_erase_of_mem hB, hC7, smul_eq_mul, mul_one]
    have hterm : ∀ v ∈ B, ((C.erase B).filter fun A => v ∈ A).card =
        (if v ∈ V3 then 2 else 0) + (if v ∈ V2 then 1 else 0) := fun v hv => by
      have heq : (C.erase B).filter (fun A => v ∈ A) = (C.filter fun A => v ∈ A).erase B := by
        ext A; simp only [mem_filter, mem_erase]; exact ⟨by rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩, by rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩⟩
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hB, hv⟩)]
      have hge1 : 1 ≤ (C.filter fun A => v ∈ A).card := card_pos.mpr ⟨B, mem_filter.mpr ⟨hB, hv⟩⟩
      have hle3 := hmax3 v
      rw [hV3_def, hV2_def]
      rcases (by omega : (C.filter fun A => v ∈ A).card = 1 ∨ (C.filter fun A => v ∈ A).card = 2 ∨ (C.filter fun A => v ∈ A).card = 3) with h | h | h
      · simp [h]
      · simp [h]
      · simp [h]
    rw [sum_congr rfl hterm, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
        smul_eq_mul, smul_eq_mul, filter_mem_eq_inter, filter_mem_eq_inter] at hsum
    have hle4 : (B ∩ V3).card + (B ∩ V2).card ≤ B.card := by
      rw [← card_union_of_disjoint (hdisj32.mono inter_subset_right inter_subset_right)]
      exact card_le_card (union_subset inter_subset_left inter_subset_left)
    have hb4B := hb4 B (mem_filter.mp (hCL hB)).1
    exact ⟨by omega, by omega⟩
  -- Let Aset = {B ∈ C | (B ∩ V2).card = 2} and Dset = C \ Aset!
  let Aset := C.filter fun B => (B ∩ V2).card = 2
  let Dset := C \ Aset
  have hA_card : Aset.card = 3 := by
    have hsum : ∑ B ∈ C, (B ∩ V2).card = 6 := by
      have h1 : ∑ B ∈ C, (B ∩ V2).card = ∑ v ∈ V2, (C.filter fun B => v ∈ B).card := by
        have hl : ∀ B ∈ C, (B ∩ V2).card = ∑ v ∈ V2, if v ∈ B then 1 else 0 := fun B _ => by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp [mem_inter, and_comm]
        rw [sum_congr rfl hl, sum_comm]
        refine sum_congr rfl fun v _ => ?_; rw [card_filter]
      have h2 : ∀ v ∈ V2, (C.filter fun B => v ∈ B).card = 2 := fun v hv => by rw [hV2_def] at hv; exact (mem_filter.mp hv).2
      rw [h1, sum_congr rfl h2, sum_const, smul_eq_mul, hV2_card]
    have hsplit : ∑ B ∈ C, (B ∩ V2).card = 2 * Aset.card := by
      rw [← sum_filter_add_sum_filter_not C (fun B => (B ∩ V2).card = 2)]
      have h1 : ∑ B ∈ Aset, (B ∩ V2).card = 2 * Aset.card := by
        rw [sum_congr rfl fun B hB => (mem_filter.mp hB).2, sum_const, smul_eq_mul]; ring
      have h2 : ∑ B ∈ C.filter (fun B => ¬ (B ∩ V2).card = 2), (B ∩ V2).card = 0 :=
        sum_eq_zero fun B hB => by
          rcases (hB_eq6 B (mem_filter.mp hB).1).2 with ⟨_, h0⟩ | ⟨_, h2', _⟩
          · exact h0
          · exact absurd h2' (mem_filter.mp hB).2
      dsimp only [Aset] at h1 ⊢; rw [h1, h2, add_zero]
    omega
  have hD_card : Dset.card = 4 := by
    have h1 := card_sdiff_add_card_eq_card (filter_subset (fun B => (B ∩ V2).card = 2) C)
    dsimp only [Dset, Aset] at *; omega
  -- Every A ∈ Aset has (A ∩ V3).card = 2, (A ∩ V2).card = 2, A.card = 4!
  have hA_props : ∀ A ∈ Aset, (A ∩ V3).card = 2 ∧ (A ∩ V2).card = 2 ∧ A.card = 4 ∧ A = (A ∩ V3) ∪ (A ∩ V2) := fun A hA => by
    have hAC := (mem_filter.mp hA).1; have h2 := (mem_filter.mp hA).2
    rcases (hB_eq6 A hAC).2 with ⟨_, h0⟩ | ⟨h3, _, h4⟩
    · omega
    · refine ⟨h3, h2, h4, (eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left) ?_).symm⟩
      rw [card_union_of_disjoint (hdisj32.mono inter_subset_right inter_subset_right), h3, h2, h4]
  -- Write Aset = {A0, A1, A2}! On V2 (card 3), A0∩V2, A1∩V2, A2∩V2 are three 2-subsets with each g ∈ V2 in 2 of them!
  obtain ⟨A0, A1, A2, hA01, hA02, hA12, hAeq⟩ := card_eq_three.mp hA_card
  have hA0m : A0 ∈ Aset := hAeq ▸ by simp
  have hA1m : A1 ∈ Aset := hAeq ▸ by simp
  have hA2m : A2 ∈ Aset := hAeq ▸ by simp
  have hA0C := (mem_filter.mp hA0m).1; have hA1C := (mem_filter.mp hA1m).1; have hA2C := (mem_filter.mp hA2m).1
  have hA_V2_inter : ∀ A ∈ Aset, ∀ B ∈ Aset, A ≠ B → (A ∩ B ∩ V2).card = 1 := fun A hA B hB hne => by
    have hsub : (A ∩ V2) ∪ (B ∩ V2) ⊆ V2 := union_subset inter_subset_right inter_subset_right
    have hu := card_union_add_card_inter (A ∩ V2) (B ∩ V2)
    have hle3 : ((A ∩ V2) ∪ (B ∩ V2)).card ≤ 3 := (card_le_card hsub).trans hV2_card.le
    have heq_int : (A ∩ V2) ∩ (B ∩ V2) = A ∩ B ∩ V2 := by ext x; simp only [mem_inter]; exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, _⟩⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, ⟨h3, h2⟩⟩⟩
    rw [heq_int, (hA_props A hA).2.1, (hA_props B hB).2.1] at hu
    have hle1 : (A ∩ B ∩ V2).card ≤ 1 := (card_le_card inter_subset_left).trans
      (hlin A (mem_filter.mp (hCL (mem_filter.mp hA).1)).1 B (mem_filter.mp (hCL (mem_filter.mp hB).1)).1 hne)
    omega
  obtain ⟨g6, hg6⟩ := card_pos.mp (by rw [hA_V2_inter A0 hA0m A1 hA1m hA01]; omega)
  obtain ⟨g7, hg7⟩ := card_pos.mp (by rw [hA_V2_inter A0 hA0m A2 hA2m hA02]; omega)
  obtain ⟨g8, hg8⟩ := card_pos.mp (by rw [hA_V2_inter A1 hA1m A2 hA2m hA12]; omega)
  have hg6_0 := (mem_inter.mp (mem_inter.mp hg6).1).1; have hg6_1 := (mem_inter.mp (mem_inter.mp hg6).1).2; have hg6V := (mem_inter.mp hg6).2
  have hg7_0 := (mem_inter.mp (mem_inter.mp hg7).1).1; have hg7_2 := (mem_inter.mp (mem_inter.mp hg7).1).2; have hg7V := (mem_inter.mp hg7).2
  have hg8_1 := (mem_inter.mp (mem_inter.mp hg8).1).1; have hg8_2 := (mem_inter.mp (mem_inter.mp hg8).1).2; have hg8V := (mem_inter.mp hg8).2
  -- g6, g7, g8 are distinct (since every g ∈ V2 has degree 2 in C, so cannot lie in all 3 of A0, A1, A2)!
  have hg_ne_3 : ∀ g ∈ V2, ¬ (g ∈ A0 ∧ g ∈ A1 ∧ g ∈ A2) := fun g hg ⟨h0, h1, h2⟩ => by
    have h3 : 3 ≤ (C.filter fun b => g ∈ b).card := by
      have hsub3 : ({A0, A1, A2} : Finset Block13) ⊆ C.filter fun b => g ∈ b := insert_subset (mem_filter.mpr ⟨hA0C, h0⟩) (insert_subset (mem_filter.mpr ⟨hA1C, h1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hA2C, h2⟩)))
      have := card_le_card hsub3; rw [card_insert_of_notMem (by simp [hA01, hA02]), card_pair hA12] at this; exact this
    rw [hV2_def] at hg; have := (mem_filter.mp hg).2; omega
  have hg67 : g6 ≠ g7 := fun h => hg_ne_3 g6 hg6V ⟨hg6_0, hg6_1, h ▸ hg7_2⟩
  have hg68 : g6 ≠ g8 := fun h => hg_ne_3 g6 hg6V ⟨hg6_0, hg6_1, h ▸ hg8_2⟩
  have hg78 : g7 ≠ g8 := fun h => hg_ne_3 g7 hg7V ⟨hg7_0, h ▸ hg8_1, hg7_2⟩
  have hA0V2 : A0 ∩ V2 = {g6, g7} := (eq_of_subset_of_card_le (insert_subset (mem_inter.mpr ⟨hg6_0, hg6V⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hg7_0, hg7V⟩))) (by rw [card_pair hg67, (hA_props A0 hA0m).2.1])).symm
  have hA1V2 : A1 ∩ V2 = {g6, g8} := (eq_of_subset_of_card_le (insert_subset (mem_inter.mpr ⟨hg6_1, hg6V⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hg8_1, hg8V⟩))) (by rw [card_pair hg68, (hA_props A1 hA1m).2.1])).symm
  have hA2V2 : A2 ∩ V2 = {g7, g8} := (eq_of_subset_of_card_le (insert_subset (mem_inter.mpr ⟨hg7_2, hg7V⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hg8_2, hg8V⟩))) (by rw [card_pair hg78, (hA_props A2 hA2m).2.1])).symm
  -- Since A0, A1, A2 already intersect pairwise in V2, their intersections with V3 are PAIRWISE DISJOINT 2-sets partitioning V3!
  have hAV3_disj : ∀ A ∈ Aset, ∀ B ∈ Aset, A ≠ B → Disjoint (A ∩ V3) (B ∩ V3) := fun A hA B hB hne => by
    rw [disjoint_left]; intro w hwA hwB
    obtain ⟨g, hg⟩ := card_pos.mp (by rw [hA_V2_inter A hA B hB hne]; omega)
    have hwg : w ≠ g := fun h => disjoint_left.mp hdisj32 (mem_inter.mp hwA).2 (h ▸ (mem_inter.mp hg).2)
    have h2c : 2 ≤ (A ∩ B).card := by
      have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hwA).1, (mem_inter.mp hwB).1⟩)
        (singleton_subset_iff.mpr (mem_inter.mp hg).1))
      rw [card_pair hwg] at this; exact this
    have := hlin A (mem_filter.mp (hCL (mem_filter.mp hA).1)).1 B (mem_filter.mp (hCL (mem_filter.mp hB).1)).1 hne; omega
  -- Every D ∈ Dset avoids V2, has (D ∩ V3).card = 3, and hits each of A0∩V3, A1∩V3, A2∩V3 in 1 vertex!
  have hD_props : ∀ D ∈ Dset, (D ∩ V3).card = 3 ∧ (D ∩ V2).card = 0 ∧
      (∀ A ∈ Aset, (D ∩ (A ∩ V3)).card = 1) := fun D hD => by
    have hDC := (mem_sdiff.mp hD).1
    have hDn2 : (D ∩ V2).card ≠ 2 := fun h => (mem_sdiff.mp hD).2 (mem_filter.mpr ⟨hDC, h⟩)
    rcases (hB_eq6 D hDC).2 with ⟨h3, h0⟩ | ⟨_, h2, _⟩
    · refine ⟨h3, h0, fun A hA => ?_⟩
      have hAC := (mem_filter.mp hA).1
      have hDA : D ≠ A := fun h => (mem_sdiff.mp hD).2 (h ▸ hA)
      obtain ⟨w, hw⟩ := hCint D hDC A hAC hDA
      have hwD := (mem_inter.mp hw).1; have hwA := (mem_inter.mp hw).2
      have hwV3 : w ∈ V3 := by
        have hwU := (hA_props A hA).2.2.2 ▸ hwA
        rcases mem_union.mp hwU with h1 | h2
        · exact (mem_inter.mp h1).2
        · exfalso; have : 0 < (D ∩ V2).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨hwD, (mem_inter.mp h2).2⟩⟩; omega
      have hge : 1 ≤ (D ∩ (A ∩ V3)).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨hwD, mem_inter.mpr ⟨hwA, hwV3⟩⟩⟩
      have hle : (D ∩ (A ∩ V3)).card ≤ 1 := (card_le_card (fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_inter.mp (mem_inter.mp hx).2).1⟩)).trans
        (hlin D (mem_filter.mp (hCL hDC)).1 A (mem_filter.mp (hCL hAC)).1 hDA)
      omega
    · exact absurd h2 hDn2
  -- Pick D0 ∈ Dset: if some D ∈ Dset has card 4 (necessarily unique since Aset has 3 four-blocks and hn4 ≤ 4!), pick it as D0!
  have hex_D0 : ∃ D0 ∈ Dset, ∀ D ∈ Dset, D ≠ D0 → D.card = 3 := by
    by_cases h4 : ∃ D0 ∈ Dset, D0.card = 4
    · obtain ⟨D0, hD0D, hD04⟩ := h4
      refine ⟨D0, hD0D, fun D hDD hne => ?_⟩
      have h3 := (mem_filter.mp (hCL (mem_sdiff.mp hDD).1)).2
      have h4' := hb4 D (mem_filter.mp (hCL (mem_sdiff.mp hDD).1)).1
      by_contra hne3
      have hD4 : D.card = 4 := by omega
      have hsub : insert D (insert D0 Aset) ⊆ L.filter fun b => b.card = 4 := by
        intro b hb; simp only [mem_insert] at hb
        rcases hb with rfl | rfl | hbA
        · exact mem_filter.mpr ⟨(mem_filter.mp (hCL (mem_sdiff.mp hDD).1)).1, hD4⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp (hCL (mem_sdiff.mp hD0D).1)).1, hD04⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp (hCL (mem_filter.mp hbA).1)).1, (hA_props b hbA).2.2.1⟩
      have h5 := (card_le_card hsub).trans hn4
      rw [card_insert_of_notMem (by simp [hne, (mem_sdiff.mp hDD).2]), card_insert_of_notMem (mem_sdiff.mp hD0D).2, hA_card] at h5; omega
    · push Not at h4
      obtain ⟨D0, hD0D⟩ := card_pos.mp (by omega : 0 < Dset.card)
      refine ⟨D0, hD0D, fun D hDD _ => ?_⟩
      have h3 := (mem_filter.mp (hCL (mem_sdiff.mp hDD).1)).2
      have h4' := hb4 D (mem_filter.mp (hCL (mem_sdiff.mp hDD).1)).1
      have hne4 := h4 D hDD; omega
  obtain ⟨D0, hD0D, hD_rest3⟩ := hex_D0
  have hD0C := (mem_sdiff.mp hD0D).1
  -- Label x0 ∈ D0 ∩ A0 ∩ V3, x1 = other pt of A0 ∩ V3; x2 ∈ D0 ∩ A1 ∩ V3, x3 = other pt of A1 ∩ V3; x4 ∈ D0 ∩ A2 ∩ V3, x5 = other pt of A2 ∩ V3!
  have hsplit_pair : ∀ A ∈ Aset, ∃ x y : Fin 13, x ≠ y ∧ x ∈ D0 ∧ A ∩ V3 = {x, y} := fun A hA => by
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [(hD_props D0 hD0D).2.2 A hA]; omega)
    have hxD := (mem_inter.mp hx).1; have hxAV := (mem_inter.mp hx).2
    have h1 : ((A ∩ V3).erase x).card = 1 := by rw [card_erase_of_mem hxAV, (hA_props A hA).1]
    obtain ⟨y, hy⟩ := card_eq_one.mp h1
    have hym := hy ▸ mem_singleton_self y
    have hyx := ne_of_mem_erase hym; have hyAV := mem_of_mem_erase hym
    refine ⟨x, y, hyx.symm, hxD, (eq_of_subset_of_card_le (insert_subset hxAV (singleton_subset_iff.mpr hyAV)) ?_).symm⟩
    rw [card_pair hyx.symm, (hA_props A hA).1]
  obtain ⟨x0, x1, hx01, hx0D0, hA0V3⟩ := hsplit_pair A0 hA0m
  obtain ⟨x2, x3, hx23, hx2D0, hA1V3⟩ := hsplit_pair A1 hA1m
  obtain ⟨x4, x5, hx45, hx4D0, hA2V3⟩ := hsplit_pair A2 hA2m
  -- All 9 vertices [x0, x1, x2, x3, x4, x5, g6, g7, g8] are distinct!
  have hnd9 : [x0, x1, x2, x3, x4, x5, g6, g7, g8].Nodup := by
    have hV3_disj_pt : ∀ (A B : Block13) (hA : A ∈ Aset) (hB : B ∈ Aset) (hAB : A ≠ B) (u v : Fin 13),
        u ∈ A ∩ V3 → v ∈ B ∩ V3 → u ≠ v := fun A B hA hB hAB u v hu hv heq =>
      disjoint_left.mp (hAV3_disj A hA B hB hAB) hu (heq ▸ hv)
    have h32_pt : ∀ (u g : Fin 13), u ∈ V3 → g ∈ V2 → u ≠ g := fun u g hu hg heq =>
      disjoint_left.mp hdisj32 hu (heq ▸ hg)
    have hx0m : x0 ∈ A0 ∩ V3 := hA0V3.symm ▸ by simp
    have hx1m : x1 ∈ A0 ∩ V3 := hA0V3.symm ▸ by simp
    have hx2m : x2 ∈ A1 ∩ V3 := hA1V3.symm ▸ by simp
    have hx3m : x3 ∈ A1 ∩ V3 := hA1V3.symm ▸ by simp
    have hx4m : x4 ∈ A2 ∩ V3 := hA2V3.symm ▸ by simp
    have hx5m : x5 ∈ A2 ∩ V3 := hA2V3.symm ▸ by simp
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨hx01, hV3_disj_pt A0 A1 hA0m hA1m hA01 x0 x2 hx0m hx2m, hV3_disj_pt A0 A1 hA0m hA1m hA01 x0 x3 hx0m hx3m,
             hV3_disj_pt A0 A2 hA0m hA2m hA02 x0 x4 hx0m hx4m, hV3_disj_pt A0 A2 hA0m hA2m hA02 x0 x5 hx0m hx5m,
             h32_pt x0 g6 (mem_inter.mp hx0m).2 hg6V, h32_pt x0 g7 (mem_inter.mp hx0m).2 hg7V, h32_pt x0 g8 (mem_inter.mp hx0m).2 hg8V⟩,
      ⟨hV3_disj_pt A0 A1 hA0m hA1m hA01 x1 x2 hx1m hx2m, hV3_disj_pt A0 A1 hA0m hA1m hA01 x1 x3 hx1m hx3m,
       hV3_disj_pt A0 A2 hA0m hA2m hA02 x1 x4 hx1m hx4m, hV3_disj_pt A0 A2 hA0m hA2m hA02 x1 x5 hx1m hx5m,
       h32_pt x1 g6 (mem_inter.mp hx1m).2 hg6V, h32_pt x1 g7 (mem_inter.mp hx1m).2 hg7V, h32_pt x1 g8 (mem_inter.mp hx1m).2 hg8V⟩,
      ⟨hx23, hV3_disj_pt A1 A2 hA1m hA2m hA12 x2 x4 hx2m hx4m, hV3_disj_pt A1 A2 hA1m hA2m hA12 x2 x5 hx2m hx5m,
       h32_pt x2 g6 (mem_inter.mp hx2m).2 hg6V, h32_pt x2 g7 (mem_inter.mp hx2m).2 hg7V, h32_pt x2 g8 (mem_inter.mp hx2m).2 hg8V⟩,
      ⟨hV3_disj_pt A1 A2 hA1m hA2m hA12 x3 x4 hx3m hx4m, hV3_disj_pt A1 A2 hA1m hA2m hA12 x3 x5 hx3m hx5m,
       h32_pt x3 g6 (mem_inter.mp hx3m).2 hg6V, h32_pt x3 g7 (mem_inter.mp hx3m).2 hg7V, h32_pt x3 g8 (mem_inter.mp hx3m).2 hg8V⟩,
      ⟨hx45, h32_pt x4 g6 (mem_inter.mp hx4m).2 hg6V, h32_pt x4 g7 (mem_inter.mp hx4m).2 hg7V, h32_pt x4 g8 (mem_inter.mp hx4m).2 hg8V⟩,
      ⟨h32_pt x5 g6 (mem_inter.mp hx5m).2 hg6V, h32_pt x5 g7 (mem_inter.mp hx5m).2 hg7V, h32_pt x5 g8 (mem_inter.mp hx5m).2 hg8V⟩,
      ⟨hg67, hg68⟩, hg78⟩
  -- Every D ∈ Dset.erase D0 has D.card = 3 and D ∈ {{x0,x3,x5}, {x1,x2,x5}, {x1,x3,x4}}!
  -- Since (Dset.erase D0).card = 3, Dset.erase D0 = {{x0,x3,x5}, {x1,x2,x5}, {x1,x3,x4}}!
  have hD0V3 : D0 ∩ V3 = {x0, x2, x4} := by
    have hx02 : x0 ≠ x2 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd9; exact hnd9.1.2.1
    have hx04 : x0 ≠ x4 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd9; exact hnd9.1.2.2.2.1
    have hx24 : x2 ≠ x4 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd9; exact hnd9.2.2.1.2.1
    have hsub : ({x0, x2, x4} : Block13) ⊆ D0 ∩ V3 :=
      insert_subset (mem_inter.mpr ⟨hx0D0, (mem_inter.mp (by rw [hA0V3]; simp : x0 ∈ A0 ∩ V3)).2⟩)
        (insert_subset (mem_inter.mpr ⟨hx2D0, (mem_inter.mp (by rw [hA1V3]; simp : x2 ∈ A1 ∩ V3)).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx4D0, (mem_inter.mp (by rw [hA2V3]; simp : x4 ∈ A2 ∩ V3)).2⟩)))
    exact (eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem (by simp [hx02, hx04]), card_pair hx24, (hD_props D0 hD0D).1])).symm
  have hDrest_eq : Dset.erase D0 = {{x0, x3, x5}, {x1, x2, x5}, {x1, x3, x4}} := by
    have hsub : Dset.erase D0 ⊆ {{x0, x3, x5}, {x1, x2, x5}, {x1, x3, x4}} := fun D hDe => by
      have hDD := mem_of_mem_erase hDe; have hDne := ne_of_mem_erase hDe
      have hDC := (mem_sdiff.mp hDD).1
      have hD3 := hD_rest3 D hDD hDne
      have hDV3 : D = D ∩ V3 := (eq_of_subset_of_card_le inter_subset_left (by rw [(hD_props D hDD).1, hD3])).symm
      obtain ⟨a, ha⟩ := card_pos.mp (by rw [(hD_props D hDD).2.2 A0 hA0m]; omega)
      obtain ⟨b, hb⟩ := card_pos.mp (by rw [(hD_props D hDD).2.2 A1 hA1m]; omega)
      obtain ⟨c, hc⟩ := card_pos.mp (by rw [(hD_props D hDD).2.2 A2 hA2m]; omega)
      have haD := (mem_inter.mp ha).1; have haA := (mem_inter.mp ha).2
      have hbD := (mem_inter.mp hb).1; have hbA := (mem_inter.mp hb).2
      have hcD := (mem_inter.mp hc).1; have hcA := (mem_inter.mp hc).2
      have hab : a ≠ b := fun h => disjoint_left.mp (hAV3_disj A0 hA0m A1 hA1m hA01) haA (h ▸ hbA)
      have hac : a ≠ c := fun h => disjoint_left.mp (hAV3_disj A0 hA0m A2 hA2m hA02) haA (h ▸ hcA)
      have hbc : b ≠ c := fun h => disjoint_left.mp (hAV3_disj A1 hA1m A2 hA2m hA12) hbA (h ▸ hcA)
      have hDeq : D = {a, b, c} := (eq_of_subset_of_card_le (insert_subset haD (insert_subset hbD (singleton_subset_iff.mpr hcD)))
        (by rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, hD3])).symm
      rw [hA0V3] at haA; rw [hA1V3] at hbA; rw [hA2V3] at hcA
      simp only [mem_insert, mem_singleton] at haA hbA hcA
      have hD0_inter : (D ∩ D0).card = 1 := le_antisymm (hlin D (mem_filter.mp (hCL hDC)).1 D0 (mem_filter.mp (hCL hD0C)).1 hDne)
        (card_pos.mpr (hCint D hDC D0 hD0C hDne))
      have hnot2 : ∀ u v : Fin 13, u ∈ D → v ∈ D → u ∈ D0 → v ∈ D0 → u ≠ v → False := fun u v huD hvD hu0 hv0 huv => by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨huD, hu0⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvD, hv0⟩)))
        rw [card_pair huv, hD0_inter] at this; omega
      have hhit1 : a = x0 ∨ b = x2 ∨ c = x4 := by
        obtain ⟨w, hw⟩ := hCint D hDC D0 hD0C hDne
        have hwD := hDeq ▸ (mem_inter.mp hw).1
        have hw0 : w ∈ ({x0, x2, x4} : Block13) := hD0V3 ▸ mem_inter.mpr ⟨(mem_inter.mp hw).2, (mem_inter.mp (hDV3 ▸ (mem_inter.mp hw).1)).2⟩
        simp only [mem_insert, mem_singleton] at hwD hw0
        have hne_nd : ∀ {i j : Fin 9}, i ≠ j → ([x0, x1, x2, x3, x4, x5, g6, g7, g8] : List (Fin 13))[i.1] ≠ ([x0, x1, x2, x3, x4, x5, g6, g7, g8] : List (Fin 13))[j.1] :=
          fun hij h => hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd9).mp h))
        rcases hwD with rfl | rfl | rfl <;> rcases hw0 with h | h | h
        · exact Or.inl h
        · exfalso; rcases haA with rfl | rfl; exact hne_nd (i := 0) (j := 2) (by decide) h; exact hne_nd (i := 1) (j := 2) (by decide) h
        · exfalso; rcases haA with rfl | rfl; exact hne_nd (i := 0) (j := 4) (by decide) h; exact hne_nd (i := 1) (j := 4) (by decide) h
        · exfalso; rcases hbA with rfl | rfl; exact hne_nd (i := 2) (j := 0) (by decide) h; exact hne_nd (i := 3) (j := 0) (by decide) h
        · exact Or.inr (Or.inl h)
        · exfalso; rcases hbA with rfl | rfl; exact hne_nd (i := 2) (j := 4) (by decide) h; exact hne_nd (i := 3) (j := 4) (by decide) h
        · exfalso; rcases hcA with rfl | rfl; exact hne_nd (i := 4) (j := 0) (by decide) h; exact hne_nd (i := 5) (j := 0) (by decide) h
        · exfalso; rcases hcA with rfl | rfl; exact hne_nd (i := 4) (j := 2) (by decide) h; exact hne_nd (i := 5) (j := 2) (by decide) h
        · exact Or.inr (Or.inr h)
      rcases haA with ha | ha <;> rcases hbA with hb | hb <;> rcases hcA with hc | hc
      · exact absurd (hnot2 a b haD hbD (ha.symm ▸ hx0D0) (hb.symm ▸ hx2D0) hab) id
      · exact absurd (hnot2 a b haD hbD (ha.symm ▸ hx0D0) (hb.symm ▸ hx2D0) hab) id
      · exact absurd (hnot2 a c haD hcD (ha.symm ▸ hx0D0) (hc.symm ▸ hx4D0) hac) id
      · rw [hDeq, ha, hb, hc]; simp
      · exact absurd (hnot2 b c hbD hcD (hb.symm ▸ hx2D0) (hc.symm ▸ hx4D0) hbc) id
      · rw [hDeq, ha, hb, hc]; simp
      · rw [hDeq, ha, hb, hc]; simp
      · exfalso; rcases hhit1 with h | h | h
        · exact hx01 (h.symm.trans ha)
        · exact hx23 (h.symm.trans hb)
        · exact hx45 (h.symm.trans hc)
    exact eq_of_subset_of_card_le hsub (by
      rw [card_erase_of_mem hD0D, hD_card]
      exact (card_insert_le _ _).trans (by have := card_insert_le ({x1, x2, x5} : Block13) {{x1, x3, x4}}; rw [card_singleton] at this; omega))
  have hD1C : ({x0, x3, x5} : Block13) ∈ C := (mem_sdiff.mp (mem_of_mem_erase (by rw [hDrest_eq]; simp : ({x0, x3, x5} : Block13) ∈ Dset.erase D0))).1
  have hD2C : ({x1, x2, x5} : Block13) ∈ C := (mem_sdiff.mp (mem_of_mem_erase (by rw [hDrest_eq]; simp : ({x1, x2, x5} : Block13) ∈ Dset.erase D0))).1
  have hD3C : ({x1, x3, x4} : Block13) ∈ C := (mem_sdiff.mp (mem_of_mem_erase (by rw [hDrest_eq]; simp : ({x1, x3, x4} : Block13) ∈ Dset.erase D0))).1
  have hA0eq : A0 = {x0, x1, g6, g7} := by rw [(hA_props A0 hA0m).2.2.2, hA0V3, hA0V2]; ext z; simp only [mem_union, mem_insert, mem_singleton]; exact ⟨by rintro ((rfl|rfl)|(rfl|rfl)) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
  have hA1eq : A1 = {x2, x3, g6, g8} := by rw [(hA_props A1 hA1m).2.2.2, hA1V3, hA1V2]; ext z; simp only [mem_union, mem_insert, mem_singleton]; exact ⟨by rintro ((rfl|rfl)|(rfl|rfl)) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
  have hA2eq : A2 = {x4, x5, g7, g8} := by rw [(hA_props A2 hA2m).2.2.2, hA2V3, hA2V2]; ext z; simp only [mem_union, mem_insert, mem_singleton]; exact ⟨by rintro ((rfl|rfl)|(rfl|rfl)) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
  have hA3_in_C4 : 3 ≤ (C.filter fun b => b.card = 4).card := by
    have hsub : Aset ⊆ C.filter fun b => b.card = 4 := fun A hA => mem_filter.mpr ⟨(mem_filter.mp hA).1, (hA_props A hA).2.2.1⟩
    exact hA_card ▸ card_le_card hsub
  have hD0_card_or : D0.card = 3 ∨ D0.card = 4 := by
    have h3 := (mem_filter.mp (hCL hD0C)).2; have h4 := hb4 D0 (mem_filter.mp (hCL hD0C)).1; omega
  rcases hD0_card_or with hD0_3 | hD0_4
  · -- k7N36_3!
    have hD0eq : D0 = {x0, x2, x4} := (eq_of_subset_of_card_le inter_subset_left (by rw [(hD_props D0 hD0D).1, hD0_3])).symm.trans hD0V3
    obtain ⟨σ, hσ⟩ := exists_perm_of_list [x0, x1, x2, x3, x4, x5, g6, g7, g8] (by simp) hnd9
    have h0 : σ.symm x0 = 0 := hσ 0 (by simp); have h1 : σ.symm x1 = 1 := hσ 1 (by simp)
    have h2 : σ.symm x2 = 2 := hσ 2 (by simp); have h3 : σ.symm x3 = 3 := hσ 3 (by simp)
    have h4 : σ.symm x4 = 4 := hσ 4 (by simp); have h5 : σ.symm x5 = 5 := hσ 5 (by simp)
    have h6 : σ.symm g6 = 6 := hσ 6 (by simp); have h7 : σ.symm g7 = 7 := hσ 7 (by simp)
    have h8 : σ.symm g8 = 8 := hσ 8 (by simp)
    refine k7_apply_config cmasks_k7N36_3 9 1 (by omega) pairs_k7N36_3
      (by rw [allBlocks3_eq, c4lin_k7N36_3_eq]; exact complete_k7N36_3) ok_k7N36_3
      L hlin hL3_le13 hb4 hn4 C hCL hC7 (by omega) σ ?_
    intro m hm; unfold cmasks_k7N36_3 at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨A0, hA0C, by rw [hA0eq]; simp only [image_insert, image_singleton, h0, h1, h6, h7]; rw [maskOf_mk4]; decide⟩
    · exact ⟨A1, hA1C, by rw [hA1eq]; simp only [image_insert, image_singleton, h2, h3, h6, h8]; rw [maskOf_mk4]; decide⟩
    · exact ⟨A2, hA2C, by rw [hA2eq]; simp only [image_insert, image_singleton, h4, h5, h7, h8]; rw [maskOf_mk4]; decide⟩
    · exact ⟨D0, hD0C, by rw [hD0eq]; simp only [image_insert, image_singleton, h0, h2, h4]; rw [maskOf_mk3]; decide⟩
    · exact ⟨{x0, x3, x5}, hD1C, by simp only [image_insert, image_singleton, h0, h3, h5]; rw [maskOf_mk3]; decide⟩
    · exact ⟨{x1, x2, x5}, hD2C, by simp only [image_insert, image_singleton, h1, h2, h5]; rw [maskOf_mk3]; decide⟩
    · exact ⟨{x1, x3, x4}, hD3C, by simp only [image_insert, image_singleton, h1, h3, h4]; rw [maskOf_mk3]; decide⟩
  · -- k7N36_4! D0 has a 4th vertex w9 ∉ V3 ∪ V2!
    have hdiff1 : (D0 \ V3).card = 1 := by have := card_sdiff_add_card_inter D0 V3; rw [(hD_props D0 hD0D).1, hD0_4] at this; omega
    obtain ⟨w9, hw9⟩ := card_eq_one.mp hdiff1
    have hw9D0 := (mem_sdiff.mp (hw9 ▸ mem_singleton_self w9)).1
    have hw9nV3 := (mem_sdiff.mp (hw9 ▸ mem_singleton_self w9)).2
    have hw9nV2 : w9 ∉ V2 := fun h => by
      have : 0 < (D0 ∩ V2).card := card_pos.mpr ⟨w9, mem_inter.mpr ⟨hw9D0, h⟩⟩
      have := (hD_props D0 hD0D).2.1; omega
    have hD0eq : D0 = {x0, x2, x4, w9} := by
      ext z; simp only [mem_insert, mem_singleton]
      constructor
      · intro hz; by_cases hz3 : z ∈ V3
        · have hm : z ∈ ({x0, x2, x4} : Block13) := hD0V3 ▸ mem_inter.mpr ⟨hz, hz3⟩
          simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl|rfl|rfl <;> simp
        · exact Or.inr (Or.inr (Or.inr (mem_singleton.mp (hw9 ▸ mem_sdiff.mpr ⟨hz, hz3⟩))))
      · rintro (rfl | rfl | rfl | rfl)
        · exact hx0D0
        · exact hx2D0
        · exact hx4D0
        · exact hw9D0
    have hnd10 : ([x0, x1, x2, x3, x4, x5, g6, g7, g8] ++ [w9]).Nodup := by
      refine List.nodup_append.mpr ⟨hnd9, List.nodup_singleton w9, fun z hz y hy heq => ?_⟩
      rw [List.mem_singleton.mp hy] at heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with h | h | h | h | h | h | h | h | h
      · exact hw9nV3 ((h.symm.trans heq) ▸ (mem_inter.mp (hA0V3.symm ▸ (by simp : x0 ∈ ({x0, x1} : Block13)))).2)
      · exact hw9nV3 ((h.symm.trans heq) ▸ (mem_inter.mp (hA0V3.symm ▸ (by simp : x1 ∈ ({x0, x1} : Block13)))).2)
      · exact hw9nV3 ((h.symm.trans heq) ▸ (mem_inter.mp (hA1V3.symm ▸ (by simp : x2 ∈ ({x2, x3} : Block13)))).2)
      · exact hw9nV3 ((h.symm.trans heq) ▸ (mem_inter.mp (hA1V3.symm ▸ (by simp : x3 ∈ ({x2, x3} : Block13)))).2)
      · exact hw9nV3 ((h.symm.trans heq) ▸ (mem_inter.mp (hA2V3.symm ▸ (by simp : x4 ∈ ({x4, x5} : Block13)))).2)
      · exact hw9nV3 ((h.symm.trans heq) ▸ (mem_inter.mp (hA2V3.symm ▸ (by simp : x5 ∈ ({x4, x5} : Block13)))).2)
      · exact hw9nV2 ((h.symm.trans heq) ▸ hg6V)
      · exact hw9nV2 ((h.symm.trans heq) ▸ hg7V)
      · exact hw9nV2 ((h.symm.trans heq) ▸ hg8V)
    obtain ⟨σ, hσ⟩ := exists_perm_of_list ([x0, x1, x2, x3, x4, x5, g6, g7, g8] ++ [w9]) (by simp) hnd10
    have h0 : σ.symm x0 = 0 := hσ 0 (by simp); have h1 : σ.symm x1 = 1 := hσ 1 (by simp)
    have h2 : σ.symm x2 = 2 := hσ 2 (by simp); have h3 : σ.symm x3 = 3 := hσ 3 (by simp)
    have h4 : σ.symm x4 = 4 := hσ 4 (by simp); have h5 : σ.symm x5 = 5 := hσ 5 (by simp)
    have h6 : σ.symm g6 = 6 := hσ 6 (by simp); have h7 : σ.symm g7 = 7 := hσ 7 (by simp)
    have h8 : σ.symm g8 = 8 := hσ 8 (by simp); have h9 : σ.symm w9 = 9 := hσ 9 (by simp)
    have hC4_4 : 4 - 0 ≤ (C.filter fun b => b.card = 4).card := by
      have hsub : insert D0 Aset ⊆ C.filter fun b => b.card = 4 :=
        insert_subset (mem_filter.mpr ⟨hD0C, hD0_4⟩) (fun A hA => mem_filter.mpr ⟨(mem_filter.mp hA).1, (hA_props A hA).2.2.1⟩)
      have h1 := card_le_card hsub; rw [card_insert_of_notMem (mem_sdiff.mp hD0D).2, hA_card] at h1; omega
    refine k7_apply_config cmasks_k7N36_4 10 0 (by omega) pairs_k7N36_4
      (by rw [allBlocks3_eq, checkConfigComplete_rem0]; exact complete_k7N36_4) ok_k7N36_4
      L hlin hL3_le13 hb4 hn4 C hCL hC7 hC4_4 σ ?_
    intro m hm; unfold cmasks_k7N36_4 at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨A0, hA0C, by rw [hA0eq]; simp only [image_insert, image_singleton, h0, h1, h6, h7]; rw [maskOf_mk4]; decide⟩
    · exact ⟨A1, hA1C, by rw [hA1eq]; simp only [image_insert, image_singleton, h2, h3, h6, h8]; rw [maskOf_mk4]; decide⟩
    · exact ⟨A2, hA2C, by rw [hA2eq]; simp only [image_insert, image_singleton, h4, h5, h7, h8]; rw [maskOf_mk4]; decide⟩
    · exact ⟨D0, hD0C, by rw [hD0eq]; simp only [image_insert, image_singleton, h0, h2, h4, h9]; rw [maskOf_mk4]; decide⟩
    · exact ⟨{x0, x3, x5}, hD1C, by simp only [image_insert, image_singleton, h0, h3, h5]; rw [maskOf_mk3]; decide⟩
    · exact ⟨{x1, x2, x5}, hD2C, by simp only [image_insert, image_singleton, h1, h2, h5]; rw [maskOf_mk3]; decide⟩
    · exact ⟨{x1, x3, x4}, hD3C, by simp only [image_insert, image_singleton, h1, h3, h4]; rw [maskOf_mk3]; decide⟩

-- Master theorem: K_7 with n_4 ≤ 4 => 7-colorable!
set_option maxHeartbeats 1200000 in
private lemma K7_7col_of_n4_le_4 (L : Finset Block13)
    (hsize : ∀ b ∈ L, 2 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ u v : Fin 13, u ≠ v → ∃ b ∈ L, u ∈ b ∧ v ∈ b)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 4)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hC7 : C.card = 7) (hCint : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) :
    ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  by_cases hC4_le1 : (C.filter fun b => b.card = 4).card ≤ 1
  · exact exists_7col_of_K7_c4_le_1 L hsize hlin hcov hb4 hL3_le13 C hCL hC4_le1 hC7 hCint
  · push Not at hC4_le1
    have hC4_le4 : (C.filter fun b => b.card = 4).card ≤ 4 :=
      (card_le_card fun b hb => mem_filter.mpr ⟨(mem_filter.mp (hCL (mem_filter.mp hb).1)).1, (mem_filter.mp hb).2⟩).trans hn4
    let dC (v : Fin 13) : ℕ := (C.filter fun b => v ∈ b).card
    -- Double counting: ∑ v, dC v = 21 + |C4| and ∑ v, dC v * (dC v - 1) = 42!
    have hsum1 : ∑ v : Fin 13, dC v = 21 + (C.filter fun b => b.card = 4).card := by
      have h1 : ∑ v : Fin 13, dC v = ∑ b ∈ C, b.card := by
        simp only [dC, card_filter, sum_comm (s := Finset.univ) (t := C)]
        refine sum_congr rfl fun b _ => ?_; rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp
      rw [h1]
      have h2 : ∀ b ∈ C, b.card = 3 + if b.card = 4 then 1 else 0 := fun b hb => by
        have h3 := (mem_filter.mp (hCL hb)).2; have h4 := hb4 b (mem_filter.mp (hCL hb)).1; split_ifs <;> omega
      rw [sum_congr rfl h2, sum_add_distrib, sum_const, hC7, smul_eq_mul, ← card_filter]
    have hsum2 : ∑ v : Fin 13, dC v * (dC v - 1) = 42 := by
      have hpair : ∑ v : Fin 13, dC v * (dC v - 1) = ∑ A ∈ C, ∑ B ∈ C.erase A, (A ∩ B).card := by
        have hstep : ∀ v : Fin 13, dC v * (dC v - 1) = ∑ A ∈ C, ∑ B ∈ C.erase A, if v ∈ A ∩ B then 1 else 0 := fun v => by
          rw [← sum_filter_add_sum_filter_not C (fun b => v ∈ b)]
          have hz : ∑ A ∈ C.filter (fun b => ¬ v ∈ b), ∑ B ∈ C.erase A, (if v ∈ A ∩ B then 1 else 0) = 0 :=
            sum_eq_zero fun A hA => sum_eq_zero fun B _ => if_neg fun hm => (mem_filter.mp hA).2 (mem_inter.mp hm).1
          rw [hz, add_zero]
          have h1 : ∑ A ∈ C.filter (fun b => v ∈ b), ∑ B ∈ C.erase A, (if v ∈ A ∩ B then 1 else 0) =
              ∑ A ∈ C.filter (fun b => v ∈ b), ((C.filter fun b => v ∈ b).erase A).card := by
            refine sum_congr rfl fun A hA => ?_
            have hA' := (mem_filter.mp hA).2
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext B
            simp only [mem_filter, mem_erase, mem_inter]; exact ⟨fun ⟨⟨hne, hB⟩, _, hvB⟩ => ⟨hne, hB, hvB⟩, fun ⟨hne, hB, hvB⟩ => ⟨⟨hne, hB⟩, hA', hvB⟩⟩
          rw [h1, sum_congr rfl fun A hA => card_erase_of_mem hA, sum_const, smul_eq_mul]
        rw [sum_congr rfl fun v _ => hstep v, sum_comm]
        refine sum_congr rfl fun A _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun B _ => ?_; rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp
      rw [hpair]
      have h1 : ∀ A ∈ C, ∀ B ∈ C.erase A, (A ∩ B).card = 1 := fun A hA B hB =>
        le_antisymm (hlin A (mem_filter.mp (hCL hA)).1 B (mem_filter.mp (hCL (mem_of_mem_erase hB))).1 (ne_of_mem_erase hB).symm)
          (card_pos.mpr (hCint A hA B (mem_of_mem_erase hB) (ne_of_mem_erase hB).symm))
      rw [sum_congr rfl fun A hA => by rw [sum_congr rfl (h1 A hA), sum_const, card_erase_of_mem hA, hC7, smul_eq_mul, mul_one],
          sum_const, hC7, smul_eq_mul]
    -- Every vertex has dC v ≤ 4!
    have hd_le4 : ∀ v : Fin 13, dC v ≤ 4 := by
      intro v; by_contra hgt; push Not at hgt
      let S0 := C.filter fun b => v ∈ b
      have hS0_ge5 : 5 ≤ S0.card := hgt
      have hS0_disj : ∀ A ∈ S0, ∀ B ∈ S0, A ≠ B → Disjoint (A.erase v) (B.erase v) := fun A hA B hB hne => by
        rw [disjoint_left]; intro w hwA hwB
        have h2c : 2 ≤ (A ∩ B).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨mem_of_mem_erase hwA, mem_of_mem_erase hwB⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩)))
          rw [card_pair (ne_of_mem_erase hwA)] at this; exact this
        have := hlin A (mem_filter.mp (hCL (mem_filter.mp hA).1)).1 B (mem_filter.mp (hCL (mem_filter.mp hB).1)).1 hne; omega
      by_cases hOut : (C \ S0).Nonempty
      · obtain ⟨B, hBO⟩ := hOut
        have hBC := (mem_sdiff.mp hBO).1
        have hvB : v ∉ B := fun h => (mem_sdiff.mp hBO).2 (mem_filter.mpr ⟨hBC, h⟩)
        have hhit : ∀ A ∈ S0, (B ∩ A.erase v).Nonempty := fun A hA => by
          have hne : B ≠ A := fun h => hvB (h ▸ (mem_filter.mp hA).2)
          obtain ⟨w, hw⟩ := hCint B hBC A (mem_filter.mp hA).1 hne
          exact ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).1, mem_erase.mpr ⟨fun h => hvB (h ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩⟩⟩
        have hpw : Set.PairwiseDisjoint (↑S0) (fun A : Block13 => B ∩ A.erase v) := fun A hA A' hA' hne =>
          (hS0_disj A (mem_coe.mp hA) A' (mem_coe.mp hA') hne).mono inter_subset_right inter_subset_right
        have hge5 : 5 ≤ B.card := by
          have h1 := card_le_card (biUnion_subset.mpr fun A (_ : A ∈ S0) => (inter_subset_left : B ∩ A.erase v ⊆ B))
          rw [card_biUnion hpw] at h1
          have h2 : S0.card ≤ ∑ A ∈ S0, (B ∩ A.erase v).card := by
            have := sum_le_sum fun A hA => Nat.succ_le_of_lt (card_pos.mpr (hhit A hA)); simpa using this
          omega
        have := hb4 B (mem_filter.mp (hCL hBC)).1; omega
      · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hOut
        have hS0eq : S0 = C := Subset.antisymm (filter_subset _ C) hOut
        have hpw : Set.PairwiseDisjoint (↑S0) (fun A : Block13 => A.erase v) := fun A hA A' hA' hne =>
          hS0_disj A (mem_coe.mp hA) A' (mem_coe.mp hA') hne
        have hge14 : 14 ≤ (S0.biUnion fun A => A.erase v).card := by
          rw [card_biUnion hpw]
          have h2 : ∀ A ∈ S0, 2 ≤ (A.erase v).card := fun A hA => by
            rw [card_erase_of_mem (mem_filter.mp hA).2]; have := (mem_filter.mp (hCL (mem_filter.mp hA).1)).2; omega
          have hS0c : S0.card = 7 := hS0eq ▸ hC7
          have := sum_le_sum h2; rw [sum_const, smul_eq_mul, hS0c] at this; omega
        have hle13 : (S0.biUnion fun A => A.erase v).card ≤ 13 := (card_le_univ _).trans (by rw [Fintype.card_fin])
        omega
    by_cases hex4 : ∃ v0 : Fin 13, dC v0 = 4
    · obtain ⟨v0, hv0⟩ := hex4
      exact k7_d4_7col L hlin hL3_le13 hb4 hn4 C hCL hC7 hCint v0 hv0
    · push Not at hex4
      have hmax3 : ∀ v : Fin 13, dC v ≤ 3 := fun v => by have := hd_le4 v; have := hex4 v; omega
      let V3 : Finset (Fin 13) := Finset.univ.filter fun v => dC v = 3
      let V2 : Finset (Fin 13) := Finset.univ.filter fun v => dC v = 2
      let V1 : Finset (Fin 13) := Finset.univ.filter fun v => dC v = 1
      have hsum1' : 3 * V3.card + 2 * V2.card + V1.card = ∑ v : Fin 13, dC v := by
        have hterm : ∀ v : Fin 13, dC v = (if dC v = 3 then 3 else 0) + (if dC v = 2 then 2 else 0) + (if dC v = 1 then 1 else 0) := fun v => by
          have := hmax3 v; rcases (by omega : dC v = 0 ∨ dC v = 1 ∨ dC v = 2 ∨ dC v = 3) with h | h | h | h <;> simp [h]
        rw [sum_congr rfl fun v _ => hterm v, sum_add_distrib, sum_add_distrib,
            ← sum_filter, ← sum_filter, ← sum_filter, sum_const, sum_const, sum_const,
            smul_eq_mul, smul_eq_mul, smul_eq_mul]; dsimp only [V3, V2, V1]; omega
      have hsum2' : 6 * V3.card + 2 * V2.card = ∑ v : Fin 13, dC v * (dC v - 1) := by
        have hterm : ∀ v : Fin 13, dC v * (dC v - 1) = (if dC v = 3 then 6 else 0) + (if dC v = 2 then 2 else 0) := fun v => by
          have := hmax3 v; rcases (by omega : dC v = 0 ∨ dC v = 1 ∨ dC v = 2 ∨ dC v = 3) with h | h | h | h <;> simp [h]
        rw [sum_congr rfl fun v _ => hterm v, sum_add_distrib, ← sum_filter, ← sum_filter,
            sum_const, sum_const, smul_eq_mul, smul_eq_mul]; dsimp only [V3, V2]; omega
      -- 6*V3 + 2*V2 = 42 and 3*V3 + 2*V2 + V1 = 21 + |C4| ≤ 25 => (V3=7, V2=0) or (V3=6, V2=3)!
      rcases (by omega : (V3.card = 7 ∧ V2.card = 0) ∨ (V3.card = 6 ∧ V2.card = 3)) with ⟨hF7, hG0⟩ | ⟨hF6, hG3⟩
      · have hno2 : ∀ v : Fin 13, v ∉ V3 → (C.filter fun b => v ∈ b).card ≤ 1 := fun v hv => by
          have hle3 := hmax3 v
          have hne3 : dC v ≠ 3 := fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩)
          have hne2 : dC v ≠ 2 := fun h => by
            have : 0 < V2.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, h⟩⟩; omega
          dsimp only [dC] at *; omega
        exact k7_fano_7col L hlin hL3_le13 hb4 hn4 C hCL hC7 hCint (by omega) V3 rfl hF7 hno2
      · exact k7_n36_7col L hlin hL3_le13 hb4 hn4 C hCL hC7 hCint V3 V2 rfl rfl hF6 hG3 hmax3


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro L L3 hsize hlin hcov hle13 hb4 hn4 hk7
  obtain ⟨C, hCL, hC7, hCint⟩ := hk7
  exact K7_7col_of_n4_le_4 L hsize hlin hcov hle13 hb4 hn4 C hCL hC7 hCint
