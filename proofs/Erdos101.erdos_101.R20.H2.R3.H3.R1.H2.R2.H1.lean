import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R2
import Mathlib

open EuclideanGeometry Finset
open scoped Classical

private lemma line_eq_of_mem_of_ne' {L : AffineSubspace ℝ ℝ²} {p q : ℝ²}
    (hL : ∃ u v : ℝ², u ≠ v ∧ L = line[ℝ, u, v]) (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    line[ℝ, p, q] = L := by
  rcases hL with ⟨u, v, _huv, rfl⟩
  apply le_antisymm
  · rw [affineSpan_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  · obtain ⟨r1, hr1⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
    obtain ⟨r2, hr2⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
    have hr12 : r1 ≠ r2 := by
      intro h; apply hpq; rw [← hr1, ← hr2, h]
    have hdiff : r2 - r1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hr12)
    rw [affineSpan_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hxu | hxv
    · rw [hxu]
      change u ∈ line[ℝ, p, q]
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨-r1 / (r2 - r1), ?_⟩
      rw [← hr1, ← hr2]
      ext i
      simp [AffineMap.lineMap_apply_module]
      field_simp [hdiff]; ring
    · rw [hxv]
      change v ∈ line[ℝ, p, q]
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(1 - r1) / (r2 - r1), ?_⟩
      rw [← hr1, ← hr2]
      ext i
      simp [AffineMap.lineMap_apply_module]
      field_simp [hdiff]; ring

private lemma div_lt_of_block (x M K : ℕ) (hK : 0 < K) (hx : x < M) :
    x / (M / K + 1) < K := by
  have hmod := Nat.div_add_mod M K
  have hlt := Nat.mod_lt M hK
  have hMK : M < K * (M / K + 1) := by nlinarith
  rw [mul_comm] at hMK
  exact Nat.div_lt_of_lt_mul (lt_trans hx hMK)

private lemma bad_block_bound (δ : ℝ) (hδ : 0 < δ) (K n b : ℕ)
    (hKpos : (0 : ℝ) < (K : ℝ)) (hKbound : 8 / δ ≤ (K : ℝ))
    (hT : 4 * K ≤ n) (hb : b ≤ n / K + 1) :
    ((K * b ^ 2 : ℕ) : ℝ) ≤ (δ / 4) * (n : ℝ) ^ 2 := by
  have hbR_le : (b : ℝ) ≤ (n : ℝ) / (K : ℝ) + 1 := by
    have h1 : (b : ℝ) ≤ ((n / K : ℕ) : ℝ) + 1 := by exact_mod_cast hb
    have h2 : ((n / K : ℕ) : ℝ) ≤ (n : ℝ) / (K : ℝ) := Nat.cast_div_le
    linarith
  have h4K : 4 * (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hT
  have hb_bound : (b : ℝ) ≤ (5 / 4 : ℝ) * ((n : ℝ) / (K : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) / (4 * (K : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h2 : (n : ℝ) / (4 * (K : ℝ)) = (1 / 4 : ℝ) * ((n : ℝ) / (K : ℝ)) := by ring
    linarith
  have hsq : (b : ℝ) ^ 2 ≤ ((5 / 4 : ℝ) * ((n : ℝ) / (K : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hb_bound 2
  have hKb2 : (K : ℝ) * (b : ℝ) ^ 2 ≤ (25 / 16 : ℝ) * (n : ℝ) ^ 2 / (K : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hsq hKpos.le
    have hsimp : (K : ℝ) * ((5 / 4 : ℝ) * ((n : ℝ) / (K : ℝ))) ^ 2 =
        (25 / 16 : ℝ) * (n : ℝ) ^ 2 / (K : ℝ) := by
      field_simp [hKpos.ne']
      ring
    linarith
  have h1K : 1 / (K : ℝ) ≤ δ / 8 := by
    rw [div_le_div_iff₀ hKpos (by positivity)]
    have := (div_le_iff₀ hδ).mp hKbound
    linarith
  have hfinal : (25 / 16 : ℝ) * (n : ℝ) ^ 2 / (K : ℝ) ≤ (δ / 4) * (n : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1K (show (0 : ℝ) ≤ (25 / 16 : ℝ) * (n : ℝ) ^ 2 by positivity)
    have h25 : (25 / 16 : ℝ) * (n : ℝ) ^ 2 * (δ / 8) ≤ (δ / 4) * (n : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (n : ℝ)]
    have heq : (25 / 16 : ℝ) * (n : ℝ) ^ 2 * (1 / (K : ℝ)) = (25 / 16 : ℝ) * (n : ℝ) ^ 2 / (K : ℝ) := by ring
    linarith
  push_cast
  linarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R2.H1 := by
  classical
  intro δ hδ
  let K : ℕ := max 2 (Nat.ceil (8 / δ))
  have hK2 : 2 ≤ K := le_max_left _ _
  have hKposN : 0 < K := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hKbound : 8 / δ ≤ (K : ℝ) := (Nat.le_ceil (8 / δ)).trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨δ / (2 * (K : ℝ) ^ 2), by positivity, 4 * K, ?_⟩
  intro T hT hinj t B hBcard hB
  set n := T.card
  let TL := T.filter (fun p => p 0 < t)
  let TR := T.filter (fun p => t < p 0)
  let XL : Finset ℝ := TL.image (fun p => p 0)
  let XR : Finset ℝ := TR.image (fun p => p 0)
  have hXL_le : XL.card ≤ n := (card_image_le).trans (card_filter_le _ _)
  have hXR_le : XR.card ≤ n := (card_image_le).trans (card_filter_le _ _)
  let eL : Fin XL.card ↪o ℝ := XL.orderEmbOfFin rfl
  let eR : Fin XR.card ↪o ℝ := XR.orderEmbOfFin rfl
  let bL : ℕ := XL.card / K + 1
  let bR : ℕ := XR.card / K + 1
  have hbL_pos : 0 < bL := Nat.succ_pos _
  have hbR_pos : 0 < bR := Nat.succ_pos _
  let cutL : Fin K → ℝ := fun m =>
    if h : (m.1 + 1) * bL < XL.card then
      (eL ⟨(m.1 + 1) * bL - 1, by omega⟩ + eL ⟨(m.1 + 1) * bL, h⟩) / 2
    else t - 1
  let cutR : Fin K → ℝ := fun r =>
    if h : (r.1 + 1) * bR < XR.card then
      (eR ⟨(r.1 + 1) * bR - 1, by omega⟩ + eR ⟨(r.1 + 1) * bR, h⟩) / 2
    else t + 1
  have hcutL_lt : ∀ m : Fin K, cutL m < t := by
    intro m
    dsimp only [cutL]
    split_ifs with h
    · have h1 : eL ⟨(m.1 + 1) * bL - 1, by omega⟩ ∈ XL := orderEmbOfFin_mem XL rfl _
      have h2 : eL ⟨(m.1 + 1) * bL, h⟩ ∈ XL := orderEmbOfFin_mem XL rfl _
      obtain ⟨p1, hp1, hx1⟩ := mem_image.mp h1
      obtain ⟨p2, hp2, hx2⟩ := mem_image.mp h2
      have ht1 : p1 0 < t := (mem_filter.mp hp1).2
      have ht2 : p2 0 < t := (mem_filter.mp hp2).2
      linarith
    · linarith
  have hcutR_gt : ∀ r : Fin K, t < cutR r := by
    intro r
    dsimp only [cutR]
    split_ifs with h
    · have h1 : eR ⟨(r.1 + 1) * bR - 1, by omega⟩ ∈ XR := orderEmbOfFin_mem XR rfl _
      have h2 : eR ⟨(r.1 + 1) * bR, h⟩ ∈ XR := orderEmbOfFin_mem XR rfl _
      obtain ⟨p1, hp1, hx1⟩ := mem_image.mp h1
      obtain ⟨p2, hp2, hx2⟩ := mem_image.mp h2
      have ht1 : t < p1 0 := (mem_filter.mp hp1).2
      have ht2 : t < p2 0 := (mem_filter.mp hp2).2
      linarith
    · linarith
  have hrankL : ∀ p ∈ TL, ∃ i : Fin XL.card, eL i = p 0 := by
    intro p hp
    have hx : p 0 ∈ XL := mem_image_of_mem _ hp
    have hmem : p 0 ∈ Set.range eL := by
      rw [range_orderEmbOfFin]; exact hx
    exact hmem
  have hrankR : ∀ p ∈ TR, ∃ i : Fin XR.card, eR i = p 0 := by
    intro p hp
    have hx : p 0 ∈ XR := mem_image_of_mem _ hp
    have hmem : p 0 ∈ Set.range eR := by
      rw [range_orderEmbOfFin]; exact hx
    exact hmem
  let Cpair : Fin K × Fin K → Finset (AffineSubspace ℝ ℝ²) := fun mr =>
    B.filter (fun L =>
      (∃ p ∈ T, p ∈ L ∧ p 0 < cutL mr.1) ∧
      (∃ p ∈ T, p ∈ L ∧ cutL mr.1 < p 0 ∧ p 0 < t) ∧
      (∃ p ∈ T, p ∈ L ∧ t < p 0 ∧ p 0 < cutR mr.2) ∧
      (∃ p ∈ T, p ∈ L ∧ cutR mr.2 < p 0))
  let BbadL := B.filter (fun L =>
    ∃ p1 ∈ TL, ∃ p2 ∈ TL, p1 ∈ L ∧ p2 ∈ L ∧ p1 ≠ p2 ∧
      ∃ i1 i2 : Fin XL.card, eL i1 = p1 0 ∧ eL i2 = p2 0 ∧ i1.1 / bL = i2.1 / bL)
  let BbadR := B.filter (fun L =>
    ∃ p1 ∈ TR, ∃ p2 ∈ TR, p1 ∈ L ∧ p2 ∈ L ∧ p1 ≠ p2 ∧
      ∃ i1 i2 : Fin XR.card, eR i1 = p1 0 ∧ eR i2 = p2 0 ∧ i1.1 / bR = i2.1 / bR)
  have hcover : B ⊆ BbadL ∪ BbadR ∪ Finset.univ.biUnion Cpair := by
    intro L hLB
    by_cases h1 : L ∈ BbadL
    · exact mem_union_left _ (mem_union_left _ h1)
    by_cases h2 : L ∈ BbadR
    · exact mem_union_left _ (mem_union_right _ h2)
    apply mem_union_right
    have hLinfo := hB L hLB
    obtain ⟨p1, hp1, p2, hp2, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < (T.filter fun p => p ∈ L ∧ p 0 < t).card)
    obtain ⟨q1, hq1, q2, hq2, hq12⟩ := Finset.one_lt_card.mp (by omega : 1 < (T.filter fun p => p ∈ L ∧ t < p 0).card)
    have hp1T : p1 ∈ T := (mem_filter.mp hp1).1
    have hp1L : p1 ∈ L := (mem_filter.mp hp1).2.1
    have hp1t : p1 0 < t := (mem_filter.mp hp1).2.2
    have hp2T : p2 ∈ T := (mem_filter.mp hp2).1
    have hp2L : p2 ∈ L := (mem_filter.mp hp2).2.1
    have hp2t : p2 0 < t := (mem_filter.mp hp2).2.2
    have hq1T : q1 ∈ T := (mem_filter.mp hq1).1
    have hq1L : q1 ∈ L := (mem_filter.mp hq1).2.1
    have hq1t : t < q1 0 := (mem_filter.mp hq1).2.2
    have hq2T : q2 ∈ T := (mem_filter.mp hq2).1
    have hq2L : q2 ∈ L := (mem_filter.mp hq2).2.1
    have hq2t : t < q2 0 := (mem_filter.mp hq2).2.2
    obtain ⟨i1, hi1⟩ := hrankL p1 (mem_filter.mpr ⟨hp1T, hp1t⟩)
    obtain ⟨i2, hi2⟩ := hrankL p2 (mem_filter.mpr ⟨hp2T, hp2t⟩)
    obtain ⟨j1, hj1⟩ := hrankR q1 (mem_filter.mpr ⟨hq1T, hq1t⟩)
    obtain ⟨j2, hj2⟩ := hrankR q2 (mem_filter.mpr ⟨hq2T, hq2t⟩)
    have hblockL_ne : i1.1 / bL ≠ i2.1 / bL := by
      intro heq
      exact h1 (mem_filter.mpr ⟨hLB, p1, mem_filter.mpr ⟨hp1T, hp1t⟩, p2, mem_filter.mpr ⟨hp2T, hp2t⟩,
        hp1L, hp2L, hp12, i1, i2, hi1, hi2, heq⟩)
    have hblockR_ne : j1.1 / bR ≠ j2.1 / bR := by
      intro heq
      exact h2 (mem_filter.mpr ⟨hLB, q1, mem_filter.mpr ⟨hq1T, hq1t⟩, q2, mem_filter.mpr ⟨hq2T, hq2t⟩,
        hq1L, hq2L, hq12, j1, j2, hj1, hj2, heq⟩)
    have hm_ex : ∃ m : Fin K, (∃ p ∈ T, p ∈ L ∧ p 0 < cutL m) ∧ (∃ p ∈ T, p ∈ L ∧ cutL m < p 0 ∧ p 0 < t) := by
      have hsep : ∀ (a b : ℝ²) (ia ib : Fin XL.card), a ∈ T → a ∈ L → a 0 < t → b ∈ T → b ∈ L → b 0 < t →
          eL ia = a 0 → eL ib = b 0 → ia.1 / bL < ib.1 / bL →
          ∃ m : Fin K, (∃ p ∈ T, p ∈ L ∧ p 0 < cutL m) ∧ (∃ p ∈ T, p ∈ L ∧ cutL m < p 0 ∧ p 0 < t) := by
        intro a b ia ib haT haL hat hbT hbL hbt hia hib hlt
        let m : Fin K := ⟨ia.1 / bL, div_lt_of_block ia.1 XL.card K hKposN ia.2⟩
        have hmb_lt : (m.1 + 1) * bL < XL.card := by
          have h1 : m.1 + 1 ≤ ib.1 / bL := hlt
          have h2 : (m.1 + 1) * bL ≤ (ib.1 / bL) * bL := Nat.mul_le_mul_right bL h1
          have h3 : (ib.1 / bL) * bL ≤ ib.1 := Nat.div_mul_le_self ib.1 bL
          omega
        have hcut_eq : cutL m = (eL ⟨(m.1 + 1) * bL - 1, by omega⟩ + eL ⟨(m.1 + 1) * bL, hmb_lt⟩) / 2 := by
          simp [cutL, hmb_lt]
        have hia_le : ia.1 ≤ (m.1 + 1) * bL - 1 := by
          have hdiv := Nat.div_add_mod ia.1 bL
          have hmod := Nat.mod_lt ia.1 hbL_pos
          have hlt2 : ia.1 < (m.1 + 1) * bL := by
            change ia.1 < (ia.1 / bL + 1) * bL
            nlinarith
          omega
        have hib_ge : (m.1 + 1) * bL ≤ ib.1 := by
          have h1 : m.1 + 1 ≤ ib.1 / bL := hlt
          have h2 : (m.1 + 1) * bL ≤ (ib.1 / bL) * bL := Nat.mul_le_mul_right bL h1
          exact h2.trans (Nat.div_mul_le_self ib.1 bL)
        have hlt_mid : eL ⟨(m.1 + 1) * bL - 1, by omega⟩ < eL ⟨(m.1 + 1) * bL, hmb_lt⟩ :=
          eL.strictMono (Fin.mk_lt_mk.mpr (by have : 0 < (m.1 + 1) * bL := Nat.mul_pos (Nat.succ_pos _) hbL_pos; omega))
        have ha_le : a 0 ≤ eL ⟨(m.1 + 1) * bL - 1, by omega⟩ := by
          rw [← hia]
          exact eL.monotone (Fin.mk_le_mk.mpr hia_le)
        have hb_ge : eL ⟨(m.1 + 1) * bL, hmb_lt⟩ ≤ b 0 := by
          rw [← hib]
          exact eL.monotone (Fin.mk_le_mk.mpr hib_ge)
        refine ⟨m, ⟨a, haT, haL, by linarith⟩, ⟨b, hbT, hbL, by linarith, hbt⟩⟩
      rcases lt_or_gt_of_ne hblockL_ne with hlt | hgt
      · exact hsep p1 p2 i1 i2 hp1T hp1L hp1t hp2T hp2L hp2t hi1 hi2 hlt
      · exact hsep p2 p1 i2 i1 hp2T hp2L hp2t hp1T hp1L hp1t hi2 hi1 hgt
    have hr_ex : ∃ r : Fin K, (∃ p ∈ T, p ∈ L ∧ t < p 0 ∧ p 0 < cutR r) ∧ (∃ p ∈ T, p ∈ L ∧ cutR r < p 0) := by
      have hsep : ∀ (a b : ℝ²) (ja jb : Fin XR.card), a ∈ T → a ∈ L → t < a 0 → b ∈ T → b ∈ L → t < b 0 →
          eR ja = a 0 → eR jb = b 0 → ja.1 / bR < jb.1 / bR →
          ∃ r : Fin K, (∃ p ∈ T, p ∈ L ∧ t < p 0 ∧ p 0 < cutR r) ∧ (∃ p ∈ T, p ∈ L ∧ cutR r < p 0) := by
        intro a b ja jb haT haL hat hbT hbL hbt hja hjb hlt
        let r : Fin K := ⟨ja.1 / bR, div_lt_of_block ja.1 XR.card K hKposN ja.2⟩
        have hrb_lt : (r.1 + 1) * bR < XR.card := by
          have h1 : r.1 + 1 ≤ jb.1 / bR := hlt
          have h2 : (r.1 + 1) * bR ≤ (jb.1 / bR) * bR := Nat.mul_le_mul_right bR h1
          have h3 : (jb.1 / bR) * bR ≤ jb.1 := Nat.div_mul_le_self jb.1 bR
          omega
        have hcut_eq : cutR r = (eR ⟨(r.1 + 1) * bR - 1, by omega⟩ + eR ⟨(r.1 + 1) * bR, hrb_lt⟩) / 2 := by
          simp [cutR, hrb_lt]
        have hja_le : ja.1 ≤ (r.1 + 1) * bR - 1 := by
          have hdiv := Nat.div_add_mod ja.1 bR
          have hmod := Nat.mod_lt ja.1 hbR_pos
          have hlt2 : ja.1 < (r.1 + 1) * bR := by
            change ja.1 < (ja.1 / bR + 1) * bR
            nlinarith
          omega
        have hjb_ge : (r.1 + 1) * bR ≤ jb.1 := by
          have h1 : r.1 + 1 ≤ jb.1 / bR := hlt
          have h2 : (r.1 + 1) * bR ≤ (jb.1 / bR) * bR := Nat.mul_le_mul_right bR h1
          exact h2.trans (Nat.div_mul_le_self jb.1 bR)
        have hlt_mid : eR ⟨(r.1 + 1) * bR - 1, by omega⟩ < eR ⟨(r.1 + 1) * bR, hrb_lt⟩ :=
          eR.strictMono (Fin.mk_lt_mk.mpr (by have : 0 < (r.1 + 1) * bR := Nat.mul_pos (Nat.succ_pos _) hbR_pos; omega))
        have ha_le : a 0 ≤ eR ⟨(r.1 + 1) * bR - 1, by omega⟩ := by
          rw [← hja]
          exact eR.monotone (Fin.mk_le_mk.mpr hja_le)
        have hb_ge : eR ⟨(r.1 + 1) * bR, hrb_lt⟩ ≤ b 0 := by
          rw [← hjb]
          exact eR.monotone (Fin.mk_le_mk.mpr hjb_ge)
        refine ⟨r, ⟨a, haT, haL, hat, by linarith⟩, ⟨b, hbT, hbL, by linarith⟩⟩
      rcases lt_or_gt_of_ne hblockR_ne with hlt | hgt
      · exact hsep q1 q2 j1 j2 hq1T hq1L hq1t hq2T hq2L hq2t hj1 hj2 hlt
      · exact hsep q2 q1 j2 j1 hq2T hq2L hq2t hq1T hq1L hq1t hj2 hj1 hgt
    obtain ⟨m, hm1, hm2⟩ := hm_ex
    obtain ⟨r, hr1, hr2⟩ := hr_ex
    rw [mem_biUnion]
    exact ⟨(m, r), mem_univ _, mem_filter.mpr ⟨hLB, hm1, hm2, hr1, hr2⟩⟩
  have hbadL_le : BbadL.card ≤ K * bL ^ 2 := by
    let PbadL := (Finset.univ : Finset (Fin K)).biUnion (fun m =>
      let blk := TL.filter (fun p => ∃ i : Fin XL.card, eL i = p 0 ∧ i.1 / bL = m.1)
      (blk ×ˢ blk).image (fun pq => line[ℝ, pq.1, pq.2]))
    have hsub : BbadL ⊆ PbadL := by
      intro L hL
      obtain ⟨hLB, p1, hp1, p2, hp2, hp1L, hp2L, hp12, i1, i2, hi1, hi2, hblk⟩ := mem_filter.mp hL
      rw [mem_biUnion]
      refine ⟨⟨i1.1 / bL, div_lt_of_block i1.1 XL.card K hKposN i1.2⟩, mem_univ _, mem_image.mpr ⟨(p1, p2), ?_, ?_⟩⟩
      · exact mem_product.mpr ⟨mem_filter.mpr ⟨hp1, i1, hi1, rfl⟩, mem_filter.mpr ⟨hp2, i2, hi2, hblk.symm⟩⟩
      · exact line_eq_of_mem_of_ne' (by
          rcases (hB L hLB).1.1 with ⟨u, _, v, _, huv, rfl⟩
          exact ⟨u, v, huv, rfl⟩) hp1L hp2L hp12
    have hblk_le : ∀ m : Fin K,
        (TL.filter (fun p => ∃ i : Fin XL.card, eL i = p 0 ∧ i.1 / bL = m.1)).card ≤ bL := by
      intro m
      let blk := TL.filter (fun p => ∃ i : Fin XL.card, eL i = p 0 ∧ i.1 / bL = m.1)
      have hcard_img : blk.card = (blk.image (fun p => p 0)).card :=
        (card_image_of_injOn (hinj.mono (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1))).symm
      rw [hcard_img]
      have hsub_idx : blk.image (fun p => p 0) ⊆
          (Finset.Ico (m.1 * bL) ((m.1 + 1) * bL)).biUnion (fun j =>
            if hj : j < XL.card then {eL ⟨j, hj⟩} else ∅) := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
        obtain ⟨_, i, hi, hdiv⟩ := mem_filter.mp hp
        rw [mem_biUnion]
        refine ⟨i.1, mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
        · have := Nat.div_mul_le_self i.1 bL; rw [hdiv] at this; exact this
        · have h1 := Nat.div_add_mod i.1 bL
          have h2 := Nat.mod_lt i.1 hbL_pos
          rw [hdiv] at h1; nlinarith
        · simp [i.2, hi]
      calc (blk.image (fun p => p 0)).card
        _ ≤ _ := card_le_card hsub_idx
        _ ≤ ∑ j ∈ Finset.Ico (m.1 * bL) ((m.1 + 1) * bL),
              (if hj : j < XL.card then ({eL ⟨j, hj⟩} : Finset ℝ) else ∅).card := card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.Ico (m.1 * bL) ((m.1 + 1) * bL), 1 := by
            refine sum_le_sum fun j _ => ?_
            split_ifs <;> simp
        _ = bL := by simp [Nat.add_mul]
    calc BbadL.card
      _ ≤ PbadL.card := card_le_card hsub
      _ ≤ ∑ m : Fin K, (((TL.filter (fun p => ∃ i : Fin XL.card, eL i = p 0 ∧ i.1 / bL = m.1)) ×ˢ
            (TL.filter (fun p => ∃ i : Fin XL.card, eL i = p 0 ∧ i.1 / bL = m.1))).image
            (fun pq => line[ℝ, pq.1, pq.2])).card := card_biUnion_le
      _ ≤ ∑ m : Fin K, bL ^ 2 := by
          refine sum_le_sum fun m _ => ?_
          calc _ ≤ _ := card_image_le
            _ = _ := card_product _ _
            _ ≤ bL * bL := Nat.mul_le_mul (hblk_le m) (hblk_le m)
            _ = bL ^ 2 := by ring
      _ = K * bL ^ 2 := by simp
  have hbadR_le : BbadR.card ≤ K * bR ^ 2 := by
    let PbadR := (Finset.univ : Finset (Fin K)).biUnion (fun r =>
      let blk := TR.filter (fun p => ∃ i : Fin XR.card, eR i = p 0 ∧ i.1 / bR = r.1)
      (blk ×ˢ blk).image (fun pq => line[ℝ, pq.1, pq.2]))
    have hsub : BbadR ⊆ PbadR := by
      intro L hL
      obtain ⟨hLB, p1, hp1, p2, hp2, hp1L, hp2L, hp12, i1, i2, hi1, hi2, hblk⟩ := mem_filter.mp hL
      rw [mem_biUnion]
      refine ⟨⟨i1.1 / bR, div_lt_of_block i1.1 XR.card K hKposN i1.2⟩, mem_univ _, mem_image.mpr ⟨(p1, p2), ?_, ?_⟩⟩
      · exact mem_product.mpr ⟨mem_filter.mpr ⟨hp1, i1, hi1, rfl⟩, mem_filter.mpr ⟨hp2, i2, hi2, hblk.symm⟩⟩
      · exact line_eq_of_mem_of_ne' (by
          rcases (hB L hLB).1.1 with ⟨u, _, v, _, huv, rfl⟩
          exact ⟨u, v, huv, rfl⟩) hp1L hp2L hp12
    have hblk_le : ∀ r : Fin K,
        (TR.filter (fun p => ∃ i : Fin XR.card, eR i = p 0 ∧ i.1 / bR = r.1)).card ≤ bR := by
      intro r
      let blk := TR.filter (fun p => ∃ i : Fin XR.card, eR i = p 0 ∧ i.1 / bR = r.1)
      have hcard_img : blk.card = (blk.image (fun p => p 0)).card :=
        (card_image_of_injOn (hinj.mono (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1))).symm
      rw [hcard_img]
      have hsub_idx : blk.image (fun p => p 0) ⊆
          (Finset.Ico (r.1 * bR) ((r.1 + 1) * bR)).biUnion (fun j =>
            if hj : j < XR.card then {eR ⟨j, hj⟩} else ∅) := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
        obtain ⟨_, i, hi, hdiv⟩ := mem_filter.mp hp
        rw [mem_biUnion]
        refine ⟨i.1, mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
        · have := Nat.div_mul_le_self i.1 bR; rw [hdiv] at this; exact this
        · have h1 := Nat.div_add_mod i.1 bR
          have h2 := Nat.mod_lt i.1 hbR_pos
          rw [hdiv] at h1; nlinarith
        · simp [i.2, hi]
      calc (blk.image (fun p => p 0)).card
        _ ≤ _ := card_le_card hsub_idx
        _ ≤ ∑ j ∈ Finset.Ico (r.1 * bR) ((r.1 + 1) * bR),
              (if hj : j < XR.card then ({eR ⟨j, hj⟩} : Finset ℝ) else ∅).card := card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.Ico (r.1 * bR) ((r.1 + 1) * bR), 1 := by
            refine sum_le_sum fun j _ => ?_
            split_ifs <;> simp
        _ = bR := by simp [Nat.add_mul]
    calc BbadR.card
      _ ≤ PbadR.card := card_le_card hsub
      _ ≤ ∑ r : Fin K, (((TR.filter (fun p => ∃ i : Fin XR.card, eR i = p 0 ∧ i.1 / bR = r.1)) ×ˢ
            (TR.filter (fun p => ∃ i : Fin XR.card, eR i = p 0 ∧ i.1 / bR = r.1))).image
            (fun pq => line[ℝ, pq.1, pq.2])).card := card_biUnion_le
      _ ≤ ∑ r : Fin K, bR ^ 2 := by
          refine sum_le_sum fun r _ => ?_
          calc _ ≤ _ := card_image_le
            _ = _ := card_product _ _
            _ ≤ bR * bR := Nat.mul_le_mul (hblk_le r) (hblk_le r)
            _ = bR ^ 2 := by ring
      _ = K * bR ^ 2 := by simp
  have hL_real : (BbadL.card : ℝ) ≤ (δ / 4) * (n : ℝ) ^ 2 :=
    (Nat.cast_le.mpr hbadL_le).trans (bad_block_bound δ hδ K n bL hKpos hKbound hT
      (Nat.add_le_add_right (Nat.div_le_div_right hXL_le) 1))
  have hR_real : (BbadR.card : ℝ) ≤ (δ / 4) * (n : ℝ) ^ 2 :=
    (Nat.cast_le.mpr hbadR_le).trans (bad_block_bound δ hδ K n bR hKpos hKbound hT
      (Nat.add_le_add_right (Nat.div_le_div_right hXR_le) 1))
  have hsum_ge : (δ / 2) * (n : ℝ) ^ 2 ≤ ∑ mr : Fin K × Fin K, ((Cpair mr).card : ℝ) := by
    have hcov : B.card ≤ BbadL.card + BbadR.card + ∑ mr : Fin K × Fin K, (Cpair mr).card := by
      calc B.card
        _ ≤ (BbadL ∪ BbadR ∪ Finset.univ.biUnion Cpair).card := card_le_card hcover
        _ ≤ (BbadL ∪ BbadR).card + (Finset.univ.biUnion Cpair).card := card_union_le _ _
        _ ≤ (BbadL.card + BbadR.card) + ∑ mr : Fin K × Fin K, (Cpair mr).card :=
            Nat.add_le_add (card_union_le _ _) card_biUnion_le
    have hcovR : (B.card : ℝ) ≤ (BbadL.card : ℝ) + (BbadR.card : ℝ) + ∑ mr : Fin K × Fin K, ((Cpair mr).card : ℝ) := by
      exact_mod_cast hcov
    linarith
  have hex : ∃ mr : Fin K × Fin K, δ / (2 * (K : ℝ) ^ 2) * (n : ℝ) ^ 2 ≤ ((Cpair mr).card : ℝ) := by
    by_contra! hlt
    have hne : (Finset.univ : Finset (Fin K × Fin K)).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), mem_univ _⟩
    have hsum_lt : ∑ mr : Fin K × Fin K, ((Cpair mr).card : ℝ) <
        ∑ _mr : Fin K × Fin K, (δ / (2 * (K : ℝ) ^ 2) * (n : ℝ) ^ 2) :=
      Finset.sum_lt_sum_of_nonempty hne (fun mr _ => hlt mr)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
    have hsimp : ((K * K : ℕ) : ℝ) * (δ / (2 * (K : ℝ) ^ 2) * (n : ℝ) ^ 2) = (δ / 2) * (n : ℝ) ^ 2 := by
      push_cast
      field_simp [hKpos.ne']
    linarith
  obtain ⟨mr, hmr⟩ := hex
  refine ⟨cutL mr.1, cutR mr.2, hcutL_lt mr.1, hcutR_gt mr.2, Cpair mr, hmr, ?_⟩
  intro L hL
  obtain ⟨hLB, h1, h2, h3, h4⟩ := mem_filter.mp hL
  exact ⟨(hB L hLB).1, h1, h2, h3, h4⟩
