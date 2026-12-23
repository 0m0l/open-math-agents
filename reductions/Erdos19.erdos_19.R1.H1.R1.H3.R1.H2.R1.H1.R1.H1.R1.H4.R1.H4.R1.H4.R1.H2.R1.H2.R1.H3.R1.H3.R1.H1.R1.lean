import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-!
# Reduction `H1.R1` for `Erdos19` (`n = 13`, `n_4 = 1`, `|L_3| = 13`, `|T| = 12`)

Closes isolated triples and exports the shared `E19H1Engine` lemmas (geometric hit lemmas
and special-case closures `close_4_d1_u32_n6`, `close_c1_E1`, `close_c1_E2`), splitting `H1` into:
- `H1`: Case 1 (`∃ cstar, Disjoint b₁ (S cstar)`, no isolated triple).
- `H2`: Case 2' (`∀ c, (b₁ ∩ S c).Nonempty`, no isolated triple).
-/

open Finset
open E19H3Bal6Engine

namespace E19H1Engine

/-- Linearity bound: two color classes `S_{c₁}` and `S_{c₂}` (each a union of `k₁, k₂` triples)
intersect in at most `k₁ * k₂` points. -/
lemma card_inter_color_classes_le (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (T : Finset (Finset (Fin 13))) (hTL : T ⊆ L)
    (C1 C2 : Finset (Finset (Fin 13))) (hC1 : C1 ⊆ T) (hC2 : C2 ⊆ T)
    (hdisj : Disjoint C1 C2) :
    (C1.biUnion id ∩ C2.biUnion id).card ≤ C1.card * C2.card := by
  have hsub : C1.biUnion id ∩ C2.biUnion id ⊆ (C1 ×ˢ C2).biUnion fun p => p.1 ∩ p.2 := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := mem_inter.mp hv
    obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hv1
    obtain ⟨B, hB, hvB⟩ := mem_biUnion.mp hv2
    exact mem_biUnion.mpr ⟨(A, B), mem_product.mpr ⟨hA, hB⟩, mem_inter.mpr ⟨hvA, hvB⟩⟩
  calc (C1.biUnion id ∩ C2.biUnion id).card
      ≤ ((C1 ×ˢ C2).biUnion fun p => p.1 ∩ p.2).card := card_le_card hsub
    _ ≤ ∑ p ∈ C1 ×ˢ C2, (p.1 ∩ p.2).card := card_biUnion_le
    _ ≤ ∑ _p ∈ C1 ×ˢ C2, 1 := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hp1, hp2⟩ := mem_product.mp hp
        have hne : p.1 ≠ p.2 := fun h => disjoint_left.mp hdisj hp1 (h ▸ hp2)
        exact hlin p.1 (hTL (hC1 hp1)) p.2 (hTL (hC2 hp2)) hne
    _ = C1.card * C2.card := by rw [sum_const, smul_eq_mul, mul_one, card_product]

/-- Linearity bound: `b₁` meets a color class `C` of triples in at most `C.card` points. -/
lemma card_b1_inter_color_class_le (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L)
    (C : Finset (Finset (Fin 13))) (hCL : C ⊆ L) (hb₁not : b₁ ∉ C) :
    (b₁ ∩ C.biUnion id).card ≤ C.card := by
  have hsub : b₁ ∩ C.biUnion id ⊆ C.biUnion fun A => b₁ ∩ A := by
    intro v hv
    obtain ⟨hvb, hvC⟩ := mem_inter.mp hv
    obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvC
    exact mem_biUnion.mpr ⟨A, hA, mem_inter.mpr ⟨hvb, hvA⟩⟩
  calc (b₁ ∩ C.biUnion id).card
      ≤ (C.biUnion fun A => b₁ ∩ A).card := card_le_card hsub
    _ ≤ ∑ A ∈ C, (b₁ ∩ A).card := card_biUnion_le
    _ ≤ ∑ _A ∈ C, 1 := by
        refine sum_le_sum fun A hA => hlin b₁ hb₁L A (hCL hA) (fun h => hb₁not (h ▸ hA))
    _ = C.card := by rw [sum_const, smul_eq_mul, mul_one]

/-- Degree sum identity for `L3 = {b ∈ L | 3 ≤ b.card}` when `b₁` is the unique 4-block:
`∑ v : Fin 13, (4 - d3 v) = 48 - 3 * T.card` (for `d3 v ≤ 4`, `T = L3.erase b₁`). -/
lemma sum_deficit_n4_one (L : Finset (Finset (Fin 13)))
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hΔ : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4) :
    ∑ v : Fin 13, (4 - ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card) =
      48 - 3 * ((L.filter fun b => 3 ≤ b.card).erase b₁).card := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let T := L3.erase b₁
  have hb₁3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
  have hsum_deg : ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card = 4 + 3 * T.card := by
    have h1 : ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card = ∑ b ∈ L3, b.card := by
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [← card_filter, filter_mem_eq_inter, univ_inter]
    rw [h1, ← add_sum_erase L3 (fun b => b.card) hb₁3, hb₁4]
    have hT3 : ∑ b ∈ T, b.card = ∑ _b ∈ T, 3 := by
      refine sum_congr rfl fun b hb => ?_
      obtain ⟨hne, hbL3⟩ := mem_erase.mp hb
      obtain ⟨hbL, h3⟩ := mem_filter.mp hbL3
      have hle := hb3 b hbL hne
      omega
    rw [hT3, sum_const, smul_eq_mul, mul_comm]
  have h52 : ∑ v : Fin 13, (4 - (L3.filter fun b => v ∈ b).card) +
      ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card = 52 := by
    rw [← sum_add_distrib]
    have h4 : ∀ v : Fin 13, (4 - (L3.filter fun b => v ∈ b).card) +
        (L3.filter fun b => v ∈ b).card = 4 := fun v => Nat.sub_add_cancel (hΔ v)
    simp_rw [h4, sum_const, card_univ, Fintype.card_fin]; decide
  change ∑ v : Fin 13, (4 - (L3.filter fun b => v ∈ b).card) = 48 - 3 * T.card
  omega

/-- Each color class `S c` has size `3 * |{A ∈ T | c3 A = c}|` (since triples in the same color are pairwise disjoint). -/
lemma card_color_class (L T : Finset (Finset (Fin 13)))
    (b₁ : Finset (Fin 13)) (hT : T = (L.filter fun b => 3 ≤ b.card).erase b₁)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 6) :
    ((univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1).card =
      3 * (univ.filter fun A : ↑T => c3 A = c).card := by
  have hpw : ((univ.filter fun A : ↑T => c3 A = c) : Set ↑T).PairwiseDisjoint (fun A : ↑T => A.1) := by
    intro A hA B hB hne
    rw [Function.onFun, Finset.disjoint_iff_inter_eq_empty]
    by_contra hne'
    have h1 := (mem_filter.mp hA).2
    have h2 := (mem_filter.mp hB).2
    exact hc3 A B hne (nonempty_iff_ne_empty.mpr hne') (h1.trans h2.symm)
  rw [card_biUnion hpw]
  have h3 : ∀ A ∈ univ.filter (fun A : ↑T => c3 A = c), A.1.card = 3 := by
    intro A _
    have hA2 : A.1 ∈ (L.filter fun b => 3 ≤ b.card).erase b₁ := hT ▸ A.2
    obtain ⟨hne, hAL3⟩ := mem_erase.mp hA2
    obtain ⟨hAL, hge⟩ := mem_filter.mp hAL3
    have hle := hb3 A.1 hAL hne
    omega
  rw [sum_congr rfl h3, sum_const, smul_eq_mul, mul_comm]

/-- A vertex `v ∉ b₁` with `d_3(v) = 1` (unique triple `t` of color `c0`) has a free color `c ≠ c0`
with `hit(v, c) ≥ 1`, UNLESS `t` is either an isolated triple (`∀ w ∈ t, d_3 w = 1`) or a
`b₁`-pinned triple (`∃ y ∈ t, y ≠ v ∧ y ∉ b₁ ∧ d_3 y = 1 ∧ ∃ x ∈ t, x ∈ b₁ ∧ d_3 x = 2`). -/
lemma hit_exists_of_d3_1 (L T : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hT : T = (L.filter fun b => 3 ≤ b.card).erase b₁)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hno_iso : ∀ t ∈ T, ∃ w ∈ t, 2 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => w ∈ b).card)
    (v : Fin 13) (hvb : v ∉ b₁)
    (hv1 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1)
    (t : ↑T) (hvt : v ∈ t.1) :
    (∃ c : Fin 6, c ≠ c3 t ∧
      1 ≤ (((univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1).filter
        fun u => ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v ∈ B ∧ u ∈ B).card) ∨
    (∃ y ∈ t.1, y ≠ v ∧ y ∉ b₁ ∧ ((L.filter fun b => 3 ≤ b.card).filter fun b => y ∈ b).card = 1 ∧
     ∃ x ∈ t.1, x ∈ b₁ ∧ ((L.filter fun b => 3 ≤ b.card).filter fun b => x ∈ b).card = 2) := by
  let L3 := L.filter fun b => 3 ≤ b.card
  have htT' : t.1 ∈ L3.erase b₁ := hT ▸ t.2
  have ht3 : t.1.card = 3 := by
    obtain ⟨hne, hL3⟩ := mem_erase.mp htT'
    obtain ⟨hL, hge⟩ := mem_filter.mp hL3
    have hle := hb3 t.1 hL hne; omega
  have htL3 : t.1 ∈ L3 := (mem_erase.mp htT').2
  have ht_rem2 : (t.1.erase v).card = 2 := by rw [card_erase_of_mem hvt, ht3]
  obtain ⟨a, b, hab, htab⟩ := card_eq_two.mp ht_rem2
  have ha_t : a ∈ t.1 := (mem_erase.mp (htab ▸ mem_insert_self a {b})).2
  have hb_t : b ∈ t.1 := (mem_erase.mp (htab ▸ mem_insert_of_mem (mem_singleton_self b))).2
  have hav : a ≠ v := (mem_erase.mp (htab ▸ mem_insert_self a {b})).1
  have hbv : b ≠ v := (mem_erase.mp (htab ▸ mem_insert_of_mem (mem_singleton_self b))).1
  have hit_of_other : ∀ w ∈ t.1, (∃ B ∈ T, B ≠ t.1 ∧ w ∈ B) →
      ∃ c : Fin 6, c ≠ c3 t ∧
        1 ≤ (((univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1).filter
          fun u => ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v ∈ B ∧ u ∈ B).card := by
    rintro w hwt ⟨B, hBT, hBne, hwB⟩
    let B' : ↑T := ⟨B, hBT⟩
    have hcne : c3 B' ≠ c3 t := hc3 B' t (fun h => hBne (congrArg Subtype.val h)) ⟨w, mem_inter.mpr ⟨hwB, hwt⟩⟩
    refine ⟨c3 B', hcne, ?_⟩
    rw [Finset.one_le_card]
    refine ⟨w, ?_⟩
    simp only [mem_filter]
    exact ⟨mem_biUnion.mpr ⟨B', mem_filter.mpr ⟨mem_univ B', rfl⟩, hwB⟩, t.1, mem_filter.mp htL3, hvt, hwt⟩
  by_cases ha_other : ∃ B ∈ T, B ≠ t.1 ∧ a ∈ B
  · exact Or.inl (hit_of_other a ha_t ha_other)
  by_cases hb_other : ∃ B ∈ T, B ≠ t.1 ∧ b ∈ B
  · exact Or.inl (hit_of_other b hb_t hb_other)
  have hd_le : ∀ w ∈ t.1, ¬ (∃ B ∈ T, B ≠ t.1 ∧ w ∈ B) →
      (L3.filter fun B => w ∈ B).card = 1 + (if w ∈ b₁ then 1 else 0) := by
    intro w hwt hno
    have hsub : L3.filter (fun B => w ∈ B) = if w ∈ b₁ then {t.1, b₁} else {t.1} := by
      ext B; split_ifs with hwb
      · simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hBL3, hwB⟩
          by_cases hBb : B = b₁
          · exact Or.inr hBb
          · by_cases hBt : B = t.1
            · exact Or.inl hBt
            · exfalso; exact hno ⟨B, hT.symm ▸ mem_erase.mpr ⟨hBb, hBL3⟩, hBt, hwB⟩
        · rintro (rfl | rfl)
          · exact ⟨htL3, hwt⟩
          · exact ⟨mem_filter.mpr ⟨hb₁L, by omega⟩, hwb⟩
      · simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hBL3, hwB⟩
          have hBb : B ≠ b₁ := fun h => hwb (h ▸ hwB)
          by_contra hBt; exact hno ⟨B, hT.symm ▸ mem_erase.mpr ⟨hBb, hBL3⟩, hBt, hwB⟩
        · rintro rfl; exact ⟨htL3, hwt⟩
    rw [hsub]; split_ifs with hwb
    · rw [card_pair (mem_erase.mp htT').1]
    · rw [card_singleton]
  have hda := hd_le a ha_t ha_other
  have hdb := hd_le b hb_t hb_other
  obtain ⟨w, hwt, hw2⟩ := hno_iso t.1 t.2
  have hw_ab : w = a ∨ w = b := by
    have hne : w ≠ v := fun h => by subst h; omega
    have hmem : w ∈ t.1.erase v := mem_erase.mpr ⟨hne, hwt⟩
    rw [htab] at hmem
    rcases mem_insert.mp hmem with rfl | hmem'
    · exact Or.inl rfl
    · exact Or.inr (mem_singleton.mp hmem')
  have hnot_both : ¬ (a ∈ b₁ ∧ b ∈ b₁) := by
    rintro ⟨hab1, hbb1⟩
    have hsub : ({a, b} : Finset (Fin 13)) ⊆ t.1 ∩ b₁ := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz'
      · exact mem_inter.mpr ⟨ha_t, hab1⟩
      · exact (mem_singleton.mp hz') ▸ mem_inter.mpr ⟨hb_t, hbb1⟩
    have hle := (card_le_card hsub).trans (hlin t.1 (mem_filter.mp htL3).1 b₁ hb₁L (mem_erase.mp htT').1)
    rw [card_pair hab] at hle; omega
  rcases hw_ab with hwa | hwb
  · subst hwa
    have hw2' : 2 ≤ (L3.filter fun B => w ∈ B).card := hw2
    have hab1 : w ∈ b₁ := by by_contra h; rw [if_neg h] at hda; omega
    have hbb1 : b ∉ b₁ := fun h => hnot_both ⟨hab1, h⟩
    rw [if_pos hab1] at hda; rw [if_neg hbb1] at hdb
    exact Or.inr ⟨b, hb_t, hbv, hbb1, hdb, w, ha_t, hab1, hda⟩
  · subst hwb
    have hw2' : 2 ≤ (L3.filter fun B => w ∈ B).card := hw2
    have hbb1 : w ∈ b₁ := by by_contra h; rw [if_neg h] at hdb; omega
    have hab1 : a ∉ b₁ := fun h => hnot_both ⟨h, hbb1⟩
    rw [if_neg hab1] at hda; rw [if_pos hbb1] at hdb
    exact Or.inr ⟨a, ha_t, hav, hab1, hda, w, hb_t, hbb1, hdb⟩

/-- A vertex `v ∉ b₁` lying in two triples `t₁, t₂ ∈ T` of colors `c₁ ≠ c₂` (each color having
2 triples) has a hit in some color `c ∉ {c₁, c₂}` whenever color `c₁` has no `d_T = 1` vertex. -/
lemma hit_exists_of_d3_2 (L T : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ : Finset (Fin 13)) (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hT : T = (L.filter fun b => 3 ≤ b.card).erase b₁)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hcol2 : ∀ c : Fin 6, (univ.filter fun A : ↑T => c3 A = c).card = 2)
    (v : Fin 13) (t₁ t₂ : ↑T) (hvt₁ : v ∈ t₁.1) (hvt₂ : v ∈ t₂.1) (hne : t₁ ≠ t₂)
    (hno_dt1 : ∀ w ∈ t₁.1, 2 ≤ (T.filter fun B => w ∈ B).card) :
    ∃ c : Fin 6, c ≠ c3 t₁ ∧ c ≠ c3 t₂ ∧
      1 ≤ (((univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1).filter
        fun u => ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v ∈ B ∧ u ∈ B).card := by
  let L3 := L.filter fun b => 3 ≤ b.card
  have hc12 : c3 t₁ ≠ c3 t₂ := hc3 t₁ t₂ hne ⟨v, mem_inter.mpr ⟨hvt₁, hvt₂⟩⟩
  have ht₁T' : t₁.1 ∈ L3.erase b₁ := hT ▸ t₁.2
  have ht₁L3 : t₁.1 ∈ L3 := (mem_erase.mp ht₁T').2
  have ht₁3 : t₁.1.card = 3 := by
    obtain ⟨hne1, hL3⟩ := mem_erase.mp ht₁T'
    obtain ⟨hL, hge⟩ := mem_filter.mp hL3
    have hle := hb3 t₁.1 hL hne1; omega
  have ht₁_rem2 : (t₁.1.erase v).card = 2 := by rw [card_erase_of_mem hvt₁, ht₁3]
  obtain ⟨a, b, hab, htab⟩ := card_eq_two.mp ht₁_rem2
  have ha_t : a ∈ t₁.1 := (mem_erase.mp (htab ▸ mem_insert_self a {b})).2
  have hb_t : b ∈ t₁.1 := (mem_erase.mp (htab ▸ mem_insert_of_mem (mem_singleton_self b))).2
  have hav : a ≠ v := (mem_erase.mp (htab ▸ mem_insert_self a {b})).1
  have hbv : b ≠ v := (mem_erase.mp (htab ▸ mem_insert_of_mem (mem_singleton_self b))).1
  let S2 := (univ.filter fun A : ↑T => c3 A = c3 t₂).biUnion fun A => A.1
  -- Neither a nor b lies in t₂.1 (linearity with v ∈ t₁ ∩ t₂), and at most 1 lies in the other triple of c3 t₂!
  have hnot_in_t2 : ∀ w ∈ t₁.1, w ≠ v → w ∉ t₂.1 := by
    intro w hwt hwv hwt2
    have hsub : ({v, w} : Finset (Fin 13)) ⊆ t₁.1 ∩ t₂.1 := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz'
      · exact mem_inter.mpr ⟨hvt₁, hvt₂⟩
      · exact (mem_singleton.mp hz') ▸ mem_inter.mpr ⟨hwt, hwt2⟩
    have hne' : t₁.1 ≠ t₂.1 := fun h => hne (Subtype.ext h)
    have ht₂T' : t₂.1 ∈ L3.erase b₁ := hT ▸ t₂.2
    have ht₂L : t₂.1 ∈ L := (mem_filter.mp (mem_erase.mp ht₂T').2).1
    have hle := (card_le_card hsub).trans (hlin t₁.1 (mem_filter.mp ht₁L3).1 t₂.1 ht₂L hne')
    rw [card_pair hwv.symm] at hle; omega
  have hex_not_S2 : ∃ w ∈ t₁.1, w ≠ v ∧ w ∉ S2 := by
    by_contra hall
    push Not at hall
    have haS2 := hall a ha_t hav
    have hbS2 := hall b hb_t hbv
    obtain ⟨A1, hA1f, haA1⟩ := mem_biUnion.mp haS2
    obtain ⟨A2, hA2f, hbA2⟩ := mem_biUnion.mp hbS2
    have hA1ne : A1 ≠ t₂ := fun h => hnot_in_t2 a ha_t hav (h ▸ haA1)
    have hA2ne : A2 ≠ t₂ := fun h => hnot_in_t2 b hb_t hbv (h ▸ hbA2)
    have hA1eqA2 : A1 = A2 := by
      have hcard := hcol2 (c3 t₂)
      have hmem2 : t₂ ∈ univ.filter fun A : ↑T => c3 A = c3 t₂ := mem_filter.mpr ⟨mem_univ _, rfl⟩
      have her : ((univ.filter fun A : ↑T => c3 A = c3 t₂).erase t₂).card = 1 := by
        rw [card_erase_of_mem hmem2, hcard]
      obtain ⟨X, hX⟩ := card_eq_one.mp her
      have h1 : A1 = X := mem_singleton.mp (hX ▸ mem_erase.mpr ⟨hA1ne, hA1f⟩)
      have h2 : A2 = X := mem_singleton.mp (hX ▸ mem_erase.mpr ⟨hA2ne, hA2f⟩)
      exact h1.trans h2.symm
    subst hA1eqA2
    have hsub : ({a, b} : Finset (Fin 13)) ⊆ t₁.1 ∩ A1.1 := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz'
      · exact mem_inter.mpr ⟨ha_t, haA1⟩
      · exact (mem_singleton.mp hz') ▸ mem_inter.mpr ⟨hb_t, hbA2⟩
    have hA1net1 : t₁.1 ≠ A1.1 := fun h => by
      have : t₁ = A1 := Subtype.ext h
      exact hc12 (this ▸ (mem_filter.mp hA1f).2)
    have hA1T' : A1.1 ∈ L3.erase b₁ := hT ▸ A1.2
    have hA1L : A1.1 ∈ L := (mem_filter.mp (mem_erase.mp hA1T').2).1
    have hle := (card_le_card hsub).trans (hlin t₁.1 (mem_filter.mp ht₁L3).1 A1.1 hA1L hA1net1)
    rw [card_pair hab] at hle; omega
  obtain ⟨w, hwt, _, hwS2⟩ := hex_not_S2
  have hge2 := hno_dt1 w hwt
  have hmem_t1 : t₁.1 ∈ T.filter fun B => w ∈ B := mem_filter.mpr ⟨t₁.2, hwt⟩
  have hpos : 0 < ((T.filter fun B => w ∈ B).erase t₁.1).card := by
    rw [card_erase_of_mem hmem_t1]; omega
  obtain ⟨B, hB⟩ := card_pos.mp hpos
  obtain ⟨hBne, hBf⟩ := mem_erase.mp hB
  obtain ⟨hBT, hwB⟩ := mem_filter.mp hBf
  let B' : ↑T := ⟨B, hBT⟩
  have hcne1 : c3 B' ≠ c3 t₁ := hc3 B' t₁ (fun h => hBne (congrArg Subtype.val h)) ⟨w, mem_inter.mpr ⟨hwB, hwt⟩⟩
  have hcne2 : c3 B' ≠ c3 t₂ := fun h => hwS2 (mem_biUnion.mpr ⟨B', mem_filter.mpr ⟨mem_univ _, h⟩, hwB⟩)
  refine ⟨c3 B', hcne1, hcne2, ?_⟩
  rw [Finset.one_le_card]
  refine ⟨w, ?_⟩
  simp only [mem_filter]
  exact ⟨mem_biUnion.mpr ⟨B', mem_filter.mpr ⟨mem_univ _, rfl⟩, hwB⟩, t₁.1, mem_filter.mp ht₁L3, hvt₁, hwt⟩

/-- If `U ⊆ S c_a ∩ S c_b` has size `4` (`c_a ≠ c_b`, each with 2 triples) and `q ∈ S c_a \ U`
has `3 ≤ d_T(q)`, then there exist `u₁ ≠ u₂ ∈ U` and `c₁ ≠ c₂` both outside `{c_a, c_b}`
such that both `u₁, u₂` get `hit ≥ 1` in both `c₁` and `c₂`. -/
lemma hit_2x2_of_4_shared (L T : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ : Finset (Fin 13))
    (hT : T = (L.filter fun b => 3 ≤ b.card).erase b₁)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hcol2 : ∀ c : Fin 6, (univ.filter fun A : ↑T => c3 A = c).card = 2)
    (c_a c_b : Fin 6) (hcab : c_a ≠ c_b)
    (U : Finset (Fin 13)) (hU4 : U.card = 4)
    (hUa : U ⊆ (univ.filter fun A : ↑T => c3 A = c_a).biUnion fun A => A.1)
    (hUb : U ⊆ (univ.filter fun A : ↑T => c3 A = c_b).biUnion fun A => A.1)
    (q : Fin 13) (hqa : q ∈ (univ.filter fun A : ↑T => c3 A = c_a).biUnion fun A => A.1)
    (hqU : q ∉ U) (hq3 : 3 ≤ (T.filter fun B => q ∈ B).card) :
    ∃ u₁ ∈ U, ∃ u₂ ∈ U, u₁ ≠ u₂ ∧ ∃ c₁ c₂ : Fin 6, c₁ ≠ c₂ ∧ c₁ ≠ c_a ∧ c₁ ≠ c_b ∧
      c₂ ≠ c_a ∧ c₂ ≠ c_b ∧
      (∀ u ∈ ({u₁, u₂} : Finset (Fin 13)), ∀ c ∈ ({c₁, c₂} : Finset (Fin 6)),
        1 ≤ (((univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1).filter
          fun w => ∃ B ∈ L.filter (fun b => 3 ≤ b.card), u ∈ B ∧ w ∈ B).card) := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let Sa := (univ.filter fun A : ↑T => c3 A = c_a).biUnion fun A => A.1
  let Sb := (univ.filter fun A : ↑T => c3 A = c_b).biUnion fun A => A.1
  obtain ⟨t1, t2, ht12, hCa⟩ := card_eq_two.mp (hcol2 c_a)
  have ht1m : t1 ∈ univ.filter fun A : ↑T => c3 A = c_a := hCa.symm ▸ mem_insert_self t1 {t2}
  have ht2m : t2 ∈ univ.filter fun A : ↑T => c3 A = c_a := hCa.symm ▸ mem_insert_of_mem (mem_singleton_self t2)
  have ht1c : c3 t1 = c_a := (mem_filter.mp ht1m).2
  have ht2c : c3 t2 = c_a := (mem_filter.mp ht2m).2
  -- Each triple of c_a meets Sb in at most 2 points!
  have hle2 : ∀ A : ↑T, c3 A = c_a → (A.1 ∩ Sb).card ≤ 2 := by
    intro A hAc
    have hsub : A.1 ∩ Sb ⊆ (univ.filter fun B : ↑T => c3 B = c_b).biUnion fun B => A.1 ∩ B.1 := by
      intro x hx
      obtain ⟨hxA, hxSb⟩ := mem_inter.mp hx
      obtain ⟨B, hBf, hxB⟩ := mem_biUnion.mp hxSb
      exact mem_biUnion.mpr ⟨B, hBf, mem_inter.mpr ⟨hxA, hxB⟩⟩
    calc (A.1 ∩ Sb).card
        ≤ ((univ.filter fun B : ↑T => c3 B = c_b).biUnion fun B => A.1 ∩ B.1).card := card_le_card hsub
      _ ≤ ∑ B ∈ univ.filter (fun B : ↑T => c3 B = c_b), (A.1 ∩ B.1).card := card_biUnion_le
      _ ≤ ∑ _B ∈ univ.filter (fun B : ↑T => c3 B = c_b), 1 := by
          refine sum_le_sum fun B hBf => ?_
          have hBc : c3 B = c_b := (mem_filter.mp hBf).2
          have hne : A.1 ≠ B.1 := fun h => hcab (hAc.symm.trans ((congrArg c3 (Subtype.ext h)).trans hBc))
          have hAT' : A.1 ∈ L3.erase b₁ := hT ▸ A.2
          have hBT' : B.1 ∈ L3.erase b₁ := hT ▸ B.2
          have hAL : A.1 ∈ L := (mem_filter.mp (mem_erase.mp hAT').2).1
          have hBL : B.1 ∈ L := (mem_filter.mp (mem_erase.mp hBT').2).1
          exact hlin A.1 hAL B.1 hBL hne
      _ = 2 := by rw [sum_const, smul_eq_mul, mul_one, hcol2 c_b]
  -- Sa ∩ Sb has size ≤ 4 and U ⊆ Sa ∩ Sb has size 4, so U = Sa ∩ Sb!
  have hSaSb_le4 : (Sa ∩ Sb).card ≤ 4 := by
    have hsub : Sa ∩ Sb ⊆ (t1.1 ∩ Sb) ∪ (t2.1 ∩ Sb) := by
      intro x hx
      obtain ⟨hxSa, hxSb⟩ := mem_inter.mp hx
      obtain ⟨A, hAf, hxA⟩ := mem_biUnion.mp hxSa
      rw [hCa] at hAf
      rcases mem_insert.mp hAf with rfl | hAf'
      · exact mem_union_left _ (mem_inter.mpr ⟨hxA, hxSb⟩)
      · rw [mem_singleton.mp hAf'] at hxA
        exact mem_union_right _ (mem_inter.mpr ⟨hxA, hxSb⟩)
    calc (Sa ∩ Sb).card ≤ ((t1.1 ∩ Sb) ∪ (t2.1 ∩ Sb)).card := card_le_card hsub
      _ ≤ (t1.1 ∩ Sb).card + (t2.1 ∩ Sb).card := card_union_le _ _
      _ ≤ 2 + 2 := Nat.add_le_add (hle2 t1 ht1c) (hle2 t2 ht2c)
  have hU_eq : U = Sa ∩ Sb := eq_of_subset_of_card_le (subset_inter hUa hUb) (by omega)
  have hq_not_Sb : q ∉ Sb := fun h => hqU (hU_eq ▸ mem_inter.mpr ⟨hqa, h⟩)
  -- Also |t1 ∩ U| = 2 and |t2 ∩ U| = 2!
  have ht1U : (t1.1 ∩ U).card = 2 := by
    have h1 : (t1.1 ∩ U).card ≤ 2 := (card_le_card (inter_subset_inter Subset.rfl hUb)).trans (hle2 t1 ht1c)
    have h2 : (t2.1 ∩ U).card ≤ 2 := (card_le_card (inter_subset_inter Subset.rfl hUb)).trans (hle2 t2 ht2c)
    have hsub : U ⊆ (t1.1 ∩ U) ∪ (t2.1 ∩ U) := fun x hx => by
      obtain ⟨A, hAf, hxA⟩ := mem_biUnion.mp (hUa hx)
      rw [hCa] at hAf
      rcases mem_insert.mp hAf with rfl | hAf'
      · exact mem_union_left _ (mem_inter.mpr ⟨hxA, hx⟩)
      · rw [mem_singleton.mp hAf'] at hxA; exact mem_union_right _ (mem_inter.mpr ⟨hxA, hx⟩)
    have := (card_le_card hsub).trans (card_union_le _ _); omega
  have ht2U : (t2.1 ∩ U).card = 2 := by
    have h1 : (t1.1 ∩ U).card ≤ 2 := (card_le_card (inter_subset_inter Subset.rfl hUb)).trans (hle2 t1 ht1c)
    have h2 : (t2.1 ∩ U).card ≤ 2 := (card_le_card (inter_subset_inter Subset.rfl hUb)).trans (hle2 t2 ht2c)
    have hsub : U ⊆ (t1.1 ∩ U) ∪ (t2.1 ∩ U) := fun x hx => by
      obtain ⟨A, hAf, hxA⟩ := mem_biUnion.mp (hUa hx)
      rw [hCa] at hAf
      rcases mem_insert.mp hAf with rfl | hAf'
      · exact mem_union_left _ (mem_inter.mpr ⟨hxA, hx⟩)
      · rw [mem_singleton.mp hAf'] at hxA; exact mem_union_right _ (mem_inter.mpr ⟨hxA, hx⟩)
    have := (card_le_card hsub).trans (card_union_le _ _); omega
  -- Find q's triple tq ∈ {t1, t2}
  obtain ⟨tq, htqf, hqtq⟩ := mem_biUnion.mp hqa
  have htqc : c3 tq = c_a := (mem_filter.mp htqf).2
  have htqU : (tq.1 ∩ U).card = 2 := by
    rw [hCa] at htqf
    rcases mem_insert.mp htqf with rfl | h'
    · exact ht1U
    · rw [mem_singleton.mp h']; exact ht2U
  obtain ⟨u1, u2, hu12, hu12_eq⟩ := card_eq_two.mp htqU
  have hu1_in : u1 ∈ tq.1 ∧ u1 ∈ U := mem_inter.mp (hu12_eq ▸ mem_insert_self u1 {u2})
  have hu2_in : u2 ∈ tq.1 ∧ u2 ∈ U := mem_inter.mp (hu12_eq ▸ mem_insert_of_mem (mem_singleton_self u2))
  -- q lies in >= 2 OTHER triples B1 ≠ B2 besides tq!
  have hmem_tq : tq.1 ∈ T.filter fun B => q ∈ B := mem_filter.mpr ⟨tq.2, hqtq⟩
  have hge2 : 2 ≤ ((T.filter fun B => q ∈ B).erase tq.1).card := by rw [card_erase_of_mem hmem_tq]; omega
  obtain ⟨B1, hB1, B2, hB2, hB12⟩ := one_lt_card.mp (by omega : 1 < ((T.filter fun B => q ∈ B).erase tq.1).card)
  obtain ⟨hB1ne, hB1f⟩ := mem_erase.mp hB1; obtain ⟨hB1T, hqB1⟩ := mem_filter.mp hB1f
  obtain ⟨hB2ne, hB2f⟩ := mem_erase.mp hB2; obtain ⟨hB2T, hqB2⟩ := mem_filter.mp hB2f
  let B1' : ↑T := ⟨B1, hB1T⟩; let B2' : ↑T := ⟨B2, hB2T⟩
  have hc12 : c3 B1' ≠ c3 B2' := hc3 B1' B2' (fun h => hB12 (congrArg Subtype.val h)) ⟨q, mem_inter.mpr ⟨hqB1, hqB2⟩⟩
  have hc1a : c3 B1' ≠ c_a := htqc ▸ hc3 B1' tq (fun h => hB1ne (congrArg Subtype.val h)) ⟨q, mem_inter.mpr ⟨hqB1, hqtq⟩⟩
  have hc2a : c3 B2' ≠ c_a := htqc ▸ hc3 B2' tq (fun h => hB2ne (congrArg Subtype.val h)) ⟨q, mem_inter.mpr ⟨hqB2, hqtq⟩⟩
  have hc1b : c3 B1' ≠ c_b := fun h => hq_not_Sb (mem_biUnion.mpr ⟨B1', mem_filter.mpr ⟨mem_univ _, h⟩, hqB1⟩)
  have hc2b : c3 B2' ≠ c_b := fun h => hq_not_Sb (mem_biUnion.mpr ⟨B2', mem_filter.mpr ⟨mem_univ _, h⟩, hqB2⟩)
  have htqT' : tq.1 ∈ L3.erase b₁ := hT ▸ tq.2
  have htqL3 : tq.1 ∈ L3 := (mem_erase.mp htqT').2
  refine ⟨u1, hu1_in.2, u2, hu2_in.2, hu12, c3 B1', c3 B2', hc12, hc1a, hc1b, hc2a, hc2b, fun u hu c hc => ?_⟩
  have hutq : u ∈ tq.1 := by
    rcases mem_insert.mp hu with rfl | hu'
    · exact hu1_in.1
    · rw [mem_singleton.mp hu']; exact hu2_in.1
  have hqSc : q ∈ (univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1 := by
    rcases mem_insert.mp hc with rfl | hc'
    · exact mem_biUnion.mpr ⟨B1', mem_filter.mpr ⟨mem_univ _, rfl⟩, hqB1⟩
    · rw [mem_singleton.mp hc']; exact mem_biUnion.mpr ⟨B2', mem_filter.mpr ⟨mem_univ _, rfl⟩, hqB2⟩
  rw [Finset.one_le_card]
  refine ⟨q, ?_⟩
  simp only [mem_filter]
  exact ⟨hqSc, tq.1, mem_filter.mp htqL3, hutq, hqtq⟩

/-- Any residual tight graph contained in two disjoint edges `{{v₁, v₄}, {v₂, v₃}}` is acyclic
(every nonempty subset `B` has a vertex of degree `≤ 1` inside `B`). -/
lemma two_disj_edges_acyclic (E : Finset (Finset (Fin 13)))
    (v₁ v₂ v₃ v₄ : Fin 13)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (hE : ∀ e ∈ E, e = ({v₁, v₄} : Finset (Fin 13)) ∨ e = ({v₂, v₃} : Finset (Fin 13))) :
    ∀ B : Finset (Fin 13), B.Nonempty →
      ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B ⟨x, hxB⟩
  refine ⟨x, hxB, ?_⟩
  by_cases hx14 : x = v₁ ∨ x = v₄
  · have hsub : (E.filter fun e => x ∈ e ∧ e ⊆ B) ⊆ {{v₁, v₄}} := by
      intro e he
      obtain ⟨heE, hxe, _⟩ := mem_filter.mp he
      rcases hE e heE with rfl | rfl
      · exact mem_singleton.mpr rfl
      · exfalso
        rcases mem_insert.mp hxe with rfl | h'
        · rcases hx14 with h | h <;> [exact h12 h.symm; exact h24 h]
        · rw [mem_singleton.mp h'] at hx14
          rcases hx14 with h | h <;> [exact h13 h.symm; exact h34 h]
    exact (card_le_card hsub).trans (by rw [card_singleton])
  · have hsub : (E.filter fun e => x ∈ e ∧ e ⊆ B) ⊆ {{v₂, v₃}} := by
      intro e he
      obtain ⟨heE, hxe, _⟩ := mem_filter.mp he
      rcases hE e heE with rfl | rfl
      · exfalso
        rcases mem_insert.mp hxe with rfl | h'
        · exact hx14 (Or.inl rfl)
        · exact hx14 (Or.inr (mem_singleton.mp h'))
      · exact mem_singleton.mpr rfl
    exact (card_le_card hsub).trans (by rw [card_singleton])

set_option maxHeartbeats 400000 in
/-- Close Case 2' `#2`: four vertices `v₁, v₂, v₃, v₄ ∉ b₁` all with `d_3 = 1` in color `c0`
(two triples `{v₁, v₂, q₁}` and `{v₃, v₄, q₂}`), all other 9 vertices having `d_3 = 4`,
with `v₁, v₂` both getting `hit ≥ 1` in some color `c_hit ≠ c0`. -/
theorem close_4_d1_u32_n6 (L T : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hT : T = (L.filter fun b => 3 ≤ b.card).erase b₁)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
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
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS6 : ∀ c : Fin 6, ((univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1).card = 6)
    (c0 c_hit : Fin 6) (hchit : c_hit ≠ c0)
    (v₁ v₂ v₃ v₄ : Fin 13)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (hb : ∀ v ∈ ({v₁, v₂, v₃, v₄} : Finset (Fin 13)), v ∉ b₁)
    (hd1 : ∀ v ∈ ({v₁, v₂, v₃, v₄} : Finset (Fin 13)),
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1)
    (hd4 : ∀ v : Fin 13, v ∉ ({v₁, v₂, v₃, v₄} : Finset (Fin 13)) →
      4 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card)
    (ht12 : ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v₁ ∈ B ∧ v₂ ∈ B)
    (ht34 : ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v₃ ∈ B ∧ v₄ ∈ B)
    (hnot_other : ∀ v ∈ ({v₁, v₂, v₃, v₄} : Finset (Fin 13)), ∀ c : Fin 6, c ≠ c0 →
      v ∉ (univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1)
    (hhit1 : 1 ≤ (((univ.filter fun A : ↑T => c3 A = c_hit).biUnion fun A => A.1).filter
      fun u => ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v₁ ∈ B ∧ u ∈ B).card)
    (hhit2 : 1 ≤ (((univ.filter fun A : ↑T => c3 A = c_hit).biUnion fun A => A.1).filter
      fun u => ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v₂ ∈ B ∧ u ∈ B).card) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let V4 : Finset (Fin 13) := {v₁, v₂, v₃, v₄}
  have hv1V : v₁ ∈ V4 := by simp [V4]
  have hv2V : v₂ ∈ V4 := by simp [V4]
  have hv3V : v₃ ∈ V4 := by simp [V4]
  have hv4V : v₄ ∈ V4 := by simp [V4]
  -- Prove {v₁, v₃} ∈ L₂ and {v₂, v₄} ∈ L₂!
  have hpair_L2 : ∀ x y : Fin 13, x ∈ V4 → y ∈ V4 → x ≠ y →
      (¬ ∃ B ∈ L3, x ∈ B ∧ y ∈ B) → ({x, y} : Finset (Fin 13)) ∈ L ∧ ({x, y} : Finset (Fin 13)).card = 2 := by
    intro x y _ _ hxy hno
    obtain ⟨e, heL, hxe, hye⟩ := hcov x y hxy
    have he_lt3 : e.card < 3 := by
      by_contra hge
      exact hno ⟨e, mem_filter.mpr ⟨heL, by omega⟩, hxe, hye⟩
    have he2 : e.card = 2 := by have := hsize e heL; omega
    have hsub : ({x, y} : Finset (Fin 13)) ⊆ e := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz'
      · exact hxe
      · exact (mem_singleton.mp hz') ▸ hye
    have heq : ({x, y} : Finset (Fin 13)) = e := eq_of_subset_of_card_le hsub (by rw [card_pair hxy, he2])
    exact ⟨heq ▸ heL, card_pair hxy⟩
  have hno_cross : ∀ x ∈ ({v₁, v₂} : Finset (Fin 13)), ∀ y ∈ ({v₃, v₄} : Finset (Fin 13)),
      ¬ ∃ B ∈ L3, x ∈ B ∧ y ∈ B := by
    intro x hx y hy ⟨B, hBL3, hxB, hyB⟩
    obtain ⟨B12, hB12, hv1B, hv2B⟩ := ht12
    obtain ⟨B34, hB34, hv3B, hv4B⟩ := ht34
    have hxB12 : x ∈ B12 := by
      rcases mem_insert.mp hx with rfl | hx'; exact hv1B; exact (mem_singleton.mp hx') ▸ hv2B
    have hyB34 : y ∈ B34 := by
      rcases mem_insert.mp hy with rfl | hy'; exact hv3B; exact (mem_singleton.mp hy') ▸ hv4B
    have hxV : x ∈ V4 := by rcases mem_insert.mp hx with rfl | hx'; exact hv1V; exact (mem_singleton.mp hx') ▸ hv2V
    have hyV : y ∈ V4 := by rcases mem_insert.mp hy with rfl | hy'; exact hv3V; exact (mem_singleton.mp hy') ▸ hv4V
    have hBeq1 : B = B12 := by
      have h1 := hd1 x hxV
      have hmem1 : B ∈ L3.filter (fun b => x ∈ b) := mem_filter.mpr ⟨hBL3, hxB⟩
      have hmem2 : B12 ∈ L3.filter (fun b => x ∈ b) := mem_filter.mpr ⟨hB12, hxB12⟩
      obtain ⟨Z, hZ⟩ := card_eq_one.mp h1
      exact (mem_singleton.mp (hZ ▸ hmem1)).trans (mem_singleton.mp (hZ ▸ hmem2)).symm
    have hBeq2 : B = B34 := by
      have h1 := hd1 y hyV
      have hmem1 : B ∈ L3.filter (fun b => y ∈ b) := mem_filter.mpr ⟨hBL3, hyB⟩
      have hmem2 : B34 ∈ L3.filter (fun b => y ∈ b) := mem_filter.mpr ⟨hB34, hyB34⟩
      obtain ⟨Z, hZ⟩ := card_eq_one.mp h1
      exact (mem_singleton.mp (hZ ▸ hmem1)).trans (mem_singleton.mp (hZ ▸ hmem2)).symm
    -- Now B12 = B34 contains all 4 distinct points v₁, v₂, v₃, v₄, so B12.card ≥ 4 ⇒ B12 = b₁, contradicting v₁ ∉ b₁!
    have hsub4 : V4 ⊆ B12 := fun z hz => by
      simp only [V4, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hv1B
      · exact hv2B
      · exact hBeq1 ▸ hBeq2.symm ▸ hv3B
      · exact hBeq1 ▸ hBeq2.symm ▸ hv4B
    have hV4c : V4.card = 4 := by
      simp only [V4]
      rw [card_insert_of_notMem (by simp [h12, h13, h14]),
          card_insert_of_notMem (by simp [h23, h24]), card_pair h34]
    have hB12_ge4 : 4 ≤ B12.card := hV4c ▸ card_le_card hsub4
    have hB12_eq : B12 = b₁ := by
      by_contra hne
      have := hb3 B12 (mem_filter.mp hB12).1 hne; omega
    exact hb v₁ hv1V (hB12_eq ▸ hv1B)
  have he13 := hpair_L2 v₁ v₃ hv1V hv3V h13 (hno_cross v₁ (by simp) v₃ (by simp))
  have he24 := hpair_L2 v₂ v₄ hv2V hv4V h24 (hno_cross v₂ (by simp) v₄ (by simp))
  -- Enumerate the 5 colors Fin 6 \ {c0} as cols : Fin 5 → Fin 6 with cols 4 = c_hit!
  have hrem4 : ((univ.erase c0).erase c_hit).card = 4 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hchit, mem_univ _⟩), card_erase_of_mem (mem_univ c0),
        card_univ, Fintype.card_fin]
  let e4 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrem4] : Fintype.card ↑((univ.erase c0).erase c_hit) = 4)
  let cols : Fin 5 → Fin 6 := fun t => if ht : t.val < 4 then (e4.symm ⟨t.val, ht⟩).1 else c_hit
  have hcols_inj : Function.Injective cols := by
    intro a b hab
    dsimp only [cols] at hab
    split_ifs at hab with ha hb1 hb2
    · have h1 : (⟨a.val, ha⟩ : Fin 4) = ⟨b.val, hb1⟩ := e4.symm.injective (Subtype.ext hab)
      have h2 : a.val = b.val := Fin.mk.inj h1
      exact Fin.ext h2
    · exfalso
      exact (mem_erase.mp (e4.symm ⟨a.val, ha⟩).2).1 hab
    · exfalso
      exact (mem_erase.mp (e4.symm ⟨b.val, hb2⟩).2).1 hab.symm
    · exact Fin.ext (by omega)
  have hcols_ne0 : ∀ t : Fin 5, cols t ≠ c0 := by
    intro t; dsimp only [cols]; split_ifs with ht
    · exact (mem_erase.mp (mem_erase.mp (e4.symm ⟨t.val, ht⟩).2).2).1
    · exact hchit
  have hcols4 : cols 4 = c_hit := by simp [cols]
  -- Schedule on Fin 5 (t = 0..4, with t=4 = c_hit):
  --   v₁: {2, 3, 4} (3)
  --   v₂: {0, 1, 4} (3)
  --   v₃: {1, 2, 3} (3)
  --   v₄: {0, 1, 2} (3)
  let S_col (t : Fin 5) : Finset (Fin 13) :=
    (univ.filter fun A : ↑T => c3 A = cols t).biUnion fun A => A.1
  let req : Fin 5 → Finset (Fin 13) := fun t =>
    match t.val with
    | 0 => {v₂, v₄}
    | 1 => {v₂, v₃, v₄}
    | 2 => {v₁, v₃, v₄}
    | 3 => {v₁, v₃}
    | _ => {v₁, v₂}
  -- Initial forbidden pairs F0 = {{v₁, v₃}, {v₂, v₄}} (to be placed in N 6)!
  let F0 : Finset (Finset (Fin 13)) := {{v₁, v₃}, {v₂, v₄}}
  have hneed3 : ∀ v ∈ V4, (univ.filter fun t : Fin 5 => v ∈ req t).card = 3 := by
    intro v hv
    simp only [V4, mem_insert, mem_singleton] at hv
    rcases hv with hv1 | hv2 | hv3 | hv4
    · rw [hv1]
      have heq : (univ.filter fun t : Fin 5 => v₁ ∈ req t) = {2, 3, 4} := by
        ext t; fin_cases t <;> simp [req, h12, h13, h14]
      rw [heq]; decide
    · rw [hv2]
      have heq : (univ.filter fun t : Fin 5 => v₂ ∈ req t) = {0, 1, 4} := by
        ext t; fin_cases t <;> simp [req, h12.symm, h23, h24]
      rw [heq]; decide
    · rw [hv3]
      have heq : (univ.filter fun t : Fin 5 => v₃ ∈ req t) = {1, 2, 3} := by
        ext t; fin_cases t <;> simp [req, h13.symm, h23.symm, h34]
      rw [heq]; decide
    · rw [hv4]
      have heq : (univ.filter fun t : Fin 5 => v₄ ∈ req t) = {0, 1, 2} := by
        ext t; fin_cases t <;> simp [req, h14.symm, h24.symm, h34.symm]
      rw [heq]; decide
  -- Build matchings N5 : Fin 5 → Finset (Finset (Fin 13)) using build_precover_dynamic_future
  -- Wait: build_precover_dynamic_future starts from empty used set; here we avoid F0 by passing L \ F0?
  -- No, even simpler: our availability bound subtracts 1 for the 1 edge of F0 at v, which is built right into
  -- passing `L2_avail = (L.filter fun e => e.card = 2) \ F0`? Wait: build_precover_dynamic_future takes L directly!
  -- So instead of modifying L, notice each v ∈ V4 has deg_L2(v) = 10, so we ONLY need `avail(v, t) - 1`
  -- Wait: build_precover_dynamic_future takes `L` and outputs `N : Fin 5 → ...` disjoint from `S_col t`.
  -- If we run build_precover_dynamic_future on `L' = L \ F0`? No, just remove F0 from L2 — build_precover_dynamic_future
  -- ONLY uses `L.filter (fun e => e.card = 2 ∧ v ∈ e)` (no `hcov` needed!!)!
  -- CHECK build_precover_dynamic_future signature in H3_R1_H3_R1.lean!
  let L' := L \ F0
  let needV : Fin 13 → ℕ := fun v => if v ∈ V4 then 3 else 0
  have hneed_le : ∀ v : Fin 13, needV v ≤ (univ.filter fun t : Fin 5 => v ∈ req t).card := by
    intro v; dsimp only [needV]; split_ifs with hv
    · rw [hneed3 v hv]
    · exact Nat.zero_le _
  have hbuild := build_precover_dynamic_future L'
    (fun c : Fin 6 => (univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1)
    cols hcols_inj needV req hneed_le (by
      intro t
      have hgood : ∀ v ∈ V4,
          3 + ((S_col t).filter fun u => ∃ B ∈ L3, v ∈ B ∧ u ∈ B).card ≤
            ((L'.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S_col t)).card := by
        intro v hv
        have hlb := avail_lb_hit_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 (S_col t) v
          (hnot_other v hv (cols t) (hcols_ne0 t))
        have hSc6 : (S_col t).card = 6 := hS6 (cols t)
        have hd1v : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1 := hd1 v hv
        have hvb : v ∉ b₁ := hb v hv
        rw [hSc6, hd1v, if_neg hvb] at hlb
        have hF0_le1 : (F0.filter fun e => v ∈ e).card ≤ 1 := by
          simp only [V4, mem_insert, mem_singleton] at hv
          rcases hv with hv1 | hv2 | hv3 | hv4
          · rw [hv1]; have heq : (F0.filter fun e => v₁ ∈ e) = {{v₁, v₃}} := by
              ext e; simp only [F0, mem_filter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hm⟩; rfl; exfalso; simp [h12, h14] at hm
              · rintro rfl; exact ⟨Or.inl rfl, by simp⟩
            rw [heq, card_singleton]
          · rw [hv2]; have heq : (F0.filter fun e => v₂ ∈ e) = {{v₂, v₄}} := by
              ext e; simp only [F0, mem_filter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hm⟩; exfalso; simp [h12.symm, h23] at hm; rfl
              · rintro rfl; exact ⟨Or.inr rfl, by simp⟩
            rw [heq, card_singleton]
          · rw [hv3]; have heq : (F0.filter fun e => v₃ ∈ e) = {{v₁, v₃}} := by
              ext e; simp only [F0, mem_filter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hm⟩; rfl; exfalso; simp [h23.symm, h34] at hm
              · rintro rfl; exact ⟨Or.inl rfl, by simp⟩
            rw [heq, card_singleton]
          · rw [hv4]; have heq : (F0.filter fun e => v₄ ∈ e) = {{v₂, v₄}} := by
              ext e; simp only [F0, mem_filter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hm⟩; exfalso; simp [h14.symm, h34.symm] at hm; rfl
              · rintro rfl; exact ⟨Or.inr rfl, by simp⟩
            rw [heq, card_singleton]
        have hsub_diff : ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S_col t)) ⊆
            ((L'.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S_col t)) ∪
            (F0.filter fun e => v ∈ e) := by
          intro e he
          obtain ⟨he1, hdisj⟩ := mem_filter.mp he
          obtain ⟨heL, he2, hve⟩ := mem_filter.mp he1
          by_cases heF : e ∈ F0
          · exact mem_union_right _ (mem_filter.mpr ⟨heF, hve⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨heL, heF⟩, he2, hve⟩, hdisj⟩)
        have hle_u := (card_le_card hsub_diff).trans (card_union_le _ _)
        have hhit_eq : ((S_col t).filter fun u => ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v ∈ B ∧ u ∈ B).card =
            ((S_col t).filter fun u => ∃ B ∈ L3, v ∈ B ∧ u ∈ B).card := by
          congr 1; ext u; simp only [L3, mem_filter]
        rw [hhit_eq] at hlb
        omega
      fin_cases t
      · -- t = 0: req 0 = {v₂, v₄}, both fut = 2
        refine ⟨2, fun i => if i.1 = 0 then v₂ else v₄, ?_, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h24 | exact absurd hab h24.symm
        · ext x; simp only [req, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · intro i; fin_cases i
          · have hg := hgood v₂ hv2V
            have hfut : (univ.filter fun t' : Fin 5 => 0 < t'.1 ∧ v₂ ∈ req t').card = 2 := by
              have : (univ.filter fun t' : Fin 5 => 0 < t'.1 ∧ v₂ ∈ req t') = {1, 4} := by
                ext x; fin_cases x <;> simp [req, h12.symm, h23, h24]
              rw [this]; decide
            dsimp only [S_col] at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [if_pos hv2V]; change 1 + min _ (3 - 1 - _) ≤ _; rw [hfut]; omega
          · have hg := hgood v₄ hv4V
            have hfut : (univ.filter fun t' : Fin 5 => 0 < t'.1 ∧ v₄ ∈ req t').card = 2 := by
              have : (univ.filter fun t' : Fin 5 => 0 < t'.1 ∧ v₄ ∈ req t') = {1, 2} := by
                ext x; fin_cases x <;> simp [req, h14.symm, h24.symm, h34.symm]
              rw [this]; decide
            dsimp only [S_col] at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [if_pos hv4V]; change 2 + min _ (3 - 1 - _) ≤ _; rw [hfut]; omega
      · -- t = 1: req 1 = {v₂, v₄, v₃}
        refine ⟨3, fun i => if i.1 = 0 then v₂ else if i.1 = 1 then v₄ else v₃, ?_, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;>
            first | rfl | exact absurd hab h24 | exact absurd hab h24.symm | exact absurd hab h23 | exact absurd hab h23.symm | exact absurd hab h34 | exact absurd hab h34.symm
        · ext x; simp only [req, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨2, rfl⟩; exact ⟨1, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · intro i; fin_cases i
          · have hg := hgood v₂ hv2V
            have hfut : (univ.filter fun t' : Fin 5 => 1 < t'.1 ∧ v₂ ∈ req t').card = 1 := by
              have : (univ.filter fun t' : Fin 5 => 1 < t'.1 ∧ v₂ ∈ req t') = {4} := by
                ext x; fin_cases x <;> simp [req, h12.symm, h23, h24]
              rw [this]; decide
            dsimp only [S_col] at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [if_pos hv2V]; change 1 + min _ (3 - 1 - _) ≤ _; rw [hfut]; omega
          · have hg := hgood v₄ hv4V
            have hfut : (univ.filter fun t' : Fin 5 => 1 < t'.1 ∧ v₄ ∈ req t').card = 1 := by
              have : (univ.filter fun t' : Fin 5 => 1 < t'.1 ∧ v₄ ∈ req t') = {2} := by
                ext x; fin_cases x <;> simp [req, h14.symm, h24.symm, h34.symm]
              rw [this]; decide
            dsimp only [S_col] at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [if_pos hv4V]; change 2 + min _ (3 - 1 - _) ≤ _; rw [hfut]; omega
          · have hg := hgood v₃ hv3V
            have hfut : (univ.filter fun t' : Fin 5 => 1 < t'.1 ∧ v₃ ∈ req t').card = 2 := by
              have : (univ.filter fun t' : Fin 5 => 1 < t'.1 ∧ v₃ ∈ req t') = {2, 3} := by
                ext x; fin_cases x <;> simp [req, h13.symm, h23.symm, h34]
              rw [this]; decide
            dsimp only [S_col] at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [if_pos hv3V]; change 3 + min _ (3 - 1 - _) ≤ _; rw [hfut]; omega
      · -- t = 2: req 2 = {v₄, v₃, v₁}
        refine ⟨3, fun i => if i.1 = 0 then v₄ else if i.1 = 1 then v₃ else v₁, ?_, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;>
            first | rfl | exact absurd hab h14 | exact absurd hab h14.symm | exact absurd hab h13 | exact absurd hab h13.symm | exact absurd hab h34 | exact absurd hab h34.symm
        · ext x; simp only [req, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl); exact ⟨2, rfl⟩; exact ⟨1, rfl⟩; exact ⟨0, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · intro i; fin_cases i
          · have hg := hgood v₄ hv4V
            dsimp only [S_col] at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [if_pos hv4V]; change 1 + min _ (3 - 1 - _) ≤ _; omega
          · have hg := hgood v₃ hv3V
            have hfut : (univ.filter fun t' : Fin 5 => 2 < t'.1 ∧ v₃ ∈ req t').card = 1 := by
              have : (univ.filter fun t' : Fin 5 => 2 < t'.1 ∧ v₃ ∈ req t') = {3} := by
                ext x; fin_cases x <;> simp [req, h13.symm, h23.symm, h34]
              rw [this]; decide
            dsimp only [S_col] at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [if_pos hv3V]; change 2 + min _ (3 - 1 - _) ≤ _; rw [hfut]; omega
          · have hg := hgood v₁ hv1V
            have hfut : (univ.filter fun t' : Fin 5 => 2 < t'.1 ∧ v₁ ∈ req t').card = 2 := by
              have : (univ.filter fun t' : Fin 5 => 2 < t'.1 ∧ v₁ ∈ req t') = {3, 4} := by
                ext x; fin_cases x <;> simp [req, h12, h13, h14]
              rw [this]; decide
            dsimp only [S_col] at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [if_pos hv1V]; change 3 + min _ (3 - 1 - _) ≤ _; rw [hfut]; omega
      · -- t = 3: req 3 = {v₃, v₁}
        refine ⟨2, fun i => if i.1 = 0 then v₃ else v₁, ?_, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h13 | exact absurd hab h13.symm
        · ext x; simp only [req, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl); exact ⟨1, rfl⟩; exact ⟨0, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · intro i; fin_cases i
          · have hg := hgood v₃ hv3V
            dsimp only [S_col] at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [if_pos hv3V]; change 1 + min _ (3 - 1 - _) ≤ _; omega
          · have hg := hgood v₁ hv1V
            have hfut : (univ.filter fun t' : Fin 5 => 3 < t'.1 ∧ v₁ ∈ req t').card = 1 := by
              have : (univ.filter fun t' : Fin 5 => 3 < t'.1 ∧ v₁ ∈ req t') = {4} := by
                ext x; fin_cases x <;> simp [req, h12, h13, h14]
              rw [this]; decide
            dsimp only [S_col] at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [if_pos hv1V]; change 2 + min _ (3 - 1 - _) ≤ _; rw [hfut]; omega
      · -- t = 4 (cols 4 = c_hit): req 4 = {v₁, v₂}, BOTH have hit >= 1!
        refine ⟨2, fun i => if i.1 = 0 then v₁ else v₂, ?_, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h12 | exact absurd hab h12.symm
        · ext x; simp only [req, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · intro i; fin_cases i
          · have hg := hgood v₁ hv1V
            have hh : 1 ≤ (((univ.filter fun A : ↑T => c3 A = cols ⟨4, by omega⟩).biUnion fun A => A.1).filter fun u => ∃ B ∈ L3, v₁ ∈ B ∧ u ∈ B).card := by
              have hc : cols ⟨4, by omega⟩ = c_hit := hcols4
              rw [hc]
              convert hhit1 using 2; ext u; simp only [L3, mem_filter]
            dsimp only [S_col] at hg; dsimp only [needV]; simp only [↓reduceIte]; rw [if_pos hv1V]; change 1 + min _ (3 - 1 - _) ≤ _; omega
          · have hg := hgood v₂ hv2V
            have hh : 1 ≤ (((univ.filter fun A : ↑T => c3 A = cols ⟨4, by omega⟩).biUnion fun A => A.1).filter fun u => ∃ B ∈ L3, v₂ ∈ B ∧ u ∈ B).card := by
              have hc : cols ⟨4, by omega⟩ = c_hit := hcols4
              rw [hc]
              convert hhit2 using 2; ext u; simp only [L3, mem_filter]
            dsimp only [S_col] at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [if_pos hv2V]; change 2 + min _ (3 - 1 - _) ≤ _; omega)
  obtain ⟨N5, hN5_sub, hN5_match, hN5_disjS, hN5_pdisj, hN5_cov⟩ := hbuild
  -- Extend c3 to L3 → Fin 7 (b₁ ↦ 6, T ↦ castSucc) and N : Fin 7 → ... (6 ↦ F0, c.castSucc ↦ N5 c)
  let c3' : ↑L3 → Fin 7 := fun A =>
    if h : A.1 = b₁ then 6 else (c3 ⟨A.1, hT.symm ▸ mem_erase.mpr ⟨h, A.2⟩⟩).castSucc
  let N : Fin 7 → Finset (Finset (Fin 13)) := fun c =>
    if h : c.val < 6 then N5 ⟨c.val, h⟩ else F0
  have hbiN : Finset.univ.biUnion N = F0 ∪ Finset.univ.biUnion N5 := by
    ext e; simp only [mem_biUnion, mem_univ, true_and, mem_union, N]
    constructor
    · rintro ⟨c, hc⟩; split_ifs at hc with h
      · exact Or.inr ⟨⟨c.val, h⟩, hc⟩
      · exact Or.inl hc
    · rintro (heF | ⟨c, hc⟩)
      · exact ⟨6, by simp [heF]⟩
      · exact ⟨c.castSucc, by simp [c.isLt, hc]⟩
  have hF0_disj_N5 : Disjoint F0 (Finset.univ.biUnion N5) := by
    rw [disjoint_right]; intro e heN5 heF
    obtain ⟨c, _, hec⟩ := mem_biUnion.mp heN5
    exact (mem_sdiff.mp (mem_filter.mp (hN5_sub c hec)).1).2 heF
  -- Residual degree ≤ 6 for every v ∈ Fin 13!
  have hrem6 : ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 6 := by
    intro v
    have hdeg := deg_eq_12_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 v
    by_cases hv : v ∈ V4
    · have hvb := hb v hv; have hd := hd1 v hv
      rw [if_neg hvb, hd] at hdeg
      -- v has 1 edge in F0 ∩ L2(v) and ≥ 3 edges in (L' ∩ L2(v)) ∩ biUnion N5, disjoint!
      have hcov5 : 3 ≤ ((L'.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N5).card := by
        simpa only [needV, if_pos hv] using hN5_cov v
      have hF0_in : 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ F0).card := by
        simp only [V4, mem_insert, mem_singleton] at hv
        rcases hv with hvv | hvv | hvv | hvv
        · exact card_pos.mpr ⟨{v₁, v₃}, mem_inter.mpr ⟨mem_filter.mpr ⟨he13.1, he13.2, hvv ▸ mem_insert_self _ _⟩, mem_insert_self _ _⟩⟩
        · exact card_pos.mpr ⟨{v₂, v₄}, mem_inter.mpr ⟨mem_filter.mpr ⟨he24.1, he24.2, hvv ▸ mem_insert_self _ _⟩, mem_insert_of_mem (mem_singleton_self _)⟩⟩
        · exact card_pos.mpr ⟨{v₁, v₃}, mem_inter.mpr ⟨mem_filter.mpr ⟨he13.1, he13.2, hvv ▸ mem_insert_of_mem (mem_singleton_self _)⟩, mem_insert_self _ _⟩⟩
        · exact card_pos.mpr ⟨{v₂, v₄}, mem_inter.mpr ⟨mem_filter.mpr ⟨he24.1, he24.2, hvv ▸ mem_insert_of_mem (mem_singleton_self _)⟩, mem_insert_of_mem (mem_singleton_self _)⟩⟩
      have hsub_u : ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ F0) ∪
          ((L'.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N5) ⊆
          (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N := by
        rw [hbiN]; intro e he
        rcases mem_union.mp he with he1 | he2
        · obtain ⟨h1, h2⟩ := mem_inter.mp he1; exact mem_inter.mpr ⟨h1, mem_union_left _ h2⟩
        · obtain ⟨h1, h2⟩ := mem_inter.mp he2
          obtain ⟨heL', h2e, hve⟩ := mem_filter.mp h1
          exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp heL').1, h2e, hve⟩, mem_union_right _ h2⟩
      have hdisj_u : Disjoint ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ F0)
          ((L'.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N5) :=
        Disjoint.mono inter_subset_right inter_subset_right hF0_disj_N5
      have hge4 : 4 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card := by
        have := card_le_card hsub_u; rw [card_union_of_disjoint hdisj_u] at this; omega
      have hsp := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N)
      omega
    · have hd := hd4 v hv
      have hle : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
          (L.filter fun e => e.card = 2 ∧ v ∈ e).card := card_le_card sdiff_subset
      split_ifs at hdeg <;> omega
  obtain ⟨M, hML, _, _, hno⟩ := hMcore
  refine hno ⟨7, c3', N, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B hAB hint; dsimp only [c3']; split_ifs with hA hB hB
    · exact absurd (Subtype.ext (hA.trans hB.symm)) hAB
    · exact Fin.ne_of_val_ne (by simp; omega)
    · exact Fin.ne_of_val_ne (by simp; omega)
    · intro heq; have := hc3 ⟨A.1, hT.symm ▸ mem_erase.mpr ⟨hA, A.2⟩⟩
        ⟨B.1, hT.symm ▸ mem_erase.mpr ⟨hB, B.2⟩⟩ (fun h => hAB (Subtype.ext (Subtype.mk.inj h))) hint
      exact this (Fin.castSucc_inj.mp heq)
  · intro c e₁ he₁ e₂ he₂ hne; dsimp only [N] at he₁ he₂; split_ifs at he₁ he₂ with h
    · exact hN5_match ⟨c.val, h⟩ e₁ he₁ e₂ he₂ hne
    · simp only [F0, mem_insert, mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact absurd rfl hne
      · exact disjoint_left.mpr fun z hz1 hz2 => by
          simp only [mem_insert, mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with h | h <;> first | exact h12 h | exact h14 h | exact h23 h.symm | exact h34 h
      · exact disjoint_left.mpr fun z hz1 hz2 => by
          simp only [mem_insert, mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with h | h <;> first | exact h12 h.symm | exact h14 h.symm | exact h23 h | exact h34 h.symm
      · exact absurd rfl hne
  · intro A e he; dsimp only [c3', N] at he; split_ifs at he with hA hlt hlt
    · omega
    · simp only [F0, mem_insert, mem_singleton] at he
      rw [hA]
      rcases he with rfl | rfl
      · exact disjoint_right.mpr fun z hz hzb => by
          rcases mem_insert.mp hz with h1 | hz'
          · exact hb v₁ hv1V (h1 ▸ hzb)
          · exact hb v₃ hv3V ((mem_singleton.mp hz') ▸ hzb)
      · exact disjoint_right.mpr fun z hz hzb => by
          rcases mem_insert.mp hz with h2 | hz'
          · exact hb v₂ hv2V (h2 ▸ hzb)
          · exact hb v₄ hv4V ((mem_singleton.mp hz') ▸ hzb)
    · have hdj := hN5_disjS (c3 ⟨A.1, hT.symm ▸ mem_erase.mpr ⟨hA, A.2⟩⟩) e he
      exact disjoint_left.mpr fun z hzA hze =>
        disjoint_left.mp hdj hze (mem_biUnion.mpr ⟨⟨A.1, hT.symm ▸ mem_erase.mpr ⟨hA, A.2⟩⟩,
          mem_filter.mpr ⟨mem_univ _, rfl⟩, hzA⟩)
    · exfalso
      have := (c3 ⟨A.1, hT.symm ▸ mem_erase.mpr ⟨hA, A.2⟩⟩).isLt
      simp only [Fin.val_castSucc] at hlt; omega
  · intro v
    have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
        (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N :=
      sdiff_subset_sdiff (fun e he => by
        obtain ⟨heM, h2, hve⟩ := mem_filter.mp he; exact mem_filter.mpr ⟨hML heM, h2, hve⟩) Subset.rfl
    have := (card_le_card hsub).trans (hrem6 v); omega
  · intro B hB hBne
    -- Every vertex of B has M-residual = 6, hence lies in V4!
    have hBV4 : B ⊆ V4 := by
      intro v hv
      by_contra hvV
      have hd := hd4 v hvV
      have hdeg := deg_eq_12_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 v
      have hM6 : ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 6 := by
        have := (mem_filter.mp (hB hv)).2; omega
      have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
          (L.filter fun e => e.card = 2 ∧ v ∈ e) := fun e he => by
        obtain ⟨heM, h2, hve⟩ := mem_filter.mp (mem_sdiff.mp he).1
        exact mem_filter.mpr ⟨hML heM, h2, hve⟩
      have := card_le_card hsub
      split_ifs at hdeg <;> omega
    -- Restrict E to edges inside B (so inside V4, not in F0, and not inside B12 or B34!):
    let E := ((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter fun e => e ⊆ B
    have hE_two : ∀ e ∈ E, e = ({v₁, v₄} : Finset (Fin 13)) ∨ e = ({v₂, v₃} : Finset (Fin 13)) := by
      intro e he
      obtain ⟨heM2N, heB⟩ := mem_filter.mp he
      obtain ⟨heM2, henotN⟩ := mem_sdiff.mp heM2N
      obtain ⟨heM, he2⟩ := mem_filter.mp heM2
      have heL : e ∈ L := hML heM
      have henotF0 : e ∉ F0 := fun h => henotN (hbiN ▸ mem_union_left _ h)
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he2
      have hxV : x ∈ V4 := hBV4 (heB (mem_insert_self x {y}))
      have hyV : y ∈ V4 := hBV4 (heB (mem_insert_of_mem (mem_singleton_self y)))
      -- {x, y} cannot be {v₁, v₂} or {v₃, v₄} (those lie in L3-blocks of size ≥ 3, contradicting linearity!)
      have hnot_12 : ({x, y} : Finset (Fin 13)) ≠ {v₁, v₂} := by
        intro heq; obtain ⟨B12, hB12, hv1B, hv2B⟩ := ht12
        have hB12L := (mem_filter.mp hB12).1; have hB12_3 := (mem_filter.mp hB12).2
        have hsub : ({v₁, v₂} : Finset (Fin 13)) ⊆ {x, y} ∩ B12 := fun z hz => by
          rw [heq]; rcases mem_insert.mp hz with rfl | hz'
          · exact mem_inter.mpr ⟨by simp, hv1B⟩
          · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨by simp, hv2B⟩
        have hne : ({x, y} : Finset (Fin 13)) ≠ B12 := fun h => by rw [← h, card_pair hxy] at hB12_3; omega
        have := (card_le_card hsub).trans (hlin {x, y} heL B12 hB12L hne); rw [card_pair h12] at this; omega
      have hnot_34 : ({x, y} : Finset (Fin 13)) ≠ {v₃, v₄} := by
        intro heq; obtain ⟨B34, hB34, hv3B, hv4B⟩ := ht34
        have hB34L := (mem_filter.mp hB34).1; have hB34_3 := (mem_filter.mp hB34).2
        have hsub : ({v₃, v₄} : Finset (Fin 13)) ⊆ {x, y} ∩ B34 := fun z hz => by
          rw [heq]; rcases mem_insert.mp hz with rfl | hz'
          · exact mem_inter.mpr ⟨by simp, hv3B⟩
          · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨by simp, hv4B⟩
        have hne : ({x, y} : Finset (Fin 13)) ≠ B34 := fun h => by rw [← h, card_pair hxy] at hB34_3; omega
        have := (card_le_card hsub).trans (hlin {x, y} heL B34 hB34L hne); rw [card_pair h34] at this; omega
      have hnot_13 : ({x, y} : Finset (Fin 13)) ≠ {v₁, v₃} := fun h => henotF0 (by simp [F0, h])
      have hnot_24 : ({x, y} : Finset (Fin 13)) ≠ {v₂, v₄} := fun h => henotF0 (by simp [F0, h])
      simp only [V4, mem_insert, mem_singleton] at hxV hyV
      rcases hxV with rfl | rfl | rfl | rfl <;> rcases hyV with rfl | rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact absurd rfl hnot_12
      · exact absurd rfl hnot_13
      · exact Or.inl rfl
      · exact absurd (pair_comm _ _) hnot_12
      · exact absurd rfl hxy
      · exact Or.inr rfl
      · exact absurd rfl hnot_24
      · exact absurd (pair_comm _ _) hnot_13
      · exact Or.inr (pair_comm _ _)
      · exact absurd rfl hxy
      · exact absurd rfl hnot_34
      · exact Or.inl (pair_comm _ _)
      · exact absurd (pair_comm _ _) hnot_24
      · exact absurd (pair_comm _ _) hnot_34
      · exact absurd rfl hxy
    obtain ⟨x, hxB, hxdeg⟩ := two_disj_edges_acyclic E v₁ v₂ v₃ v₄ h12 h13 h14 h23 h24 h34 hE_two B hBne
    refine ⟨x, hxB, ?_⟩
    have heq_f : (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) =
        (E.filter fun e => x ∈ e ∧ e ⊆ B) := by
      ext e; simp only [E, mem_filter]; tauto
    rw [heq_f]; exact hxdeg

set_option maxHeartbeats 800000 in
/-- Close Case 1 `E1`: `v₀` has `d_3 = 0`, `v₁ ≠ v₂ ∉ b₁` have `d_3 = 1` in the same color `c4`,
all other vertices outside `b₁` have `d_3 ≥ 3`, and at most one vertex `s ∈ b₁` has `d_3 ≤ 2`
(necessarily `d_3 s = 2`, since `∑(4 - d_3) = 12`). Uses `k = 7` zero-bonus via `close_of_k7_beta_precover`. -/
theorem close_c1_E1 (L T : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hT : T = (L.filter fun b => 3 ≤ b.card).erase b₁)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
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
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS6 : ∀ c : Fin 6, ((univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1).card = 6)
    (c4 : Fin 6)
    (v₀ v₁ v₂ : Fin 13) (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
    (h0b : v₀ ∉ b₁) (h1b : v₁ ∉ b₁) (h2b : v₂ ∉ b₁)
    (hd0 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v₀ ∈ b).card = 0)
    (hd1 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v₁ ∈ b).card = 1)
    (hd2 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v₂ ∈ b).card = 1)
    (hv0_not : ∀ c : Fin 6, v₀ ∉ (univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1)
    (hv1_not : ∀ c : Fin 6, c ≠ c4 → v₁ ∉ (univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1)
    (hv2_not : ∀ c : Fin 6, c ≠ c4 → v₂ ∉ (univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1)
    (hrest : ∀ v : Fin 13, v ≠ v₀ → v ≠ v₁ → v ≠ v₂ →
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 →
      v ∈ b₁ ∧ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 2)
    (huniq_b : ∀ x y : Fin 13, x ∈ b₁ → y ∈ b₁ →
      ((L.filter fun b => 3 ≤ b.card).filter fun b => x ∈ b).card ≤ 2 →
      ((L.filter fun b => 3 ≤ b.card).filter fun b => y ∈ b).card ≤ 2 → x = y) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let S (c : Fin 6) : Finset (Fin 13) := (univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1
  -- Pick optional s ∈ b₁ with d_3 s = 2 (if any exists), else s = v₀!
  let Bopt := b₁.filter fun v => (L3.filter fun b => v ∈ b).card ≤ 2
  let s : Fin 13 := if h : Bopt.Nonempty then h.choose else v₀
  have hBopt_sub : ∀ v ∈ Bopt, v = s := fun v hv => by
    have hne : Bopt.Nonempty := ⟨v, hv⟩
    simp only [s, dif_pos hne]
    exact huniq_b v hne.choose (mem_filter.mp hv).1 (mem_filter.mp hne.choose_spec).1
      (mem_filter.mp hv).2 (mem_filter.mp hne.choose_spec).2
  -- Pick a bijection cols : Fin 6 → Fin 6 with cols 5 = c4, and if s ∈ Bopt, s ∉ S (cols 0)!
  -- Notice s ∈ Bopt has d_3 s = 2, s ∈ b₁ ⇒ d_T s = 1 ⇒ s lies in AT MOST 1 color of Fin 6!
  have hrem5 : (univ.erase c4).card = 5 := by
    rw [card_erase_of_mem (mem_univ c4), card_univ, Fintype.card_fin]
  let e5 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrem5] : Fintype.card ↑(univ.erase c4) = 5)
  let cols : Fin 6 → Fin 6 := fun t => if ht : t.val < 5 then (e5.symm ⟨t.val, ht⟩).1 else c4
  have hcols_inj : Function.Injective cols := by
    intro a b hab; dsimp only [cols] at hab; split_ifs at hab with ha hb1 hb2
    · have h1 : (⟨a.val, ha⟩ : Fin 5) = ⟨b.val, hb1⟩ := e5.symm.injective (Subtype.ext hab)
      have h2 : a.val = b.val := Fin.mk.inj h1
      exact Fin.ext h2
    · exact absurd hab (mem_erase.mp (e5.symm ⟨a.val, ha⟩).2).1
    · exact absurd hab.symm (mem_erase.mp (e5.symm ⟨b.val, hb2⟩).2).1
    · exact Fin.ext (by omega)
  have hcols_ne5 : ∀ t : Fin 6, t.val < 5 → cols t ≠ c4 := fun t ht => by
    simp only [cols, dif_pos ht]; exact (mem_erase.mp (e5.symm ⟨t.val, ht⟩).2).1
  -- If s ∈ Bopt, s lies in at most 1 of {cols 0, cols 1} (since d_3 s = 2 and s ∈ b₁ ⇒ d_T s = 1)!
  have hs_slot : s ∈ Bopt → s ∉ S (cols 0) ∨ s ∉ S (cols 1) := by
    intro hsB
    by_contra hboth
    push Not at hboth
    obtain ⟨h0, h1⟩ := hboth
    obtain ⟨A0, hA0f, hsA0⟩ := mem_biUnion.mp h0
    obtain ⟨A1, hA1f, hsA1⟩ := mem_biUnion.mp h1
    have hA0ne : A0.1 ≠ A1.1 := by
      intro heq
      have h01' : cols 0 = cols 1 :=
        (mem_filter.mp hA0f).2.symm.trans ((congrArg c3 (Subtype.ext heq)).trans (mem_filter.mp hA1f).2)
      have := hcols_inj h01'; omega
    have hA0T' : A0.1 ∈ L3.erase b₁ := hT ▸ A0.2
    have hA1T' : A1.1 ∈ L3.erase b₁ := hT ▸ A1.2
    have hA0L3 : A0.1 ∈ L3 := (mem_erase.mp hA0T').2
    have hA1L3 : A1.1 ∈ L3 := (mem_erase.mp hA1T').2
    have hA0nb : A0.1 ≠ b₁ := (mem_erase.mp hA0T').1
    have hA1nb : A1.1 ≠ b₁ := (mem_erase.mp hA1T').1
    have hb₁3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
    have hsub : ({A0.1, A1.1, b₁} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => s ∈ b := by
      intro B hB; simp only [mem_insert, mem_singleton] at hB
      rcases hB with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hA0L3, hsA0⟩
      · exact mem_filter.mpr ⟨hA1L3, hsA1⟩
      · exact mem_filter.mpr ⟨hb₁3, (mem_filter.mp hsB).1⟩
    have hcard3 : ({A0.1, A1.1, b₁} : Finset (Finset (Fin 13))).card = 3 := by
      rw [card_insert_of_notMem (by simp [hA0ne, hA0nb]), card_pair hA1nb]
    have hge3 := hcard3 ▸ card_le_card hsub
    have hle2 := (mem_filter.mp hsB).2
    omega
  -- Choose t_s ∈ {0, 1} for s ∈ Bopt!
  let use0 : Bool := decide (s ∈ Bopt ∧ s ∉ S (cols 0))
  let use1 : Bool := decide (s ∈ Bopt ∧ s ∈ S (cols 0))
  let req : Fin 6 → Finset (Fin 13) := fun t =>
    match t.val with
    | 0 => if use0 then {v₀, v₁, v₂, s} else {v₀, v₁, v₂}
    | 1 => if use1 then {v₀, v₁, v₂, s} else {v₀, v₁, v₂}
    | 2 => {v₀, v₁, v₂}
    | 3 => {v₀, v₂}
    | 4 => {v₀, v₁}
    | _ => {v₀}
  let needV : Fin 13 → ℕ := fun v =>
    if v = v₀ then 6 else if v = v₁ ∨ v = v₂ then 4 else if v ∈ Bopt then 1 else 0
  have hsb_ne : s ∈ Bopt → s ≠ v₀ ∧ s ≠ v₁ ∧ s ≠ v₂ := fun hsB => by
    have hsb1 := (mem_filter.mp hsB).1
    exact ⟨fun h => h0b (h ▸ hsb1), fun h => h1b (h ▸ hsb1), fun h => h2b (h ▸ hsb1)⟩
  have hneed_le : ∀ v : Fin 13, needV v ≤ (univ.filter fun t : Fin 6 => v ∈ req t).card := by
    intro v; dsimp only [needV]
    by_cases hv0 : v = v₀
    · rw [if_pos hv0, hv0]
      have : (univ.filter fun t : Fin 6 => v₀ ∈ req t) = univ := by
        ext t; fin_cases t <;> simp [req] <;> split_ifs <;> simp
      rw [this, card_univ, Fintype.card_fin]
    · rw [if_neg hv0]
      by_cases hv12 : v = v₁ ∨ v = v₂
      · rw [if_pos hv12]
        rcases hv12 with hv1 | hv2
        · rw [hv1]
          have hsub : ({0, 1, 2, 4} : Finset (Fin 6)) ⊆ univ.filter fun t : Fin 6 => v₁ ∈ req t := by
            intro t ht; simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl | rfl | rfl <;> (simp only [mem_filter, mem_univ, true_and, req]; try split_ifs <;> simp)
          exact (by decide : 4 ≤ ({0, 1, 2, 4} : Finset (Fin 6)).card).trans (card_le_card hsub)
        · rw [hv2]
          have hsub : ({0, 1, 2, 3} : Finset (Fin 6)) ⊆ univ.filter fun t : Fin 6 => v₂ ∈ req t := by
            intro t ht; simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl | rfl | rfl <;> (simp only [mem_filter, mem_univ, true_and, req]; try split_ifs <;> simp)
          exact (by decide : 4 ≤ ({0, 1, 2, 3} : Finset (Fin 6)).card).trans (card_le_card hsub)
      · rw [if_neg hv12]
        by_cases hvB : v ∈ Bopt
        · rw [if_pos hvB, hBopt_sub v hvB]
          have hsB : s ∈ Bopt := hBopt_sub v hvB ▸ hvB
          by_cases h0 : s ∉ S (cols 0)
          · have hu0 : use0 = true := decide_eq_true ⟨hsB, h0⟩
            exact card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, by simp [req, hu0]⟩⟩
          · push Not at h0
            have hu1 : use1 = true := decide_eq_true ⟨hsB, h0⟩
            exact card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_univ _, by simp [req, hu1]⟩⟩
        · rw [if_neg hvB]; exact Nat.zero_le _
  have hbuild := build_precover_dynamic_future L S cols hcols_inj needV req hneed_le (by
    intro t
    have hgood0 : 6 ≤ ((L.filter fun e => e.card = 2 ∧ v₀ ∈ e).filter fun e => Disjoint e (S (cols t))).card := by
      have hlb := avail_lb_hit_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 (S (cols t)) v₀ (hv0_not (cols t))
      rw [hS6 (cols t), hd0, if_neg h0b] at hlb; omega
    have hgood1 : t.val < 5 → 4 ≤ ((L.filter fun e => e.card = 2 ∧ v₁ ∈ e).filter fun e => Disjoint e (S (cols t))).card := fun ht => by
      have hlb := avail_lb_hit_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 (S (cols t)) v₁ (hv1_not (cols t) (hcols_ne5 t ht))
      rw [hS6 (cols t), hd1, if_neg h1b] at hlb; omega
    have hgood2 : t.val < 5 → 4 ≤ ((L.filter fun e => e.card = 2 ∧ v₂ ∈ e).filter fun e => Disjoint e (S (cols t))).card := fun ht => by
      have hlb := avail_lb_hit_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 (S (cols t)) v₂ (hv2_not (cols t) (hcols_ne5 t ht))
      rw [hS6 (cols t), hd2, if_neg h2b] at hlb; omega
    have hgoods : s ∈ Bopt → s ∉ S (cols t) →
        1 ≤ ((L.filter fun e => e.card = 2 ∧ s ∈ e).filter fun e => Disjoint e (S (cols t))).card := fun hsB hsnot => by
      have hlb := avail_lb_hit_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 (S (cols t)) s hsnot
      have hsb1 := (mem_filter.mp hsB).1; have hsd2 : ((L.filter fun b => 3 ≤ b.card).filter fun b => s ∈ b).card ≤ 2 := (mem_filter.mp hsB).2
      rw [hS6 (cols t), if_pos hsb1] at hlb; omega
    -- Check fut lower bounds for v₀, v₁, v₂!
    have hfut0 : ∀ k : Fin 6, 5 - k.val ≤ (univ.filter fun t' : Fin 6 => k.1 < t'.1 ∧ v₀ ∈ req t').card := by
      intro k
      have hsub : (univ.filter fun t' : Fin 6 => k.1 < t'.1) ⊆
          (univ.filter fun t' : Fin 6 => k.1 < t'.1 ∧ v₀ ∈ req t') := fun t' ht' => by
        refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht').2, ?_⟩
        fin_cases t' <;> simp [req] <;> split_ifs <;> simp
      have hcard : (univ.filter fun t' : Fin 6 => k.1 < t'.1).card = 5 - k.val := by
        fin_cases k <;> decide
      exact hcard ▸ card_le_card hsub
    fin_cases t
    · -- t = 0
      by_cases hu0 : use0 = true
      · have hsB : s ∈ Bopt := (of_decide_eq_true hu0).1
        have hsnot : s ∉ S (cols 0) := (of_decide_eq_true hu0).2
        obtain ⟨hs0, hs1, hs2⟩ := hsb_ne hsB
        refine ⟨4, fun i => if i.1 = 0 then s else if i.1 = 1 then v₁ else if i.1 = 2 then v₂ else v₀, ?_, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h01 | exact absurd hab h01.symm | exact absurd hab h02 | exact absurd hab h02.symm | exact absurd hab h12 | exact absurd hab h12.symm | exact absurd hab hs0 | exact absurd hab hs0.symm | exact absurd hab hs1 | exact absurd hab hs1.symm | exact absurd hab hs2 | exact absurd hab hs2.symm
        · ext x; simp only [req, hu0, ↓reduceIte, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl); exact ⟨3, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨0, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · intro i; fin_cases i
          · have hg := hgoods hsB hsnot; dsimp only at hg; dsimp only [needV]; simp only [↓reduceIte, hs0, hs1, hs2, or_self, if_pos hsB]; omega
          · have hg := hgood1 (by decide); dsimp only at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, h01.symm, true_or]
            have hf : 3 ≤ (univ.filter fun t' : Fin 6 => 0 < t'.1 ∧ v₁ ∈ req t').card := by
              have hsub : ({1, 2, 4} : Finset (Fin 6)) ⊆ univ.filter fun t' : Fin 6 => 0 < t'.1 ∧ v₁ ∈ req t' := by
                intro x hx; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> (simp only [mem_filter, mem_univ, true_and, req]; refine ⟨by decide, ?_⟩; try split_ifs <;> simp)
              exact (by decide : 3 ≤ ({1, 2, 4} : Finset (Fin 6)).card).trans (card_le_card hsub)
            change 2 + min _ (4 - 1 - _) ≤ _; omega
          · have hg := hgood2 (by decide); dsimp only at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, h02.symm, or_true]
            have hf : 3 ≤ (univ.filter fun t' : Fin 6 => 0 < t'.1 ∧ v₂ ∈ req t').card := by
              have hsub : ({1, 2, 3} : Finset (Fin 6)) ⊆ univ.filter fun t' : Fin 6 => 0 < t'.1 ∧ v₂ ∈ req t' := by
                intro x hx; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> (simp only [mem_filter, mem_univ, true_and, req]; refine ⟨by decide, ?_⟩; try split_ifs <;> simp)
              exact (by decide : 3 ≤ ({1, 2, 3} : Finset (Fin 6)).card).trans (card_le_card hsub)
            change 3 + min _ (4 - 1 - _) ≤ _; omega
          · have hg := hgood0; dsimp only at hg; have hf : 5 ≤ (univ.filter fun t' : Fin 6 => 0 < t'.1 ∧ v₀ ∈ req t').card := hfut0 0
            dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; change 4 + min _ (6 - 1 - _) ≤ _; omega
      · have hu0f : use0 = false := Bool.eq_false_iff.mpr hu0
        refine ⟨3, fun i => if i.1 = 0 then v₁ else if i.1 = 1 then v₂ else v₀, ?_, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h01 | exact absurd hab h01.symm | exact absurd hab h02 | exact absurd hab h02.symm | exact absurd hab h12 | exact absurd hab h12.symm
        · ext x; simp only [req, hu0f, Bool.false_eq_true, ↓reduceIte, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl); exact ⟨2, rfl⟩; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · intro i; fin_cases i
          · have hg := hgood1 (by decide); dsimp only at hg; dsimp only [needV]; simp only [↓reduceIte, h01.symm, true_or]
            have hf : 3 ≤ (univ.filter fun t' : Fin 6 => 0 < t'.1 ∧ v₁ ∈ req t').card := by
              have hsub : ({1, 2, 4} : Finset (Fin 6)) ⊆ univ.filter fun t' : Fin 6 => 0 < t'.1 ∧ v₁ ∈ req t' := by
                intro x hx; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> (simp only [mem_filter, mem_univ, true_and, req]; refine ⟨by decide, ?_⟩; try split_ifs <;> simp)
              exact (by decide : 3 ≤ ({1, 2, 4} : Finset (Fin 6)).card).trans (card_le_card hsub)
            change 1 + min _ (4 - 1 - _) ≤ _; omega
          · have hg := hgood2 (by decide); dsimp only at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, h02.symm, or_true]
            have hf : 3 ≤ (univ.filter fun t' : Fin 6 => 0 < t'.1 ∧ v₂ ∈ req t').card := by
              have hsub : ({1, 2, 3} : Finset (Fin 6)) ⊆ univ.filter fun t' : Fin 6 => 0 < t'.1 ∧ v₂ ∈ req t' := by
                intro x hx; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> (simp only [mem_filter, mem_univ, true_and, req]; refine ⟨by decide, ?_⟩; try split_ifs <;> simp)
              exact (by decide : 3 ≤ ({1, 2, 3} : Finset (Fin 6)).card).trans (card_le_card hsub)
            change 2 + min _ (4 - 1 - _) ≤ _; omega
          · have hg := hgood0; dsimp only at hg; have hf : 5 ≤ (univ.filter fun t' : Fin 6 => 0 < t'.1 ∧ v₀ ∈ req t').card := hfut0 0
            dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; change 3 + min _ (6 - 1 - _) ≤ _; omega
    · -- t = 1
      by_cases hu1 : use1 = true
      · have hsB : s ∈ Bopt := (of_decide_eq_true hu1).1
        have hsin0 : s ∈ S (cols 0) := (of_decide_eq_true hu1).2
        have hsnot1 : s ∉ S (cols 1) := (hs_slot hsB).resolve_left (not_not.mpr hsin0)
        obtain ⟨hs0, hs1, hs2⟩ := hsb_ne hsB
        refine ⟨4, fun i => if i.1 = 0 then s else if i.1 = 1 then v₁ else if i.1 = 2 then v₂ else v₀, ?_, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h01 | exact absurd hab h01.symm | exact absurd hab h02 | exact absurd hab h02.symm | exact absurd hab h12 | exact absurd hab h12.symm | exact absurd hab hs0 | exact absurd hab hs0.symm | exact absurd hab hs1 | exact absurd hab hs1.symm | exact absurd hab hs2 | exact absurd hab hs2.symm
        · ext x; simp only [req, hu1, ↓reduceIte, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl); exact ⟨3, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨0, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · intro i; fin_cases i
          · have hg := hgoods hsB hsnot1; dsimp only at hg; dsimp only [needV]; simp only [↓reduceIte, hs0, hs1, hs2, or_self, if_pos hsB]; omega
          · have hg := hgood1 (by decide); dsimp only at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, h01.symm, true_or]
            have hf : 2 ≤ (univ.filter fun t' : Fin 6 => 1 < t'.1 ∧ v₁ ∈ req t').card := by
              have hsub : ({2, 4} : Finset (Fin 6)) ⊆ univ.filter fun t' : Fin 6 => 1 < t'.1 ∧ v₁ ∈ req t' := by
                intro x hx; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl <;> simp [req]
              exact (by decide : 2 ≤ ({2, 4} : Finset (Fin 6)).card).trans (card_le_card hsub)
            change 2 + min _ (4 - 1 - _) ≤ _; omega
          · have hg := hgood2 (by decide); dsimp only at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, h02.symm, or_true]
            have hf : 2 ≤ (univ.filter fun t' : Fin 6 => 1 < t'.1 ∧ v₂ ∈ req t').card := by
              have hsub : ({2, 3} : Finset (Fin 6)) ⊆ univ.filter fun t' : Fin 6 => 1 < t'.1 ∧ v₂ ∈ req t' := by
                intro x hx; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl <;> simp [req]
              exact (by decide : 2 ≤ ({2, 3} : Finset (Fin 6)).card).trans (card_le_card hsub)
            change 3 + min _ (4 - 1 - _) ≤ _; omega
          · have hg := hgood0; dsimp only at hg; have hf : 4 ≤ (univ.filter fun t' : Fin 6 => 1 < t'.1 ∧ v₀ ∈ req t').card := hfut0 1
            dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; change 4 + min _ (6 - 1 - _) ≤ _; omega
      · have hu1f : use1 = false := Bool.eq_false_iff.mpr hu1
        refine ⟨3, fun i => if i.1 = 0 then v₁ else if i.1 = 1 then v₂ else v₀, ?_, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h01 | exact absurd hab h01.symm | exact absurd hab h02 | exact absurd hab h02.symm | exact absurd hab h12 | exact absurd hab h12.symm
        · ext x; simp only [req, hu1f, Bool.false_eq_true, ↓reduceIte, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl); exact ⟨2, rfl⟩; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · intro i; fin_cases i
          · have hg := hgood1 (by decide); dsimp only at hg; dsimp only [needV]; simp only [↓reduceIte, h01.symm, true_or]
            have hf : 2 ≤ (univ.filter fun t' : Fin 6 => 1 < t'.1 ∧ v₁ ∈ req t').card := by
              have hsub : ({2, 4} : Finset (Fin 6)) ⊆ univ.filter fun t' : Fin 6 => 1 < t'.1 ∧ v₁ ∈ req t' := by
                intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [req]
              exact (by decide : 2 ≤ ({2, 4} : Finset (Fin 6)).card).trans (card_le_card hsub)
            change 1 + min _ (4 - 1 - _) ≤ _; omega
          · have hg := hgood2 (by decide); dsimp only at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, h02.symm, or_true]
            have hf : 2 ≤ (univ.filter fun t' : Fin 6 => 1 < t'.1 ∧ v₂ ∈ req t').card := by
              have hsub : ({2, 3} : Finset (Fin 6)) ⊆ univ.filter fun t' : Fin 6 => 1 < t'.1 ∧ v₂ ∈ req t' := by
                intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [req]
              exact (by decide : 2 ≤ ({2, 3} : Finset (Fin 6)).card).trans (card_le_card hsub)
            change 2 + min _ (4 - 1 - _) ≤ _; omega
          · have hg := hgood0; dsimp only at hg; have hf : 4 ≤ (univ.filter fun t' : Fin 6 => 1 < t'.1 ∧ v₀ ∈ req t').card := hfut0 1
            dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; change 3 + min _ (6 - 1 - _) ≤ _; omega
    · -- t = 2: {v₁, v₂, v₀}
      refine ⟨3, fun i => if i.1 = 0 then v₁ else if i.1 = 1 then v₂ else v₀, ?_, ?_, ?_⟩
      · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h01 | exact absurd hab h01.symm | exact absurd hab h02 | exact absurd hab h02.symm | exact absurd hab h12 | exact absurd hab h12.symm
      · ext x; simp only [req, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl); exact ⟨2, rfl⟩; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · intro i; fin_cases i
        · have hg := hgood1 (by decide); dsimp only at hg; dsimp only [needV]; simp only [↓reduceIte, h01.symm, true_or]
          have hf : 1 ≤ (univ.filter fun t' : Fin 6 => 2 < t'.1 ∧ v₁ ∈ req t').card :=
            card_pos.mpr ⟨4, mem_filter.mpr ⟨mem_univ _, by decide, by simp [req]⟩⟩
          change 1 + min _ (4 - 1 - _) ≤ _; omega
        · have hg := hgood2 (by decide); dsimp only at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, h02.symm, or_true]
          have hf : 1 ≤ (univ.filter fun t' : Fin 6 => 2 < t'.1 ∧ v₂ ∈ req t').card :=
            card_pos.mpr ⟨3, mem_filter.mpr ⟨mem_univ _, by decide, by simp [req]⟩⟩
          change 2 + min _ (4 - 1 - _) ≤ _; omega
        · have hg := hgood0; dsimp only at hg; have hf : 3 ≤ (univ.filter fun t' : Fin 6 => 2 < t'.1 ∧ v₀ ∈ req t').card := hfut0 2
          dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; change 3 + min _ (6 - 1 - _) ≤ _; omega
    · -- t = 3: {v₂, v₀}
      refine ⟨2, fun i => if i.1 = 0 then v₂ else v₀, ?_, ?_, ?_⟩
      · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h02 | exact absurd hab h02.symm
      · ext x; simp only [req, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl); exact ⟨1, rfl⟩; exact ⟨0, rfl⟩
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · intro i; fin_cases i
        · have hg := hgood2 (by decide); dsimp only at hg; dsimp only [needV]; simp only [↓reduceIte, h02.symm, or_true]
          change 1 + min _ (4 - 1 - _) ≤ _; omega
        · have hg := hgood0; dsimp only at hg; have hf : 2 ≤ (univ.filter fun t' : Fin 6 => 3 < t'.1 ∧ v₀ ∈ req t').card := hfut0 3
          dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; change 2 + min _ (6 - 1 - _) ≤ _; omega
    · -- t = 4: {v₁, v₀}
      refine ⟨2, fun i => if i.1 = 0 then v₁ else v₀, ?_, ?_, ?_⟩
      · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h01 | exact absurd hab h01.symm
      · ext x; simp only [req, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl); exact ⟨1, rfl⟩; exact ⟨0, rfl⟩
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · intro i; fin_cases i
        · have hg := hgood1 (by decide); dsimp only at hg; dsimp only [needV]; simp only [↓reduceIte, h01.symm, true_or]
          change 1 + min _ (4 - 1 - _) ≤ _; omega
        · have hg := hgood0; dsimp only at hg; have hf : 1 ≤ (univ.filter fun t' : Fin 6 => 4 < t'.1 ∧ v₀ ∈ req t').card := hfut0 4
          dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte]; change 2 + min _ (6 - 1 - _) ≤ _; omega
    · -- t = 5: {v₀}
      refine ⟨1, fun _ => v₀, fun a b _ => Subsingleton.elim a b, ?_, ?_⟩
      · ext x; simp [req]
      · intro i; fin_cases i; have hg := hgood0; dsimp only at hg; dsimp only [needV]; simp only [↓reduceIte]; change 1 + min _ (6 - 1 - _) ≤ _; omega)
  obtain ⟨N6, hN6_sub, hN6_match, hN6_disjS, hN6_pdisj, hN6_cov⟩ := hbuild
  let c3' : ↑L3 → Fin 7 := fun A =>
    if h : A.1 = b₁ then 6 else (c3 ⟨A.1, hT.symm ▸ mem_erase.mpr ⟨h, A.2⟩⟩).castSucc
  let N0 : Fin 7 → Finset (Finset (Fin 13)) := fun c => if h : c.val < 6 then N6 ⟨c.val, h⟩ else ∅
  have hbi0 : Finset.univ.biUnion N0 = Finset.univ.biUnion N6 := by
    ext e; simp only [mem_biUnion, mem_univ, true_and, N0]
    constructor
    · rintro ⟨c, hc⟩; split_ifs at hc with h; exact ⟨⟨c.val, h⟩, hc⟩; exact absurd hc (notMem_empty _)
    · rintro ⟨c, hc⟩; exact ⟨c.castSucc, by simp [c.isLt, hc]⟩
  exact close_of_k7_beta_precover L hsize hlin hcov b₁ hb₁L hb₁4 hb3 hMcore c3'
    (fun A B hAB hint => by
      dsimp only [c3']; split_ifs with hA hB hB
      · exact absurd (Subtype.ext (hA.trans hB.symm)) hAB
      · exact Fin.ne_of_val_ne (by simp; omega)
      · exact Fin.ne_of_val_ne (by simp; omega)
      · intro heq; exact hc3 ⟨A.1, hT.symm ▸ mem_erase.mpr ⟨hA, A.2⟩⟩
          ⟨B.1, hT.symm ▸ mem_erase.mpr ⟨hB, B.2⟩⟩ (fun h => hAB (Subtype.ext (Subtype.mk.inj h))) hint
          (Fin.castSucc_inj.mp heq))
    (fun A hA => by dsimp only [c3'] at hA; split_ifs at hA with h; exact h; exact absurd (congrArg Fin.val hA) (by simp; omega))
    N0
    (fun c => by dsimp only [N0]; split_ifs with h; exact hN6_sub ⟨c.val, h⟩; exact empty_subset _)
    (fun c => by dsimp only [N0]; split_ifs with h; exact hN6_match ⟨c.val, h⟩; exact fun _ he => absurd he (notMem_empty _))
    (fun A e he => by
      dsimp only [c3', N0] at he; split_ifs at he with hA hlt hlt
      · omega
      · exact absurd he (notMem_empty _)
      · have hdj := hN6_disjS (c3 ⟨A.1, hT.symm ▸ mem_erase.mpr ⟨hA, A.2⟩⟩) e he
        exact disjoint_left.mpr fun z hzA hze =>
          disjoint_left.mp hdj hze (mem_biUnion.mpr ⟨⟨A.1, hT.symm ▸ mem_erase.mpr ⟨hA, A.2⟩⟩,
            mem_filter.mpr ⟨mem_univ _, rfl⟩, hzA⟩)
      · exfalso
        have := (c3 ⟨A.1, hT.symm ▸ mem_erase.mpr ⟨hA, A.2⟩⟩).isLt
        simp only [Fin.val_castSucc] at hlt; omega)
    (fun c₁ c₂ hne => by
      dsimp only [N0]; split_ifs with h1 h2
      · exact hN6_pdisj ⟨c₁.val, h1⟩ ⟨c₂.val, h2⟩ (fun h => hne (Fin.ext (Fin.mk.inj h)))
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _)
    (by simp [N0]) s
    (fun v hv => by
      rw [hbi0]
      have hdeg := deg_eq_12_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 v
      have hsp := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N6)
      have hcv := hN6_cov v
      dsimp only [needV] at hcv
      by_cases hv0 : v = v₀
      · subst hv0; rw [if_pos rfl] at hcv; rw [hd0, if_neg h0b] at hdeg; omega
      · by_cases hv1 : v = v₁
        · subst hv1; rw [if_neg hv0, if_pos (Or.inl rfl)] at hcv; rw [hd1, if_neg h1b] at hdeg; omega
        · by_cases hv2 : v = v₂
          · subst hv2; rw [if_neg hv0, if_pos (Or.inr rfl)] at hcv; rw [hd2, if_neg h2b] at hdeg; omega
          · obtain ⟨hvb1, hvd2⟩ := hrest v hv0 hv1 hv2 hv
            have hvB : v ∈ Bopt := mem_filter.mpr ⟨hvb1, hv⟩
            rw [if_neg hv0, if_neg (by rintro (rfl | rfl); exact hv1 rfl; exact hv2 rfl), if_pos hvB] at hcv
            rw [hvd2, if_pos hvb1] at hdeg; omega)
    (fun v hv hvs hvb1 => by
      exfalso
      have hvB : v ∈ Bopt := mem_filter.mpr ⟨hvb1, hv⟩
      exact hvs (hBopt_sub v hvB))

/-- Helper: if `x ∈ t ∈ T` and every `v ∈ t` has `d_3 v = 1`, then `Disjoint t b₁`. -/
private lemma disjoint_of_isolated (L T : Finset (Finset (Fin 13)))
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hT : T = (L.filter fun b => 3 ≤ b.card).erase b₁)
    (t_iso : ↑T)
    (hiso : ∀ w ∈ t_iso.1, ((L.filter fun b => 3 ≤ b.card).filter fun b => w ∈ b).card = 1) :
    Disjoint t_iso.1 b₁ := by
  let L3 := L.filter fun b => 3 ≤ b.card
  have htT' : t_iso.1 ∈ L3.erase b₁ := hT ▸ t_iso.2
  have htne : t_iso.1 ≠ b₁ := (mem_erase.mp htT').1
  have htL3 : t_iso.1 ∈ L3 := (mem_erase.mp htT').2
  have hb₁3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
  rw [disjoint_left]
  intro w hwt hwb
  have hsub : ({t_iso.1, b₁} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => w ∈ b := by
    intro B hB; simp only [mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl
    · exact mem_filter.mpr ⟨htL3, hwt⟩
    · exact mem_filter.mpr ⟨hb₁3, hwb⟩
  have h2 : 2 ≤ (L3.filter fun b => w ∈ b).card := by
    have := card_le_card hsub; rw [card_pair htne] at this; exact this
  have h1 : (L3.filter fun b => w ∈ b).card = 1 := hiso w hwt; omega

set_option maxHeartbeats 1200000 in
/-- Close any instance containing an isolated triple `t_iso ∈ T` (`∀ w ∈ t_iso, d_3 w = 1`).
Moves `t_iso` into color `6` alongside `b₁` (disjoint), leaving `c_iso` of size `3`,
and uses an explicit zero-hit `k = 7` schedule (`N 6 = ∅`) whose tight set is a star! -/
theorem close_isolated_triple (L T : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hT : T = (L.filter fun b => 3 ≤ b.card).erase b₁)
    (hΔ : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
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
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hcol2 : ∀ c : Fin 6, (univ.filter fun A : ↑T => c3 A = c).card = 2)
    (hS6 : ∀ c : Fin 6, ((univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1).card = 6)
    (t_iso : ↑T)
    (hiso : ∀ w ∈ t_iso.1, ((L.filter fun b => 3 ≤ b.card).filter fun b => w ∈ b).card = 1) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 (v : Fin 13) : ℕ := (L3.filter fun b => v ∈ b).card
  have hdisj_b : Disjoint t_iso.1 b₁ := disjoint_of_isolated L T b₁ hb₁L hb₁4 hT t_iso hiso
  have htT' : t_iso.1 ∈ L3.erase b₁ := hT ▸ t_iso.2
  have htL3 : t_iso.1 ∈ L3 := (mem_erase.mp htT').2
  have ht3 : t_iso.1.card = 3 := by
    obtain ⟨hne, hL3⟩ := mem_erase.mp htT'
    obtain ⟨hL, hge⟩ := mem_filter.mp hL3
    have := hb3 t_iso.1 hL hne; omega
  obtain ⟨v₀, v₁, v₂, h01, h02, h12, ht_eq⟩ := card_eq_three.mp ht3
  have hv0t : v₀ ∈ t_iso.1 := ht_eq.symm ▸ mem_insert_self v₀ _
  have hv1t : v₁ ∈ t_iso.1 := ht_eq.symm ▸ mem_insert_of_mem (mem_insert_self v₁ _)
  have hv2t : v₂ ∈ t_iso.1 := ht_eq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self v₂))
  have hT12 : T.card = 12 := by
    have hsum : (univ : Finset ↑T).card = ∑ c : Fin 6, (univ.filter fun A : ↑T => c3 A = c).card :=
      card_eq_sum_card_fiberwise (f := c3) (t := univ) fun _ _ => mem_univ _
    simp_rw [hcol2, sum_const, card_univ, Fintype.card_fin] at hsum
    simpa [Fintype.card_coe] using hsum
  -- Sum of deficits outside t_iso is 3!
  have hsum_def : ∑ v : Fin 13, (4 - d3 v) = 12 := by
    have hb₁3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
    have hsum_deg : ∑ v : Fin 13, d3 v = 4 + 3 * T.card := by
      have h1 : ∑ v : Fin 13, d3 v = ∑ b ∈ L3, b.card := by
        simp_rw [d3, card_filter]; rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_; rw [← card_filter, filter_mem_eq_inter, univ_inter]
      rw [h1, ← add_sum_erase L3 (fun b => b.card) hb₁3, hb₁4, ← hT]
      have h3 : ∑ b ∈ T, b.card = ∑ _b ∈ T, 3 := sum_congr rfl fun b hb => by
        obtain ⟨hne, hbL3⟩ := mem_erase.mp (hT ▸ hb)
        obtain ⟨hbL, hge⟩ := mem_filter.mp hbL3
        have := hb3 b hbL hne; omega
      rw [h3, sum_const, smul_eq_mul, mul_comm]
    have h52 : ∑ v : Fin 13, (4 - d3 v) + ∑ v : Fin 13, d3 v = 52 := by
      rw [← sum_add_distrib]
      have h4 : ∀ v : Fin 13, (4 - d3 v) + d3 v = 4 := fun v => Nat.sub_add_cancel (hΔ v)
      simp_rw [h4, sum_const, card_univ, Fintype.card_fin]; decide
    omega
  have hsum_iso : ∑ v ∈ t_iso.1, (4 - d3 v) = 9 := by
    have : ∑ v ∈ t_iso.1, (4 - d3 v) = ∑ _v ∈ t_iso.1, 3 := sum_congr rfl fun v hv => by
      have h1 : d3 v = 1 := hiso v hv; omega
    rw [this, sum_const, ht3]; decide
  have hsum_out : ∑ v ∈ univ \ t_iso.1, (4 - d3 v) = 3 := by
    have hsp := sum_sdiff (subset_univ t_iso.1) (f := fun v => 4 - d3 v)
    omega
  -- Define S' c = union of triples in T \ {t_iso} of color c!
  let c_iso : Fin 6 := c3 t_iso
  let S' (c : Fin 6) : Finset (Fin 13) :=
    ((univ.erase t_iso).filter fun A : ↑T => c3 A = c).biUnion fun A => A.1
  have hS'_card : ∀ c : Fin 6, (S' c).card = if c = c_iso then 3 else 6 := by
    intro c
    by_cases hc : c = c_iso
    · rw [if_pos hc]
      have hmem : t_iso ∈ univ.filter fun A : ↑T => c3 A = c := mem_filter.mpr ⟨mem_univ _, hc.symm⟩
      have heq : (univ.erase t_iso).filter (fun A : ↑T => c3 A = c) =
          (univ.filter fun A : ↑T => c3 A = c).erase t_iso := by
        ext A; simp only [mem_filter, mem_erase, mem_univ, true_and]; tauto
      have h1 : ((univ.erase t_iso).filter fun A : ↑T => c3 A = c).card = 1 := by
        rw [heq, card_erase_of_mem hmem, hcol2 c]
      obtain ⟨A, hA⟩ := card_eq_one.mp h1
      rw [show S' c = A.1 by dsimp only [S']; rw [hA]; simp]
      obtain ⟨hne, hAL3⟩ := mem_erase.mp (by rw [← hT]; exact A.2)
      obtain ⟨hAL, hge⟩ := mem_filter.mp hAL3
      have := hb3 A.1 hAL hne; omega
    · rw [if_neg hc]
      have heq : (univ.erase t_iso).filter (fun A : ↑T => c3 A = c) =
          univ.filter fun A : ↑T => c3 A = c := by
        ext A; simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
        exact ⟨fun h => h.2, fun h => ⟨fun h' => hc (h.symm.trans (congrArg c3 h')), h⟩⟩
      simp only [S', heq]; exact hS6 c
  -- No vertex of t_iso lies in S' c for any c!
  have hiso_not_S' : ∀ v ∈ t_iso.1, ∀ c : Fin 6, v ∉ S' c := by
    intro v hvt c hvS
    obtain ⟨A, hAf, hvA⟩ := mem_biUnion.mp hvS
    have hAne : A ≠ t_iso := (mem_erase.mp (mem_filter.mp hAf).1).1
    have hA_ne_t : A.1 ≠ t_iso.1 := fun h => hAne (Subtype.ext h)
    have hAL3 : A.1 ∈ L3 := (mem_erase.mp (by rw [← hT]; exact A.2)).2
    have hsub : ({A.1, t_iso.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
      intro B hB; simp only [mem_insert, mem_singleton] at hB
      rcases hB with rfl | rfl
      · exact mem_filter.mpr ⟨hAL3, hvA⟩
      · exact mem_filter.mpr ⟨htL3, hvt⟩
    have h2 : 2 ≤ (L3.filter fun b => v ∈ b).card := by
      have := card_le_card hsub; rw [card_pair hA_ne_t] at this; exact this
    have h1 : (L3.filter fun b => v ∈ b).card = 1 := hiso v hvt; omega
  -- Every z ∉ t_iso with z ∉ S' c has >= 3 L2-edges disjoint from S' c (namely {z, v₀}, {z, v₁}, {z, v₂})!
  have havail_ge3 : ∀ z : Fin 13, z ∉ t_iso.1 → ∀ c : Fin 6, z ∉ S' c →
      3 ≤ ((L.filter fun e => e.card = 2 ∧ z ∈ e).filter fun e => Disjoint e (S' c)).card := by
    intro z hzt c hzS
    have hpair : ∀ v ∈ t_iso.1, ({z, v} : Finset (Fin 13)) ∈
        (L.filter fun e => e.card = 2 ∧ z ∈ e).filter fun e => Disjoint e (S' c) := by
      intro v hvt
      have hzv : z ≠ v := fun h => hzt (h ▸ hvt)
      obtain ⟨e, heL, hze, hve⟩ := hcov z v hzv
      have he2 : e.card = 2 := by
        by_contra hne2
        have hge3 : 3 ≤ e.card := by have := hsize e heL; omega
        have heL3 : e ∈ L3 := mem_filter.mpr ⟨heL, hge3⟩
        have he_ne_t : e ≠ t_iso.1 := fun h => hzt (h ▸ hze)
        have hsub : ({e, t_iso.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
          intro B hB; simp only [mem_insert, mem_singleton] at hB
          rcases hB with rfl | rfl
          · exact mem_filter.mpr ⟨heL3, hve⟩
          · exact mem_filter.mpr ⟨htL3, hvt⟩
        have h2 : 2 ≤ (L3.filter fun b => v ∈ b).card := by
          have := card_le_card hsub; rw [card_pair he_ne_t] at this; exact this
        have h1 : (L3.filter fun b => v ∈ b).card = 1 := hiso v hvt; omega
      have heq : ({z, v} : Finset (Fin 13)) = e :=
        eq_of_subset_of_card_le (fun u hu => by
          rcases mem_insert.mp hu with rfl | hu'
          · exact hze
          · exact (mem_singleton.mp hu') ▸ hve) (by rw [card_pair hzv, he2])
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨heq ▸ heL, heq ▸ he2, mem_insert_self z _⟩, ?_⟩
      exact disjoint_left.mpr fun u hu huS => by
        rcases mem_insert.mp hu with rfl | hu'
        · exact hzS huS
        · exact hiso_not_S' v hvt c ((mem_singleton.mp hu') ▸ huS)
    have hsub : t_iso.1.image (fun v => ({z, v} : Finset (Fin 13))) ⊆
        (L.filter fun e => e.card = 2 ∧ z ∈ e).filter fun e => Disjoint e (S' c) := by
      intro e he; obtain ⟨v, hvt, rfl⟩ := mem_image.mp he; exact hpair v hvt
    have hinj : Set.InjOn (fun v : Fin 13 => ({z, v} : Finset (Fin 13))) (t_iso.1 : Set (Fin 13)) := by
      intro a ha b hb hab
      have hza : z ≠ a := fun h => hzt (h ▸ ha)
      have ha_in : a ∈ ({z, b} : Finset (Fin 13)) := by dsimp only at hab; rw [← hab]; exact mem_insert_of_mem (mem_singleton_self a)
      rcases mem_insert.mp ha_in with h | h
      · exact absurd h.symm hza
      · exact mem_singleton.mp h
    have hcard_im := card_image_of_injOn hinj
    have := card_le_card hsub; omega
  -- Helper: any z ∉ t_iso has at least `6 - d3 z + (if z ∈ b₁ then 1 else 0)` free colors in Fin 6!
  have hfree_card : ∀ z : Fin 13, z ∉ t_iso.1 →
      6 - (d3 z - (if z ∈ b₁ then 1 else 0)) ≤ (univ.filter fun c : Fin 6 => z ∉ S' c).card := by
    intro z _
    have hin_le : (univ.filter fun c : Fin 6 => z ∈ S' c).card ≤ d3 z - (if z ∈ b₁ then 1 else 0) := by
      -- Map each c with z ∈ S' c to a triple A ∈ T with z ∈ A and c3 A = c!
      have hmap : ∀ c ∈ univ.filter (fun c : Fin 6 => z ∈ S' c),
          ∃ A : ↑T, A ≠ t_iso ∧ c3 A = c ∧ z ∈ A.1 := by
        intro c hc
        obtain ⟨A, hAf, hzA⟩ := mem_biUnion.mp (mem_filter.mp hc).2
        exact ⟨A, (mem_erase.mp (mem_filter.mp hAf).1).1, (mem_filter.mp hAf).2, hzA⟩
      have hT_le : (T.filter fun B => z ∈ B).card = d3 z - (if z ∈ b₁ then 1 else 0) := by
        have heq : T.filter (fun B => z ∈ B) = (L3.filter fun B => z ∈ B).erase b₁ := by
          rw [show T = L3.erase b₁ from hT]; ext B; simp only [mem_filter, mem_erase]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        rw [heq]
        by_cases hzb : z ∈ b₁
        · rw [if_pos hzb, card_erase_of_mem (mem_filter.mpr ⟨mem_filter.mpr ⟨hb₁L, by omega⟩, hzb⟩)]
        · have hnot : b₁ ∉ L3.filter fun B => z ∈ B := fun h => hzb (mem_filter.mp h).2
          rw [if_neg hzb, erase_eq_of_notMem hnot]; change d3 z = d3 z - 0; omega
      rw [← hT_le]
      -- Each c ∈ filter maps injectively into T.filter (z ∈ ·) via c3!
      have hsub_im : univ.filter (fun c : Fin 6 => z ∈ S' c) ⊆
          (univ.filter fun A : ↑T => z ∈ A.1).image c3 := by
        intro c hc; obtain ⟨A, _, hcA, hzA⟩ := hmap c hc
        exact mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, hzA⟩, hcA⟩
      have hcard_eq : (univ.filter fun A : ↑T => z ∈ A.1).card = (T.filter fun B => z ∈ B).card := by
        refine Finset.card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun B hB => ⟨⟨B, (mem_filter.mp hB).1⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hB).2⟩, rfl⟩)
      exact (card_le_card hsub_im).trans (card_image_le.trans (le_of_eq hcard_eq))
    have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (p := fun c => z ∈ S' c)
    rw [card_univ, Fintype.card_fin] at hsp; omega
  -- Enumerate Fin 6 as cols : Fin 6 → Fin 6 with cols 5 = c_iso!
  have hrem5 : (univ.erase c_iso).card = 5 := by
    rw [card_erase_of_mem (mem_univ c_iso), card_univ, Fintype.card_fin]
  let e5 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrem5] : Fintype.card ↑(univ.erase c_iso) = 5)
  let cols : Fin 6 → Fin 6 := fun t => if ht : t.val < 5 then (e5.symm ⟨t.val, ht⟩).1 else c_iso
  have hcols_inj : Function.Injective cols := by
    intro a b hab; dsimp only [cols] at hab; split_ifs at hab with ha hb1 hb2
    · exact Fin.ext (Fin.mk.inj (e5.symm.injective (Subtype.ext hab)))
    · exact absurd hab (mem_erase.mp (e5.symm ⟨a.val, ha⟩).2).1
    · exact absurd hab.symm (mem_erase.mp (e5.symm ⟨b.val, hb2⟩).2).1
    · exact Fin.ext (by omega)
  have hcols_bij : Function.Bijective cols := (Fintype.bijective_iff_injective_and_card cols).mpr ⟨hcols_inj, rfl⟩
  have hcols5 : cols 5 = c_iso := by simp [cols]
  have hcols_ne5 : ∀ t : Fin 6, t.val < 5 → cols t ≠ c_iso := fun t ht => by
    simp only [cols, dif_pos ht]; exact (mem_erase.mp (e5.symm ⟨t.val, ht⟩).2).1
  -- Construct extra assignment `extV : Fin 6 → Option (Fin 13)` and star center `s : Fin 13`!
  let Pout : Finset (Fin 13) := (univ \ t_iso.1).filter fun v => d3 v ≤ 2
  let D3 : Finset (Fin 13) := (univ \ t_iso.1).filter fun v => d3 v = 3 ∧ v ∉ b₁
  have hPout_le1 : Pout.card ≤ 1 := by
    have hge : 2 * Pout.card ≤ ∑ v ∈ univ \ t_iso.1, (4 - d3 v) := by
      calc 2 * Pout.card = ∑ _v ∈ Pout, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ Pout, (4 - d3 v) := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
        _ ≤ ∑ v ∈ univ \ t_iso.1, (4 - d3 v) := sum_le_sum_of_subset (filter_subset _ _)
    omega
  have hD3_le : 2 * Pout.card + D3.card ≤ 3 := by
    have hdisj : Disjoint Pout D3 := disjoint_left.mpr fun v h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.1; omega
    have hsub : Pout ∪ D3 ⊆ univ \ t_iso.1 := union_subset (filter_subset _ _) (filter_subset _ _)
    have hge : 2 * Pout.card + D3.card ≤ ∑ v ∈ Pout ∪ D3, (4 - d3 v) := by
      rw [sum_union hdisj]
      have h1 : 2 * Pout.card ≤ ∑ v ∈ Pout, (4 - d3 v) := by
        calc 2 * Pout.card = ∑ _v ∈ Pout, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ Pout, (4 - d3 v) := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
      have h2 : D3.card ≤ ∑ v ∈ D3, (4 - d3 v) := by
        calc D3.card = ∑ _v ∈ D3, 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ v ∈ D3, (4 - d3 v) := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2.1; omega
      omega
    have := sum_le_sum_of_subset (f := fun v => 4 - d3 v) hsub; omega
  -- Helper: given a vertex z ∉ t_iso, free slots in Fin 6 (under cols) have card >= 6 - (d3 z - inb)!
  have hfree_slots : ∀ z : Fin 13, z ∉ t_iso.1 →
      6 - (d3 z - (if z ∈ b₁ then 1 else 0)) ≤ (univ.filter fun t : Fin 6 => z ∉ S' (cols t)).card := by
    intro z hzt
    have hcard_eq : (univ.filter fun t : Fin 6 => z ∉ S' (cols t)).card =
        (univ.filter fun c : Fin 6 => z ∉ S' c).card := by
      refine Finset.card_bij (fun t _ => cols t)
        (fun t ht => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩)
        (fun a _ b _ h => hcols_inj h)
        (fun c hc => by
          obtain ⟨t, rfl⟩ := hcols_bij.2 c
          exact ⟨t, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩, rfl⟩)
    rw [hcard_eq]; exact hfree_card z hzt
  -- Define needE for every v ∉ t_iso:
  -- if v ∈ Pout then 6 - 2*d3 v - inb (i.e. deg2(v) - 6, in {1,2,3,4})
  -- else if v ∈ D3 then 1
  -- else 0
  let needE (v : Fin 13) : ℕ :=
    if v ∈ Pout then 6 - 2 * d3 v - (if v ∈ b₁ then 1 else 0)
    else if v ∈ D3 then 1 else 0
  -- Existence of an assignment `extV : Fin 6 → Option (Fin 13)` covering every `v ∉ t_iso` with `needE v` slots!
  have hex_ext : ∃ extV : Fin 6 → Option (Fin 13),
      (∀ t : Fin 6, ∀ v : Fin 13, extV t = some v → v ∉ t_iso.1 ∧ v ∉ S' (cols t) ∧ 1 ≤ needE v) ∧
      (∀ v : Fin 13, v ∉ t_iso.1 → needE v ≤ (univ.filter fun t : Fin 6 => extV t = some v).card) := by
    by_cases hP : Pout.Nonempty
    · obtain ⟨w, hwP⟩ := hP
      have hP_eq : Pout = {w} := eq_singleton_iff_unique_mem.mpr ⟨hwP, fun x hx => by
        by_contra hne
        have hsub : ({w, x} : Finset (Fin 13)) ⊆ Pout := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz'; exact hwP; exact (mem_singleton.mp hz') ▸ hx
        have := card_le_card hsub; rw [card_pair (Ne.symm hne)] at this; omega⟩
      have hwt : w ∉ t_iso.1 := (mem_sdiff.mp (mem_filter.mp hwP).1).2
      have hwd : d3 w ≤ 2 := (mem_filter.mp hwP).2
      have hwd_pos : 1 ≤ d3 w := by
        have hle := single_le_sum (f := fun v => 4 - d3 v) (fun _ _ => Nat.zero_le _) (mem_filter.mp hwP).1
        omega
      let Fw := univ.filter fun t : Fin 6 => w ∉ S' (cols t)
      have hFw : 6 - (d3 w - (if w ∈ b₁ then 1 else 0)) ≤ Fw.card := hfree_slots w hwt
      have hnw_le : needE w ≤ Fw.card := by
        simp only [needE, if_pos hwP]; split_ifs at hFw ⊢ <;> omega
      obtain ⟨Aw, hAw_sub, hAw_card⟩ := exists_subset_card_eq hnw_le
      by_cases hD : D3.Nonempty
      · obtain ⟨z, hzD⟩ := hD
        have hD_eq : D3 = {z} := eq_singleton_iff_unique_mem.mpr ⟨hzD, fun x hx => by
          by_contra hne
          have hsub : ({z, x} : Finset (Fin 13)) ⊆ D3 := fun u hu => by
            rcases mem_insert.mp hu with rfl | hu'; exact hzD; exact (mem_singleton.mp hu') ▸ hx
          have := card_le_card hsub; rw [card_pair (Ne.symm hne)] at this
          rw [hP_eq, card_singleton] at hD3_le; omega⟩
        have hwd2 : d3 w = 2 := by
          have hdisj : w ≠ z := fun h => by subst h; have := (mem_filter.mp hzD).2.1; omega
          have hsub : ({w, z} : Finset (Fin 13)) ⊆ univ \ t_iso.1 := fun u hu => by
            rcases mem_insert.mp hu with rfl | hu'
            · exact (mem_filter.mp hwP).1
            · exact (mem_singleton.mp hu') ▸ (mem_filter.mp hzD).1
          have hsum2 := sum_le_sum_of_subset (f := fun v => 4 - d3 v) hsub
          rw [sum_pair hdisj] at hsum2
          have := (mem_filter.mp hzD).2.1; omega
        have hnw_le2 : Aw.card ≤ 2 := by rw [hAw_card]; simp only [needE, if_pos hwP, hwd2]; split_ifs <;> omega
        have hzt : z ∉ t_iso.1 := (mem_sdiff.mp (mem_filter.mp hzD).1).2
        have hzd3 : d3 z = 3 := (mem_filter.mp hzD).2.1
        have hzb : z ∉ b₁ := (mem_filter.mp hzD).2.2
        have hFz : 3 ≤ (univ.filter fun t : Fin 6 => z ∉ S' (cols t)).card := by
          have := hfree_slots z hzt; rw [hzd3, if_neg hzb] at this; omega
        have hpos : 0 < ((univ.filter fun t : Fin 6 => z ∉ S' (cols t)) \ Aw).card := by
          have := card_sdiff_add_card_inter (univ.filter fun t : Fin 6 => z ∉ S' (cols t)) Aw
          have := card_le_card (inter_subset_right (s₁ := univ.filter fun t : Fin 6 => z ∉ S' (cols t)) (s₂ := Aw))
          omega
        obtain ⟨tz, htz⟩ := card_pos.mp hpos
        obtain ⟨htzF, htzA⟩ := mem_sdiff.mp htz
        have hwz : w ≠ z := fun h => by subst h; omega
        refine ⟨fun t => if t ∈ Aw then some w else if t = tz then some z else none, ?_, ?_⟩
        · intro t v htv; dsimp only at htv; split_ifs at htv with h1 h2
          · injection htv with hv; subst hv
            refine ⟨hwt, (mem_filter.mp (hAw_sub h1)).2, ?_⟩
            simp only [needE, if_pos hwP, hwd2]; split_ifs <;> omega
          · injection htv with hv; subst hv; subst h2
            refine ⟨hzt, (mem_filter.mp htzF).2, ?_⟩
            have hznotP : z ∉ Pout := by rw [hP_eq, mem_singleton]; exact hwz.symm
            simp only [needE, if_neg hznotP, if_pos hzD]; omega
        · intro v hvt
          by_cases hvw : v = w
          · rw [hvw]
            have heq : (univ.filter fun t : Fin 6 => (if t ∈ Aw then some w else if t = tz then some z else none) = some w) = Aw := by
              ext t; simp only [mem_filter, mem_univ, true_and]
              by_cases htA : t ∈ Aw
              · simp [htA]
              · simp only [htA, ↓reduceIte]; split_ifs with h2
                · constructor
                  · intro h; exact absurd (Option.some.inj h) hwz.symm
                  · intro h; exact False.elim h
                · simp
            rw [heq, hAw_card]
          · by_cases hvz : v = z
            · rw [hvz]
              have hznotP : z ∉ Pout := by rw [hP_eq, mem_singleton]; exact hwz.symm
              simp only [needE, if_neg hznotP, if_pos hzD]
              exact card_pos.mpr ⟨tz, mem_filter.mpr ⟨mem_univ _, by simp only [htzA, ↓reduceIte]⟩⟩
            · have hvP : v ∉ Pout := by rw [hP_eq, mem_singleton]; exact hvw
              have hvD : v ∉ D3 := by rw [hD_eq, mem_singleton]; exact hvz
              simp only [needE, if_neg hvP, if_neg hvD]; exact Nat.zero_le _
      · -- D3 = ∅, only w ∈ Pout!
        have hD_emp : D3 = ∅ := not_nonempty_iff_eq_empty.mp hD
        refine ⟨fun t => if t ∈ Aw then some w else none, ?_, ?_⟩
        · intro t v htv; dsimp only at htv; split_ifs at htv with h1
          · injection htv with hv; subst hv
            refine ⟨hwt, (mem_filter.mp (hAw_sub h1)).2, ?_⟩
            simp only [needE, if_pos hwP]; split_ifs <;> omega
        · intro v _
          by_cases hvw : v = w
          · rw [hvw]
            have heq : (univ.filter fun t : Fin 6 => (if t ∈ Aw then some w else none) = some w) = Aw := by
              ext t; simp only [mem_filter, mem_univ, true_and]; by_cases htA : t ∈ Aw <;> simp [htA]
            rw [heq, hAw_card]
          · have hvP : v ∉ Pout := by rw [hP_eq, mem_singleton]; exact hvw
            simp only [needE, if_neg hvP, hD_emp, notMem_empty, ↓reduceIte]; exact Nat.zero_le _
    · -- Pout = ∅, |D3| ≤ 3, each z ∈ D3 has >= 3 free colors!
      have hP_emp : Pout = ∅ := not_nonempty_iff_eq_empty.mp hP
      have hD3_le3 : D3.card ≤ 3 := by omega
      -- Pick an injection f : ↑D3 → Fin 6 with z ∉ S' (cols (f z)) by induction on D3!
      have hD3_free : ∀ z ∈ D3, 3 ≤ (univ.filter fun t : Fin 6 => z ∉ S' (cols t)).card := by
        intro z hz
        have hzt : z ∉ t_iso.1 := (mem_sdiff.mp (mem_filter.mp hz).1).2
        have hzd3 : d3 z = 3 := (mem_filter.mp hz).2.1
        have hzb : z ∉ b₁ := (mem_filter.mp hz).2.2
        have := hfree_slots z hzt; rw [hzd3, if_neg hzb] at this; omega
      have hex_inj : ∀ A : Finset (Fin 13), A ⊆ D3 →
          ∃ g : Fin 13 → Fin 6, Set.InjOn g (A : Set (Fin 13)) ∧ ∀ z ∈ A, z ∉ S' (cols (g z)) := by
        intro A
        induction A using Finset.induction_on with
        | empty => intro _; exact ⟨fun _ => 0, by simp, by simp⟩
        | @insert a B ha ih =>
          intro hsub
          obtain ⟨g, hginj, hgf⟩ := ih (Subset.trans (subset_insert a B) hsub)
          have haD : a ∈ D3 := hsub (mem_insert_self a B)
          have hB_le2 : B.card ≤ 2 := by
            have := card_le_card hsub; rw [card_insert_of_notMem ha] at this; omega
          have hFa : 3 ≤ (univ.filter fun t : Fin 6 => a ∉ S' (cols t)).card := hD3_free a haD
          have hpos : 0 < ((univ.filter fun t : Fin 6 => a ∉ S' (cols t)) \ B.image g).card := by
            have := card_sdiff_add_card_inter (univ.filter fun t : Fin 6 => a ∉ S' (cols t)) (B.image g)
            have := (card_le_card (inter_subset_right (s₁ := univ.filter fun t : Fin 6 => a ∉ S' (cols t))
              (s₂ := B.image g))).trans card_image_le
            omega
          obtain ⟨ta, hta⟩ := card_pos.mp hpos
          obtain ⟨htaF, htaB⟩ := mem_sdiff.mp hta
          refine ⟨fun z => if z = a then ta else g z, ?_, ?_⟩
          · intro x hx y hy hxy
            dsimp only at hxy
            rcases mem_insert.mp hx with hxa | hxB <;> rcases mem_insert.mp hy with hya | hyB
            · exact hxa.trans hya.symm
            · exfalso; have hny : y ≠ a := fun h => ha (h ▸ hyB)
              rw [if_pos hxa, if_neg hny] at hxy
              exact htaB (mem_image.mpr ⟨y, hyB, hxy.symm⟩)
            · exfalso; have hnx : x ≠ a := fun h => ha (h ▸ hxB)
              rw [if_neg hnx, if_pos hya] at hxy
              exact htaB (mem_image.mpr ⟨x, hxB, hxy⟩)
            · have hnx : x ≠ a := fun h => ha (h ▸ hxB)
              have hny : y ≠ a := fun h => ha (h ▸ hyB)
              rw [if_neg hnx, if_neg hny] at hxy
              exact hginj hxB hyB hxy
          · intro z hz; dsimp only; rcases mem_insert.mp hz with hza | hzB
            · rw [if_pos hza]; exact hza ▸ (mem_filter.mp htaF).2
            · have hnz : z ≠ a := fun h => ha (h ▸ hzB)
              rw [if_neg hnz]; exact hgf z hzB
      obtain ⟨g, hginj, hgf⟩ := hex_inj D3 Subset.rfl
      refine ⟨fun t => if h : ∃ z ∈ D3, g z = t then some h.choose else none, ?_, ?_⟩
      · intro t v htv; dsimp only at htv; split_ifs at htv with h
        · injection htv with hv; subst hv
          have huD : h.choose ∈ D3 := h.choose_spec.1
          have hgu : g h.choose = t := h.choose_spec.2
          have hnotS : h.choose ∉ S' (cols t) := by
            have h1 := hgf h.choose huD
            exact (congrArg (fun x => h.choose ∉ S' (cols x)) hgu).mp h1
          refine ⟨(mem_sdiff.mp (mem_filter.mp huD).1).2, hnotS, ?_⟩
          simp only [needE, hP_emp, notMem_empty, ↓reduceIte, if_pos huD]; omega
      · intro v _
        by_cases hvD : v ∈ D3
        · simp only [needE, hP_emp, notMem_empty, ↓reduceIte, if_pos hvD]
          refine card_pos.mpr ⟨g v, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          have hex : ∃ z ∈ D3, g z = g v := ⟨v, hvD, rfl⟩
          rw [dif_pos hex]
          congr 1
          exact hginj hex.choose_spec.1 hvD hex.choose_spec.2
        · simp only [needE, hP_emp, notMem_empty, ↓reduceIte, if_neg hvD]; exact Nat.zero_le _
  obtain ⟨extV, hext_ok, hext_cov⟩ := hex_ext
  -- Build schedule req : Fin 6 → Finset (Fin 13) combining v₀, v₁, v₂ (need 4 each) + extV!
  let baseReq (t : Fin 6) : Finset (Fin 13) :=
    match t.val with
    | 0 => {v₀, v₁, v₂}
    | 1 => {v₀, v₁}
    | 2 => {v₀, v₂}
    | 3 => {v₁}
    | 4 => {v₂}
    | _ => {v₀, v₁, v₂}
  let req (t : Fin 6) : Finset (Fin 13) :=
    match extV t with
    | some z => insert z (baseReq t)
    | none => baseReq t
  let needV (v : Fin 13) : ℕ := if v ∈ t_iso.1 then 4 else needE v
  have hneed_le : ∀ v : Fin 13, needV v ≤ (univ.filter fun t : Fin 6 => v ∈ req t).card := by
    intro v; dsimp only [needV]; split_ifs with hvt
    · have hbase_sub : ∀ t : Fin 6, baseReq t ⊆ req t := fun t => by
        dsimp only [req]; cases extV t with
        | none => exact Subset.rfl
        | some z => exact subset_insert z _
      rw [ht_eq] at hvt; simp only [mem_insert, mem_singleton] at hvt
      rcases hvt with hveq | hveq | hveq
      · rw [hveq]; have hsub : ({0, 1, 2, 5} : Finset (Fin 6)) ⊆ univ.filter fun t : Fin 6 => v₀ ∈ req t := fun t ht => by
          simp only [mem_insert, mem_singleton] at ht
          refine mem_filter.mpr ⟨mem_univ _, hbase_sub t ?_⟩
          rcases ht with rfl | rfl | rfl | rfl <;> simp [baseReq]
        exact (by decide : 4 ≤ ({0, 1, 2, 5} : Finset (Fin 6)).card).trans (card_le_card hsub)
      · rw [hveq]; have hsub : ({0, 1, 3, 5} : Finset (Fin 6)) ⊆ univ.filter fun t : Fin 6 => v₁ ∈ req t := fun t ht => by
          simp only [mem_insert, mem_singleton] at ht
          refine mem_filter.mpr ⟨mem_univ _, hbase_sub t ?_⟩
          rcases ht with rfl | rfl | rfl | rfl <;> simp [baseReq]
        exact (by decide : 4 ≤ ({0, 1, 3, 5} : Finset (Fin 6)).card).trans (card_le_card hsub)
      · rw [hveq]; have hsub : ({0, 2, 4, 5} : Finset (Fin 6)) ⊆ univ.filter fun t : Fin 6 => v₂ ∈ req t := fun t ht => by
          simp only [mem_insert, mem_singleton] at ht
          refine mem_filter.mpr ⟨mem_univ _, hbase_sub t ?_⟩
          rcases ht with rfl | rfl | rfl | rfl <;> simp [baseReq]
        exact (by decide : 4 ≤ ({0, 2, 4, 5} : Finset (Fin 6)).card).trans (card_le_card hsub)
    · have hsub : (univ.filter fun t : Fin 6 => extV t = some v) ⊆ univ.filter fun t : Fin 6 => v ∈ req t := fun t ht => by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        dsimp only [req]; rw [(mem_filter.mp ht).2]; exact mem_insert_self v _
      exact (hext_cov v hvt).trans (card_le_card hsub)
  have hbuild := build_precover_dynamic_future L S' cols hcols_inj needV req hneed_le (by
    intro t
    have hgood_iso : ∀ v ∈ t_iso.1, (if t.val = 5 then 7 else 4) ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S' (cols t))).card := by
      intro v hvt
      have hlb := avail_lb_hit_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 (S' (cols t)) v (hiso_not_S' v hvt (cols t))
      have hvb : v ∉ b₁ := disjoint_left.mp hdisj_b hvt
      have hd1 := hiso v hvt
      have hSc := hS'_card (cols t)
      by_cases ht5 : t.val = 5
      · have hteq : t = 5 := Fin.ext ht5
        rw [if_pos ht5, hteq, hcols5]; rw [hteq, hcols5, if_pos rfl] at hSc
        rw [hteq, hcols5] at hlb; rw [hSc, hd1, if_neg hvb] at hlb; omega
      · rw [if_neg ht5]
        have hne := hcols_ne5 t (by omega)
        rw [if_neg hne] at hSc
        rw [hSc, hd1, if_neg hvb] at hlb; omega
    have hgood_ext : ∀ z : Fin 13, extV t = some z →
        needE z ≤ ((L.filter fun e => e.card = 2 ∧ z ∈ e).filter fun e => Disjoint e (S' (cols t))).card := by
      intro z hzt
      obtain ⟨hznot, hzS, _⟩ := hext_ok t z hzt
      by_cases hzP : z ∈ Pout
      · have hlb := avail_lb_hit_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 (S' (cols t)) z hzS
        have hSc := hS'_card (cols t)
        simp only [needE, if_pos hzP]
        have hSc6 : (S' (cols t)).card ≤ 6 := by split_ifs at hSc <;> omega
        dsimp only [d3, L3] at *; split_ifs at hlb ⊢ <;> omega
      · have h3 := havail_ge3 z hznot (cols t) hzS
        simp only [needE, if_neg hzP]; split_ifs <;> omega
    have hbase_sub : ∀ t' : Fin 6, baseReq t' ⊆ req t' := fun t' => by
      dsimp only [req]; cases extV t' with
      | none => exact Subset.rfl
      | some z => exact subset_insert z _
    have hfut_v0 : ∀ k : Fin 6, ({t' : Fin 6 | k.1 < t'.1 ∧ t'.1 ∈ ({0, 1, 2, 5} : Finset ℕ)} : Finset (Fin 6)).card ≤
        (univ.filter fun t' : Fin 6 => k.1 < t'.1 ∧ v₀ ∈ req t').card := fun k => card_le_card fun t' ht' => by
      obtain ⟨_, hlt, hmem⟩ := mem_filter.mp ht'
      refine mem_filter.mpr ⟨mem_univ _, hlt, hbase_sub t' ?_⟩
      fin_cases t' <;> simp [baseReq] at hmem ⊢
    have hfut_v1 : ∀ k : Fin 6, ({t' : Fin 6 | k.1 < t'.1 ∧ t'.1 ∈ ({0, 1, 3, 5} : Finset ℕ)} : Finset (Fin 6)).card ≤
        (univ.filter fun t' : Fin 6 => k.1 < t'.1 ∧ v₁ ∈ req t').card := fun k => card_le_card fun t' ht' => by
      obtain ⟨_, hlt, hmem⟩ := mem_filter.mp ht'
      refine mem_filter.mpr ⟨mem_univ _, hlt, hbase_sub t' ?_⟩
      fin_cases t' <;> simp [baseReq] at hmem ⊢
    have hfut_v2 : ∀ k : Fin 6, ({t' : Fin 6 | k.1 < t'.1 ∧ t'.1 ∈ ({0, 2, 4, 5} : Finset ℕ)} : Finset (Fin 6)).card ≤
        (univ.filter fun t' : Fin 6 => k.1 < t'.1 ∧ v₂ ∈ req t').card := fun k => card_le_card fun t' ht' => by
      obtain ⟨_, hlt, hmem⟩ := mem_filter.mp ht'
      refine mem_filter.mpr ⟨mem_univ _, hlt, hbase_sub t' ?_⟩
      fin_cases t' <;> simp [baseReq] at hmem ⊢
    -- Helper for extV t = some z at index i = 0!
    have hext_i0 : ∀ z : Fin 13, extV t = some z →
        0 + 1 + min (univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ z ∉ S' (cols t')).card
          (needV z - 1 - (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ z ∈ req t').card) ≤
        ((L.filter fun e => e.card = 2 ∧ z ∈ e).filter fun e => Disjoint e (S' (cols t))).card := by
      intro z hzt
      have hg := hgood_ext z hzt
      obtain ⟨hznot, _, hzpos⟩ := hext_ok t z hzt
      dsimp only [needV]; rw [if_neg hznot]; omega
    -- Case split on extV t and t : Fin 6!
    cases hxt : extV t with
    | some z =>
      obtain ⟨hznot, _, _⟩ := hext_ok t z hxt
      have hz0 : z ≠ v₀ := fun h => hznot (h ▸ hv0t)
      have hz1 : z ≠ v₁ := fun h => hznot (h ▸ hv1t)
      have hz2 : z ≠ v₂ := fun h => hznot (h ▸ hv2t)
      fin_cases t
      · -- t = 0: {z, v₀, v₁, v₂}
        refine ⟨4, fun i => if i.1 = 0 then z else if i.1 = 1 then v₀ else if i.1 = 2 then v₁ else v₂, ?_, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hz0 | exact absurd hab hz0.symm | exact absurd hab hz1 | exact absurd hab hz1.symm | exact absurd hab hz2 | exact absurd hab hz2.symm | exact absurd hab h01 | exact absurd hab h01.symm | exact absurd hab h02 | exact absurd hab h02.symm | exact absurd hab h12 | exact absurd hab h12.symm
        · ext x; simp only [req, hxt, baseReq, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · intro i; fin_cases i
          · simpa only [↓reduceIte] using hext_i0 z hxt
          · have hg := hgood_iso v₀ hv0t; dsimp only at hg; rw [if_neg (by decide)] at hg
            dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, if_pos hv0t]; change 2 + min (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ _).card _ ≤ _
            have h0 : (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ v₀ ∉ S' (cols t')).card = 0 := by simp
            rw [h0]; omega
          · have hg := hgood_iso v₁ hv1t; dsimp only at hg; rw [if_neg (by decide)] at hg
            dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, if_pos hv1t]; change 3 + min (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ _).card _ ≤ _
            have h0 : (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ v₁ ∉ S' (cols t')).card = 0 := by simp
            rw [h0]; omega
          · have hg := hgood_iso v₂ hv2t; dsimp only at hg; rw [if_neg (by decide)] at hg
            dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, if_pos hv2t]; change 4 + min (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ _).card _ ≤ _
            have h0 : (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ v₂ ∉ S' (cols t')).card = 0 := by simp
            rw [h0]; omega
      · -- t = 1: {z, v₀, v₁}
        refine ⟨3, fun i => if i.1 = 0 then z else if i.1 = 1 then v₀ else v₁, ?_, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hz0 | exact absurd hab hz0.symm | exact absurd hab hz1 | exact absurd hab hz1.symm | exact absurd hab h01 | exact absurd hab h01.symm
        · ext x; simp only [req, hxt, baseReq, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · intro i; fin_cases i
          · simpa only [↓reduceIte] using hext_i0 z hxt
          · have hg := hgood_iso v₀ hv0t; dsimp only at hg; rw [if_neg (by decide)] at hg
            have hf : 2 ≤ (univ.filter fun t' : Fin 6 => 1 < t'.1 ∧ v₀ ∈ req t').card := (by decide : 2 ≤ _).trans (hfut_v0 1)
            dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, if_pos hv0t]; change 2 + min _ (4 - 1 - _) ≤ _; omega
          · have hg := hgood_iso v₁ hv1t; dsimp only at hg; rw [if_neg (by decide)] at hg
            have hf : 2 ≤ (univ.filter fun t' : Fin 6 => 1 < t'.1 ∧ v₁ ∈ req t').card := (by decide : 2 ≤ _).trans (hfut_v1 1)
            dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, if_pos hv1t]; change 3 + min _ (4 - 1 - _) ≤ _; omega
      · -- t = 2: {z, v₀, v₂}
        refine ⟨3, fun i => if i.1 = 0 then z else if i.1 = 1 then v₀ else v₂, ?_, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hz0 | exact absurd hab hz0.symm | exact absurd hab hz2 | exact absurd hab hz2.symm | exact absurd hab h02 | exact absurd hab h02.symm
        · ext x; simp only [req, hxt, baseReq, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · intro i; fin_cases i
          · simpa only [↓reduceIte] using hext_i0 z hxt
          · have hg := hgood_iso v₀ hv0t; dsimp only at hg; rw [if_neg (by decide)] at hg
            have hf : 1 ≤ (univ.filter fun t' : Fin 6 => 2 < t'.1 ∧ v₀ ∈ req t').card := (by decide : 1 ≤ _).trans (hfut_v0 2)
            dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, if_pos hv0t]; change 2 + min _ (4 - 1 - _) ≤ _; omega
          · have hg := hgood_iso v₂ hv2t; dsimp only at hg; rw [if_neg (by decide)] at hg
            have hf : 2 ≤ (univ.filter fun t' : Fin 6 => 2 < t'.1 ∧ v₂ ∈ req t').card := (by decide : 2 ≤ _).trans (hfut_v2 2)
            dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, if_pos hv2t]; change 3 + min _ (4 - 1 - _) ≤ _; omega
      · -- t = 3: {z, v₁}
        refine ⟨2, fun i => if i.1 = 0 then z else v₁, ?_, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hz1 | exact absurd hab hz1.symm
        · ext x; simp only [req, hxt, baseReq, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · intro i; fin_cases i
          · simpa only [↓reduceIte] using hext_i0 z hxt
          · have hg := hgood_iso v₁ hv1t; dsimp only at hg; rw [if_neg (by decide)] at hg
            have hf : 1 ≤ (univ.filter fun t' : Fin 6 => 3 < t'.1 ∧ v₁ ∈ req t').card := (by decide : 1 ≤ _).trans (hfut_v1 3)
            dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, if_pos hv1t]; change 2 + min _ (4 - 1 - _) ≤ _; omega
      · -- t = 4: {z, v₂}
        refine ⟨2, fun i => if i.1 = 0 then z else v₂, ?_, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hz2 | exact absurd hab hz2.symm
        · ext x; simp only [req, hxt, baseReq, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · intro i; fin_cases i
          · simpa only [↓reduceIte] using hext_i0 z hxt
          · have hg := hgood_iso v₂ hv2t; dsimp only at hg; rw [if_neg (by decide)] at hg
            have hf : 1 ≤ (univ.filter fun t' : Fin 6 => 4 < t'.1 ∧ v₂ ∈ req t').card := (by decide : 1 ≤ _).trans (hfut_v2 4)
            dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, if_pos hv2t]; change 2 + min _ (4 - 1 - _) ≤ _; omega
      · -- t = 5 (c_iso, avail = 7): {z, v₀, v₁, v₂}
        refine ⟨4, fun i => if i.1 = 0 then z else if i.1 = 1 then v₀ else if i.1 = 2 then v₁ else v₂, ?_, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hz0 | exact absurd hab hz0.symm | exact absurd hab hz1 | exact absurd hab hz1.symm | exact absurd hab hz2 | exact absurd hab hz2.symm | exact absurd hab h01 | exact absurd hab h01.symm | exact absurd hab h02 | exact absurd hab h02.symm | exact absurd hab h12 | exact absurd hab h12.symm
        · ext x; simp only [req, hxt, baseReq, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · intro i; fin_cases i
          · simpa only [↓reduceIte] using hext_i0 z hxt
          · have hg := hgood_iso v₀ hv0t; dsimp only at hg; rw [if_pos rfl] at hg
            dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, if_pos hv0t]; change 2 + min _ (4 - 1 - _) ≤ _; omega
          · have hg := hgood_iso v₁ hv1t; dsimp only at hg; rw [if_pos rfl] at hg
            dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, if_pos hv1t]; change 3 + min _ (4 - 1 - _) ≤ _; omega
          · have hg := hgood_iso v₂ hv2t; dsimp only at hg; rw [if_pos rfl] at hg
            dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, if_pos hv2t]; change 4 + min _ (4 - 1 - _) ≤ _; omega
    | none =>
      fin_cases t
      · -- t = 0: {v₀, v₁, v₂}
        refine ⟨3, fun i => if i.1 = 0 then v₀ else if i.1 = 1 then v₁ else v₂, ?_, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h01 | exact absurd hab h01.symm | exact absurd hab h02 | exact absurd hab h02.symm | exact absurd hab h12 | exact absurd hab h12.symm
        · ext x; simp only [req, hxt, baseReq, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · intro i; fin_cases i
          · have hg := hgood_iso v₀ hv0t; dsimp only at hg; rw [if_neg (by decide)] at hg
            dsimp only [needV]; simp only [↓reduceIte, if_pos hv0t]; change 1 + min (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ _).card _ ≤ _
            have h0 : (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ v₀ ∉ S' (cols t')).card = 0 := by simp
            rw [h0]; omega
          · have hg := hgood_iso v₁ hv1t; dsimp only at hg; rw [if_neg (by decide)] at hg
            dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, if_pos hv1t]; change 2 + min (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ _).card _ ≤ _
            have h0 : (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ v₁ ∉ S' (cols t')).card = 0 := by simp
            rw [h0]; omega
          · have hg := hgood_iso v₂ hv2t; dsimp only at hg; rw [if_neg (by decide)] at hg
            dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, if_pos hv2t]; change 3 + min (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ _).card _ ≤ _
            have h0 : (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ v₂ ∉ S' (cols t')).card = 0 := by simp
            rw [h0]; omega
      · -- t = 1: {v₀, v₁}
        refine ⟨2, fun i => if i.1 = 0 then v₀ else v₁, ?_, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h01 | exact absurd hab h01.symm
        · ext x; simp only [req, hxt, baseReq, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · intro i; fin_cases i
          · have hg := hgood_iso v₀ hv0t; dsimp only at hg; rw [if_neg (by decide)] at hg
            have hf : 2 ≤ (univ.filter fun t' : Fin 6 => 1 < t'.1 ∧ v₀ ∈ req t').card := (by decide : 2 ≤ _).trans (hfut_v0 1)
            dsimp only [needV]; simp only [↓reduceIte, if_pos hv0t]; change 1 + min _ (4 - 1 - _) ≤ _; omega
          · have hg := hgood_iso v₁ hv1t; dsimp only at hg; rw [if_neg (by decide)] at hg
            have hf : 2 ≤ (univ.filter fun t' : Fin 6 => 1 < t'.1 ∧ v₁ ∈ req t').card := (by decide : 2 ≤ _).trans (hfut_v1 1)
            dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, if_pos hv1t]; change 2 + min _ (4 - 1 - _) ≤ _; omega
      · -- t = 2: {v₀, v₂}
        refine ⟨2, fun i => if i.1 = 0 then v₀ else v₂, ?_, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h02 | exact absurd hab h02.symm
        · ext x; simp only [req, hxt, baseReq, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · intro i; fin_cases i
          · have hg := hgood_iso v₀ hv0t; dsimp only at hg; rw [if_neg (by decide)] at hg
            have hf : 1 ≤ (univ.filter fun t' : Fin 6 => 2 < t'.1 ∧ v₀ ∈ req t').card := (by decide : 1 ≤ _).trans (hfut_v0 2)
            dsimp only [needV]; simp only [↓reduceIte, if_pos hv0t]; change 1 + min _ (4 - 1 - _) ≤ _; omega
          · have hg := hgood_iso v₂ hv2t; dsimp only at hg; rw [if_neg (by decide)] at hg
            have hf : 2 ≤ (univ.filter fun t' : Fin 6 => 2 < t'.1 ∧ v₂ ∈ req t').card := (by decide : 2 ≤ _).trans (hfut_v2 2)
            dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, if_pos hv2t]; change 2 + min _ (4 - 1 - _) ≤ _; omega
      · -- t = 3: {v₁}
        refine ⟨1, fun _ => v₁, fun a b _ => Subsingleton.elim a b, ?_, ?_⟩
        · ext x; simp only [req, hxt, baseReq, mem_image, mem_univ, true_and, mem_singleton]; exact ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
        · intro i; fin_cases i
          have hg := hgood_iso v₁ hv1t; dsimp only at hg; rw [if_neg (by decide)] at hg
          have hf : 1 ≤ (univ.filter fun t' : Fin 6 => 3 < t'.1 ∧ v₁ ∈ req t').card := (by decide : 1 ≤ _).trans (hfut_v1 3)
          dsimp only [needV]; simp only [if_pos hv1t]; change 1 + min _ (4 - 1 - _) ≤ _; omega
      · -- t = 4: {v₂}
        refine ⟨1, fun _ => v₂, fun a b _ => Subsingleton.elim a b, ?_, ?_⟩
        · ext x; simp only [req, hxt, baseReq, mem_image, mem_univ, true_and, mem_singleton]; exact ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
        · intro i; fin_cases i
          have hg := hgood_iso v₂ hv2t; dsimp only at hg; rw [if_neg (by decide)] at hg
          have hf : 1 ≤ (univ.filter fun t' : Fin 6 => 4 < t'.1 ∧ v₂ ∈ req t').card := (by decide : 1 ≤ _).trans (hfut_v2 4)
          dsimp only [needV]; simp only [if_pos hv2t]; change 1 + min _ (4 - 1 - _) ≤ _; omega
      · -- t = 5: {v₀, v₁, v₂}
        refine ⟨3, fun i => if i.1 = 0 then v₀ else if i.1 = 1 then v₁ else v₂, ?_, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h01 | exact absurd hab h01.symm | exact absurd hab h02 | exact absurd hab h02.symm | exact absurd hab h12 | exact absurd hab h12.symm
        · ext x; simp only [req, hxt, baseReq, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · intro i; fin_cases i
          · have hg := hgood_iso v₀ hv0t; dsimp only at hg; rw [if_pos rfl] at hg
            dsimp only [needV]; simp only [↓reduceIte, if_pos hv0t]; change 1 + min _ (4 - 1 - _) ≤ _; omega
          · have hg := hgood_iso v₁ hv1t; dsimp only at hg; rw [if_pos rfl] at hg
            dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, if_pos hv1t]; change 2 + min _ (4 - 1 - _) ≤ _; omega
          · have hg := hgood_iso v₂ hv2t; dsimp only at hg; rw [if_pos rfl] at hg
            dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, if_pos hv2t]; change 3 + min _ (4 - 1 - _) ≤ _; omega)
  obtain ⟨N6, hN6_sub, hN6_match, hN6_disjS, _, hN6_cov⟩ := hbuild
  -- Extend to k = 7 with b₁ ↦ 6, t_iso ↦ 6, N 6 = ∅!
  let c3' : ↑L3 → Fin 7 := fun A =>
    if h : A.1 = b₁ ∨ A.1 = t_iso.1 then 6
    else (c3 ⟨A.1, hT.symm ▸ mem_erase.mpr ⟨fun hb => h (Or.inl hb), A.2⟩⟩).castSucc
  let N : Fin 7 → Finset (Finset (Fin 13)) := fun c => if h : c.val < 6 then N6 ⟨c.val, h⟩ else ∅
  have hbiN : Finset.univ.biUnion N = Finset.univ.biUnion N6 := by
    ext e; simp only [mem_biUnion, mem_univ, true_and, N]
    constructor
    · rintro ⟨c, hc⟩; split_ifs at hc with h; exact ⟨⟨c.val, h⟩, hc⟩; exact absurd hc (notMem_empty _)
    · rintro ⟨c, hc⟩; exact ⟨c.castSucc, by simp [c.isLt, hc]⟩
  -- Star center s: unique element of Pout if nonempty, else v₀!
  let s : Fin 13 := if h : Pout.Nonempty then h.choose else v₀
  have hrem6 : ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 6 := by
    intro v; rw [hbiN]
    have hdeg := deg_eq_12_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 v
    have hsp := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N6)
    have hcv := hN6_cov v
    dsimp only [needV] at hcv
    by_cases hvt : v ∈ t_iso.1
    · rw [if_pos hvt] at hcv; rw [hiso v hvt, if_neg (disjoint_left.mp hdisj_b hvt)] at hdeg; omega
    · rw [if_neg hvt] at hcv; dsimp only [needE] at hcv
      by_cases hvP : v ∈ Pout
      · rw [if_pos hvP] at hcv; dsimp only [d3, L3] at hcv; split_ifs at hcv hdeg <;> omega
      · have hd3 : 3 ≤ d3 v := by
          by_contra hlt; exact hvP (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvt⟩, by omega⟩)
        dsimp only [d3, L3] at hd3; split_ifs at hdeg <;> omega
  have hrem5_other : ∀ v : Fin 13, v ∉ t_iso.1 → v ≠ s →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 5 := by
    intro v hvt hvs; rw [hbiN]
    have hdeg := deg_eq_12_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 v
    have hsp := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N6)
    have hcv := hN6_cov v; dsimp only [needV] at hcv; rw [if_neg hvt] at hcv
    have hvnotP : v ∉ Pout := by
      intro hvP
      have hne : Pout.Nonempty := ⟨v, hvP⟩
      have hseq : s = hne.choose := dif_pos hne
      have hsub : ({v, hne.choose} : Finset (Fin 13)) ⊆ Pout := fun u hu => by
        rcases mem_insert.mp hu with rfl | hu'; exact hvP; exact (mem_singleton.mp hu') ▸ hne.choose_spec
      have hne' : v ≠ hne.choose := hseq ▸ hvs
      have := card_le_card hsub; rw [card_pair hne'] at this; omega
    have hd3 : 3 ≤ d3 v := by
      by_contra hlt; exact hvnotP (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvt⟩, by omega⟩)
    by_cases h4 : 4 ≤ d3 v
    · dsimp only [d3, L3] at h4; split_ifs at hdeg <;> omega
    · have hd3_eq : d3 v = 3 := by omega
      by_cases hvb : v ∈ b₁
      · have hd3_eq' : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 3 := hd3_eq
        rw [hd3_eq', if_pos hvb] at hdeg; omega
      · have hvD : v ∈ D3 := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvt⟩, hd3_eq, hvb⟩
        dsimp only [needE] at hcv; rw [if_neg hvnotP, if_pos hvD] at hcv
        have hd3_eq' : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 3 := hd3_eq
        rw [hd3_eq', if_neg hvb] at hdeg; omega
  obtain ⟨M, hML, _, _, hno⟩ := hMcore
  refine hno ⟨7, c3', N, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B hAB hint; dsimp only [c3']; split_ifs with hA hB hB
    · exfalso
      rcases hA with hAb | hAt <;> rcases hB with hBb | hBt
      · exact hAB (Subtype.ext (hAb.trans hBb.symm))
      · obtain ⟨w, hw⟩ := hint; rw [hAb, hBt] at hw
        exact disjoint_right.mp hdisj_b (mem_inter.mp hw).1 (mem_inter.mp hw).2
      · obtain ⟨w, hw⟩ := hint; rw [hAt, hBb] at hw
        exact disjoint_left.mp hdisj_b (mem_inter.mp hw).1 (mem_inter.mp hw).2
      · exact hAB (Subtype.ext (hAt.trans hBt.symm))
    · exact Fin.ne_of_val_ne (by simp; omega)
    · exact Fin.ne_of_val_ne (by simp; omega)
    · intro heq
      exact hc3 ⟨A.1, hT.symm ▸ mem_erase.mpr ⟨fun h => hA (Or.inl h), A.2⟩⟩
        ⟨B.1, hT.symm ▸ mem_erase.mpr ⟨fun h => hB (Or.inl h), B.2⟩⟩
        (fun h => hAB (Subtype.ext (Subtype.mk.inj h))) hint (Fin.castSucc_inj.mp heq)
  · intro c e₁ he₁ e₂ he₂ hne; dsimp only [N] at he₁ he₂; split_ifs at he₁ he₂ with h
    · exact hN6_match ⟨c.val, h⟩ e₁ he₁ e₂ he₂ hne
    · exact absurd he₁ (notMem_empty _)
  · intro A e he; dsimp only [c3', N] at he; split_ifs at he with hA hlt hlt
    · omega
    · exact absurd he (notMem_empty _)
    · have hAnotT : (⟨A.1, hT.symm ▸ mem_erase.mpr ⟨fun h => hA (Or.inl h), A.2⟩⟩ : ↑T) ≠ t_iso :=
        fun h => hA (Or.inr (Subtype.mk.inj h))
      have hdj := hN6_disjS (c3 ⟨A.1, hT.symm ▸ mem_erase.mpr ⟨fun h => hA (Or.inl h), A.2⟩⟩) e he
      exact disjoint_left.mpr fun z hzA hze =>
        disjoint_left.mp hdj hze (mem_biUnion.mpr ⟨⟨A.1, hT.symm ▸ mem_erase.mpr ⟨fun h => hA (Or.inl h), A.2⟩⟩,
          mem_filter.mpr ⟨mem_erase.mpr ⟨hAnotT, mem_univ _⟩, rfl⟩, hzA⟩)
    · exfalso; have := (c3 ⟨A.1, hT.symm ▸ mem_erase.mpr ⟨fun h => hA (Or.inl h), A.2⟩⟩).isLt
      simp only [Fin.val_castSucc] at hlt; omega
  · intro v
    have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
        (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N :=
      sdiff_subset_sdiff (fun e he => by
        obtain ⟨heM, h2, hve⟩ := mem_filter.mp he; exact mem_filter.mpr ⟨hML heM, h2, hve⟩) Subset.rfl
    have := (card_le_card hsub).trans (hrem6 v); omega
  · -- Every tight edge e ∈ (M_2 \ biUnion N) inside B must contain s (since B ⊆ t_iso ∪ {s} and t_iso has no L2-edges)!
    intro B hB hBne
    have hBsub : B ⊆ insert s t_iso.1 := by
      intro v hv
      by_contra hnot
      have hvs : v ≠ s := fun h => hnot (by rw [h]; exact mem_insert_self s _)
      have hvt : v ∉ t_iso.1 := fun h => hnot (mem_insert_of_mem h)
      have hM6 : ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 6 := by
        have := (mem_filter.mp (hB hv)).2; omega
      have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
          (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N :=
        sdiff_subset_sdiff (fun e he => by
          obtain ⟨heM, h2, hve⟩ := mem_filter.mp he; exact mem_filter.mpr ⟨hML heM, h2, hve⟩) Subset.rfl
      have hle5 := hrem5_other v hvt hvs
      have hge := card_le_card hsub; omega
    have hstar : ∀ e ∈ (M.filter fun e => e.card = 2) \ Finset.univ.biUnion N, e ⊆ B → s ∈ e := by
      intro e he heB
      by_contra hsnot
      obtain ⟨heM2, _⟩ := mem_sdiff.mp he
      obtain ⟨heM, he2⟩ := mem_filter.mp heM2
      have hesub : e ⊆ t_iso.1 := fun z hz => by
        rcases mem_insert.mp (hBsub (heB hz)) with rfl | hzt
        · exact absurd hz hsnot
        · exact hzt
      have hene : e ≠ t_iso.1 := fun h => by rw [h, ht3] at he2; omega
      have hle1 := hlin e (hML heM) t_iso.1 (mem_filter.mp htL3).1 hene
      rw [inter_eq_left.mpr hesub, he2] at hle1; omega
    exact star_acyclic ((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N)
      (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2) B s hstar B Subset.rfl hBne

set_option maxHeartbeats 1000000 in
/-- Close Case 1 `E2` (`FAIL #2` & `FAIL #3`): `v₁, v₂, v₃ ∉ b₁` distinct with `d_3 = 1` in one color `c_u`,
`Disjoint b₁ (S c*)`, `c_u ≠ c*`, at most one `s ∈ b₁` with `d_3 s ≤ 2` (`d_3 s = 1` or `2`),
and `v₃` has `hit(v₃, c₁) ≥ 1` for some `c₁ ≠ c_u`. Uses `k = 7` via `close_of_k7_beta_precover`. -/
theorem close_c1_E2 (L T : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hT : T = (L.filter fun b => 3 ≤ b.card).erase b₁)
    (hΔ : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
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
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hcol2 : ∀ c : Fin 6, (univ.filter fun A : ↑T => c3 A = c).card = 2)
    (hS6 : ∀ c : Fin 6, ((univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1).card = 6)
    (cstar c_u c₁ : Fin 6) (hcu_star : c_u ≠ cstar) (hc1_u : c₁ ≠ c_u)
    (hdisj_star : Disjoint b₁ ((univ.filter fun A : ↑T => c3 A = cstar).biUnion fun A => A.1))
    (v₁ v₂ v₃ : Fin 13) (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (h1b : v₁ ∉ b₁) (h2b : v₂ ∉ b₁) (h3b : v₃ ∉ b₁)
    (hd1 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v₁ ∈ b).card = 1)
    (hd2 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v₂ ∈ b).card = 1)
    (hd3 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v₃ ∈ b).card = 1)
    (hv1_not : ∀ c : Fin 6, c ≠ c_u → v₁ ∉ (univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1)
    (hv2_not : ∀ c : Fin 6, c ≠ c_u → v₂ ∉ (univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1)
    (hv3_not : ∀ c : Fin 6, c ≠ c_u → v₃ ∉ (univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1)
    (hhit3 : 1 ≤ (((univ.filter fun A : ↑T => c3 A = c₁).biUnion fun A => A.1).filter
      fun u => ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v₃ ∈ B ∧ u ∈ B).card)
    (hrest : ∀ v : Fin 13, v ≠ v₁ → v ≠ v₂ → v ≠ v₃ →
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 → v ∈ b₁)
    (huniq_b : ∀ x y : Fin 13, x ∈ b₁ → y ∈ b₁ →
      ((L.filter fun b => 3 ≤ b.card).filter fun b => x ∈ b).card ≤ 2 →
      ((L.filter fun b => 3 ≤ b.card).filter fun b => y ∈ b).card ≤ 2 → x = y) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 (v : Fin 13) : ℕ := (L3.filter fun b => v ∈ b).card
  let S (c : Fin 6) : Finset (Fin 13) := (univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1
  let Bopt : Finset (Fin 13) := b₁.filter fun v => d3 v ≤ 2
  let s : Fin 13 := if h : Bopt.Nonempty then h.choose else v₁
  have hBopt_sub : ∀ v ∈ Bopt, v = s := fun v hv => by
    have hne : Bopt.Nonempty := ⟨v, hv⟩
    simp only [s, dif_pos hne]
    exact huniq_b v hne.choose (mem_filter.mp hv).1 (mem_filter.mp hne.choose_spec).1
      (mem_filter.mp hv).2 (mem_filter.mp hne.choose_spec).2
  have hsb_ne : s ∈ Bopt → s ≠ v₁ ∧ s ≠ v₂ ∧ s ≠ v₃ := fun hsB => by
    have hsb1 := (mem_filter.mp hsB).1
    exact ⟨fun h => h1b (h ▸ hsb1), fun h => h2b (h ▸ hsb1), fun h => h3b (h ▸ hsb1)⟩
  -- Enumerate Fin 6 as cols : Fin 6 → Fin 6 with cols 5 = c_u, cols 4 = c₁, and cols 3 ≠ cstar!
  have hrem4 : ((univ.erase c_u).erase c₁).card = 4 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hc1_u, mem_univ _⟩), card_erase_of_mem (mem_univ c_u),
        card_univ, Fintype.card_fin]
  -- Pick an ordering of (univ.erase c_u).erase c₁ so that slot 3 ≠ cstar!
  have hex_cols : ∃ cols : Fin 6 → Fin 6, Function.Injective cols ∧
      cols 5 = c_u ∧ cols 4 = c₁ ∧ cols 3 ≠ cstar := by
    let e4 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrem4] : Fintype.card ↑((univ.erase c_u).erase c₁) = 4)
    let f0 : Fin 6 → Fin 6 := fun t => if ht : t.val < 4 then (e4.symm ⟨t.val, ht⟩).1 else if t.val = 4 then c₁ else c_u
    have hf0_inj : Function.Injective f0 := by
      intro a b hab; dsimp only [f0] at hab
      by_cases ha : a.val < 4 <;> by_cases hb : b.val < 4
      · rw [dif_pos ha, dif_pos hb] at hab
        exact Fin.ext (Fin.mk.inj (e4.symm.injective (Subtype.ext hab)))
      · rw [dif_pos ha, dif_neg hb] at hab; split_ifs at hab
        · exact absurd hab (mem_erase.mp (e4.symm ⟨a.val, ha⟩).2).1
        · exact absurd hab (mem_erase.mp (mem_erase.mp (e4.symm ⟨a.val, ha⟩).2).2).1
      · rw [dif_neg ha, dif_pos hb] at hab; split_ifs at hab
        · exact absurd hab.symm (mem_erase.mp (e4.symm ⟨b.val, hb⟩).2).1
        · exact absurd hab.symm (mem_erase.mp (mem_erase.mp (e4.symm ⟨b.val, hb⟩).2).2).1
      · rw [dif_neg ha, dif_neg hb] at hab; split_ifs at hab with h4a h4b h4c
        · exact Fin.ext (by omega)
        · exact absurd hab hc1_u
        · exact absurd hab.symm hc1_u
        · exact Fin.ext (by omega)
    by_cases h3 : f0 3 ≠ cstar
    · exact ⟨f0, hf0_inj, by simp [f0], by simp [f0], h3⟩
    · push Not at h3
      -- Swap 0 and 3!
      let cols : Fin 6 → Fin 6 := fun t => f0 (if t = 0 then 3 else if t = 3 then 0 else t)
      have hsw_inj : Function.Injective (fun t : Fin 6 => if t = 0 then (3 : Fin 6) else if t = 3 then 0 else t) := by
        decide
      refine ⟨cols, hf0_inj.comp hsw_inj, by simp [cols, f0], by simp [cols, f0], ?_⟩
      intro heq; simp only [cols, show (3 : Fin 6) ≠ 0 by decide, ↓reduceIte] at heq
      have := hf0_inj (heq.trans h3.symm); exact absurd this (by decide)
  obtain ⟨cols, hcols_inj, hcols5, hcols4, hcols3_ne⟩ := hex_cols
  have hcols_ne5 : ∀ t : Fin 6, t.val < 5 → cols t ≠ c_u := fun t ht h => by
    have := hcols_inj (h.trans hcols5.symm); omega
  -- If s ∈ Bopt has d3 s = 1, then b₁ meets S (cols 3) (so hit(s, cols 3) >= 1)!
  have hs_d1_hit3 : s ∈ Bopt → d3 s = 1 →
      1 ≤ ((S (cols 3)).filter fun u => ∃ B ∈ L3, s ∈ B ∧ u ∈ B).card := by
    intro hsB hsd1
    have hsb1 : s ∈ b₁ := (mem_filter.mp hsB).1
    have hT12 : T.card = 12 := by
      have hsum : (univ : Finset ↑T).card = ∑ c : Fin 6, (univ.filter fun A : ↑T => c3 A = c).card :=
        card_eq_sum_card_fiberwise (f := c3) (t := univ) fun _ _ => mem_univ _
      simp_rw [hcol2, sum_const, card_univ, Fintype.card_fin] at hsum
      simpa [Fintype.card_coe] using hsum
    have hsum_def : ∑ v : Fin 13, (4 - d3 v) = 12 := by
      have hb₁3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
      have hsum_deg : ∑ v : Fin 13, d3 v = 4 + 3 * T.card := by
        have h1 : ∑ v : Fin 13, d3 v = ∑ b ∈ L3, b.card := by
          simp_rw [d3, card_filter]; rw [sum_comm]
          refine sum_congr rfl fun b _ => ?_; rw [← card_filter, filter_mem_eq_inter, univ_inter]
        rw [h1, ← add_sum_erase L3 (fun b => b.card) hb₁3, hb₁4, ← hT]
        have h3 : ∑ b ∈ T, b.card = ∑ _b ∈ T, 3 := sum_congr rfl fun b hb => by
          obtain ⟨hne, hbL3⟩ := mem_erase.mp (hT ▸ hb)
          obtain ⟨hbL, hge⟩ := mem_filter.mp hbL3
          have := hb3 b hbL hne; omega
        rw [h3, sum_const, smul_eq_mul, mul_comm]
      have h52 : ∑ v : Fin 13, (4 - d3 v) + ∑ v : Fin 13, d3 v = 52 := by
        rw [← sum_add_distrib]
        have h4 : ∀ v : Fin 13, (4 - d3 v) + d3 v = 4 := fun v => Nat.sub_add_cancel (hΔ v)
        simp_rw [h4, sum_const, card_univ, Fintype.card_fin]; decide
      omega
    obtain ⟨hs1, hs2, hs3⟩ := hsb_ne hsB
    -- Every other vertex x ∈ b₁.erase s has d3 x = 4 (since {s, v₁, v₂, v₃} already uses all 12 deficit)!
    have hb_d4 : ∀ x ∈ b₁.erase s, d3 x = 4 := by
      intro x hx
      obtain ⟨hxs, hxb⟩ := mem_erase.mp hx
      have hx1 : x ≠ v₁ := fun h => h1b (h ▸ hxb)
      have hx2 : x ≠ v₂ := fun h => h2b (h ▸ hxb)
      have hx3 : x ≠ v₃ := fun h => h3b (h ▸ hxb)
      let V4 : Finset (Fin 13) := {s, v₁, v₂, v₃}
      have hxnot : x ∉ V4 := by simp [V4, hxs, hx1, hx2, hx3]
      have hsum4 : ∑ v ∈ V4, (4 - d3 v) = 12 := by
        have hV4_card : V4.card = 4 := by
          rw [card_insert_of_notMem (by simp [hs1, hs2, hs3]),
              card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
        have h3 : ∑ v ∈ V4, (4 - d3 v) = ∑ _v ∈ V4, 3 := sum_congr rfl fun v hv => by
          simp only [V4, mem_insert, mem_singleton] at hv
          have hd1' : d3 v₁ = 1 := hd1; have hd2' : d3 v₂ = 1 := hd2; have hd3' : d3 v₃ = 1 := hd3; rcases hv with rfl | rfl | rfl | rfl <;> omega
        rw [h3, sum_const, hV4_card]; decide
      have hle := sum_le_sum_of_subset (f := fun v => 4 - d3 v) (subset_univ (insert x V4))
      rw [sum_insert hxnot, hsum4] at hle
      have hdx : d3 x ≤ 4 := hΔ x; omega
    -- Each color c ≠ cstar meets b₁ in at most 2 points (linearity with 2 triples), while total incidences = 9!
    have hcard_le2 : ∀ c : Fin 6, (b₁ ∩ S c).card ≤ 2 := by
      intro c
      have hsub : b₁ ∩ S c ⊆ (univ.filter fun A : ↑T => c3 A = c).biUnion fun A => b₁ ∩ A.1 := by
        intro u hu; obtain ⟨hub, huS⟩ := mem_inter.mp hu
        obtain ⟨A, hAf, huA⟩ := mem_biUnion.mp huS
        exact mem_biUnion.mpr ⟨A, hAf, mem_inter.mpr ⟨hub, huA⟩⟩
      calc (b₁ ∩ S c).card
          ≤ ((univ.filter fun A : ↑T => c3 A = c).biUnion fun A => b₁ ∩ A.1).card := card_le_card hsub
        _ ≤ ∑ A ∈ univ.filter (fun A : ↑T => c3 A = c), (b₁ ∩ A.1).card := card_biUnion_le
        _ ≤ ∑ _A ∈ univ.filter (fun A : ↑T => c3 A = c), 1 := sum_le_sum fun A _ => by
            obtain ⟨hne, hAL3⟩ := mem_erase.mp (by rw [← hT]; exact A.2)
            exact hlin b₁ hb₁L A.1 (mem_filter.mp hAL3).1 hne.symm
        _ = 2 := by rw [sum_const, smul_eq_mul, mul_one, hcol2 c]
    -- Show b₁ ∩ S (cols 3) is nonempty!
    have hne_inter : (b₁ ∩ S (cols 3)).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have hsum_in : ∑ c : Fin 6, (b₁ ∩ S c).card ≤ 8 := by
        have hsp1 := add_sum_erase (univ : Finset (Fin 6)) (fun c => (b₁ ∩ S c).card) (mem_univ cstar)
        have hmem3 : cols 3 ∈ univ.erase cstar := mem_erase.mpr ⟨hcols3_ne, mem_univ _⟩
        have hsp2 := add_sum_erase (univ.erase cstar) (fun c => (b₁ ∩ S c).card) hmem3
        have h0s : (b₁ ∩ S cstar).card = 0 := by rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj_star, card_empty]
        have h03 : (b₁ ∩ S (cols 3)).card = 0 := by rw [hemp, card_empty]
        have hrest_le : ∑ c ∈ (univ.erase cstar).erase (cols 3), (b₁ ∩ S c).card ≤ 8 := by
          calc ∑ c ∈ (univ.erase cstar).erase (cols 3), (b₁ ∩ S c).card
              ≤ ∑ _c ∈ (univ.erase cstar).erase (cols 3), 2 := sum_le_sum fun c _ => hcard_le2 c
            _ = ((univ.erase cstar).erase (cols 3)).card * 2 := by rw [sum_const, smul_eq_mul]
            _ = 8 := by rw [card_erase_of_mem hmem3, card_erase_of_mem (mem_univ cstar), card_univ, Fintype.card_fin]
        omega
      -- On the other hand, ∑ c, |b₁ ∩ S c| = ∑ x ∈ b₁, |{c | x ∈ S c}| >= 3 * 3 = 9!
      have hsum_ge9 : 9 ≤ ∑ c : Fin 6, (b₁ ∩ S c).card := by
        have hswap : ∑ c : Fin 6, (b₁ ∩ S c).card = ∑ x ∈ b₁, (univ.filter fun c : Fin 6 => x ∈ S c).card := by
          simp_rw [← filter_mem_eq_inter, card_filter]; rw [sum_comm]
        rw [hswap]
        have hsub : b₁.erase s ⊆ b₁ := erase_subset s b₁
        have hge : ∑ x ∈ b₁.erase s, 3 ≤ ∑ x ∈ b₁.erase s, (univ.filter fun c : Fin 6 => x ∈ S c).card := by
          refine sum_le_sum fun x hx => ?_
          have hxb : x ∈ b₁ := (mem_erase.mp hx).2
          have hxd4 := hb_d4 x hx
          have hT3 : (T.filter fun B => x ∈ B).card = 3 := by
            have heq : T.filter (fun B => x ∈ B) = (L3.filter fun B => x ∈ B).erase b₁ := by
              rw [show T = L3.erase b₁ from hT]; ext B; simp only [mem_filter, mem_erase]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
            rw [heq, card_erase_of_mem (mem_filter.mpr ⟨mem_filter.mpr ⟨hb₁L, by omega⟩, hxb⟩)]
            have hxd4' : (L3.filter fun B => x ∈ B).card = 4 := hxd4
            rw [hxd4']
          -- Map each B ∈ T.filter (x ∈ ·) injectively to c3 B ∈ univ.filter (x ∈ S ·)!
          have hcard_le : (univ.filter fun A : ↑T => x ∈ A.1).card ≤ (univ.filter fun c : Fin 6 => x ∈ S c).card := by
            refine Finset.card_le_card_of_injOn c3 (fun A hA => mem_filter.mpr ⟨mem_univ _,
              mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, (mem_filter.mp hA).2⟩⟩) ?_
            intro A hA B hB hcAB
            by_contra hAB
            exact hc3 A B hAB ⟨x, mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩⟩ hcAB
          have hcard_eq : (univ.filter fun A : ↑T => x ∈ A.1).card = (T.filter fun B => x ∈ B).card := by
            refine Finset.card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
              (fun _ _ _ _ h => Subtype.ext h) (fun B hB => ⟨⟨B, (mem_filter.mp hB).1⟩,
                mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hB).2⟩, rfl⟩)
          omega
        have hcard3 : (b₁.erase s).card = 3 := by rw [card_erase_of_mem hsb1, hb₁4]
        have h9 : ∑ _x ∈ b₁.erase s, 3 = 9 := by rw [sum_const, hcard3]; decide
        exact (h9 ▸ hge).trans (sum_le_sum_of_subset hsub)
      omega
    obtain ⟨u, hu⟩ := hne_inter
    obtain ⟨hub, huS⟩ := mem_inter.mp hu
    exact card_pos.mpr ⟨u, mem_filter.mpr ⟨huS, b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hsb1, hub⟩⟩
  -- Check if s ∈ Bopt has d3 s = 1 or d3 s = 2!
  have hs_d_pos : s ∈ Bopt → 1 ≤ d3 s := fun hsB =>
    card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb₁L, by omega⟩, (mem_filter.mp hsB).1⟩⟩
  have hs_not_0_of_in_cu : s ∈ Bopt → d3 s = 2 → s ∈ S c_u → s ∉ S (cols 0) := by
    intro hsB hsd2 hscu hs0
    obtain ⟨A1, hA1f, hsA1⟩ := mem_biUnion.mp hscu
    obtain ⟨A0, hA0f, hsA0⟩ := mem_biUnion.mp hs0
    have hAne : A0.1 ≠ A1.1 := by
      intro heq
      have : cols 0 = c_u := (mem_filter.mp hA0f).2.symm.trans ((congrArg c3 (Subtype.ext heq)).trans (mem_filter.mp hA1f).2)
      exact hcols_ne5 0 (by decide) this
    have hA0nb : A0.1 ≠ b₁ := (mem_erase.mp (by rw [← hT]; exact A0.2)).1
    have hA1nb : A1.1 ≠ b₁ := (mem_erase.mp (by rw [← hT]; exact A1.2)).1
    have hsub : ({A0.1, A1.1, b₁} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => s ∈ b := by
      intro B hB; simp only [mem_insert, mem_singleton] at hB
      rcases hB with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨(mem_erase.mp (by rw [← hT]; exact A0.2)).2, hsA0⟩
      · exact mem_filter.mpr ⟨(mem_erase.mp (by rw [← hT]; exact A1.2)).2, hsA1⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb₁L, by omega⟩, (mem_filter.mp hsB).1⟩
    have h3 : 3 ≤ d3 s := by
      have := card_le_card hsub; rw [card_insert_of_notMem (by simp [hAne, hA0nb]), card_pair hA1nb] at this; exact this
    omega
  have hs_not_any_of_d1 : s ∈ Bopt → d3 s = 1 → ∀ c : Fin 6, s ∉ S c := by
    intro hsB hsd1 c hsS
    obtain ⟨A, _, hsA⟩ := mem_biUnion.mp hsS
    have hAnb : A.1 ≠ b₁ := (mem_erase.mp (by rw [← hT]; exact A.2)).1
    have hsub : ({A.1, b₁} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => s ∈ b := by
      intro B hB; simp only [mem_insert, mem_singleton] at hB
      rcases hB with rfl | rfl
      · exact mem_filter.mpr ⟨(mem_erase.mp (by rw [← hT]; exact A.2)).2, hsA⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb₁L, by omega⟩, (mem_filter.mp hsB).1⟩
    have h2 : 2 ≤ d3 s := by
      have := card_le_card hsub; rw [card_pair hAnb] at this; exact this
    omega
  -- Define schedule on Fin 6!
  let isD1 : Bool := decide (s ∈ Bopt ∧ d3 s = 1)
  let use0 : Bool := decide (s ∈ Bopt ∧ (d3 s = 1 ∨ s ∈ S c_u))
  let use3 : Bool := isD1
  let use5 : Bool := decide (s ∈ Bopt ∧ (d3 s = 1 ∨ s ∉ S c_u))
  let req (t : Fin 6) : Finset (Fin 13) :=
    match t.val with
    | 0 => if use0 then {s, v₁, v₂, v₃} else {v₁, v₂, v₃}
    | 1 => {v₁, v₂, v₃}
    | 2 => {v₁, v₂}
    | 3 => if use3 then {v₁, v₃, s} else {v₁, v₃}
    | 4 => {v₂, v₃}
    | _ => if use5 then {s} else ∅
  let needV (v : Fin 13) : ℕ :=
    if v = v₁ ∨ v = v₂ ∨ v = v₃ then 4
    else if v ∈ Bopt then (if d3 v = 1 then 3 else 1)
    else 0
  have hneed_le : ∀ v : Fin 13, needV v ≤ (univ.filter fun t : Fin 6 => v ∈ req t).card := by
    intro v; dsimp only [needV]
    by_cases hv123 : v = v₁ ∨ v = v₂ ∨ v = v₃
    · rw [if_pos hv123]
      rcases hv123 with hveq | hveq | hveq
      · rw [hveq]; have hsub : ({0, 1, 2, 3} : Finset (Fin 6)) ⊆ univ.filter fun t : Fin 6 => v₁ ∈ req t := fun t ht => by
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> (simp only [mem_filter, mem_univ, true_and, req]; try split_ifs <;> simp)
        exact (by decide : 4 ≤ ({0, 1, 2, 3} : Finset (Fin 6)).card).trans (card_le_card hsub)
      · rw [hveq]; have hsub : ({0, 1, 2, 4} : Finset (Fin 6)) ⊆ univ.filter fun t : Fin 6 => v₂ ∈ req t := fun t ht => by
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> (simp only [mem_filter, mem_univ, true_and, req]; try split_ifs <;> simp)
        exact (by decide : 4 ≤ ({0, 1, 2, 4} : Finset (Fin 6)).card).trans (card_le_card hsub)
      · rw [hveq]; have hsub : ({0, 1, 3, 4} : Finset (Fin 6)) ⊆ univ.filter fun t : Fin 6 => v₃ ∈ req t := fun t ht => by
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> (simp only [mem_filter, mem_univ, true_and, req]; try split_ifs <;> simp)
        exact (by decide : 4 ≤ ({0, 1, 3, 4} : Finset (Fin 6)).card).trans (card_le_card hsub)
    · rw [if_neg hv123]
      by_cases hvB : v ∈ Bopt
      · rw [if_pos hvB, hBopt_sub v hvB]
        have hsB : s ∈ Bopt := hBopt_sub v hvB ▸ hvB
        by_cases hd1s : d3 s = 1
        · rw [if_pos hd1s]
          have hu0 : use0 = true := decide_eq_true ⟨hsB, Or.inl hd1s⟩
          have hu3 : use3 = true := decide_eq_true ⟨hsB, hd1s⟩
          have hu5 : use5 = true := decide_eq_true ⟨hsB, Or.inl hd1s⟩
          have hsub : ({0, 3, 5} : Finset (Fin 6)) ⊆ univ.filter fun t : Fin 6 => s ∈ req t := fun t ht => by
            simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl | rfl <;> simp [req, hu0, hu3, hu5]
          exact (by decide : 3 ≤ ({0, 3, 5} : Finset (Fin 6)).card).trans (card_le_card hsub)
        · rw [if_neg hd1s]
          by_cases hscu : s ∈ S c_u
          · have hu0 : use0 = true := decide_eq_true ⟨hsB, Or.inr hscu⟩
            exact card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, by simp [req, hu0]⟩⟩
          · have hu5 : use5 = true := decide_eq_true ⟨hsB, Or.inr hscu⟩
            exact card_pos.mpr ⟨5, mem_filter.mpr ⟨mem_univ _, by simp [req, hu5]⟩⟩
      · rw [if_neg hvB]; exact Nat.zero_le _
  have hbuild := build_precover_dynamic_future L S cols hcols_inj needV req hneed_le (by
    intro t
    have hgood1 : t.val < 5 → 4 ≤ ((L.filter fun e => e.card = 2 ∧ v₁ ∈ e).filter fun e => Disjoint e (S (cols t))).card := fun ht => by
      have hlb := avail_lb_hit_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 (S (cols t)) v₁ (hv1_not (cols t) (hcols_ne5 t ht))
      rw [hS6 (cols t), hd1, if_neg h1b] at hlb; omega
    have hgood2 : t.val < 5 → 4 ≤ ((L.filter fun e => e.card = 2 ∧ v₂ ∈ e).filter fun e => Disjoint e (S (cols t))).card := fun ht => by
      have hlb := avail_lb_hit_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 (S (cols t)) v₂ (hv2_not (cols t) (hcols_ne5 t ht))
      rw [hS6 (cols t), hd2, if_neg h2b] at hlb; omega
    have hgood3 : t.val < 5 → 4 + ((S (cols t)).filter fun u => ∃ B ∈ L3, v₃ ∈ B ∧ u ∈ B).card ≤
        ((L.filter fun e => e.card = 2 ∧ v₃ ∈ e).filter fun e => Disjoint e (S (cols t))).card := fun ht => by
      have hlb := avail_lb_hit_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 (S (cols t)) v₃ (hv3_not (cols t) (hcols_ne5 t ht))
      have hheq : ((S (cols t)).filter fun u => ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v₃ ∈ B ∧ u ∈ B).card =
          ((S (cols t)).filter fun u => ∃ B ∈ L3, v₃ ∈ B ∧ u ∈ B).card := by congr 1; ext u; simp only [L3, mem_filter]
      rw [hS6 (cols t), hd3, if_neg h3b, hheq] at hlb; omega
    have hgoods : s ∈ Bopt → s ∉ S (cols t) →
        (if d3 s = 1 then 3 else 1) + ((S (cols t)).filter fun u => ∃ B ∈ L3, s ∈ B ∧ u ∈ B).card ≤
        ((L.filter fun e => e.card = 2 ∧ s ∈ e).filter fun e => Disjoint e (S (cols t))).card := fun hsB hsnot => by
      have hlb := avail_lb_hit_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 (S (cols t)) s hsnot
      have hsb1 := (mem_filter.mp hsB).1; have hsd2 := (mem_filter.mp hsB).2
      have hheq : ((S (cols t)).filter fun u => ∃ B ∈ L.filter (fun b => 3 ≤ b.card), s ∈ B ∧ u ∈ B).card =
          ((S (cols t)).filter fun u => ∃ B ∈ L3, s ∈ B ∧ u ∈ B).card := by congr 1; ext u; simp only [L3, mem_filter]
      rw [hS6 (cols t), if_pos hsb1, hheq] at hlb
      have hsd2' : (L.filter fun b => 3 ≤ b.card).filter (fun b => s ∈ b) = L3.filter (fun b => s ∈ b) := rfl
      dsimp only [d3] at hsd2 ⊢; rw [hsd2'] at hlb; split_ifs <;> omega
    fin_cases t
    · -- t = 0
      by_cases hu0 : use0 = true
      · obtain ⟨hsB, hsd1_or⟩ := of_decide_eq_true hu0
        obtain ⟨hs1, hs2, hs3⟩ := hsb_ne hsB
        have hsnot0 : s ∉ S (cols 0) := by
          rcases hsd1_or with hd1s | hscu
          · exact hs_not_any_of_d1 hsB hd1s (cols 0)
          · have hsd_pos := hs_d_pos hsB; have hsd_le2 := (mem_filter.mp hsB).2
            by_cases h1 : d3 s = 1
            · exact hs_not_any_of_d1 hsB h1 (cols 0)
            · exact hs_not_0_of_in_cu hsB (by omega) hscu
        refine ⟨4, fun i => if i.1 = 0 then s else if i.1 = 1 then v₁ else if i.1 = 2 then v₂ else v₃, ?_, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hs1 | exact absurd hab hs1.symm | exact absurd hab hs2 | exact absurd hab hs2.symm | exact absurd hab hs3 | exact absurd hab hs3.symm | exact absurd hab h12 | exact absurd hab h12.symm | exact absurd hab h13 | exact absurd hab h13.symm | exact absurd hab h23 | exact absurd hab h23.symm
        · ext x; simp only [req, hu0, ↓reduceIte, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · intro i; fin_cases i
          · have hg := hgoods hsB hsnot0; dsimp only at hg; dsimp only [needV]; simp only [↓reduceIte, hs1, hs2, hs3, or_self, if_pos hsB]
            change 1 + min (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ _).card _ ≤ _
            have h0 : (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ s ∉ S (cols t')).card = 0 := by simp
            rw [h0]; split_ifs at hg ⊢ <;> omega
          · have hg := hgood1 (by decide); dsimp only at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, true_or]
            change 2 + min (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ _).card _ ≤ _
            have h0 : (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ v₁ ∉ S (cols t')).card = 0 := by simp
            rw [h0]; omega
          · have hg := hgood2 (by decide); dsimp only at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, true_or, or_true]
            change 3 + min (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ _).card _ ≤ _
            have h0 : (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ v₂ ∉ S (cols t')).card = 0 := by simp
            rw [h0]; omega
          · have hg := hgood3 (by decide); dsimp only at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, or_true]
            change 4 + min (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ _).card _ ≤ _
            have h0 : (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ v₃ ∉ S (cols t')).card = 0 := by simp
            rw [h0]; omega
      · have hu0f : use0 = false := Bool.eq_false_iff.mpr hu0
        refine ⟨3, fun i => if i.1 = 0 then v₁ else if i.1 = 1 then v₂ else v₃, ?_, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h12 | exact absurd hab h12.symm | exact absurd hab h13 | exact absurd hab h13.symm | exact absurd hab h23 | exact absurd hab h23.symm
        · ext x; simp only [req, hu0f, Bool.false_eq_true, ↓reduceIte, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · intro i; fin_cases i
          · have hg := hgood1 (by decide); dsimp only at hg; dsimp only [needV]; simp only [↓reduceIte, true_or]
            change 1 + min (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ _).card _ ≤ _
            have h0 : (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ v₁ ∉ S (cols t')).card = 0 := by simp
            rw [h0]; omega
          · have hg := hgood2 (by decide); dsimp only at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, true_or, or_true]
            change 2 + min (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ _).card _ ≤ _
            have h0 : (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ v₂ ∉ S (cols t')).card = 0 := by simp
            rw [h0]; omega
          · have hg := hgood3 (by decide); dsimp only at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, or_true]
            change 3 + min (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ _).card _ ≤ _
            have h0 : (univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ v₃ ∉ S (cols t')).card = 0 := by simp
            rw [h0]; omega
    · -- t = 1: {v₁, v₂, v₃}
      refine ⟨3, fun i => if i.1 = 0 then v₁ else if i.1 = 1 then v₂ else v₃, ?_, ?_, ?_⟩
      · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h12 | exact absurd hab h12.symm | exact absurd hab h13 | exact absurd hab h13.symm | exact absurd hab h23 | exact absurd hab h23.symm
      · ext x; simp only [req, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · intro i; fin_cases i
        · have hg := hgood1 (by decide); dsimp only at hg; dsimp only [needV]; simp only [↓reduceIte, true_or]
          have hf : 2 ≤ (univ.filter fun t' : Fin 6 => 1 < t'.1 ∧ v₁ ∈ req t').card := by
            have hsub : ({2, 3} : Finset (Fin 6)) ⊆ univ.filter fun t' : Fin 6 => 1 < t'.1 ∧ v₁ ∈ req t' := fun x hx => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> (simp only [mem_filter, mem_univ, true_and, req]; refine ⟨by decide, ?_⟩; try split_ifs <;> simp)
            exact (by decide : 2 ≤ ({2, 3} : Finset (Fin 6)).card).trans (card_le_card hsub)
          change 1 + min _ (4 - 1 - _) ≤ _; omega
        · have hg := hgood2 (by decide); dsimp only at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, true_or, or_true]
          have hf : 2 ≤ (univ.filter fun t' : Fin 6 => 1 < t'.1 ∧ v₂ ∈ req t').card := by
            have hsub : ({2, 4} : Finset (Fin 6)) ⊆ univ.filter fun t' : Fin 6 => 1 < t'.1 ∧ v₂ ∈ req t' := fun x hx => by
              simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [req]
            exact (by decide : 2 ≤ ({2, 4} : Finset (Fin 6)).card).trans (card_le_card hsub)
          change 2 + min _ (4 - 1 - _) ≤ _; omega
        · have hg := hgood3 (by decide); dsimp only at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, or_true]
          have hf : 2 ≤ (univ.filter fun t' : Fin 6 => 1 < t'.1 ∧ v₃ ∈ req t').card := by
            have hsub : ({3, 4} : Finset (Fin 6)) ⊆ univ.filter fun t' : Fin 6 => 1 < t'.1 ∧ v₃ ∈ req t' := fun x hx => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> (simp only [mem_filter, mem_univ, true_and, req]; refine ⟨by decide, ?_⟩; try split_ifs <;> simp)
            exact (by decide : 2 ≤ ({3, 4} : Finset (Fin 6)).card).trans (card_le_card hsub)
          change 3 + min _ (4 - 1 - _) ≤ _; omega
    · -- t = 2: {v₁, v₂}
      refine ⟨2, fun i => if i.1 = 0 then v₁ else v₂, ?_, ?_, ?_⟩
      · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h12 | exact absurd hab h12.symm
      · ext x; simp only [req, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · intro i; fin_cases i
        · have hg := hgood1 (by decide); dsimp only at hg; dsimp only [needV]; simp only [↓reduceIte, true_or]
          have hf : 1 ≤ (univ.filter fun t' : Fin 6 => 2 < t'.1 ∧ v₁ ∈ req t').card :=
            card_pos.mpr ⟨3, mem_filter.mpr ⟨mem_univ _, by decide, by simp only [req]; split_ifs <;> simp⟩⟩
          change 1 + min _ (4 - 1 - _) ≤ _; omega
        · have hg := hgood2 (by decide); dsimp only at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, true_or, or_true]
          have hf : 1 ≤ (univ.filter fun t' : Fin 6 => 2 < t'.1 ∧ v₂ ∈ req t').card :=
            card_pos.mpr ⟨4, mem_filter.mpr ⟨mem_univ _, by decide, by simp [req]⟩⟩
          change 2 + min _ (4 - 1 - _) ≤ _; omega
    · -- t = 3: if use3 then {v₁, v₃, s} else {v₁, v₃}
      by_cases hu3 : use3 = true
      · obtain ⟨hsB, hsd1⟩ := of_decide_eq_true hu3
        obtain ⟨hs1, hs2, hs3⟩ := hsb_ne hsB
        have hsnot3 := hs_not_any_of_d1 hsB hsd1 (cols 3)
        have hhit_s := hs_d1_hit3 hsB hsd1
        have hu5 : use5 = true := decide_eq_true ⟨hsB, Or.inl hsd1⟩
        refine ⟨3, fun i => if i.1 = 0 then v₁ else if i.1 = 1 then v₃ else s, ?_, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h13 | exact absurd hab h13.symm | exact absurd hab hs1 | exact absurd hab hs1.symm | exact absurd hab hs3 | exact absurd hab hs3.symm
        · ext x; simp only [req, hu3, ↓reduceIte, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · intro i; fin_cases i
          · have hg := hgood1 (by decide); dsimp only at hg; dsimp only [needV]; simp only [↓reduceIte, true_or]
            change 1 + min _ (4 - 1 - _) ≤ _; omega
          · have hg := hgood3 (by decide); dsimp only at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, or_true]
            have hf : 1 ≤ (univ.filter fun t' : Fin 6 => 3 < t'.1 ∧ v₃ ∈ req t').card :=
              card_pos.mpr ⟨4, mem_filter.mpr ⟨mem_univ _, by decide, by simp [req]⟩⟩
            change 2 + min _ (4 - 1 - _) ≤ _; omega
          · have hg := hgoods hsB hsnot3; dsimp only at hg; rw [if_pos hsd1] at hg
            have hf : 1 ≤ (univ.filter fun t' : Fin 6 => 3 < t'.1 ∧ s ∈ req t').card :=
              card_pos.mpr ⟨5, mem_filter.mpr ⟨mem_univ _, by decide, by simp [req, hu5]⟩⟩
            have hhit_s' : 1 ≤ ((S (cols ⟨3, by omega⟩)).filter fun u => ∃ B ∈ L3, s ∈ B ∧ u ∈ B).card := hhit_s
            dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, hs1, hs2, hs3, or_self, if_pos hsB, if_pos hsd1]
            change 3 + min _ (3 - 1 - _) ≤ _; omega
      · have hu3f : use3 = false := Bool.eq_false_iff.mpr hu3
        refine ⟨2, fun i => if i.1 = 0 then v₁ else v₃, ?_, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h13 | exact absurd hab h13.symm
        · ext x; simp only [req, hu3f, Bool.false_eq_true, ↓reduceIte, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · intro i; fin_cases i
          · have hg := hgood1 (by decide); dsimp only at hg; dsimp only [needV]; simp only [↓reduceIte, true_or]
            change 1 + min _ (4 - 1 - _) ≤ _; omega
          · have hg := hgood3 (by decide); dsimp only at hg; dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, or_true]
            have hf : 1 ≤ (univ.filter fun t' : Fin 6 => 3 < t'.1 ∧ v₃ ∈ req t').card :=
              card_pos.mpr ⟨4, mem_filter.mpr ⟨mem_univ _, by decide, by simp [req]⟩⟩
            change 2 + min _ (4 - 1 - _) ≤ _; omega
    · -- t = 4 (cols 4 = c₁, hit(v₃, c₁) >= 1): {v₂, v₃}
      refine ⟨2, fun i => if i.1 = 0 then v₂ else v₃, ?_, ?_, ?_⟩
      · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h23 | exact absurd hab h23.symm
      · ext x; simp only [req, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · intro i; fin_cases i
        · have hg := hgood2 (by decide); dsimp only at hg; dsimp only [needV]; simp only [↓reduceIte, true_or, or_true]
          change 1 + min _ (4 - 1 - _) ≤ _; omega
        · have hg := hgood3 (by decide); dsimp only at hg
          have hh : 1 ≤ ((S (cols ⟨4, by omega⟩)).filter fun u => ∃ B ∈ L3, v₃ ∈ B ∧ u ∈ B).card := by
            have hc : cols ⟨4, by omega⟩ = c₁ := hcols4
            rw [hc]
            have hheq : ((S c₁).filter fun u => ∃ B ∈ L3, v₃ ∈ B ∧ u ∈ B) =
                (((univ.filter fun A : ↑T => c3 A = c₁).biUnion fun A => A.1).filter
                  fun u => ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v₃ ∈ B ∧ u ∈ B) := by
              ext u; simp only [S, L3, mem_filter]
            rw [hheq]; exact hhit3
          dsimp only [needV]; simp only [Nat.reduceEqDiff, ↓reduceIte, or_true]
          change 2 + min _ (4 - 1 - _) ≤ _; omega
    · -- t = 5: if use5 then {s} else ∅
      by_cases hu5 : use5 = true
      · obtain ⟨hsB, hsd1_or⟩ := of_decide_eq_true hu5
        obtain ⟨hs1, hs2, hs3⟩ := hsb_ne hsB
        have hsnot5 : s ∉ S (cols 5) := by
          rw [hcols5]
          rcases hsd1_or with hd1s | hscu
          · exact hs_not_any_of_d1 hsB hd1s c_u
          · exact hscu
        refine ⟨1, fun _ => s, fun a b _ => Subsingleton.elim a b, ?_, ?_⟩
        · ext x; simp [req, hu5]
        · intro i; fin_cases i
          have hg := hgoods hsB hsnot5; dsimp only at hg
          dsimp only [needV]; simp only [hs1, hs2, hs3, or_self, ↓reduceIte, if_pos hsB]
          split_ifs at hg ⊢ <;> omega
      · have hu5f : use5 = false := Bool.eq_false_iff.mpr hu5
        refine ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i⟩
        ext x; simp [req, hu5f])
  obtain ⟨N6, hN6_sub, hN6_match, hN6_disjS, hN6_pdisj, hN6_cov⟩ := hbuild
  let c3' : ↑L3 → Fin 7 := fun A =>
    if h : A.1 = b₁ then 6 else (c3 ⟨A.1, hT.symm ▸ mem_erase.mpr ⟨h, A.2⟩⟩).castSucc
  let N0 : Fin 7 → Finset (Finset (Fin 13)) := fun c => if h : c.val < 6 then N6 ⟨c.val, h⟩ else ∅
  have hbi0 : Finset.univ.biUnion N0 = Finset.univ.biUnion N6 := by
    ext e; simp only [mem_biUnion, mem_univ, true_and, N0]
    constructor
    · rintro ⟨c, hc⟩; split_ifs at hc with h; exact ⟨⟨c.val, h⟩, hc⟩; exact absurd hc (notMem_empty _)
    · rintro ⟨c, hc⟩; exact ⟨c.castSucc, by simp [c.isLt, hc]⟩
  exact close_of_k7_beta_precover L hsize hlin hcov b₁ hb₁L hb₁4 hb3 hMcore c3'
    (fun A B hAB hint => by
      dsimp only [c3']; split_ifs with hA hB hB
      · exact absurd (Subtype.ext (hA.trans hB.symm)) hAB
      · exact Fin.ne_of_val_ne (by simp; omega)
      · exact Fin.ne_of_val_ne (by simp; omega)
      · intro heq; exact hc3 ⟨A.1, hT.symm ▸ mem_erase.mpr ⟨hA, A.2⟩⟩
          ⟨B.1, hT.symm ▸ mem_erase.mpr ⟨hB, B.2⟩⟩ (fun h => hAB (Subtype.ext (Subtype.mk.inj h))) hint
          (Fin.castSucc_inj.mp heq))
    (fun A hA => by dsimp only [c3'] at hA; split_ifs at hA with h; exact h; exact absurd (congrArg Fin.val hA) (by simp; omega))
    N0
    (fun c => by dsimp only [N0]; split_ifs with h; exact hN6_sub ⟨c.val, h⟩; exact empty_subset _)
    (fun c => by dsimp only [N0]; split_ifs with h; exact hN6_match ⟨c.val, h⟩; exact fun _ he => absurd he (notMem_empty _))
    (fun A e he => by
      dsimp only [c3', N0] at he; split_ifs at he with hA hlt hlt
      · omega
      · exact absurd he (notMem_empty _)
      · have hdj := hN6_disjS (c3 ⟨A.1, hT.symm ▸ mem_erase.mpr ⟨hA, A.2⟩⟩) e he
        exact disjoint_left.mpr fun z hzA hze =>
          disjoint_left.mp hdj hze (mem_biUnion.mpr ⟨⟨A.1, hT.symm ▸ mem_erase.mpr ⟨hA, A.2⟩⟩,
            mem_filter.mpr ⟨mem_univ _, rfl⟩, hzA⟩)
      · exfalso; have := (c3 ⟨A.1, hT.symm ▸ mem_erase.mpr ⟨hA, A.2⟩⟩).isLt
        simp only [Fin.val_castSucc] at hlt; omega)
    (fun c₁ c₂ hne => by
      dsimp only [N0]; split_ifs with h1 h2
      · exact hN6_pdisj ⟨c₁.val, h1⟩ ⟨c₂.val, h2⟩ (fun h => hne (Fin.ext (Fin.mk.inj h)))
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _)
    (by simp [N0]) s
    (fun v hv => by
      rw [hbi0]
      have hdeg := deg_eq_12_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 v
      have hsp := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N6)
      have hcv := hN6_cov v; dsimp only [needV] at hcv
      by_cases hv123 : v = v₁ ∨ v = v₂ ∨ v = v₃
      · rw [if_pos hv123] at hcv
        rcases hv123 with rfl | rfl | rfl
        · rw [hd1, if_neg h1b] at hdeg; omega
        · rw [hd2, if_neg h2b] at hdeg; omega
        · rw [hd3, if_neg h3b] at hdeg; omega
      · push Not at hv123
        have hvb1 := hrest v hv123.1 hv123.2.1 hv123.2.2 hv
        have hvB : v ∈ Bopt := mem_filter.mpr ⟨hvb1, hv⟩
        rw [if_neg (by rintro (rfl | rfl | rfl) <;> first | exact hv123.1 rfl | exact hv123.2.1 rfl | exact hv123.2.2 rfl), if_pos hvB] at hcv
        have hvd_pos : 1 ≤ d3 v := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb₁L, by omega⟩, hvb1⟩⟩
        dsimp only [d3, L3] at hvd_pos hcv; rw [if_pos hvb1] at hdeg; split_ifs at hcv <;> omega)
    (fun v hv hvs hvb1 => by
      exfalso; exact hvs (hBopt_sub v (mem_filter.mpr ⟨hvb1, hv⟩)))

/-- For `C2` `btype = 1` (and `C1` `E2`): if `U` has `≥ 3` vertices all `∉ b₁` with `d_3 = 1` in one color `c0`
and no triple of `T` is isolated, AND at most one `x ∈ b₁` has `d_3 x = 2` (automatic when `∑(4 - d_3) = 12` and `|U| ≥ 3`!),
then `∃ v ∈ U, ∃ c ≠ c0, 1 ≤ hit(v, c)`. -/
lemma hit_of_3_d1_same_col (L T : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hT : T = (L.filter fun b => 3 ≤ b.card).erase b₁)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hcol2 : ∀ c : Fin 6, (univ.filter fun A : ↑T => c3 A = c).card = 2)
    (hno_iso : ∀ t ∈ T, ∃ w ∈ t, 2 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => w ∈ b).card)
    (huniq_b : ∀ x y : Fin 13, x ∈ b₁ → y ∈ b₁ →
      ((L.filter fun b => 3 ≤ b.card).filter fun b => x ∈ b).card = 2 →
      ((L.filter fun b => 3 ≤ b.card).filter fun b => y ∈ b).card = 2 → x = y)
    (c0 : Fin 6) (U : Finset (Fin 13)) (hU3 : 3 ≤ U.card)
    (hUS : U ⊆ (univ.filter fun A : ↑T => c3 A = c0).biUnion fun A => A.1)
    (hUb : ∀ v ∈ U, v ∉ b₁)
    (hUd : ∀ v ∈ U, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1) :
    ∃ v ∈ U, ∃ c : Fin 6, c ≠ c0 ∧
      1 ≤ (((univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1).filter
        fun u => ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v ∈ B ∧ u ∈ B).card := by
  let L3 := L.filter fun b => 3 ≤ b.card
  obtain ⟨t1, t2, ht12, hC0⟩ := card_eq_two.mp (hcol2 c0)
  have ht1m : t1 ∈ univ.filter fun A : ↑T => c3 A = c0 := by rw [hC0]; exact mem_insert_self t1 {t2}
  have ht2m : t2 ∈ univ.filter fun A : ↑T => c3 A = c0 := by rw [hC0]; exact mem_insert_of_mem (mem_singleton_self t2)
  have ht1c : c3 t1 = c0 := (mem_filter.mp ht1m).2
  have ht2c : c3 t2 = c0 := (mem_filter.mp ht2m).2
  have hdisj12 : Disjoint t1.1 t2.1 := by
    rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hne
    exact hc3 t1 t2 ht12 (nonempty_iff_ne_empty.mpr hne) (ht1c.trans ht2c.symm)
  -- Each v ∈ U lies in t1 or t2, and neither t1 nor t2 can hold >= 3 elements of U (else isolated)!
  have hle2 : ∀ t : ↑T, (t.1 ∩ U).card ≤ 2 := by
    intro t
    have ht3 : t.1.card = 3 := by
      obtain ⟨hne, hL3⟩ := mem_erase.mp (by rw [← hT]; exact t.2)
      obtain ⟨hL, hge⟩ := mem_filter.mp hL3; have := hb3 t.1 hL hne; omega
    by_contra hgt
    have heq : t.1 ∩ U = t.1 := eq_of_subset_of_card_le inter_subset_left (by omega)
    obtain ⟨w, hwt, hw2⟩ := hno_iso t.1 t.2
    have hwU : w ∈ U := (mem_inter.mp (heq.symm ▸ hwt)).2
    have := hUd w hwU; omega
  have hUsub : U ⊆ (t1.1 ∩ U) ∪ (t2.1 ∩ U) := fun v hv => by
    obtain ⟨A, hAf, hvA⟩ := mem_biUnion.mp (hUS hv)
    rw [hC0] at hAf
    rcases mem_insert.mp hAf with rfl | h'
    · exact mem_union_left _ (mem_inter.mpr ⟨hvA, hv⟩)
    · rw [mem_singleton.mp h'] at hvA; exact mem_union_right _ (mem_inter.mpr ⟨hvA, hv⟩)
  have h1ne : (t1.1 ∩ U).Nonempty := by
    have := (card_le_card hUsub).trans (card_union_le _ _); have := hle2 t2; exact card_pos.mp (by omega)
  have h2ne : (t2.1 ∩ U).Nonempty := by
    have := (card_le_card hUsub).trans (card_union_le _ _); have := hle2 t1; exact card_pos.mp (by omega)
  -- Helper: if t ∈ {t1, t2} has a vertex v ∈ t ∩ U and some w ∈ t with w ∈ B ∈ T \ {t}, then v has a hit!
  have hfrom_t : ∀ t : ↑T, c3 t = c0 → ∀ v ∈ t.1 ∩ U,
      (∃ c : Fin 6, c ≠ c0 ∧ 1 ≤ (((univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1).filter
        fun u => ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v ∈ B ∧ u ∈ B).card) ∨
      (∃ x ∈ t.1, x ∈ b₁ ∧ (L3.filter fun b => x ∈ b).card = 2) := by
    intro t htc v hv
    obtain ⟨hvt, hvU⟩ := mem_inter.mp hv
    have ht3 : t.1.card = 3 := by
      obtain ⟨hne, hL3⟩ := mem_erase.mp (by rw [← hT]; exact t.2)
      obtain ⟨hL, hge⟩ := mem_filter.mp hL3; have := hb3 t.1 hL hne; omega
    have htL3 : t.1 ∈ L3 := (mem_erase.mp (by rw [← hT]; exact t.2)).2
    have hrem2 : (t.1.erase v).card = 2 := by rw [card_erase_of_mem hvt, ht3]
    obtain ⟨a, b, hab, htab⟩ := card_eq_two.mp hrem2
    have ha_t : a ∈ t.1 := (mem_erase.mp (htab ▸ mem_insert_self a {b})).2
    have hb_t : b ∈ t.1 := (mem_erase.mp (htab ▸ mem_insert_of_mem (mem_singleton_self b))).2
    have hav : a ≠ v := (mem_erase.mp (htab ▸ mem_insert_self a {b})).1
    have hbv : b ≠ v := (mem_erase.mp (htab ▸ mem_insert_of_mem (mem_singleton_self b))).1
    by_cases ha_o : ∃ B ∈ T, B ≠ t.1 ∧ a ∈ B
    · obtain ⟨B, hBT, hBne, haB⟩ := ha_o
      let B' : ↑T := ⟨B, hBT⟩
      refine Or.inl ⟨c3 B', htc ▸ hc3 B' t (fun h => hBne (Subtype.mk.inj h)) ⟨a, mem_inter.mpr ⟨haB, ha_t⟩⟩, ?_⟩
      rw [Finset.one_le_card]; refine ⟨a, ?_⟩; simp only [mem_filter]
      exact ⟨mem_biUnion.mpr ⟨B', mem_filter.mpr ⟨mem_univ _, rfl⟩, haB⟩, t.1, mem_filter.mp htL3, hvt, ha_t⟩
    by_cases hb_o : ∃ B ∈ T, B ≠ t.1 ∧ b ∈ B
    · obtain ⟨B, hBT, hBne, hbB⟩ := hb_o
      let B' : ↑T := ⟨B, hBT⟩
      refine Or.inl ⟨c3 B', htc ▸ hc3 B' t (fun h => hBne (Subtype.mk.inj h)) ⟨b, mem_inter.mpr ⟨hbB, hb_t⟩⟩, ?_⟩
      rw [Finset.one_le_card]; refine ⟨b, ?_⟩; simp only [mem_filter]
      exact ⟨mem_biUnion.mpr ⟨B', mem_filter.mpr ⟨mem_univ _, rfl⟩, hbB⟩, t.1, mem_filter.mp htL3, hvt, hb_t⟩
    obtain ⟨w, hwt, hw2⟩ := hno_iso t.1 t.2
    have hne_v : w ≠ v := fun h => by subst h; have := hUd w hvU; omega
    have hmem : w ∈ t.1.erase v := mem_erase.mpr ⟨hne_v, hwt⟩
    rw [htab] at hmem
    have hno_w : ¬ ∃ B ∈ T, B ≠ t.1 ∧ w ∈ B := by
      rcases mem_insert.mp hmem with rfl | h'; exact ha_o; exact (mem_singleton.mp h') ▸ hb_o
    have hwb : w ∈ b₁ := by
      by_contra hnot
      have hsub1 : L3.filter (fun B => w ∈ B) ⊆ {t.1} := fun B hB => by
        obtain ⟨hBL3, hwB⟩ := mem_filter.mp hB
        have hBb : B ≠ b₁ := fun h => hnot (h ▸ hwB)
        by_contra hBt
        have hne : B ≠ t.1 := fun h => hBt (mem_singleton.mpr h)
        exact hno_w ⟨B, by rw [hT]; exact mem_erase.mpr ⟨hBb, hBL3⟩, hne, hwB⟩
      have hw2' : 2 ≤ (L3.filter fun B => w ∈ B).card := hw2
      have := (card_le_card hsub1).trans (by rw [card_singleton]); omega
    have hdw2 : (L3.filter fun B => w ∈ B).card = 2 := by
      have hsub2 : L3.filter (fun B => w ∈ B) ⊆ {t.1, b₁} := fun B hB => by
        obtain ⟨hBL3, hwB⟩ := mem_filter.mp hB
        by_cases hBb : B = b₁; exact mem_insert_of_mem (mem_singleton.mpr hBb)
        by_cases hBt : B = t.1; · rw [hBt]; exact mem_insert_self _ _
        exact absurd ⟨B, by rw [hT]; exact mem_erase.mpr ⟨hBb, hBL3⟩, hBt, hwB⟩ hno_w
      have hw2' : 2 ≤ (L3.filter fun B => w ∈ B).card := hw2
      have := (card_le_card hsub2).trans (card_le_two); omega
    exact Or.inr ⟨w, hwt, hwb, hdw2⟩
  obtain ⟨v1, hv1⟩ := h1ne; obtain ⟨v2, hv2⟩ := h2ne
  rcases hfrom_t t1 ht1c v1 hv1 with h1 | ⟨x1, hx1t, hx1b, hx1d⟩
  · exact ⟨v1, (mem_inter.mp hv1).2, h1⟩
  rcases hfrom_t t2 ht2c v2 hv2 with h2 | ⟨x2, hx2t, hx2b, hx2d⟩
  · exact ⟨v2, (mem_inter.mp hv2).2, h2⟩
  exfalso
  have hxeq := huniq_b x1 x2 hx1b hx2b hx1d hx2d
  exact disjoint_left.mp hdisj12 hx1t (hxeq ▸ hx2t)

/-- For `C2` `btype = 2`: if `U` has `3` vertices all `∉ b₁` with `d_3 = 1` in color `c0`,
every vertex of `S c0 \ U` has `d_3 = 4`, and no triple is isolated, then `∃ u₁ ≠ u₂ ∈ U`
and `∃ c₁ ≠ c₂` both `≠ c0` such that both `u₁, u₂` get `hit ≥ 1` in both `c₁, c₂`. -/
lemma hit_2x2_of_3_d1_tot12 (L T : Finset (Finset (Fin 13)))
    (b₁ : Finset (Fin 13)) (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hT : T = (L.filter fun b => 3 ≤ b.card).erase b₁)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hcol2 : ∀ c : Fin 6, (univ.filter fun A : ↑T => c3 A = c).card = 2)
    (hno_iso : ∀ t ∈ T, ∃ w ∈ t, 2 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => w ∈ b).card)
    (c0 : Fin 6) (U : Finset (Fin 13)) (hU3 : U.card = 3)
    (hUS : U ⊆ (univ.filter fun A : ↑T => c3 A = c0).biUnion fun A => A.1)
    (hUd : ∀ v ∈ U, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1)
    (hrest4 : ∀ w ∈ (univ.filter fun A : ↑T => c3 A = c0).biUnion fun A => A.1,
      w ∉ U → ((L.filter fun b => 3 ≤ b.card).filter fun b => w ∈ b).card = 4) :
    ∃ u₁ ∈ U, ∃ u₂ ∈ U, u₁ ≠ u₂ ∧ ∃ c₁ c₂ : Fin 6, c₁ ≠ c₂ ∧ c₁ ≠ c0 ∧ c₂ ≠ c0 ∧
      (∀ u ∈ ({u₁, u₂} : Finset (Fin 13)), ∀ c ∈ ({c₁, c₂} : Finset (Fin 6)),
        1 ≤ (((univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1).filter
          fun w => ∃ B ∈ L.filter (fun b => 3 ≤ b.card), u ∈ B ∧ w ∈ B).card) := by
  let L3 := L.filter fun b => 3 ≤ b.card
  obtain ⟨t1, t2, ht12, hC0⟩ := card_eq_two.mp (hcol2 c0)
  have ht1m : t1 ∈ univ.filter fun A : ↑T => c3 A = c0 := by rw [hC0]; exact mem_insert_self t1 {t2}
  have ht2m : t2 ∈ univ.filter fun A : ↑T => c3 A = c0 := by rw [hC0]; exact mem_insert_of_mem (mem_singleton_self t2)
  have ht1c : c3 t1 = c0 := (mem_filter.mp ht1m).2
  have ht2c : c3 t2 = c0 := (mem_filter.mp ht2m).2
  have hle2 : ∀ t : ↑T, (t.1 ∩ U).card ≤ 2 := by
    intro t
    have ht3 : t.1.card = 3 := by
      obtain ⟨hne, hL3⟩ := mem_erase.mp (by rw [← hT]; exact t.2)
      obtain ⟨hL, hge⟩ := mem_filter.mp hL3; have := hb3 t.1 hL hne; omega
    by_contra hgt
    have heq : t.1 ∩ U = t.1 := eq_of_subset_of_card_le inter_subset_left (by omega)
    obtain ⟨w, hwt, hw2⟩ := hno_iso t.1 t.2
    have := hUd w (mem_inter.mp (heq.symm ▸ hwt)).2; omega
  have hUsub : U ⊆ (t1.1 ∩ U) ∪ (t2.1 ∩ U) := fun v hv => by
    obtain ⟨A, hAf, hvA⟩ := mem_biUnion.mp (hUS hv)
    rw [hC0] at hAf
    rcases mem_insert.mp hAf with rfl | h'
    · exact mem_union_left _ (mem_inter.mpr ⟨hvA, hv⟩)
    · rw [mem_singleton.mp h'] at hvA; exact mem_union_right _ (mem_inter.mpr ⟨hvA, hv⟩)
  have h2ex : ∃ t : ↑T, c3 t = c0 ∧ (t.1 ∩ U).card = 2 := by
    have hsum := (card_le_card hUsub).trans (card_union_le _ _)
    have h1 := hle2 t1; have h2 := hle2 t2
    by_cases h : (t1.1 ∩ U).card = 2
    · exact ⟨t1, ht1c, h⟩
    · exact ⟨t2, ht2c, by omega⟩
  obtain ⟨t, htc, htU2⟩ := h2ex
  obtain ⟨u1, u2, hu12, hu12_eq⟩ := card_eq_two.mp htU2
  have hu1_in : u1 ∈ t.1 ∧ u1 ∈ U := mem_inter.mp (hu12_eq ▸ mem_insert_self u1 {u2})
  have hu2_in : u2 ∈ t.1 ∧ u2 ∈ U := mem_inter.mp (hu12_eq ▸ mem_insert_of_mem (mem_singleton_self u2))
  have ht3 : t.1.card = 3 := by
    obtain ⟨hne, hL3⟩ := mem_erase.mp (by rw [← hT]; exact t.2)
    obtain ⟨hL, hge⟩ := mem_filter.mp hL3; have := hb3 t.1 hL hne; omega
  have hq_pos : 0 < (t.1 \ U).card := by
    have := card_sdiff_add_card_inter t.1 U; omega
  obtain ⟨q, hq⟩ := card_pos.mp hq_pos
  obtain ⟨hqt, hqU⟩ := mem_sdiff.mp hq
  have hqS : q ∈ (univ.filter fun A : ↑T => c3 A = c0).biUnion fun A => A.1 :=
    mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, htc⟩, hqt⟩
  have hqd4 := hrest4 q hqS hqU
  have hqT3 : 3 ≤ (T.filter fun B => q ∈ B).card := by
    have heq : T.filter (fun B => q ∈ B) = (L3.filter fun B => q ∈ B).erase b₁ := by
      rw [show T = L3.erase b₁ from hT]; ext B; simp only [mem_filter, mem_erase]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [heq]; have := card_erase_le (s := L3.filter fun B => q ∈ B) (a := b₁)
    by_cases hmem : b₁ ∈ L3.filter fun B => q ∈ B
    · rw [card_erase_of_mem hmem]; change (L3.filter fun B => q ∈ B).card = 4 at hqd4; omega
    · rw [erase_eq_of_notMem hmem]; change (L3.filter fun B => q ∈ B).card = 4 at hqd4; omega
  have hmem_t : t.1 ∈ T.filter fun B => q ∈ B := mem_filter.mpr ⟨t.2, hqt⟩
  have hge2 : 2 ≤ ((T.filter fun B => q ∈ B).erase t.1).card := by rw [card_erase_of_mem hmem_t]; omega
  obtain ⟨B1, hB1, B2, hB2, hB12⟩ := one_lt_card.mp (by omega : 1 < ((T.filter fun B => q ∈ B).erase t.1).card)
  obtain ⟨hB1ne, hB1f⟩ := mem_erase.mp hB1; obtain ⟨hB1T, hqB1⟩ := mem_filter.mp hB1f
  obtain ⟨hB2ne, hB2f⟩ := mem_erase.mp hB2; obtain ⟨hB2T, hqB2⟩ := mem_filter.mp hB2f
  let B1' : ↑T := ⟨B1, hB1T⟩; let B2' : ↑T := ⟨B2, hB2T⟩
  have hc12 : c3 B1' ≠ c3 B2' := hc3 B1' B2' (fun h => hB12 (Subtype.mk.inj h)) ⟨q, mem_inter.mpr ⟨hqB1, hqB2⟩⟩
  have hc10 : c3 B1' ≠ c0 := htc ▸ hc3 B1' t (fun h => hB1ne (Subtype.mk.inj h)) ⟨q, mem_inter.mpr ⟨hqB1, hqt⟩⟩
  have hc20 : c3 B2' ≠ c0 := htc ▸ hc3 B2' t (fun h => hB2ne (Subtype.mk.inj h)) ⟨q, mem_inter.mpr ⟨hqB2, hqt⟩⟩
  have htL3 : t.1 ∈ L3 := (mem_erase.mp (by rw [← hT]; exact t.2)).2
  refine ⟨u1, hu1_in.2, u2, hu2_in.2, hu12, c3 B1', c3 B2', hc12, hc10, hc20, fun u hu c hc => ?_⟩
  have hut : u ∈ t.1 := by
    rcases mem_insert.mp hu with rfl | hu'; exact hu1_in.1; exact (mem_singleton.mp hu') ▸ hu2_in.1
  have hqSc : q ∈ (univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1 := by
    rcases mem_insert.mp hc with rfl | hc'
    · exact mem_biUnion.mpr ⟨B1', mem_filter.mpr ⟨mem_univ _, rfl⟩, hqB1⟩
    · exact (mem_singleton.mp hc') ▸ mem_biUnion.mpr ⟨B2', mem_filter.mpr ⟨mem_univ _, rfl⟩, hqB2⟩
  rw [Finset.one_le_card]; refine ⟨q, ?_⟩; simp only [mem_filter]
  exact ⟨hqSc, t.1, mem_filter.mp htL3, hut, hqt⟩

/-- For `C1` `E3`: if `v ∉ b₁` lies in `S cstar` and `S c_a` (`c_a ≠ cstar`), `Disjoint b₁ (S cstar)`,
and every `w ∉ b₁` has `d_3 w ≥ 2`, then `∃ c ≠ cstar, c ≠ c_a` with `1 ≤ hit(v, c)`. -/
lemma c1_hit_of_in_cstar (L T : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ : Finset (Fin 13)) (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hT : T = (L.filter fun b => 3 ≤ b.card).erase b₁)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hcol2 : ∀ c : Fin 6, (univ.filter fun A : ↑T => c3 A = c).card = 2)
    (cstar c_a : Fin 6) (hne : c_a ≠ cstar)
    (hdisj_star : Disjoint b₁ ((univ.filter fun A : ↑T => c3 A = cstar).biUnion fun A => A.1))
    (hd2_out : ∀ w : Fin 13, w ∉ b₁ → 2 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => w ∈ b).card)
    (v : Fin 13)
    (hv_star : v ∈ (univ.filter fun A : ↑T => c3 A = cstar).biUnion fun A => A.1)
    (hv_ca : v ∈ (univ.filter fun A : ↑T => c3 A = c_a).biUnion fun A => A.1) :
    ∃ c : Fin 6, c ≠ cstar ∧ c ≠ c_a ∧
      1 ≤ (((univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1).filter
        fun u => ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v ∈ B ∧ u ∈ B).card := by
  let L3 := L.filter fun b => 3 ≤ b.card
  obtain ⟨t1, ht1f, hvt1⟩ := mem_biUnion.mp hv_star
  obtain ⟨t2, ht2f, hvt2⟩ := mem_biUnion.mp hv_ca
  have ht1c : c3 t1 = cstar := (mem_filter.mp ht1f).2
  have ht2c : c3 t2 = c_a := (mem_filter.mp ht2f).2
  have ht1L3 : t1.1 ∈ L3 := (mem_erase.mp (by rw [← hT]; exact t1.2)).2
  have ht13 : t1.1.card = 3 := by
    obtain ⟨hne1, hL3⟩ := mem_erase.mp (by rw [← hT]; exact t1.2)
    obtain ⟨hL, hge⟩ := mem_filter.mp hL3; have := hb3 t1.1 hL hne1; omega
  have hrem2 : (t1.1.erase v).card = 2 := by rw [card_erase_of_mem hvt1, ht13]
  obtain ⟨a, b, hab, htab⟩ := card_eq_two.mp hrem2
  have ha_t : a ∈ t1.1 := (mem_erase.mp (htab ▸ mem_insert_self a {b})).2
  have hb_t : b ∈ t1.1 := (mem_erase.mp (htab ▸ mem_insert_of_mem (mem_singleton_self b))).2
  have hav : a ≠ v := (mem_erase.mp (htab ▸ mem_insert_self a {b})).1
  have hbv : b ≠ v := (mem_erase.mp (htab ▸ mem_insert_of_mem (mem_singleton_self b))).1
  let Sa := (univ.filter fun A : ↑T => c3 A = c_a).biUnion fun A => A.1
  have hnot_in_t2 : ∀ w ∈ t1.1, w ≠ v → w ∉ t2.1 := fun w hwt hwv hwt2 => by
    have hsub : ({v, w} : Finset (Fin 13)) ⊆ t1.1 ∩ t2.1 := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz'
      · exact mem_inter.mpr ⟨hvt1, hvt2⟩
      · exact (mem_singleton.mp hz') ▸ mem_inter.mpr ⟨hwt, hwt2⟩
    have ht12ne : t1.1 ≠ t2.1 := fun h => hne.symm (ht1c.symm.trans ((congrArg c3 (Subtype.ext h)).trans ht2c))
    have ht2L : t2.1 ∈ L := (mem_filter.mp (mem_erase.mp (by rw [← hT]; exact t2.2)).2).1
    have hle := (card_le_card hsub).trans (hlin t1.1 (mem_filter.mp ht1L3).1 t2.1 ht2L ht12ne)
    rw [card_pair hwv.symm] at hle; omega
  have hex_not_Sa : ∃ w ∈ t1.1, w ≠ v ∧ w ∉ Sa := by
    by_contra hall; push Not at hall
    obtain ⟨A1, hA1f, haA1⟩ := mem_biUnion.mp (hall a ha_t hav)
    obtain ⟨A2, hA2f, hbA2⟩ := mem_biUnion.mp (hall b hb_t hbv)
    have hA1ne : A1 ≠ t2 := fun h => hnot_in_t2 a ha_t hav (h ▸ haA1)
    have hA2ne : A2 ≠ t2 := fun h => hnot_in_t2 b hb_t hbv (h ▸ hbA2)
    have hAeq : A1 = A2 := by
      have her : ((univ.filter fun A : ↑T => c3 A = c_a).erase t2).card = 1 := by
        rw [card_erase_of_mem ht2f, hcol2 c_a]
      obtain ⟨X, hX⟩ := card_eq_one.mp her
      exact (mem_singleton.mp (hX ▸ mem_erase.mpr ⟨hA1ne, hA1f⟩)).trans
        (mem_singleton.mp (hX ▸ mem_erase.mpr ⟨hA2ne, hA2f⟩)).symm
    subst hAeq
    have hsub : ({a, b} : Finset (Fin 13)) ⊆ t1.1 ∩ A1.1 := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz'
      · exact mem_inter.mpr ⟨ha_t, haA1⟩
      · exact (mem_singleton.mp hz') ▸ mem_inter.mpr ⟨hb_t, hbA2⟩
    have hne1 : t1.1 ≠ A1.1 := fun h => hne.symm (ht1c.symm.trans ((congrArg c3 (Subtype.ext h)).trans (mem_filter.mp hA1f).2))
    have hA1L : A1.1 ∈ L := (mem_filter.mp (mem_erase.mp (by rw [← hT]; exact A1.2)).2).1
    have hle := (card_le_card hsub).trans (hlin t1.1 (mem_filter.mp ht1L3).1 A1.1 hA1L hne1)
    rw [card_pair hab] at hle; omega
  obtain ⟨w, hwt, _, hwSa⟩ := hex_not_Sa
  have hwb : w ∉ b₁ := disjoint_right.mp hdisj_star (mem_biUnion.mpr ⟨t1, ht1f, hwt⟩)
  have hwd2 := hd2_out w hwb
  have hwT2 : 2 ≤ (T.filter fun B => w ∈ B).card := by
    have heq : T.filter (fun B => w ∈ B) = L3.filter fun B => w ∈ B := by
      rw [show T = L3.erase b₁ from hT]; ext B; simp only [mem_filter, mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun hb => hwb (hb ▸ h.2), h.1⟩, h.2⟩⟩
    rw [heq]; exact hwd2
  have hpos : 0 < ((T.filter fun B => w ∈ B).erase t1.1).card := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨t1.2, hwt⟩)]; omega
  obtain ⟨B, hB⟩ := card_pos.mp hpos
  obtain ⟨hBne, hBf⟩ := mem_erase.mp hB; obtain ⟨hBT, hwB⟩ := mem_filter.mp hBf
  let B' : ↑T := ⟨B, hBT⟩
  have hcs : c3 B' ≠ cstar := ht1c ▸ hc3 B' t1 (fun h => hBne (Subtype.mk.inj h)) ⟨w, mem_inter.mpr ⟨hwB, hwt⟩⟩
  have hca : c3 B' ≠ c_a := fun h => hwSa (mem_biUnion.mpr ⟨B', mem_filter.mpr ⟨mem_univ _, h⟩, hwB⟩)
  refine ⟨c3 B', hcs, hca, ?_⟩
  rw [Finset.one_le_card]; refine ⟨w, ?_⟩; simp only [mem_filter]
  exact ⟨mem_biUnion.mpr ⟨B', mem_filter.mpr ⟨mem_univ _, rfl⟩, hwB⟩, t1.1, mem_filter.mp ht1L3, hvt1, hwt⟩

set_option maxHeartbeats 600000 in
/-- For `C1` `E3` (`FAIL #7, #9, #10, #11`): if `U` has `3` vertices all `∉ b₁, ∉ S cstar, ∈ S c4` with `d_3 = 2`,
`V5` (`U ⊆ V5`, `|V5| = 5`, all `∉ b₁, d_3 = 2`), `Disjoint b₁ (S cstar)`, every `w ∉ V5` has either
`w ∉ b₁ ∧ 3 ≤ d_3 w` or `w ∈ b₁ ∧ 2 ≤ d_3 w`, and at most one `x_b ∈ b₁` has `d_3 x_b = 2`:
- If `V5 ⊆ S c4` (`FAIL #7, #9, #11`), OR
- If `U ⊆ S c3_col ∩ S c4` and `V5 \ S c4` has size `1` and `V5 \ S c3_col` has size `1` (`FAIL #10`),
then `∃ v ∈ U, ∃ c : Fin 6, c ≠ cstar ∧ c ≠ c4 ∧ v ∉ S c ∧ 1 ≤ hit(v, c)`. -/
lemma c1_hit_of_3_in_col4 (L T : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hT : T = (L.filter fun b => 3 ≤ b.card).erase b₁)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hcol2 : ∀ c : Fin 6, (univ.filter fun A : ↑T => c3 A = c).card = 2)
    (cstar c4 : Fin 6) (hc4_star : c4 ≠ cstar)
    (hdisj_star : Disjoint b₁ ((univ.filter fun A : ↑T => c3 A = cstar).biUnion fun A => A.1))
    (U V5 : Finset (Fin 13)) (hUV : U ⊆ V5) (hU3 : U.card = 3)
    (hU_S4 : U ⊆ (univ.filter fun A : ↑T => c3 A = c4).biUnion fun A => A.1)
    (hU_not_star : ∀ v ∈ U, v ∉ (univ.filter fun A : ↑T => c3 A = cstar).biUnion fun A => A.1)
    (hU_d2 : ∀ v ∈ U, v ∉ b₁ ∧ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 2)
    (hrest : ∀ w : Fin 13, w ∉ V5 →
      (w ∉ b₁ ∧ 3 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => w ∈ b).card) ∨
      (w ∈ b₁ ∧ 2 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => w ∈ b).card))
    (huniq_b2 : ∀ x y : Fin 13, x ∈ b₁ → y ∈ b₁ →
      ((L.filter fun b => 3 ≤ b.card).filter fun b => x ∈ b).card = 2 →
      ((L.filter fun b => 3 ≤ b.card).filter fun b => y ∈ b).card = 2 → x = y)
    (hcase : V5 ⊆ (univ.filter fun A : ↑T => c3 A = c4).biUnion (fun A => A.1) ∨
      ∃ c3_col : Fin 6, c3_col ≠ cstar ∧ c3_col ≠ c4 ∧
        U ⊆ (univ.filter fun A : ↑T => c3 A = c3_col).biUnion (fun A => A.1) ∧
        (V5 \ (univ.filter fun A : ↑T => c3 A = c4).biUnion (fun A => A.1)).card ≤ 1 ∧
        (V5 \ (univ.filter fun A : ↑T => c3 A = c3_col).biUnion (fun A => A.1)).card ≤ 1) :
    ∃ v ∈ U, ∃ c : Fin 6, c ≠ cstar ∧ c ≠ c4 ∧
      v ∉ (univ.filter fun A : ↑T => c3 A = c).biUnion (fun A => A.1) ∧
      1 ≤ (((univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1).filter
        fun u => ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v ∈ B ∧ u ∈ B).card := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let S (c : Fin 6) : Finset (Fin 13) := (univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1
  -- Key helper: any triple t ∈ T with c3 t ∉ {cstar, c4} meets S c4 in <= 2 points!
  have hle2_inter : ∀ t : ↑T, ∀ c : Fin 6, c3 t ≠ c → (t.1 ∩ S c).card ≤ 2 := by
    intro t c htc
    have hsub : t.1 ∩ S c ⊆ (univ.filter fun B : ↑T => c3 B = c).biUnion fun B => t.1 ∩ B.1 := by
      intro x hx; obtain ⟨hxt, hxS⟩ := mem_inter.mp hx
      obtain ⟨B, hBf, hxB⟩ := mem_biUnion.mp hxS
      exact mem_biUnion.mpr ⟨B, hBf, mem_inter.mpr ⟨hxt, hxB⟩⟩
    calc (t.1 ∩ S c).card
        ≤ ((univ.filter fun B : ↑T => c3 B = c).biUnion fun B => t.1 ∩ B.1).card := card_le_card hsub
      _ ≤ ∑ B ∈ univ.filter (fun B : ↑T => c3 B = c), (t.1 ∩ B.1).card := card_biUnion_le
      _ ≤ ∑ _B ∈ univ.filter (fun B : ↑T => c3 B = c), 1 := sum_le_sum fun B hBf => by
          have hne : t.1 ≠ B.1 := fun h => htc ((congrArg c3 (Subtype.ext h)).trans (mem_filter.mp hBf).2)
          exact hlin t.1 (mem_filter.mp (mem_erase.mp (by rw [← hT]; exact t.2)).2).1
            B.1 (mem_filter.mp (mem_erase.mp (by rw [← hT]; exact B.2)).2).1 hne
      _ = 2 := by rw [sum_const, smul_eq_mul, mul_one, hcol2 c]
  -- Key helper: given a triple t ∈ T containing v ∈ U and w ∈ t \ V5 with w ∉ S c_forb (where c_forb ≠ c3 t, c_forb ≠ cstar,
  -- and v ∈ S c_forb), if ¬(w ∈ b₁ ∧ d_3 w = 2), then w gives a hit for v in some c ∉ {cstar, c3 t, c_forb}!
  have hhit_of_w : ∀ t : ↑T, ∀ c_forb : Fin 6, c3 t ≠ c_forb →
      ∀ v ∈ U, v ∈ t.1 → v ∈ S c_forb →
      ∀ w ∈ t.1, w ∉ V5 → w ∉ S c_forb → ¬(w ∈ b₁ ∧ (L3.filter fun B => w ∈ B).card = 2) →
      ∃ c : Fin 6, c ≠ cstar ∧ c ≠ c3 t ∧ c ≠ c_forb ∧
        v ∉ S c ∧ 1 ≤ ((S c).filter fun u => ∃ B ∈ L3, v ∈ B ∧ u ∈ B).card := by
    intro t c_forb htf v hvU hvt hvSf w hwt hwV hwSf hnotxb
    -- Show w lies in a triple B ∈ T with c3 B ∉ {cstar, c3 t, c_forb}!
    have htL3 : t.1 ∈ L3 := (mem_erase.mp (by rw [← hT]; exact t.2)).2
    have hv_only2 : ∀ c : Fin 6, c ≠ c3 t → c ≠ c_forb → v ∉ S c := by
      intro c hc1 hc2 hvSc
      obtain ⟨B1, hB1f, hvB1⟩ := mem_biUnion.mp hvSf
      obtain ⟨B2, hB2f, hvB2⟩ := mem_biUnion.mp hvSc
      have h1 : t.1 ≠ B1.1 := fun h => htf ((congrArg c3 (Subtype.ext h)).trans (mem_filter.mp hB1f).2)
      have h2 : t.1 ≠ B2.1 := fun h => hc1.symm ((congrArg c3 (Subtype.ext h)).trans (mem_filter.mp hB2f).2)
      have h3 : B1.1 ≠ B2.1 := fun h => hc2.symm ((mem_filter.mp hB1f).2.symm.trans ((congrArg c3 (Subtype.ext h)).trans (mem_filter.mp hB2f).2))
      have hsub : ({t.1, B1.1, B2.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun B => v ∈ B := by
        intro X hX; simp only [mem_insert, mem_singleton] at hX
        rcases hX with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨htL3, hvt⟩
        · exact mem_filter.mpr ⟨(mem_erase.mp (by rw [← hT]; exact B1.2)).2, hvB1⟩
        · exact mem_filter.mpr ⟨(mem_erase.mp (by rw [← hT]; exact B2.2)).2, hvB2⟩
      have hcard3 : 3 ≤ (L3.filter fun B => v ∈ B).card := by
        have := card_le_card hsub; rw [card_insert_of_notMem (by simp [h1, h2]), card_pair h3] at this; exact this
      have hd2' : (L3.filter fun B => v ∈ B).card = 2 := (hU_d2 v hvU).2; omega
    have hex_B : ∃ B : ↑T, w ∈ B.1 ∧ c3 B ≠ cstar ∧ c3 B ≠ c3 t ∧ c3 B ≠ c_forb := by
      rcases hrest w hwV with ⟨hwb, hwd3⟩ | ⟨hwb, hwd2⟩
      · have hwT3 : 3 ≤ (T.filter fun B => w ∈ B).card := by
          have heq : T.filter (fun B => w ∈ B) = L3.filter fun B => w ∈ B := by
            rw [show T = L3.erase b₁ from hT]; ext B; simp only [mem_filter, mem_erase]
            exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun hb => hwb (hb ▸ h.2), h.1⟩, h.2⟩⟩
          rw [heq]; exact hwd3
        have hge2 : 2 ≤ ((T.filter fun B => w ∈ B).erase t.1).card := by
          rw [card_erase_of_mem (mem_filter.mpr ⟨t.2, hwt⟩)]; omega
        obtain ⟨B1, hB1, B2, hB2, hB12⟩ := one_lt_card.mp (by omega : 1 < ((T.filter fun B => w ∈ B).erase t.1).card)
        obtain ⟨hB1ne, hB1f⟩ := mem_erase.mp hB1; obtain ⟨hB1T, hwB1⟩ := mem_filter.mp hB1f
        obtain ⟨hB2ne, hB2f⟩ := mem_erase.mp hB2; obtain ⟨hB2T, hwB2⟩ := mem_filter.mp hB2f
        let B1' : ↑T := ⟨B1, hB1T⟩; let B2' : ↑T := ⟨B2, hB2T⟩
        have hc12 : c3 B1' ≠ c3 B2' := hc3 B1' B2' (fun h => hB12 (Subtype.mk.inj h)) ⟨w, mem_inter.mpr ⟨hwB1, hwB2⟩⟩
        have hc1t : c3 B1' ≠ c3 t := hc3 B1' t (fun h => hB1ne (Subtype.mk.inj h)) ⟨w, mem_inter.mpr ⟨hwB1, hwt⟩⟩
        have hc2t : c3 B2' ≠ c3 t := hc3 B2' t (fun h => hB2ne (Subtype.mk.inj h)) ⟨w, mem_inter.mpr ⟨hwB2, hwt⟩⟩
        have hc1f : c3 B1' ≠ c_forb := fun h => hwSf (mem_biUnion.mpr ⟨B1', mem_filter.mpr ⟨mem_univ _, h⟩, hwB1⟩)
        have hc2f : c3 B2' ≠ c_forb := fun h => hwSf (mem_biUnion.mpr ⟨B2', mem_filter.mpr ⟨mem_univ _, h⟩, hwB2⟩)
        by_cases h1s : c3 B1' = cstar
        · exact ⟨B2', hwB2, fun h => hc12 (h1s.trans h.symm), hc2t, hc2f⟩
        · exact ⟨B1', hwB1, h1s, hc1t, hc1f⟩
      · have hwd2' : 2 ≤ (L3.filter fun B => w ∈ B).card := hwd2
        have hwd3 : 3 ≤ (L3.filter fun B => w ∈ B).card := by
          by_contra hlt; exact hnotxb ⟨hwb, by omega⟩
        have hwT2 : 2 ≤ (T.filter fun B => w ∈ B).card := by
          have heq : T.filter (fun B => w ∈ B) = (L3.filter fun B => w ∈ B).erase b₁ := by
            rw [show T = L3.erase b₁ from hT]; ext B; simp only [mem_filter, mem_erase]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
          have hmem_b : b₁ ∈ L3.filter fun B => w ∈ B := mem_filter.mpr ⟨mem_filter.mpr ⟨hb₁L, by omega⟩, hwb⟩
          rw [heq, card_erase_of_mem hmem_b]; omega
        have hpos : 0 < ((T.filter fun B => w ∈ B).erase t.1).card := by
          rw [card_erase_of_mem (mem_filter.mpr ⟨t.2, hwt⟩)]; omega
        obtain ⟨B1, hB1⟩ := card_pos.mp hpos
        obtain ⟨hB1ne, hB1f⟩ := mem_erase.mp hB1; obtain ⟨hB1T, hwB1⟩ := mem_filter.mp hB1f
        let B1' : ↑T := ⟨B1, hB1T⟩
        have hc1t : c3 B1' ≠ c3 t := hc3 B1' t (fun h => hB1ne (Subtype.mk.inj h)) ⟨w, mem_inter.mpr ⟨hwB1, hwt⟩⟩
        have hc1f : c3 B1' ≠ c_forb := fun h => hwSf (mem_biUnion.mpr ⟨B1', mem_filter.mpr ⟨mem_univ _, h⟩, hwB1⟩)
        have hc1s : c3 B1' ≠ cstar := fun h => disjoint_left.mp hdisj_star hwb
          (mem_biUnion.mpr ⟨B1', mem_filter.mpr ⟨mem_univ _, h⟩, hwB1⟩)
        exact ⟨B1', hwB1, hc1s, hc1t, hc1f⟩
    obtain ⟨B, hwB, hBs, hBt, hBf⟩ := hex_B
    exact ⟨c3 B, hBs, hBt, hBf, hv_only2 (c3 B) hBt hBf,
      card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨mem_univ _, rfl⟩, hwB⟩,
        t.1, htL3, hvt, hwt⟩⟩⟩
  -- Key helper: any x_b ∈ b₁ with d_3 x_b = 2 lies in AT MOST ONE triple of T!
  have hxb_uniq_triple : ∀ tA tB : ↑T, tA ≠ tB → ∀ wA ∈ tA.1, ∀ wB ∈ tB.1,
      ¬((wA ∈ b₁ ∧ (L3.filter fun B => wA ∈ B).card = 2) ∧ (wB ∈ b₁ ∧ (L3.filter fun B => wB ∈ B).card = 2)) := by
    intro tA tB hne wA hwA wB hwB ⟨⟨hAb, hAd⟩, ⟨hBb, hBd⟩⟩
    have hweq : wA = wB := huniq_b2 wA wB hAb hBb hAd hBd
    subst hweq
    have hsub : ({tA.1, tB.1, b₁} : Finset (Finset (Fin 13))) ⊆ L3.filter fun B => wA ∈ B := by
      intro X hX; simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨(mem_erase.mp (by rw [← hT]; exact tA.2)).2, hwA⟩
      · exact mem_filter.mpr ⟨(mem_erase.mp (by rw [← hT]; exact tB.2)).2, hwB⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb₁L, by omega⟩, hAb⟩
    have hne1 : tA.1 ≠ tB.1 := fun h => hne (Subtype.ext h)
    have hne2 : tA.1 ≠ b₁ := (mem_erase.mp (by rw [← hT]; exact tA.2)).1
    have hne3 : tB.1 ≠ b₁ := (mem_erase.mp (by rw [← hT]; exact tB.2)).1
    have := card_le_card hsub; rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3] at this; omega
  -- Helper: given ANY v ∈ U, find its unique triple t_v ∈ T with c3 t_v ≠ c4!
  have hex_other_t : ∀ v ∈ U, ∃ t : ↑T, v ∈ t.1 ∧ c3 t ≠ c4 ∧ c3 t ≠ cstar := by
    intro v hvU
    obtain ⟨t4, ht4f, hvt4⟩ := mem_biUnion.mp (hU_S4 hvU)
    have hvt4c : c3 t4 = c4 := (mem_filter.mp ht4f).2
    have hvb : v ∉ b₁ := (hU_d2 v hvU).1
    have hvT2 : (T.filter fun B => v ∈ B).card = 2 := by
      have heq : T.filter (fun B => v ∈ B) = L3.filter fun B => v ∈ B := by
        rw [show T = L3.erase b₁ from hT]; ext B; simp only [mem_filter, mem_erase]
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun hb => hvb (hb ▸ h.2), h.1⟩, h.2⟩⟩
      rw [heq]; exact (hU_d2 v hvU).2
    have hpos : 0 < ((T.filter fun B => v ∈ B).erase t4.1).card := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨t4.2, hvt4⟩)]; omega
    obtain ⟨B, hB⟩ := card_pos.mp hpos
    obtain ⟨hBne, hBf⟩ := mem_erase.mp hB; obtain ⟨hBT, hvB⟩ := mem_filter.mp hBf
    let B' : ↑T := ⟨B, hBT⟩
    have hBc4 : c3 B' ≠ c4 := hvt4c ▸ hc3 B' t4 (fun h => hBne (Subtype.mk.inj h)) ⟨v, mem_inter.mpr ⟨hvB, hvt4⟩⟩
    have hBcs : c3 B' ≠ cstar := fun h => hU_not_star v hvU (mem_biUnion.mpr ⟨B', mem_filter.mpr ⟨mem_univ _, h⟩, hvB⟩)
    exact ⟨B', hvB, hBc4, hBcs⟩
  rcases hcase with hV5_S4 | ⟨c3_col, hc3s, hc34, hU_S3, hV5_out4, hV5_out3⟩
  · -- Case A: V5 ⊆ S c4! Pick two distinct triples tA ≠ tB of vertices vA, vB ∈ U with c3 ≠ c4!
    obtain ⟨v0, v1, v2, h01, h02, h12, hUeq⟩ := card_eq_three.mp hU3
    obtain ⟨t0, hv0t0, ht0c4, _⟩ := hex_other_t v0 (hUeq.symm ▸ mem_insert_self v0 _)
    obtain ⟨t1, hv1t1, ht1c4, _⟩ := hex_other_t v1 (hUeq.symm ▸ mem_insert_of_mem (mem_insert_self v1 _))
    obtain ⟨t2, hv2t2, ht2c4, _⟩ := hex_other_t v2 (hUeq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self v2)))
    -- Cannot have t0 = t1 = t2 since |t0 ∩ S c4| <= 2 while v0, v1, v2 ∈ U ⊆ S c4!
    have hex2 : ∃ vA ∈ U, ∃ tA : ↑T, ∃ vB ∈ U, ∃ tB : ↑T,
        vA ∈ tA.1 ∧ c3 tA ≠ c4 ∧ vB ∈ tB.1 ∧ c3 tB ≠ c4 ∧ tA ≠ tB := by
      by_cases h01t : t0 ≠ t1
      · exact ⟨v0, hUeq.symm ▸ mem_insert_self _ _, t0,
          v1, hUeq.symm ▸ mem_insert_of_mem (mem_insert_self _ _), t1, hv0t0, ht0c4, hv1t1, ht1c4, h01t⟩
      · push Not at h01t
        have h02t : t0 ≠ t2 := by
          intro heq
          have hsub : U ⊆ t0.1 ∩ S c4 := fun x hx => by
            refine mem_inter.mpr ⟨?_, hU_S4 hx⟩
            rw [hUeq] at hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact hv0t0
            · exact h01t ▸ hv1t1
            · exact heq ▸ hv2t2
          have := (card_le_card hsub).trans (hle2_inter t0 c4 ht0c4); omega
        exact ⟨v0, hUeq.symm ▸ mem_insert_self _ _, t0,
          v2, hUeq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), t2, hv0t0, ht0c4, hv2t2, ht2c4, h02t⟩
    obtain ⟨vA, hvAU, tA, vB, hvBU, tB, hvAtA, htAc4, hvBtB, htBc4, htAB⟩ := hex2
    have htA3 : tA.1.card = 3 := by
      obtain ⟨hne, hL3⟩ := mem_erase.mp (by rw [← hT]; exact tA.2); obtain ⟨hL, hge⟩ := mem_filter.mp hL3; have := hb3 tA.1 hL hne; omega
    have htB3 : tB.1.card = 3 := by
      obtain ⟨hne, hL3⟩ := mem_erase.mp (by rw [← hT]; exact tB.2); obtain ⟨hL, hge⟩ := mem_filter.mp hL3; have := hb3 tB.1 hL hne; omega
    have hwA_pos : 0 < (tA.1 \ S c4).card := by have := card_sdiff_add_card_inter tA.1 (S c4); have := hle2_inter tA c4 htAc4; omega
    have hwB_pos : 0 < (tB.1 \ S c4).card := by have := card_sdiff_add_card_inter tB.1 (S c4); have := hle2_inter tB c4 htBc4; omega
    obtain ⟨wA, hwA⟩ := card_pos.mp hwA_pos; obtain ⟨hwAtA, hwAS4⟩ := mem_sdiff.mp hwA
    obtain ⟨wB, hwB⟩ := card_pos.mp hwB_pos; obtain ⟨hwBtB, hwBS4⟩ := mem_sdiff.mp hwB
    have hwAV : wA ∉ V5 := fun h => hwAS4 (hV5_S4 h)
    have hwBV : wB ∉ V5 := fun h => hwBS4 (hV5_S4 h)
    by_cases hxbA : wA ∈ b₁ ∧ (L3.filter fun B => wA ∈ B).card = 2
    · have hnotB : ¬(wB ∈ b₁ ∧ (L3.filter fun B => wB ∈ B).card = 2) := fun hxbB =>
        hxb_uniq_triple tA tB htAB wA hwAtA wB hwBtB ⟨hxbA, hxbB⟩
      obtain ⟨c, hcs, _, hc4, hvBc, hhit⟩ := hhit_of_w tB c4 htBc4 vB hvBU hvBtB (hU_S4 hvBU) wB hwBtB hwBV hwBS4 hnotB
      exact ⟨vB, hvBU, c, hcs, hc4, hvBc, by convert hhit using 2; ext u; simp only [S, L3, mem_filter]⟩
    · obtain ⟨c, hcs, _, hc4, hvAc, hhit⟩ := hhit_of_w tA c4 htAc4 vA hvAU hvAtA (hU_S4 hvAU) wA hwAtA hwAV hwAS4 hxbA
      exact ⟨vA, hvAU, c, hcs, hc4, hvAc, by convert hhit using 2; ext u; simp only [S, L3, mem_filter]⟩
  · -- Case B (`FAIL #10`): U ⊆ S c3_col ∩ S c4, |V5 \ S c4| ≤ 1, |V5 \ S c3_col| ≤ 1!
    -- Both triples of c3_col meet U (since |t ∩ S c4| ≤ 2 and |U| = 3), and similarly both triples of c4 meet U!
    obtain ⟨t3a, t3b, ht3ab, hC3⟩ := card_eq_two.mp (hcol2 c3_col)
    obtain ⟨t4a, t4b, ht4ab, hC4⟩ := card_eq_two.mp (hcol2 c4)
    have ht3am : t3a ∈ univ.filter fun A : ↑T => c3 A = c3_col := by rw [hC3]; exact mem_insert_self t3a {t3b}
    have ht3bm : t3b ∈ univ.filter fun A : ↑T => c3 A = c3_col := by rw [hC3]; exact mem_insert_of_mem (mem_singleton_self t3b)
    have ht4am : t4a ∈ univ.filter fun A : ↑T => c3 A = c4 := by rw [hC4]; exact mem_insert_self t4a {t4b}
    have ht4bm : t4b ∈ univ.filter fun A : ↑T => c3 A = c4 := by rw [hC4]; exact mem_insert_of_mem (mem_singleton_self t4b)
    have ht3ac : c3 t3a = c3_col := (mem_filter.mp ht3am).2
    have ht3bc : c3 t3b = c3_col := (mem_filter.mp ht3bm).2
    have ht4ac : c3 t4a = c4 := (mem_filter.mp ht4am).2
    have ht4bc : c3 t4b = c4 := (mem_filter.mp ht4bm).2
    have hdisj3 : Disjoint t3a.1 t3b.1 := by
      rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hne
      exact hc3 t3a t3b ht3ab (nonempty_iff_ne_empty.mpr hne) (ht3ac.trans ht3bc.symm)
    have hdisj4 : Disjoint t4a.1 t4b.1 := by
      rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hne
      exact hc3 t4a t4b ht4ab (nonempty_iff_ne_empty.mpr hne) (ht4ac.trans ht4bc.symm)
    -- Find t3 ∈ {t3a, t3b} with v3 ∈ t3 ∩ U and w3 ∈ t3 \ (S c4 ∪ V5)!
    have hex_t3 : ∃ t3 : ↑T, c3 t3 = c3_col ∧ (∃ v ∈ U, v ∈ t3.1) ∧ (∃ w ∈ t3.1, w ∉ S c4 ∧ w ∉ V5) := by
      have hU3sub : U ⊆ (t3a.1 ∩ U) ∪ (t3b.1 ∩ U) := fun v hv => by
        obtain ⟨A, hAf, hvA⟩ := mem_biUnion.mp (hU_S3 hv); rw [hC3] at hAf
        rcases mem_insert.mp hAf with rfl | h'; exact mem_union_left _ (mem_inter.mpr ⟨hvA, hv⟩)
        rw [mem_singleton.mp h'] at hvA; exact mem_union_right _ (mem_inter.mpr ⟨hvA, hv⟩)
      have haU : (t3a.1 ∩ U).Nonempty := by
        have := (card_le_card hU3sub).trans (card_union_le _ _)
        have := (card_le_card (inter_subset_inter Subset.rfl hU_S4)).trans (hle2_inter t3b c4 (ht3bc.symm ▸ hc34))
        exact card_pos.mp (by omega)
      have hbU : (t3b.1 ∩ U).Nonempty := by
        have := (card_le_card hU3sub).trans (card_union_le _ _)
        have := (card_le_card (inter_subset_inter Subset.rfl hU_S4)).trans (hle2_inter t3a c4 (ht3ac.symm ▸ hc34))
        exact card_pos.mp (by omega)
      have ht3a3 : t3a.1.card = 3 := by
        obtain ⟨hne, hL3⟩ := mem_erase.mp (by rw [← hT]; exact t3a.2); obtain ⟨hL, hge⟩ := mem_filter.mp hL3; have := hb3 t3a.1 hL hne; omega
      have ht3b3 : t3b.1.card = 3 := by
        obtain ⟨hne, hL3⟩ := mem_erase.mp (by rw [← hT]; exact t3b.2); obtain ⟨hL, hge⟩ := mem_filter.mp hL3; have := hb3 t3b.1 hL hne; omega
      have hwa : 0 < (t3a.1 \ S c4).card := by have := card_sdiff_add_card_inter t3a.1 (S c4); have := hle2_inter t3a c4 (ht3ac.symm ▸ hc34); omega
      have hwb : 0 < (t3b.1 \ S c4).card := by have := card_sdiff_add_card_inter t3b.1 (S c4); have := hle2_inter t3b c4 (ht3bc.symm ▸ hc34); omega
      obtain ⟨wa, hwa_m⟩ := card_pos.mp hwa; obtain ⟨hwb_v, hwb_m⟩ := card_pos.mp hwb
      obtain ⟨hwat, hwaS⟩ := mem_sdiff.mp hwa_m; obtain ⟨hwbt, hwbS⟩ := mem_sdiff.mp hwb_m
      have hwne : wa ≠ hwb_v := fun h => disjoint_left.mp hdisj3 hwat (h ▸ hwbt)
      by_cases hwaV : wa ∉ V5
      · obtain ⟨va, hva⟩ := haU; exact ⟨t3a, ht3ac, ⟨va, (mem_inter.mp hva).2, (mem_inter.mp hva).1⟩, ⟨wa, hwat, hwaS, hwaV⟩⟩
      · push Not at hwaV
        have hwbV : hwb_v ∉ V5 := by
          intro hV
          have hsub : ({wa, hwb_v} : Finset (Fin 13)) ⊆ V5 \ S c4 := fun z hz => by
            rcases mem_insert.mp hz with rfl | hz'; exact mem_sdiff.mpr ⟨hwaV, hwaS⟩
            exact (mem_singleton.mp hz') ▸ mem_sdiff.mpr ⟨hV, hwbS⟩
          have hV5' : (V5 \ S c4).card ≤ 1 := hV5_out4; have := card_le_card hsub; rw [card_pair hwne] at this; omega
        obtain ⟨vb, hvb⟩ := hbU; exact ⟨t3b, ht3bc, ⟨vb, (mem_inter.mp hvb).2, (mem_inter.mp hvb).1⟩, ⟨hwb_v, hwbt, hwbS, hwbV⟩⟩
    -- Symmetrically find t4 ∈ {t4a, t4b} with v4 ∈ t4 ∩ U and w4 ∈ t4 \ (S c3_col ∪ V5)!
    have hex_t4 : ∃ t4 : ↑T, c3 t4 = c4 ∧ (∃ v ∈ U, v ∈ t4.1) ∧ (∃ w ∈ t4.1, w ∉ S c3_col ∧ w ∉ V5) := by
      have hU4sub : U ⊆ (t4a.1 ∩ U) ∪ (t4b.1 ∩ U) := fun v hv => by
        obtain ⟨A, hAf, hvA⟩ := mem_biUnion.mp (hU_S4 hv); rw [hC4] at hAf
        rcases mem_insert.mp hAf with rfl | h'; exact mem_union_left _ (mem_inter.mpr ⟨hvA, hv⟩)
        rw [mem_singleton.mp h'] at hvA; exact mem_union_right _ (mem_inter.mpr ⟨hvA, hv⟩)
      have haU : (t4a.1 ∩ U).Nonempty := by
        have := (card_le_card hU4sub).trans (card_union_le _ _)
        have := (card_le_card (inter_subset_inter Subset.rfl hU_S3)).trans (hle2_inter t4b c3_col (ht4bc.symm ▸ hc34.symm))
        exact card_pos.mp (by omega)
      have hbU : (t4b.1 ∩ U).Nonempty := by
        have := (card_le_card hU4sub).trans (card_union_le _ _)
        have := (card_le_card (inter_subset_inter Subset.rfl hU_S3)).trans (hle2_inter t4a c3_col (ht4ac.symm ▸ hc34.symm))
        exact card_pos.mp (by omega)
      have ht4a3 : t4a.1.card = 3 := by
        obtain ⟨hne, hL3⟩ := mem_erase.mp (by rw [← hT]; exact t4a.2); obtain ⟨hL, hge⟩ := mem_filter.mp hL3; have := hb3 t4a.1 hL hne; omega
      have ht4b3 : t4b.1.card = 3 := by
        obtain ⟨hne, hL3⟩ := mem_erase.mp (by rw [← hT]; exact t4b.2); obtain ⟨hL, hge⟩ := mem_filter.mp hL3; have := hb3 t4b.1 hL hne; omega
      have hwa : 0 < (t4a.1 \ S c3_col).card := by have := card_sdiff_add_card_inter t4a.1 (S c3_col); have := hle2_inter t4a c3_col (ht4ac.symm ▸ hc34.symm); omega
      have hwb : 0 < (t4b.1 \ S c3_col).card := by have := card_sdiff_add_card_inter t4b.1 (S c3_col); have := hle2_inter t4b c3_col (ht4bc.symm ▸ hc34.symm); omega
      obtain ⟨wa, hwa_m⟩ := card_pos.mp hwa; obtain ⟨wb, hwb_m⟩ := card_pos.mp hwb
      obtain ⟨hwat, hwaS⟩ := mem_sdiff.mp hwa_m; obtain ⟨hwbt, hwbS⟩ := mem_sdiff.mp hwb_m
      have hwne : wa ≠ wb := fun h => disjoint_left.mp hdisj4 hwat (h ▸ hwbt)
      by_cases hwaV : wa ∉ V5
      · obtain ⟨va, hva⟩ := haU; exact ⟨t4a, ht4ac, ⟨va, (mem_inter.mp hva).2, (mem_inter.mp hva).1⟩, ⟨wa, hwat, hwaS, hwaV⟩⟩
      · push Not at hwaV
        have hwbV : wb ∉ V5 := by
          intro hV
          have hsub : ({wa, wb} : Finset (Fin 13)) ⊆ V5 \ S c3_col := fun z hz => by
            rcases mem_insert.mp hz with rfl | hz'; exact mem_sdiff.mpr ⟨hwaV, hwaS⟩
            exact (mem_singleton.mp hz') ▸ mem_sdiff.mpr ⟨hV, hwbS⟩
          have hV5' : (V5 \ S c3_col).card ≤ 1 := hV5_out3; have := card_le_card hsub; rw [card_pair hwne] at this; omega
        obtain ⟨vb, hvb⟩ := hbU; exact ⟨t4b, ht4bc, ⟨vb, (mem_inter.mp hvb).2, (mem_inter.mp hvb).1⟩, ⟨wb, hwbt, hwbS, hwbV⟩⟩
    obtain ⟨t3, ht3c, ⟨v3, hv3U, hv3t3⟩, ⟨w3, hw3t3, hw3S4, hw3V⟩⟩ := hex_t3
    obtain ⟨t4, ht4c, ⟨v4, hv4U, hv4t4⟩, ⟨w4, hw4t4, hw4S3, hw4V⟩⟩ := hex_t4
    have ht34ne : t3 ≠ t4 := fun h => hc34 (ht3c.symm.trans ((congrArg c3 h).trans ht4c))
    by_cases hxb3 : w3 ∈ b₁ ∧ (L3.filter fun B => w3 ∈ B).card = 2
    · have hnot4 : ¬(w4 ∈ b₁ ∧ (L3.filter fun B => w4 ∈ B).card = 2) := fun hxb4 =>
        hxb_uniq_triple t3 t4 ht34ne w3 hw3t3 w4 hw4t4 ⟨hxb3, hxb4⟩
      obtain ⟨c, hcs, hc4ne, _, hv4c, hhit⟩ := hhit_of_w t4 c3_col (ht4c.symm ▸ hc34.symm) v4 hv4U hv4t4 (hU_S3 hv4U) w4 hw4t4 hw4V hw4S3 hnot4
      exact ⟨v4, hv4U, c, hcs, ht4c ▸ hc4ne, hv4c, by convert hhit using 2; ext u; simp only [S, L3, mem_filter]⟩
    · obtain ⟨c, hcs, _, hc4ne, hv3c, hhit⟩ := hhit_of_w t3 c4 (ht3c.symm ▸ hc34) v3 hv3U hv3t3 (hU_S4 hv3U) w3 hw3t3 hw3V hw3S4 hxb3
      exact ⟨v3, hv3U, c, hcs, hc4ne, hv3c, by convert hhit using 2; ext u; simp only [S, L3, mem_filter]⟩

end E19H1Engine

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

open Finset E19H3Bal6Engine E19H1Engine

/-- H1: Case 1 (`∃ cstar, Disjoint b₁ (S cstar)`, no isolated triple) for `|L_3| = 13`, `|T| = 12`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  L3.card = 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  ∀ b₁ ∈ L, b₁.card = 4 → (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 4) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4) →
  ∀ (c3 : ↑(L3.erase b₁) → Fin 6),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∀ c : Fin 6, (Finset.univ.filter fun A : ↑(L3.erase b₁) => c3 A = c).card = 2) →
    (∀ c : Fin 6, ((Finset.univ.filter fun A : ↑(L3.erase b₁) => c3 A = c).biUnion fun A => A.1).card = 6) →
    (∀ t ∈ L3.erase b₁, ∃ w ∈ t, 2 ≤ (L3.filter fun b => w ∈ b).card) →
    ∀ (cstar : Fin 6),
      Disjoint b₁ ((Finset.univ.filter fun A : ↑(L3.erase b₁) => c3 A = cstar).biUnion fun A => A.1) →
  False

/-- H2: Case 2' (`∀ c, (b₁ ∩ S c).Nonempty`, no isolated triple) for `|L_3| = 13`, `|T| = 12`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  L3.card = 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  ∀ b₁ ∈ L, b₁.card = 4 → (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 4) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4) →
  ∀ (c3 : ↑(L3.erase b₁) → Fin 6),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∀ c : Fin 6, (Finset.univ.filter fun A : ↑(L3.erase b₁) => c3 A = c).card = 2) →
    (∀ c : Fin 6, ((Finset.univ.filter fun A : ↑(L3.erase b₁) => c3 A = c).biUnion fun A => A.1).card = 6) →
    (∀ t ∈ L3.erase b₁, ∃ w ∈ t, 2 ≤ (L3.filter fun b => w ∈ b).card) →
    (∀ c : Fin 6, (b₁ ∩ (Finset.univ.filter fun A : ↑(L3.erase b₁) => c3 A = c).biUnion fun A => A.1).Nonempty) →
  False

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 L L3 hsize hlin hcov hMcore hL313 hLlo hLhi hW12 b₁ hb₁L hb₁4 hb3 hd4ex hd4 ⟨c3, hc3, hcol2_raw⟩
  have hcol2 : ∀ c : Fin 6, (univ.filter fun A : ↑(L3.erase b₁) => c3 A = c).card = 2 := fun c => by
    have hc := hcol2_raw c; rw [if_pos c.2] at hc; exact hc
  have hS6 : ∀ c : Fin 6, ((univ.filter fun A : ↑(L3.erase b₁) => c3 A = c).biUnion fun A => A.1).card = 6 := by
    intro c
    have hc := card_color_class L (L3.erase b₁) b₁ rfl hb3 c3 hc3 c
    rw [hcol2 c] at hc; exact hc
  by_cases hiso : ∃ t : ↑(L3.erase b₁), ∀ w ∈ t.1, (L3.filter fun b => w ∈ b).card = 1
  · obtain ⟨t_iso, ht_iso⟩ := hiso
    exact close_isolated_triple L (L3.erase b₁) hsize hlin hcov b₁ hb₁L hb₁4 hb3 rfl hd4 hMcore c3 hc3 hcol2 hS6 t_iso ht_iso
  · have hno_iso : ∀ t ∈ L3.erase b₁, ∃ w ∈ t, 2 ≤ (L3.filter fun b => w ∈ b).card := by
      intro t ht
      by_contra hall; push Not at hall
      apply hiso
      refine ⟨⟨t, ht⟩, fun w hwt => ?_⟩
      have hlt2 := hall w hwt
      have hge1 : 1 ≤ (L3.filter fun b => w ∈ b).card :=
        card_pos.mpr ⟨t, mem_filter.mpr ⟨(mem_erase.mp ht).2, hwt⟩⟩
      omega
    by_cases hcs : ∃ cstar : Fin 6, Disjoint b₁ ((univ.filter fun A : ↑(L3.erase b₁) => c3 A = cstar).biUnion fun A => A.1)
    · obtain ⟨cstar, hdisj⟩ := hcs
      exact h1 L hsize hlin hcov hMcore hL313 hLlo hLhi hW12 b₁ hb₁L hb₁4 hb3 hd4ex hd4 c3 hc3 hcol2 hS6 hno_iso cstar hdisj
    · push Not at hcs
      have hmeet : ∀ c : Fin 6, (b₁ ∩ (univ.filter fun A : ↑(L3.erase b₁) => c3 A = c).biUnion fun A => A.1).Nonempty := by
        intro c; exact not_disjoint_iff_nonempty_inter.mp (hcs c)
      exact h2 L hsize hlin hcov hMcore hL313 hLlo hLhi hW12 b₁ hb₁L hb₁4 hb3 hd4ex hd4 c3 hc3 hcol2 hS6 hno_iso hmeet

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
