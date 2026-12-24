import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H3.R1.H2.R1` (`n = 13`, `1x5 + only 3s + all3hit5`)

Splits `P.H3.R1.H2` (`1x5 + only 3s`, every 3-block hits `b_1`, `9 <= |L_3| <= 13`) by the maximum 3-block degree of a vertex in `b_1`:
- `H1`: exists `u ∈ b_1` contained in at least three distinct 3-blocks (`deg_3(u) >= 3`);
- `H2`: every `u ∈ b_1` lies in at most two 3-blocks, and by pigeonhole some `u ∈ b_1` lies in two distinct 3-blocks.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1

open Finset
open scoped Classical

/-- H1: `1x5 + only 3s + all3hit5` with some `u ∈ b_1` in three distinct 3-blocks. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ u ∈ b₁, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ t₃ ∈ L,
    b₁.card = 5 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ t₃.card = 3 ∧
    u ∈ t₁ ∧ u ∈ t₂ ∧ u ∈ t₃ ∧ t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ ∧
    (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) ∧
    ∀ b ∈ L, b.card = 3 → (b₁ ∩ b).Nonempty) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `1x5 + only 3s + all3hit5` where every vertex of `b_1` lies in at most two 3-blocks, and some vertex of `b_1` lies in two. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ u ∈ b₁, ∃ t₁ ∈ L, ∃ t₂ ∈ L,
    b₁.card = 5 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧
    u ∈ t₁ ∧ u ∈ t₂ ∧ t₁ ≠ t₂ ∧
    (∀ w ∈ b₁, ∀ s₁ ∈ L, ∀ s₂ ∈ L, ∀ s₃ ∈ L,
      s₁.card = 3 → s₂.card = 3 → s₃.card = 3 →
      w ∈ s₁ → w ∈ s₂ → w ∈ s₃ → s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ → False) ∧
    (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) ∧
    ∀ b ∈ L, b.card = 3 → (b₁ ∩ b).Nonempty) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 L L3 hsize hlin hcov hge9 hle13 hLlo hLhi hspec
  obtain ⟨b₁, hb₁L, hb₁5, hother3, hall_hit5⟩ := hspec
  let T3 := L.filter fun b => b.card = 3
  have hT3_eq : T3 = L3.erase b₁ := by
    ext b; simp only [T3, L3, mem_filter, mem_erase]
    constructor
    · rintro ⟨hbL, hb3⟩; refine ⟨fun h => by rw [h] at hb3; omega, hbL, by omega⟩
    · rintro ⟨hne, hbL, hge3⟩; have := hother3 b hbL hne; exact ⟨hbL, by omega⟩
  have hb₁L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
  have hT3_ge8 : 8 ≤ T3.card := by
    rw [hT3_eq, card_erase_of_mem hb₁L3]; omega
  by_cases hdeg3 : ∃ u ∈ b₁, 3 ≤ (T3.filter fun t => u ∈ t).card
  · obtain ⟨u, hub1, h3⟩ := hdeg3
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq h3
    obtain ⟨t₁, t₂, t₃, h12, h13, h23, hSeq⟩ := card_eq_three.mp hScard
    have hm : ∀ t ∈ ({t₁, t₂, t₃} : Finset (Finset (Fin 13))), t ∈ L ∧ t.card = 3 ∧ u ∈ t := by
      intro t ht
      have ht' := hSsub (hSeq ▸ ht)
      obtain ⟨htT3, hut⟩ := mem_filter.mp ht'
      obtain ⟨htL, ht3⟩ := mem_filter.mp htT3
      exact ⟨htL, ht3, hut⟩
    obtain ⟨ht1L, ht13, hut1⟩ := hm t₁ (by simp)
    obtain ⟨ht2L, ht23, hut2⟩ := hm t₂ (by simp)
    obtain ⟨ht3L, ht33, hut3⟩ := hm t₃ (by simp)
    exact h1 L hsize hlin hcov hge9 hle13 hLlo hLhi
      ⟨b₁, hb₁L, u, hub1, t₁, ht1L, t₂, ht2L, t₃, ht3L,
       hb₁5, ht13, ht23, ht33, hut1, hut2, hut3, h12, h13, h23, hother3, hall_hit5⟩
  · have hle2 : ∀ u ∈ b₁, (T3.filter fun t => u ∈ t).card ≤ 2 := by
      intro u hub1; by_contra hgt; exact hdeg3 ⟨u, hub1, by omega⟩
    have hno3 : ∀ w ∈ b₁, ∀ s₁ ∈ L, ∀ s₂ ∈ L, ∀ s₃ ∈ L,
        s₁.card = 3 → s₂.card = 3 → s₃.card = 3 →
        w ∈ s₁ → w ∈ s₂ → w ∈ s₃ → s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ → False := by
      intro w hwb1 s₁ hs1 s₂ hs2 s₃ hs3 h1c h2c h3c hw1 hw2 hw3 h12 h13 h23
      have hsub : ({s₁, s₂, s₃} : Finset (Finset (Fin 13))) ⊆ T3.filter fun t => w ∈ t := by
        intro s hs; simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs1, h1c⟩, hw1⟩
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs2, h2c⟩, hw2⟩
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs3, h3c⟩, hw3⟩
      have hcard3 : ({s₁, s₂, s₃} : Finset (Finset (Fin 13))).card = 3 := by
        rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
      have hle := (card_le_card hsub).trans (hle2 w hwb1)
      omega
    have hcovT3 : T3 ⊆ b₁.biUnion (fun u => T3.filter fun t => u ∈ t) := by
      intro t ht
      obtain ⟨htL, ht3⟩ := mem_filter.mp ht
      obtain ⟨u, hu⟩ := hall_hit5 t htL ht3
      exact mem_biUnion.mpr ⟨u, (mem_inter.mp hu).1, mem_filter.mpr ⟨ht, (mem_inter.mp hu).2⟩⟩
    have hsum_ge8 : 8 ≤ ∑ u ∈ b₁, (T3.filter fun t => u ∈ t).card :=
      hT3_ge8.trans ((card_le_card hcovT3).trans card_biUnion_le)
    have hex2 : ∃ u ∈ b₁, 2 ≤ (T3.filter fun t => u ∈ t).card := by
      by_contra hall1
      have hle1 : ∀ u ∈ b₁, (T3.filter fun t => u ∈ t).card ≤ 1 := fun u hu => by
        by_contra hgt; exact hall1 ⟨u, hu, by omega⟩
      have hsum_le5 : ∑ u ∈ b₁, (T3.filter fun t => u ∈ t).card ≤ 5 := by
        calc ∑ u ∈ b₁, (T3.filter fun t => u ∈ t).card ≤ ∑ _u ∈ b₁, 1 := sum_le_sum hle1
          _ = b₁.card := by simp
          _ = 5 := hb₁5
      omega
    obtain ⟨u, hub1, hge2⟩ := hex2
    have heq2 : (T3.filter fun t => u ∈ t).card = 2 := by have := hle2 u hub1; omega
    obtain ⟨t₁, t₂, h12, hEq⟩ := card_eq_two.mp heq2
    have ht1 : t₁ ∈ T3.filter fun t => u ∈ t := hEq ▸ mem_insert_self t₁ {t₂}
    have ht2 : t₂ ∈ T3.filter fun t => u ∈ t := hEq ▸ mem_insert_of_mem (mem_singleton_self t₂)
    obtain ⟨ht1T, hut1⟩ := mem_filter.mp ht1
    obtain ⟨ht1L, ht13⟩ := mem_filter.mp ht1T
    obtain ⟨ht2T, hut2⟩ := mem_filter.mp ht2
    obtain ⟨ht2L, ht23⟩ := mem_filter.mp ht2T
    exact h2 L hsize hlin hcov hge9 hle13 hLlo hLhi
      ⟨b₁, hb₁L, u, hub1, t₁, ht1L, t₂, ht2L, hb₁5, ht13, ht23, hut1, hut2, h12,
       hno3, hother3, hall_hit5⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1
