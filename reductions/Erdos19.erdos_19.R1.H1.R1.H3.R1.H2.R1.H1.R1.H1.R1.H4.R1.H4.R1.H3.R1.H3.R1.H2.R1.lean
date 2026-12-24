import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H3.R1.H3.R1.H2.R1` (`n = 13`, `1x5 + exact 2x3disj5`)

Splits `P.H3.R1.H3.R1.H2` (`b_1` of size 5, `b_2, b_3` of size 3 disjoint from `b_1` intersecting in one vertex, all other 3-blocks hitting `b_1`, `R = univ \ (b_1 ∪ b_2 ∪ b_3)` of size 3) by how many 3-blocks hit `R` in at least two vertices:
- `H1`: zero 3-blocks hit `R` in at least two vertices;
- `H2`: exactly one 3-block `b_4` hits `R` in at least two vertices;
- `H3`: at least two distinct 3-blocks `b_4, b_5` hit `R` in at least two vertices (sharing one vertex in `R` and using distinct vertices of `b_1`).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1

open Finset
open scoped Classical

/-- H1: no 3-block hits `univ \ (b_1 ∪ b_2 ∪ b_3)` in at least two vertices. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 5 ∧ b₂.card = 3 ∧ b₃.card = 3 ∧ b₂ ≠ b₃ ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ (b₂ ∩ b₃).Nonempty ∧
    (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) ∧
    (∀ b ∈ L, b.card = 3 → b ≠ b₂ → b ≠ b₃ → (b₁ ∩ b).Nonempty) ∧
    ∀ b ∈ L, b.card = 3 → (b ∩ (univ \ (b₁ ∪ b₂ ∪ b₃))).card ≤ 1) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: exactly one 3-block `b_4` hits `univ \ (b_1 ∪ b_2 ∪ b_3)` in two vertices. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, ∃ b₄ ∈ L,
    b₁.card = 5 ∧ b₂.card = 3 ∧ b₃.card = 3 ∧ b₄.card = 3 ∧ b₂ ≠ b₃ ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ (b₂ ∩ b₃).Nonempty ∧
    (b₁ ∩ b₄).Nonempty ∧ Disjoint b₄ b₂ ∧ Disjoint b₄ b₃ ∧
    (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) ∧
    (∀ b ∈ L, b.card = 3 → b ≠ b₂ → b ≠ b₃ → (b₁ ∩ b).Nonempty) ∧
    ∀ b ∈ L, b.card = 3 → b ≠ b₄ → (b ∩ (univ \ (b₁ ∪ b₂ ∪ b₃))).card ≤ 1) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: two distinct 3-blocks `b_4, b_5` both hit `univ \ (b_1 ∪ b_2 ∪ b_3)` in two vertices. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, ∃ b₄ ∈ L, ∃ b₅ ∈ L,
    b₁.card = 5 ∧ b₂.card = 3 ∧ b₃.card = 3 ∧ b₄.card = 3 ∧ b₅.card = 3 ∧
    b₂ ≠ b₃ ∧ b₄ ≠ b₅ ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ (b₂ ∩ b₃).Nonempty ∧
    (b₁ ∩ b₄).Nonempty ∧ Disjoint b₄ b₂ ∧ Disjoint b₄ b₃ ∧
    (b₁ ∩ b₅).Nonempty ∧ Disjoint b₅ b₂ ∧ Disjoint b₅ b₃ ∧
    (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) ∧
    ∀ b ∈ L, b.card = 3 → b ≠ b₂ → b ≠ b₃ → (b₁ ∩ b).Nonempty) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 L L3 hsize hlin hcov hge9 hle13 hLlo hLhi hspec
  obtain ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, hb₁5, hb₂3, hb₃3, h23ne, hd12, hd13, h23hit, hother3, honly2⟩ := hspec
  let U := b₁ ∪ b₂ ∪ b₃
  let R := univ \ U
  have hge2_props : ∀ b ∈ L, b.card = 3 → 2 ≤ (b ∩ R).card →
      (b₁ ∩ b).Nonempty ∧ Disjoint b b₂ ∧ Disjoint b b₃ := by
    intro b hbL hb3 h2R
    have hnb2 : b ≠ b₂ := fun h => by
      subst h
      have hdisj : Disjoint b R := disjoint_left.mpr fun x hxb hxR =>
        (mem_sdiff.mp hxR).2 (mem_union_left _ (mem_union_right _ hxb))
      rw [disjoint_iff_inter_eq_empty.mp hdisj, card_empty] at h2R; omega
    have hnb3 : b ≠ b₃ := fun h => by
      subst h
      have hdisj : Disjoint b R := disjoint_left.mpr fun x hxb hxR =>
        (mem_sdiff.mp hxR).2 (mem_union_right _ hxb)
      rw [disjoint_iff_inter_eq_empty.mp hdisj, card_empty] at h2R; omega
    have hhit1 := honly2 b hbL hb3 hnb2 hnb3
    have hsub1 : (b ∩ b₁) ∪ (b ∩ R) ⊆ b := union_subset inter_subset_left inter_subset_left
    have hdisj1R : Disjoint (b ∩ b₁) (b ∩ R) := disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_union_left _ (mem_union_left _ (mem_inter.mp h1).2))
    have h1pos : 1 ≤ (b ∩ b₁).card := card_pos.mpr (by rw [inter_comm]; exact hhit1)
    have hcard_eq : ((b ∩ b₁) ∪ (b ∩ R)).card = b.card := by
      have hle := card_le_card hsub1
      rw [card_union_of_disjoint hdisj1R] at hle ⊢; omega
    have hb_eq : (b ∩ b₁) ∪ (b ∩ R) = b := eq_of_subset_of_card_le hsub1 (by omega)
    have hd_b2 : Disjoint b b₂ := disjoint_left.mpr fun x hxb hxb2 => by
      rw [← hb_eq, mem_union] at hxb
      rcases hxb with hx1 | hxR
      · exact disjoint_left.mp hd12 (mem_inter.mp hx1).2 hxb2
      · exact (mem_sdiff.mp (mem_inter.mp hxR).2).2 (mem_union_left _ (mem_union_right _ hxb2))
    have hd_b3 : Disjoint b b₃ := disjoint_left.mpr fun x hxb hxb3 => by
      rw [← hb_eq, mem_union] at hxb
      rcases hxb with hx1 | hxR
      · exact disjoint_left.mp hd13 (mem_inter.mp hx1).2 hxb3
      · exact (mem_sdiff.mp (mem_inter.mp hxR).2).2 (mem_union_right _ hxb3)
    exact ⟨hhit1, hd_b2, hd_b3⟩
  by_cases hex4 : ∃ b₄ ∈ L, b₄.card = 3 ∧ 2 ≤ (b₄ ∩ R).card
  · obtain ⟨b₄, hb₄L, hb₄3, h4R⟩ := hex4
    obtain ⟨h4hit1, h4d2, h4d3⟩ := hge2_props b₄ hb₄L hb₄3 h4R
    by_cases hex5 : ∃ b₅ ∈ L, b₅.card = 3 ∧ b₅ ≠ b₄ ∧ 2 ≤ (b₅ ∩ R).card
    · obtain ⟨b₅, hb₅L, hb₅3, h54, h5R⟩ := hex5
      obtain ⟨h5hit1, h5d2, h5d3⟩ := hge2_props b₅ hb₅L hb₅3 h5R
      exact h3 L hsize hlin hcov hge9 hle13 hLlo hLhi
        ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, b₄, hb₄L, b₅, hb₅L,
         hb₁5, hb₂3, hb₃3, hb₄3, hb₅3, h23ne, h54.symm, hd12, hd13, h23hit,
         h4hit1, h4d2, h4d3, h5hit1, h5d2, h5d3, hother3, honly2⟩
    · have honly4 : ∀ b ∈ L, b.card = 3 → b ≠ b₄ → (b ∩ R).card ≤ 1 := by
        intro b hb hb3 hnb4; by_contra hgt; exact hex5 ⟨b, hb, hb3, hnb4, by omega⟩
      exact h2 L hsize hlin hcov hge9 hle13 hLlo hLhi
        ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, b₄, hb₄L,
         hb₁5, hb₂3, hb₃3, hb₄3, h23ne, hd12, hd13, h23hit,
         h4hit1, h4d2, h4d3, hother3, honly2, honly4⟩
  · have hnone : ∀ b ∈ L, b.card = 3 → (b ∩ R).card ≤ 1 := by
      intro b hb hb3; by_contra hgt; exact hex4 ⟨b, hb, hb3, by omega⟩
    exact h1 L hsize hlin hcov hge9 hle13 hLlo hLhi
      ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, hb₁5, hb₂3, hb₃3, h23ne, hd12, hd13, h23hit, hother3, honly2, hnone⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1
