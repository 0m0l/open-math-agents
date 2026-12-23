import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.R1` (`n = 13`, `1x5 + only 3s + 2x3disj5`)

Splits `P.H3.R1.H1` (`b_1` of size 5, `b_2, b_3` of size 3, pairwise disjoint) into three disjoint sub-leaves:
- `H1`: exists pairwise-disjoint 3-blocks `b_2, b_3` disjoint from `b_1` and a 3-block `b_4` hitting `b_1` and avoiding `b_2 ∪ b_3`;
- `H2`: exists pairwise-disjoint 3-blocks `b_2, b_3` disjoint from `b_1` and a 3-block `b_4` hitting `b_2` and avoiding `b_1 ∪ b_3`;
- `H3`: for every pair of disjoint 3-blocks `c_2, c_3` avoiding `b_1`, no 3-block contains `univ \ (b_1 ∪ c_2 ∪ c_3)`.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1

open Finset
open scoped Classical

/-- H1: `2x3 disj from b_1` plus a 3-block hitting `b_1` and disjoint from `b_2, b_3`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, ∃ b₄ ∈ L,
    b₁.card = 5 ∧ b₂.card = 3 ∧ b₃.card = 3 ∧ b₄.card = 3 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃ ∧
    (b₄ ∩ b₁).Nonempty ∧ Disjoint b₄ b₂ ∧ Disjoint b₄ b₃ ∧
    ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `2x3 disj from b_1` plus a 3-block hitting `b_2` and disjoint from `b_1, b_3`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, ∃ b₄ ∈ L,
    b₁.card = 5 ∧ b₂.card = 3 ∧ b₃.card = 3 ∧ b₄.card = 3 ∧ b₄ ≠ b₂ ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃ ∧
    Disjoint b₄ b₁ ∧ (b₄ ∩ b₂).Nonempty ∧ Disjoint b₄ b₃ ∧
    ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: `2x3 disj from b_1` where for every pair `(c_2, c_3)` of disjoint 3-blocks avoiding `b_1`, no 3-block contains `univ \ (b_1 ∪ c_2 ∪ c_3)`. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 5 ∧ b₂.card = 3 ∧ b₃.card = 3 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃ ∧
    (∀ c₂ ∈ L, ∀ c₃ ∈ L, c₂.card = 3 → c₃.card = 3 →
      Disjoint b₁ c₂ → Disjoint b₁ c₃ → Disjoint c₂ c₃ →
      ∀ b ∈ L, b.card = 3 → ¬ (univ \ (b₁ ∪ c₂ ∪ c₃) ⊆ b)) ∧
    ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 h3 L L3 hsize hlin hcov hge9 hle13 hLlo hLhi hspec
  obtain ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, hb₁5, hb₂3, hb₃3, hd12, hd13, hd23, hother3⟩ := hspec
  by_cases hex : ∃ c₂ ∈ L, ∃ c₃ ∈ L, ∃ b₄ ∈ L,
      c₂.card = 3 ∧ c₃.card = 3 ∧ b₄.card = 3 ∧
      Disjoint b₁ c₂ ∧ Disjoint b₁ c₃ ∧ Disjoint c₂ c₃ ∧
      univ \ (b₁ ∪ c₂ ∪ c₃) ⊆ b₄
  · obtain ⟨c₂, hc₂L, c₃, hc₃L, b₄, hb₄L, hc₂3, hc₃3, hb₄3, h12, h13, h23, hRb₄⟩ := hex
    let U := b₁ ∪ c₂ ∪ c₃
    let R := univ \ U
    have hU_card : U.card = 11 := by
      have h12_3 : Disjoint (b₁ ∪ c₂) c₃ := disjoint_union_left.mpr ⟨h13, h23⟩
      rw [show U = (b₁ ∪ c₂) ∪ c₃ from rfl, card_union_of_disjoint h12_3,
          card_union_of_disjoint h12, hb₁5, hc₂3, hc₃3]
    have hR_card : R.card = 2 := by
      rw [show R = univ \ U from rfl, card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hU_card]
    have hcard_sdiff : (b₄ \ R).card = 1 := by
      rw [card_sdiff_of_subset hRb₄, hb₄3, hR_card]
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp hcard_sdiff
    have hw_mem : w ∈ b₄ \ R := hw_eq ▸ mem_singleton_self w
    have hw_b4 : w ∈ b₄ := (mem_sdiff.mp hw_mem).1
    have hw_notR : w ∉ R := (mem_sdiff.mp hw_mem).2
    have hw_U : w ∈ U := by
      by_contra hnotU; exact hw_notR (mem_sdiff.mpr ⟨mem_univ w, hnotU⟩)
    have hdisj_of_not : ∀ S : Finset (Fin 13), S ⊆ U → w ∉ S → Disjoint b₄ S := by
      intro S hSU hwS
      refine disjoint_left.mpr fun x hxb4 hxS => ?_
      have hx_notR : x ∉ R := fun hxR => (mem_sdiff.mp hxR).2 (hSU hxS)
      have hx_eq : x = w := mem_singleton.mp (hw_eq ▸ mem_sdiff.mpr ⟨hxb4, hx_notR⟩)
      exact hwS (hx_eq ▸ hxS)
    have hb1U : b₁ ⊆ U := subset_union_left.trans subset_union_left
    have hc2U : c₂ ⊆ U := subset_union_right.trans subset_union_left
    have hc3U : c₃ ⊆ U := subset_union_right
    rcases mem_union.mp hw_U with hw12 | hw3
    · rcases mem_union.mp hw12 with hw1 | hw2
      · exact h1 L hsize hlin hcov hge9 hle13 hLlo hLhi
          ⟨b₁, hb₁L, c₂, hc₂L, c₃, hc₃L, b₄, hb₄L, hb₁5, hc₂3, hc₃3, hb₄3,
           h12, h13, h23, ⟨w, mem_inter.mpr ⟨hw_b4, hw1⟩⟩,
           hdisj_of_not c₂ hc2U (fun h => disjoint_left.mp h12 hw1 h),
           hdisj_of_not c₃ hc3U (fun h => disjoint_left.mp h13 hw1 h), hother3⟩
      · have hne42 : b₄ ≠ c₂ := fun h => by
          obtain ⟨r, hr⟩ := card_pos.mp (by omega : 0 < R.card)
          exact (mem_sdiff.mp hr).2 (hc2U (h ▸ hRb₄ hr))
        exact h2 L hsize hlin hcov hge9 hle13 hLlo hLhi
          ⟨b₁, hb₁L, c₂, hc₂L, c₃, hc₃L, b₄, hb₄L, hb₁5, hc₂3, hc₃3, hb₄3, hne42,
           h12, h13, h23,
           hdisj_of_not b₁ hb1U (fun h => disjoint_left.mp h12 h hw2),
           ⟨w, mem_inter.mpr ⟨hw_b4, hw2⟩⟩,
           hdisj_of_not c₃ hc3U (fun h => disjoint_left.mp h23 hw2 h), hother3⟩
    · have hne43 : b₄ ≠ c₃ := fun h => by
        obtain ⟨r, hr⟩ := card_pos.mp (by omega : 0 < R.card)
        exact (mem_sdiff.mp hr).2 (hc3U (h ▸ hRb₄ hr))
      exact h2 L hsize hlin hcov hge9 hle13 hLlo hLhi
        ⟨b₁, hb₁L, c₃, hc₃L, c₂, hc₂L, b₄, hb₄L, hb₁5, hc₃3, hc₂3, hb₄3, hne43,
         h13, h12, h23.symm,
         hdisj_of_not b₁ hb1U (fun h => disjoint_left.mp h13 h hw3),
         ⟨w, mem_inter.mpr ⟨hw_b4, hw3⟩⟩,
         hdisj_of_not c₂ hc2U (fun h => disjoint_left.mp h23 h hw3), hother3⟩
  · have hno : ∀ c₂ ∈ L, ∀ c₃ ∈ L, c₂.card = 3 → c₃.card = 3 →
        Disjoint b₁ c₂ → Disjoint b₁ c₃ → Disjoint c₂ c₃ →
        ∀ b ∈ L, b.card = 3 → ¬ (univ \ (b₁ ∪ c₂ ∪ c₃) ⊆ b) :=
      fun c₂ hc₂ c₃ hc₃ hc₂3 hc₃3 h12 h13 h23 b hb hb3 hsub =>
        hex ⟨c₂, hc₂, c₃, hc₃, b, hb, hc₂3, hc₃3, hb3, h12, h13, h23, hsub⟩
    exact h3 L hsize hlin hcov hge9 hle13 hLlo hLhi
      ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, hb₁5, hb₂3, hb₃3, hd12, hd13, hd23, hno, hother3⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
