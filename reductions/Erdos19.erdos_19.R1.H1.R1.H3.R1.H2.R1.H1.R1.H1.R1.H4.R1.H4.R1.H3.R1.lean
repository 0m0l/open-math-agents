import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H3.R1` (`n = 13`, `1x5 + only 3s`)

Splits `n = 13`, unique 5-block `b_1` plus only `<= 3`-blocks (`9 <= |L_3| <= 13`) into three disjoint sub-leaves:
- `H1`: exists two pairwise-disjoint 3-blocks both disjoint from `b_1` (`2x3 disj from b_1`);
- `H2`: every 3-block hits `b_1` (`all 3s hit b_1`);
- `H3`: residual (exists a 3-block disjoint from `b_1`, and every two 3-blocks disjoint from `b_1` intersect).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1

open Finset
open scoped Classical

/-- H1: `1x5 + only 3s`, `9 <= |L_3| <= 13`, with two disjoint 3-blocks avoiding `b_1`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 5 ∧ b₂.card = 3 ∧ b₃.card = 3 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃ ∧
    ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `1x5 + only 3s`, `9 <= |L_3| <= 13`, where every 3-block intersects `b_1`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, b₁.card = 5 ∧ (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) ∧
    ∀ b ∈ L, b.card = 3 → (b₁ ∩ b).Nonempty) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: `1x5 + only 3s` residual (exists a 3-block disjoint from `b_1`, and all such 3-blocks pairwise intersect). -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁.card = 5 ∧ b₂.card = 3 ∧ Disjoint b₁ b₂ ∧
    (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) ∧
    ∀ a ∈ L, ∀ b ∈ L, a.card = 3 → b.card = 3 → Disjoint b₁ a → Disjoint b₁ b → (a ∩ b).Nonempty) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 h3 L L3 hsize hlin hcov hge9 hle13 hLlo hLhi hspec
  obtain ⟨b₁, hb₁L, hb₁5, hother3⟩ := hspec
  by_cases h2d : ∃ b₂ ∈ L, ∃ b₃ ∈ L, b₂.card = 3 ∧ b₃.card = 3 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃
  · obtain ⟨b₂, hb₂L, b₃, hb₃L, hb₂3, hb₃3, hd12, hd13, hd23⟩ := h2d
    exact h1 L hsize hlin hcov hge9 hle13 hLlo hLhi
      ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, hb₁5, hb₂3, hb₃3, hd12, hd13, hd23, hother3⟩
  · by_cases h1d : ∃ b₂ ∈ L, b₂.card = 3 ∧ Disjoint b₁ b₂
    · obtain ⟨b₂, hb₂L, hb₂3, hd12⟩ := h1d
      have hall_hit : ∀ a ∈ L, ∀ b ∈ L, a.card = 3 → b.card = 3 →
          Disjoint b₁ a → Disjoint b₁ b → (a ∩ b).Nonempty := by
        intro a ha b hb ha3 hb3 hda hdb
        rw [← not_disjoint_iff_nonempty_inter]
        intro hd; exact h2d ⟨a, ha, b, hb, ha3, hb3, hda, hdb, hd⟩
      exact h3 L hsize hlin hcov hge9 hle13 hLlo hLhi
        ⟨b₁, hb₁L, b₂, hb₂L, hb₁5, hb₂3, hd12, hother3, hall_hit⟩
    · have hall_hit5 : ∀ b ∈ L, b.card = 3 → (b₁ ∩ b).Nonempty := by
        intro b hb hb3
        rw [← not_disjoint_iff_nonempty_inter]
        intro hd; exact h1d ⟨b, hb, hb3, hd⟩
      exact h2 L hsize hlin hcov hge9 hle13 hLlo hLhi ⟨b₁, hb₁L, hb₁5, hother3, hall_hit5⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
