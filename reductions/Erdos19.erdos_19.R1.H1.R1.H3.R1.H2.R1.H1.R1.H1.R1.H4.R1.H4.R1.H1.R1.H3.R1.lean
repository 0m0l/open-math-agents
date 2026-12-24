import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1` (`n = 13`, `1x5 + >=3x4-hit share5`)

Splits `n = 13`, `1x5 + >=3x4-hit` with every two 4-blocks intersecting outside `b_1` into two disjoint sub-leaves:
- `H1`: three 4-blocks share a common vertex outside `b_1` (`star5`);
- `H2`: three 4-blocks meet pairwise at distinct vertices outside `b_1` (`tri68`).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1

open Finset
open scoped Classical

/-- H1: `1x5 + >=3x4-hit` with three 4-blocks forming a star outside `b_1`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  4 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, ∃ b₄ ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧ b₄.card = 4 ∧
    b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ ∧
    (∀ b ∈ L, b ≠ b₁ → b.card ≤ 4) ∧
    (∀ b ∈ L, b.card = 4 → (b₁ ∩ b).Nonempty) ∧
    (∀ a ∈ L, ∀ b ∈ L, a.card = 4 → b.card = 4 → (a ∩ b).Nonempty) ∧
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → a.card = 4 → b.card = 4 → Disjoint b₁ (a ∩ b)) ∧
    (b₂ ∩ b₃ ∩ b₄).Nonempty) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `1x5 + >=3x4-hit` with three 4-blocks forming a triangle outside `b_1`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  4 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, ∃ b₄ ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧ b₄.card = 4 ∧
    b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ ∧
    (∀ b ∈ L, b ≠ b₁ → b.card ≤ 4) ∧
    (∀ b ∈ L, b.card = 4 → (b₁ ∩ b).Nonempty) ∧
    (∀ a ∈ L, ∀ b ∈ L, a.card = 4 → b.card = 4 → (a ∩ b).Nonempty) ∧
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → a.card = 4 → b.card = 4 → Disjoint b₁ (a ∩ b)) ∧
    Disjoint (b₂ ∩ b₃) b₄) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro h1 h2 L L3 hsize hlin hcov hge4 hle13 hLlo hLhi hspec
  obtain ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, b₄, hb₄L, hb₁5, hb₂4, hb₃4, hb₄4,
    hb23, hb24, hb34, hother4, hhit5, hall4, hno_sh0⟩ := hspec
  by_cases hstar : (b₂ ∩ b₃ ∩ b₄).Nonempty
  · exact h1 L hsize hlin hcov hge4 hle13 hLlo hLhi
      ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, b₄, hb₄L, hb₁5, hb₂4, hb₃4, hb₄4,
        hb23, hb24, hb34, hother4, hhit5, hall4, hno_sh0, hstar⟩
  · have htri : Disjoint (b₂ ∩ b₃) b₄ := by
      rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]; exact hstar
    exact h2 L hsize hlin hcov hge4 hle13 hLlo hLhi
      ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, b₄, hb₄L, hb₁5, hb₂4, hb₃4, hb₄4,
        hb23, hb24, hb34, hother4, hhit5, hall4, hno_sh0, htri⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
