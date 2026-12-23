import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H3.R1.H3.R1` (`n = 13`, `1x5 + only 3s`, pairwise-hitting 3-blocks disjoint from `b_1`)

Splits `P.H3.R1.H3` by the structure of the pairwise-intersecting family `D` of 3-blocks disjoint from `b_1`:
- `H1`: `|D| = 1` (unique 3-block `b_2` disjoint from `b_1`; all other 3-blocks hit `b_1`);
- `H2`: `|D| = 2` (exactly two 3-blocks `b_2, b_3` disjoint from `b_1`, sharing one vertex; all other 3-blocks hit `b_1`);
- `H3`: `|D| >= 3` star (three 3-blocks `b_2, b_3, b_4` disjoint from `b_1` sharing a common vertex `u`);
- `H4`: `|D| >= 3` triangle (three pairwise-intersecting 3-blocks `b_2, b_3, b_4` disjoint from `b_1` with empty triple intersection).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1

open Finset
open scoped Classical

/-- H1: unique 3-block `b_2` disjoint from `b_1`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁.card = 5 ∧ b₂.card = 3 ∧ Disjoint b₁ b₂ ∧
    (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) ∧
    ∀ b ∈ L, b.card = 3 → b ≠ b₂ → (b₁ ∩ b).Nonempty) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: exactly two 3-blocks `b_2, b_3` disjoint from `b_1`, intersecting in one vertex. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 5 ∧ b₂.card = 3 ∧ b₃.card = 3 ∧ b₂ ≠ b₃ ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ (b₂ ∩ b₃).Nonempty ∧
    (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) ∧
    ∀ b ∈ L, b.card = 3 → b ≠ b₂ → b ≠ b₃ → (b₁ ∩ b).Nonempty) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: three 3-blocks `b_2, b_3, b_4` disjoint from `b_1` sharing a common vertex `u`. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, ∃ b₄ ∈ L, ∃ u : Fin 13,
    b₁.card = 5 ∧ b₂.card = 3 ∧ b₃.card = 3 ∧ b₄.card = 3 ∧
    b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₁ b₄ ∧
    u ∈ b₂ ∧ u ∈ b₃ ∧ u ∈ b₄ ∧
    (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) ∧
    ∀ a ∈ L, ∀ b ∈ L, a.card = 3 → b.card = 3 → Disjoint b₁ a → Disjoint b₁ b → (a ∩ b).Nonempty) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H4: three pairwise-intersecting 3-blocks `b_2, b_3, b_4` disjoint from `b_1` forming a triangle. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, ∃ b₄ ∈ L,
    b₁.card = 5 ∧ b₂.card = 3 ∧ b₃.card = 3 ∧ b₄.card = 3 ∧
    b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₁ b₄ ∧
    (b₂ ∩ b₃).Nonempty ∧ (b₂ ∩ b₄).Nonempty ∧ (b₃ ∩ b₄).Nonempty ∧
    Disjoint (b₂ ∩ b₃) b₄ ∧
    (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) ∧
    ∀ a ∈ L, ∀ b ∈ L, a.card = 3 → b.card = 3 → Disjoint b₁ a → Disjoint b₁ b → (a ∩ b).Nonempty) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hge9 hle13 hLlo hLhi hspec
  obtain ⟨b₁, hb₁L, b₂, hb₂L, hb₁5, hb₂3, hd12, hother3, hall_hit⟩ := hspec
  by_cases hex3 : ∃ b₃ ∈ L, b₃.card = 3 ∧ Disjoint b₁ b₃ ∧ b₃ ≠ b₂
  · obtain ⟨b₃, hb₃L, hb₃3, hd13, h32⟩ := hex3
    have h23_ne : b₂ ≠ b₃ := h32.symm
    have h23_hit : (b₂ ∩ b₃).Nonempty := hall_hit b₂ hb₂L b₃ hb₃L hb₂3 hb₃3 hd12 hd13
    by_cases hex4 : ∃ b₄ ∈ L, b₄.card = 3 ∧ Disjoint b₁ b₄ ∧ b₄ ≠ b₂ ∧ b₄ ≠ b₃
    · obtain ⟨b₄, hb₄L, hb₄3, hd14, h42, h43⟩ := hex4
      by_cases hstar : ((b₂ ∩ b₃) ∩ b₄).Nonempty
      · obtain ⟨u, hu⟩ := hstar
        have hu23 := (mem_inter.mp hu).1
        exact h3 L hsize hlin hcov hge9 hle13 hLlo hLhi
          ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, b₄, hb₄L, u, hb₁5, hb₂3, hb₃3, hb₄3,
           h23_ne, h42.symm, h43.symm, hd12, hd13, hd14,
           (mem_inter.mp hu23).1, (mem_inter.mp hu23).2, (mem_inter.mp hu).2, hother3, hall_hit⟩
      · have hdisj23_4 : Disjoint (b₂ ∩ b₃) b₄ := by
          rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]; exact hstar
        exact h4 L hsize hlin hcov hge9 hle13 hLlo hLhi
          ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, b₄, hb₄L, hb₁5, hb₂3, hb₃3, hb₄3,
           h23_ne, h42.symm, h43.symm, hd12, hd13, hd14,
           h23_hit, hall_hit b₂ hb₂L b₄ hb₄L hb₂3 hb₄3 hd12 hd14,
           hall_hit b₃ hb₃L b₄ hb₄L hb₃3 hb₄3 hd13 hd14, hdisj23_4, hother3, hall_hit⟩
    · have honly2 : ∀ b ∈ L, b.card = 3 → b ≠ b₂ → b ≠ b₃ → (b₁ ∩ b).Nonempty := by
        intro b hb hb3 hnb2 hnb3
        rw [← not_disjoint_iff_nonempty_inter]
        intro hd; exact hex4 ⟨b, hb, hb3, hd, hnb2, hnb3⟩
      exact h2 L hsize hlin hcov hge9 hle13 hLlo hLhi
        ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, hb₁5, hb₂3, hb₃3, h23_ne, hd12, hd13, h23_hit, hother3, honly2⟩
  · have honly1 : ∀ b ∈ L, b.card = 3 → b ≠ b₂ → (b₁ ∩ b).Nonempty := by
      intro b hb hb3 hnb2
      rw [← not_disjoint_iff_nonempty_inter]
      intro hd; exact hex3 ⟨b, hb, hb3, hd, hnb2⟩
    exact h1 L hsize hlin hcov hge9 hle13 hLlo hLhi
      ⟨b₁, hb₁L, b₂, hb₂L, hb₁5, hb₂3, hd12, hother3, honly1⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
