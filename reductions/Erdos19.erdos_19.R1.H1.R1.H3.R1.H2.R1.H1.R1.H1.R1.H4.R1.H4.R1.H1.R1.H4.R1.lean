import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H4.R1` (`n = 13`, `1x5 + exact 2x4-hit share5`)

Splits `n = 13`, `1x5 + exact 2x4-hit` intersecting outside `b_1` (`6 <= |L_3| <= 13`)
into four disjoint sub-leaves according to `3`-blocks disjoint from `b_1`:
- `H1`: exists a `3`-block disjoint from `b_1 ∪ b_2 ∪ b_3`;
- `H2`: no `H1` `3`-block, exists a `3`-block disjoint from `b_1` hitting `b_2 ∩ b_3`;
- `H3`: no `H1`/`H2` `3`-block, exists a `3`-block disjoint from `b_1`;
- `H4`: every `3`-block hits `b_1`.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1

open Finset
open scoped Classical

/-- H1: `1x5 + exact 2x4-hit share5` with a `3`-block disjoint from `b_1 ∪ b_2 ∪ b_3`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  6 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, ∃ t ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧ t.card = 3 ∧ b₂ ≠ b₃ ∧
    (b₁ ∩ b₂).Nonempty ∧ (b₁ ∩ b₃).Nonempty ∧ (b₂ ∩ b₃).Nonempty ∧
    Disjoint b₁ (b₂ ∩ b₃) ∧ Disjoint t (b₁ ∪ b₂ ∪ b₃) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b ≠ b₃ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `1x5 + exact 2x4-hit share5`, no `H1` `3`-block, with a `3`-block disjoint from `b_1` hitting `b_2 ∩ b_3`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  6 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, ∃ t ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧ t.card = 3 ∧ b₂ ≠ b₃ ∧
    (b₁ ∩ b₂).Nonempty ∧ (b₁ ∩ b₃).Nonempty ∧ (b₂ ∩ b₃).Nonempty ∧
    Disjoint b₁ (b₂ ∩ b₃) ∧ Disjoint t b₁ ∧ (t ∩ b₂ ∩ b₃).Nonempty ∧
    (∀ s ∈ L, s.card = 3 → (s ∩ (b₁ ∪ b₂ ∪ b₃)).Nonempty) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b ≠ b₃ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: `1x5 + exact 2x4-hit share5`, no `H1`/`H2` `3`-block, with a `3`-block disjoint from `b_1`. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  6 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, ∃ t ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧ t.card = 3 ∧ b₂ ≠ b₃ ∧
    (b₁ ∩ b₂).Nonempty ∧ (b₁ ∩ b₃).Nonempty ∧ (b₂ ∩ b₃).Nonempty ∧
    Disjoint b₁ (b₂ ∩ b₃) ∧ Disjoint t b₁ ∧
    (∀ s ∈ L, s.card = 3 → (s ∩ (b₁ ∪ b₂ ∪ b₃)).Nonempty) ∧
    (∀ s ∈ L, s.card = 3 → Disjoint s b₁ → Disjoint s (b₂ ∩ b₃)) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b ≠ b₃ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H4: `1x5 + exact 2x4-hit share5` where every `3`-block hits `b_1`. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  6 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧ b₂ ≠ b₃ ∧
    (b₁ ∩ b₂).Nonempty ∧ (b₁ ∩ b₃).Nonempty ∧ (b₂ ∩ b₃).Nonempty ∧
    Disjoint b₁ (b₂ ∩ b₃) ∧
    (∀ s ∈ L, s.card = 3 → (s ∩ b₁).Nonempty) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b ≠ b₃ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hge6 hle13 hLlo hLhi hspec
  obtain ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, hb₁5, hb₂4, hb₃4, hb23,
    hb12, hb13, hb23i, hdisj1, hother3⟩ := hspec
  by_cases hc1 : ∃ t ∈ L, t.card = 3 ∧ Disjoint t (b₁ ∪ b₂ ∪ b₃)
  · obtain ⟨t, htL, ht3, hdt⟩ := hc1
    exact h1 L hsize hlin hcov hge6 hle13 hLlo hLhi
      ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, t, htL, hb₁5, hb₂4, hb₃4, ht3, hb23,
        hb12, hb13, hb23i, hdisj1, hdt, hother3⟩
  · have hno1 : ∀ s ∈ L, s.card = 3 → (s ∩ (b₁ ∪ b₂ ∪ b₃)).Nonempty := by
      intro s hsL hs3
      rw [← not_disjoint_iff_nonempty_inter]
      intro hd; exact hc1 ⟨s, hsL, hs3, hd⟩
    by_cases hc2 : ∃ t ∈ L, t.card = 3 ∧ Disjoint t b₁ ∧ (t ∩ b₂ ∩ b₃).Nonempty
    · obtain ⟨t, htL, ht3, hdt1, htw⟩ := hc2
      exact h2 L hsize hlin hcov hge6 hle13 hLlo hLhi
        ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, t, htL, hb₁5, hb₂4, hb₃4, ht3, hb23,
          hb12, hb13, hb23i, hdisj1, hdt1, htw, hno1, hother3⟩
    · have hno2 : ∀ s ∈ L, s.card = 3 → Disjoint s b₁ → Disjoint s (b₂ ∩ b₃) := by
        intro s hsL hs3 hds1
        rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
        intro hne
        have hne' : (s ∩ b₂ ∩ b₃).Nonempty := by rw [inter_assoc]; exact hne
        exact hc2 ⟨s, hsL, hs3, hds1, hne'⟩
      by_cases hc3 : ∃ t ∈ L, t.card = 3 ∧ Disjoint t b₁
      · obtain ⟨t, htL, ht3, hdt1⟩ := hc3
        exact h3 L hsize hlin hcov hge6 hle13 hLlo hLhi
          ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, t, htL, hb₁5, hb₂4, hb₃4, ht3, hb23,
            hb12, hb13, hb23i, hdisj1, hdt1, hno1, hno2, hother3⟩
      · have hall5 : ∀ s ∈ L, s.card = 3 → (s ∩ b₁).Nonempty := by
          intro s hsL hs3
          rw [← not_disjoint_iff_nonempty_inter]
          intro hd; exact hc3 ⟨s, hsL, hs3, hd⟩
        exact h4 L hsize hlin hcov hge6 hle13 hLlo hLhi
          ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, hb₁5, hb₂4, hb₃4, hb23,
            hb12, hb13, hb23i, hdisj1, hall5, hother3⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
