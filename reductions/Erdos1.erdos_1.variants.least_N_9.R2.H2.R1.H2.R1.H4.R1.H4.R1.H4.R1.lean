import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1_H4_R1

/-! Splits Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4 (exact maximum 160, second-largest 159) into four
kernel-search slices by the third-largest element: below 136, in [136,143),
in [143,150), and at least 150. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1

open Finset

/-- Exact maximum 160, second-largest 159, third-largest below 136. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 160 → 160 ∈ A → 159 ∈ A → (∀ y ∈ A.erase 160, y ≤ 159) →
    (∀ y ∈ (A.erase 160).erase 159, y < 136) →
    A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Exact maximum 160, second-largest 159, third-largest in [136,143). -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 160 → 160 ∈ A → 159 ∈ A → (∀ y ∈ A.erase 160, y ≤ 159) →
    (∃ y ∈ (A.erase 160).erase 159, 136 ≤ y) → (∀ y ∈ (A.erase 160).erase 159, y < 143) →
    A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Exact maximum 160, second-largest 159, third-largest in [143,150). -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 160 → 160 ∈ A → 159 ∈ A → (∀ y ∈ A.erase 160, y ≤ 159) →
    (∃ y ∈ (A.erase 160).erase 159, 143 ≤ y) → (∀ y ∈ (A.erase 160).erase 159, y < 150) →
    A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Exact maximum 160, second-largest 159, third-largest at least 150. -/
def H4 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 160 → 160 ∈ A → 159 ∈ A → (∀ y ∈ A.erase 160, y ≤ 159) →
    (∃ y ∈ (A.erase 160).erase 159, 150 ≤ y) →
    A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1_H4_R1.H4 := by
  classical
  intro h1 h2 h3 h4 A hA hm hb hc hsq hsum htwo
  have hle : ∀ y ∈ A.erase 160, y ≤ 159 := by
    intro y hy
    have hy1 := (mem_Icc.mp (hA (mem_of_mem_erase hy))).2
    have hyne := (mem_erase.mp hy).1
    omega
  let B : Finset ℕ := (A.erase 160).erase 159
  by_cases q150 : ∃ y ∈ B, 150 ≤ y
  · exact h4 A hA hm hb hle q150 hc hsq hsum htwo
  have u150 : ∀ y ∈ B, y < 150 := by
    intro y hy
    by_contra hlt
    exact q150 ⟨y,hy,by omega⟩
  by_cases q143 : ∃ y ∈ B, 143 ≤ y
  · exact h3 A hA hm hb hle q143 u150 hc hsq hsum htwo
  have u143 : ∀ y ∈ B, y < 143 := by
    intro y hy
    by_contra hlt
    exact q143 ⟨y,hy,by omega⟩
  by_cases q136 : ∃ y ∈ B, 136 ≤ y
  · exact h2 A hA hm hb hle q136 u143 hc hsq hsum htwo
  have u136 : ∀ y ∈ B, y < 136 := by
    intro y hy
    by_contra hlt
    exact q136 ⟨y,hy,by omega⟩
  exact h1 A hA hm hb hle u136 hc hsq hsum htwo

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
