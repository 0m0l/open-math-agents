import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1

/-! Splits Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H2.R1.H4.R1.H4 (exact maximum 160,
second-largest element at least 156) into four slices by the exact second-largest element:
156, 157, 158, and 159. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1_H4_R1

open Finset

/-- Nine-element candidates of exact maximum 160 with second-largest element exactly 156. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 160 → 160 ∈ A → 156 ∈ A → (∀ y ∈ A.erase 160, y ≤ 156) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 160 with second-largest element exactly 157. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 160 → 160 ∈ A → 157 ∈ A → (∀ y ∈ A.erase 160, y ≤ 157) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 160 with second-largest element exactly 158. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 160 → 160 ∈ A → 158 ∈ A → (∀ y ∈ A.erase 160, y ≤ 158) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 160 with second-largest element 159. -/
def H4 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 160 → 160 ∈ A → 159 ∈ A → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1.H4 := by
  classical
  intro h1 h2 h3 h4 A hA hm hex hc hsq hsum htwo
  by_cases c159 : 159 ∈ A
  · exact h4 A hA hm c159 hc hsq hsum htwo
  have hle158 : ∀ y ∈ A.erase 160, y ≤ 158 := by
    intro y hy
    have h1 := (mem_Icc.mp (hA (mem_of_mem_erase hy))).2
    have h2 := (mem_erase.mp hy).1
    have h3 : y ≠ 159 := fun e => c159 (e ▸ mem_of_mem_erase hy)
    omega
  by_cases c158 : 158 ∈ A
  · exact h3 A hA hm c158 hle158 hc hsq hsum htwo
  have hle157 : ∀ y ∈ A.erase 160, y ≤ 157 := by
    intro y hy
    have h1 := hle158 y hy
    have h2 : y ≠ 158 := fun e => c158 (e ▸ mem_of_mem_erase hy)
    omega
  by_cases c157 : 157 ∈ A
  · exact h2 A hA hm c157 hle157 hc hsq hsum htwo
  have hle156 : ∀ y ∈ A.erase 160, y ≤ 156 := by
    intro y hy
    have h1 := hle157 y hy
    have h2 : y ≠ 157 := fun e => c157 (e ▸ mem_of_mem_erase hy)
    omega
  obtain ⟨y, hy, hy156⟩ := hex
  have hy156' := hle156 y hy
  have hyeq : y = 156 := by omega
  exact h1 A hA hm (hyeq ▸ mem_of_mem_erase hy) hle156 hc hsq hsum htwo

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1_H4_R1
