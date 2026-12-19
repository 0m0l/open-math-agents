import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1_H2_R1

/-! Split the maximum-155, second-largest-153 case by the third-largest element: 150..152, 146..149, 140..145, or at most 139.
Each case is a smaller rejection search. The hypotheses are stated for a sum-distinct set
(`Erdos1.IsSumDistinctSet A 155`); `main` derives that from the leaf's negated conclusion. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1

open Finset

/-- The third-largest element lies in [150, 152]. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, Erdos1.IsSumDistinctSet A 155 → A.card = 9 → 155 ∈ A → 153 ∈ A →
    (∃ x ∈ A, 150 ≤ x ∧ x ≤ 152) → (∀ x ∈ A, 152 < x → x = 153 ∨ x = 155) → False

/-- The third-largest element lies in [146, 149]. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, Erdos1.IsSumDistinctSet A 155 → A.card = 9 → 155 ∈ A → 153 ∈ A →
    (∃ x ∈ A, 146 ≤ x ∧ x ≤ 149) → (∀ x ∈ A, 149 < x → x = 153 ∨ x = 155) → False

/-- The third-largest element lies in [140, 145]. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, Erdos1.IsSumDistinctSet A 155 → A.card = 9 → 155 ∈ A → 153 ∈ A →
    (∃ x ∈ A, 140 ≤ x ∧ x ≤ 145) → (∀ x ∈ A, 145 < x → x = 153 ∨ x = 155) → False

/-- Every element other than 153 and 155 is at most 139. -/
def H4 : Prop :=
  ∀ A : Finset ℕ, Erdos1.IsSumDistinctSet A 155 → A.card = 9 → 155 ∈ A → 153 ∈ A →
    (∀ x ∈ A, 139 < x → x = 153 ∨ x = 155) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 A hA hN hex hle hc _ _ _
  by_contra! hnone
  have hsd : Erdos1.IsSumDistinctSet A 155 := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ hST
    by_contra hne
    exact hnone S (mem_powerset.mp hS) T (mem_powerset.mp hT) (fun h => hne (Subtype.ext h)) hST
  have hAA : 153 ∈ A := by
    obtain ⟨y, hy, hy1⟩ := hex
    have h2 := hle y hy
    have hy2 : y = 153 := by omega
    exact hy2 ▸ (mem_erase.mp hy).2
  have hbase : ∀ x ∈ A, x ≠ 153 → x ≠ 155 → x < 153 := fun x hx h1 h2 => by
    have := hle x (mem_erase.mpr ⟨h2, hx⟩)
    omega
  by_cases e1 : ∃ x ∈ A, 150 ≤ x ∧ x ≤ 152
  · exact h1 A hsd hc hN hAA e1 (fun x hx hlt => by
      by_contra hne
      have := hbase x hx (fun e => hne (Or.inl e)) (fun e => hne (Or.inr e))
      omega)
  by_cases e2 : ∃ x ∈ A, 146 ≤ x ∧ x ≤ 149
  · exact h2 A hsd hc hN hAA e2 (fun x hx hlt => by
      by_contra hne
      have := hbase x hx (fun e => hne (Or.inl e)) (fun e => hne (Or.inr e))
      exact e1 ⟨x, hx, by omega, by omega⟩)
  by_cases e3 : ∃ x ∈ A, 140 ≤ x ∧ x ≤ 145
  · exact h3 A hsd hc hN hAA e3 (fun x hx hlt => by
      by_contra hne
      have := hbase x hx (fun e => hne (Or.inl e)) (fun e => hne (Or.inr e))
      by_cases hx1 : 150 ≤ x
      · exact e1 ⟨x, hx, hx1, by omega⟩
      exact e2 ⟨x, hx, by omega, by omega⟩)
  exact h4 A hsd hc hN hAA (fun x hx hlt => by
      by_contra hne
      have := hbase x hx (fun e => hne (Or.inl e)) (fun e => hne (Or.inr e))
      by_cases hx1 : 150 ≤ x
      · exact e1 ⟨x, hx, hx1, by omega⟩
      by_cases hx2 : 146 ≤ x
      · exact e2 ⟨x, hx, hx2, by omega⟩
      exact e3 ⟨x, hx, by omega, by omega⟩)

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
