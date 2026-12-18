import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2
import Mathlib

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2_H3_R1

def H1 : Prop :=
  ∀ {N : ℕ}, (hN : 2 ≤ N) → (a : Fin N → Fin N → Fin 11) →
    (∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨
        (a j k ≤ a i k ∧ a i k ≤ a i j)) →
    (∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
    (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10)) →
    (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10)) →
    ((a ⟨0, by omega⟩ ⟨N-1, by omega⟩ : ℕ) = 1 ∨
      (a ⟨0, by omega⟩ ⟨N-1, by omega⟩ : ℕ) = 9) → N ≤ 40

def H2 : Prop :=
  ∀ {n N : ℕ}, (hn : 6 ≤ n) → (hN : 2 ≤ N) →
    ∀ (a : Fin N → Fin N → Fin (2 * n - 1)),
      (∀ i j k : Fin N, i < j → j < k →
        (a i j ≤ a i k ∧ a i k ≤ a j k) ∨
          (a j k ≤ a i k ∧ a i k ≤ a i j)) →
      (∀ i j k : Fin N, i < j → j < k →
        (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
      (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
        ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2)) →
      (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
        ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2)) →
      (1 ≤ (a ⟨0, by omega⟩ ⟨N-1, by omega⟩ : ℕ) ∧
        (a ⟨0, by omega⟩ ⟨N-1, by omega⟩ : ℕ) ≤ 2 * n - 3) →
      (n = 6 → (a ⟨0, by omega⟩ ⟨N-1, by omega⟩ : ℕ) ≠ 1 ∧
        (a ⟨0, by omega⟩ ⟨N-1, by omega⟩ : ℕ) ≠ 9) →
      N ≤ 2 ^ (n - 1) + 2 ^ (n - 3)

theorem main : H1 → H2 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2.H3 := by
  intro hNear hRest
  unfold OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2.H3 H1 H2 at *
  intro n N hn hN a hTB hNZ hWAR hWAL hInt
  by_cases hn6 : n = 6
  · subst n
    by_cases he : (a ⟨0, by omega⟩ ⟨N-1, by omega⟩ : ℕ) = 1 ∨
        (a ⟨0, by omega⟩ ⟨N-1, by omega⟩ : ℕ) = 9
    · change N ≤ 40
      exact hNear hN a hTB hNZ hWAR hWAL he
    · apply hRest (by omega) hN a hTB hNZ hWAR hWAL hInt
      intro _
      exact ⟨fun h => he (Or.inl h), fun h => he (Or.inr h)⟩
  · exact hRest hn hN a hTB hNZ hWAR hWAL hInt (fun h => (hn6 h).elim)


end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2_H3_R1
