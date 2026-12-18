import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R2
import Mathlib

/-! Split the semiprime count at the smaller factor. When the factors coincide, the pair belongs to exactly one band. -/

open scoped Classical

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H3_R1

/-- Semiprimes whose smaller prime factor lies in the band nearest the square root. -/
def H1 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let S := (Finset.Icc ((N + 2) / 2) N).filter (fun q =>
      Nat.Prime q ∧ ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧
        2 * N < r ^ 3 ∧ r ≤ s ∧ 2 * q - 1 = r * s)
    ((S.filter (fun q => (N : ℝ) ^ (999 / 2000 : ℝ) ≤ ((2*q-1).minFac : ℝ))).card : ℝ)
      ≤ (11 : ℝ) / 500 * N / (Real.log N) ^ 2

/-- The complementary range retains the strict upper bound needed for the parent. -/
def H2 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let S := (Finset.Icc ((N + 2) / 2) N).filter (fun q =>
      Nat.Prime q ∧ ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧
        2 * N < r ^ 3 ∧ r ≤ s ∧ 2 * q - 1 = r * s)
    ((S.filter (fun q => ((2*q-1).minFac : ℝ) < (N : ℝ) ^ (999 / 2000 : ℝ))).card : ℝ)
      < (239 : ℝ) / 500 * N / (Real.log N) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2.H3 := by
  classical
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨max a b, fun N hN => ?_⟩
  let S := (Finset.Icc ((N + 2) / 2) N).filter (fun q =>
      Nat.Prime q ∧ ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧
        2 * N < r ^ 3 ∧ r ≤ s ∧ 2 * q - 1 = r * s)
  let z := (N : ℝ) ^ (999 / 2000 : ℝ)
  have h₁ := ha N ((le_max_left a b).trans hN)
  have h₂ := hb N ((le_max_right a b).trans hN)
  change ((S.filter (fun q => z ≤ ((2*q-1).minFac : ℝ))).card : ℝ) ≤ _ at h₁
  change ((S.filter (fun q => ((2*q-1).minFac : ℝ) < z)).card : ℝ) < _ at h₂
  have hp := S.card_filter_add_card_filter_not (fun q => z ≤ ((2*q-1).minFac : ℝ))
  simp only [not_le] at hp
  change (S.card : ℝ) < _
  rw [← hp, Nat.cast_add]
  calc
    _ < _ := add_lt_add_of_le_of_lt h₁ h₂
    _ = _ := by ring

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H3_R1
