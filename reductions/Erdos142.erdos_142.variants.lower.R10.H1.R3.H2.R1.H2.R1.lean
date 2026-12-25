import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1

/-!
Split tail 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1_H2_R1

open Erdos142 Filter Real
open OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3 hiding H1 H2 main

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → k % 2 = 0 → ∀ᶠ N : ℕ in atTop,
    ∀ (q : ℕ) (c : ℕ → Fin q),
      (∀ i, ((k : ℕ∞) ≤ 1 ∨ ¬ ∃ a₇ d₇ : ℕ, 0 < d₇ ∧ ∀ i₇ : ℕ, (i₇ : ℕ∞) < (k : ℕ∞) → a₇ + i₇ * d₇ ∈ {x : ℕ | x ∈ Set.Icc 1 N ∧ c x = i})) →
      (log N) ^ 4 ≤ (q : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → k % 2 = 0 → ∀ᶠ N : ℕ in atTop,
    ∀ (q : ℕ) (c : ℕ → Fin q),
      (∀ i, ((k : ℕ∞) ≤ 1 ∨ ¬ ∃ a₇ d₇ : ℕ, 0 < d₇ ∧ ∀ i₇ : ℕ, (i₇ : ℕ∞) < (k : ℕ∞) → a₇ + i₇ * d₇ ∈ {x : ℕ | x ∈ Set.Icc 1 N ∧ c x = i})) →
      (log N) ^ 4 ≤ (q : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1_H2_R1
