import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R1

-- Reduction CollatzConjecture.collatz_conjecture.R3.H1.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R3.H1.R1.H2
-- Credit: @Oceanswave

/-!
# Dyadic-Scale and Two-Step Odd-Shortcut Reduction of Collatz Odd-Density Zero

Reduces `CollatzConjecture.collatz_conjecture.R3.H1.R1.H2` from arbitrary upper bounds `Y`
and odd integers `50000 ≤ m < Y` to dyadic scales `Y = 2 ^ K` and the accelerated odd-index
interval `Ico 25000 (2 ^ K)` via `collatzStep^[2] (2 * k + 1) = 3 * k + 2` and the injective
half-map `m ↦ m / 2`, preserving the exact constant `4 * d` without factor loss.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R1

open CollatzConjecture
open Classical

def H1 : Prop :=
  (∀ d : ℕ, 0 < d → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
    4 * d * ((Finset.Ico 25000 (2 ^ K)).filter
      (fun k => ∀ t : ℕ, collatzStep^[t] (3 * k + 2) ≠ 1)).card ≤ 2 ^ K) →
  (∀ d : ℕ, 0 < d → ∃ M : ℕ, ∀ Y : ℕ, M ≤ Y →
    4 * d * ((Finset.range Y).filter
      (fun m => 50000 ≤ m ∧ m % 2 = 1 ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1)).card ≤ Y)

def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
    4 * d * ((Finset.Ico 25000 (2 ^ K)).filter
      (fun k => ∀ t : ℕ, collatzStep^[t] (3 * k + 2) ≠ 1)).card ≤ 2 ^ K

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R1
