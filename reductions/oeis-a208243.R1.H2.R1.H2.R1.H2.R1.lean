import OMAReductions.R_oeis_a208243_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 3450 < n at n = 3750.
-/

namespace OMA.R_oeis_a208243_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a208243

def H1 : Prop :=
  ∀ n : ℕ, 3450 < n → n ≤ 3750 → ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * n - 1 = p + q

def H2 : Prop :=
  ∀ n : ℕ, 3750 < n → ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * n - 1 = p + q

theorem main : H1 → H2 → OMA.R_oeis_a208243_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 3750
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a208243_R1_H2_R1_H2_R1_H2_R1
