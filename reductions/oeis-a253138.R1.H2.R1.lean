import OMAReductions.R_oeis_a253138_R1
import Mathlib

/-!
Split tail 3000 < n at n = 3300.
-/

namespace OMA.R_oeis_a253138_R1_H2_R1

open OMA.S_oeis_a253138

def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 3300 → ∃ s t : ℕ, s < t ∧ IsSemiprime s ∧ IsSemiprime t ∧ s + t = 2 * Nat.nth Nat.Prime (n - 1)

def H2 : Prop :=
  ∀ n : ℕ, 3300 < n → ∃ s t : ℕ, s < t ∧ IsSemiprime s ∧ IsSemiprime t ∧ s + t = 2 * Nat.nth Nat.Prime (n - 1)

theorem main : H1 → H2 → OMA.R_oeis_a253138_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 3300
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a253138_R1_H2_R1
