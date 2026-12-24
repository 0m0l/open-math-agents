import OMAReductions.R_mo_135608_R1_H2_R1
import Mathlib

/-!
Split tail 200 < n at n = 500.
-/

namespace OMA.R_mo_135608_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, Even n → 200 < n → n ≤ 500 → (∃ k p : ℕ, 0 < k ∧ p.Prime ∧ 8 * n + 3 = (2 * k - 1) ^ 2 + 2 * p)

def H2 : Prop :=
  ∀ n : ℕ, Even n → 500 < n → (∃ k p : ℕ, 0 < k ∧ p.Prime ∧ 8 * n + 3 = (2 * k - 1) ^ 2 + 2 * p)

theorem main : H1 → H2 → OMA.R_mo_135608_R1_H2_R1.H1 := by
  intro h1 h2 n he hn
  by_cases hle : n ≤ 500
  · exact h1 n he hn hle
  · exact h2 n he (by omega)

end OMA.R_mo_135608_R1_H2_R1_H1_R1
