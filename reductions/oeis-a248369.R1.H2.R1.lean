import OMAReductions.R_oeis_a248369_R1
import Mathlib

/-!
Split tail 9 < n at n = 309.
-/

namespace OMA.R_oeis_a248369_R1_H2_R1

open OMA.S_oeis_a248369

def H1 : Prop :=
  ∀ n : ℕ, 9 < n → n ≤ 309 → ((∃ m : ℕ, 0 < m ∧ m < n ^ 2 ∧ prime (m + n) - prime m ∣ m) ↔ n ∉ ({12, 19, 36, 38} : Finset ℕ))

def H2 : Prop :=
  ∀ n : ℕ, 309 < n → ((∃ m : ℕ, 0 < m ∧ m < n ^ 2 ∧ prime (m + n) - prime m ∣ m) ↔ n ∉ ({12, 19, 36, 38} : Finset ℕ))

theorem main : H1 → H2 → OMA.R_oeis_a248369_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 309
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a248369_R1_H2_R1
