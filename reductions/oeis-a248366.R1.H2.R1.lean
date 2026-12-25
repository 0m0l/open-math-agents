import OMAReductions.R_oeis_a248366_R1
import Mathlib

/-!
Split tail 0 < n at n = 300.
-/

namespace OMA.R_oeis_a248366_R1_H2_R1

open OMA.S_oeis_a248366

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → ((∃ m : ℕ, 0 < m ∧ m ≤ n ^ 2 ∧ prime (m + n) - prime m ∣ m + n) ↔ n ∉ ({5, 10, 15, 27} : Finset ℕ))

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ((∃ m : ℕ, 0 < m ∧ m ≤ n ^ 2 ∧ prime (m + n) - prime m ∣ m + n) ↔ n ∉ ({5, 10, 15, 27} : Finset ℕ))

theorem main : H1 → H2 → OMA.R_oeis_a248366_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 300
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a248366_R1_H2_R1
