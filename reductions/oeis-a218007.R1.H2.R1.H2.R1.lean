import OMAReductions.R_oeis_a218007_R1_H2_R1
import Mathlib

/-!
Split tail 3020 < n at n = 3320.
-/

namespace OMA.R_oeis_a218007_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 3020 < n → n ≤ 3320 → ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t = n

def H2 : Prop :=
  ∀ n : ℕ, 3320 < n → ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t = n

theorem main : H1 → H2 → OMA.R_oeis_a218007_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 3320
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a218007_R1_H2_R1_H2_R1
