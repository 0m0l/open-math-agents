import OMAReductions.R_oeis_a219157_R1_H2_R1
import Mathlib

/-!
Split tail 40150 < n at n = 40450.
-/

namespace OMA.R_oeis_a219157_R1_H2_R1_H2_R1

open OMA.S_oeis_a219157

def H1 : Prop :=
  ∀ n : ℕ, 40150 < n → n ≤ 40450 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q

def H2 : Prop :=
  ∀ n : ℕ, 40450 < n → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q

theorem main : H1 → H2 → OMA.R_oeis_a219157_R1_H2_R1.H2 := by
  intro h1 h2 n hn hnot
  by_cases hle : n ≤ 40450
  · exact h1 n hn hle hnot
  · exact h2 n (by omega) hnot

end OMA.R_oeis_a219157_R1_H2_R1_H2_R1
