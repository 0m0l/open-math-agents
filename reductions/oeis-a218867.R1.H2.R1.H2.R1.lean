import OMAReductions.R_oeis_a218867_R1_H2_R1
import Mathlib

/-!
Split tail 50300 < n at n = 50600.
-/

namespace OMA.R_oeis_a218867_R1_H2_R1_H2_R1

open OMA.S_oeis_a218867

def H1 : Prop :=
  ∀ n : ℕ, 50300 < n → n ≤ 50600 → 50000 < n → n ∉ ({50627, 61127, 66503} : Finset ℕ) → ∃ p q : ℕ, Counted n p q

def H2 : Prop :=
  ∀ n : ℕ, 50600 < n → 50000 < n → n ∉ ({50627, 61127, 66503} : Finset ℕ) → ∃ p q : ℕ, Counted n p q

theorem main : H1 → H2 → OMA.R_oeis_a218867_R1_H2_R1.H2 := by
  intro h1 h2 n hn h5 hnot
  by_cases hle : n ≤ 50600
  · exact h1 n hn hle h5 hnot
  · exact h2 n (by omega) h5 hnot

end OMA.R_oeis_a218867_R1_H2_R1_H2_R1
