import OMAReductions.R_oeis_a074636_R2

/-!
Split tail 1 ≤ n at n = 100.
-/

namespace OMA.R_oeis_a074636_R2_H2_R1

open OMA.S_oeis_a074636 Finset

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 100 → ∃ m : ℕ, 5 ≤ m ∧ ((Ico (4^m) (2*4^m)).filter fun t : ℕ => 3 * (t:ℤ) < 2 * b n t ^ 2).card < 2^m

def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ m : ℕ, 5 ≤ m ∧ ((Ico (4^m) (2*4^m)).filter fun t : ℕ => 3 * (t:ℤ) < 2 * b n t ^ 2).card < 2^m

theorem main : H1 → H2 → OMA.R_oeis_a074636_R2.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 100
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a074636_R2_H2_R1
