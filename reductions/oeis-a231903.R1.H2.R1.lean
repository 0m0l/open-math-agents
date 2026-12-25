import OMAReductions.R_oeis_a231903_R1

/-!
Split tail 62 < n at n = 362.
-/

namespace OMA.R_oeis_a231903_R1_H2_R1

open OMA.S_oeis_a231903

def H1 : Prop :=
  ∀ n : ℕ, 62 < n → n ≤ 362 → Even n → n % 6 ≠ 0 → numReps n ≠ 1

def H2 : Prop :=
  ∀ n : ℕ, 362 < n → Even n → n % 6 ≠ 0 → numReps n ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a231903_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 362
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a231903_R1_H2_R1
