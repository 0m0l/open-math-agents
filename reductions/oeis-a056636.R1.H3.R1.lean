import OMAReductions.R_oeis_a056636_R1

namespace OMA.R_oeis_a056636_R1_H3_R1

open OMA.S_oeis_a056636

/-- Bounded even integers `m ≤ 200`: unordered prime-pair representation counts exceed `i` whenever `terms[i] < m`. -/
def H1 : Prop :=
  ∀ i : ℕ, i < terms.length → ∀ m : ℕ, m ≤ 200 → Even m → terms.getD i 0 < m → i < r m

/-- Remaining even integers `200 < m`. -/
def H2 : Prop :=
  ∀ i : ℕ, i < terms.length → ∀ m : ℕ, 200 < m → Even m → terms.getD i 0 < m → i < r m

theorem main : H1 → H2 → OMA.R_oeis_a056636_R1.H3 := by
  intro h1 h2 i hi m hm hgt
  by_cases hle : m ≤ 200
  · exact h1 i hi m hle hm hgt
  · exact h2 i hi m (by omega) hm hgt

end OMA.R_oeis_a056636_R1_H3_R1
