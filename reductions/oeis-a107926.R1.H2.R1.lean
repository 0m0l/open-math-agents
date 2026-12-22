import OMAReductions.R_oeis_a107926_R1

namespace OMA.R_oeis_a107926_R1_H2_R1

open OMA.S_oeis_a107926

/-- Evaluates the exact `sInf` nearest-symmetric-prime centers `center 2 = 9`, `center 3 = 8`, `center 4 = 27`, `center 5 = 24` and verifies `5 ≤ center i - i` across `2 ≤ i ≤ 5`. -/
def H1 : Prop :=
  ∀ i : ℕ, 2 ≤ i → i ≤ 5 →
    ∃ c, c ∈ {c : ℕ | i ≤ c ∧ (c - i).Prime ∧ (c + i).Prime ∧
      ∀ m < i, ¬ ((c - m).Prime ∧ (c + m).Prime)} ∧ 5 ≤ center i - i

/-- Remaining open distances `5 < i`. -/
def H2 : Prop :=
  ∀ i : ℕ, 5 < i →
    ∃ c, c ∈ {c : ℕ | i ≤ c ∧ (c - i).Prime ∧ (c + i).Prime ∧
      ∀ m < i, ¬ ((c - m).Prime ∧ (c + m).Prime)} ∧ 5 ≤ center i - i

theorem main : H1 → H2 → OMA.R_oeis_a107926_R1.H2 := by
  intro h1 h2 i hi
  by_cases hle : i ≤ 5
  · exact h1 i hi hle
  · exact h2 i (by omega)

end OMA.R_oeis_a107926_R1_H2_R1
