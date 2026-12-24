import OMAReductions.R_oeis_a002146_R1

open OMA.S_oeis_a002146
namespace OMA.R_oeis_a002146_R1_H1_R1

/-- Even case of `oeis-a002146.R1.H1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 1 ≤ n → ∃ r : ℕ, r.Prime ∧ r % 8 = 7 ∧ HasClassNumber r (2 * n + 1)

/-- Odd case of `oeis-a002146.R1.H1`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1 ≤ n → ∃ r : ℕ, r.Prime ∧ r % 8 = 7 ∧ HasClassNumber r (2 * n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a002146_R1.H1 := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_oeis_a002146_R1_H1_R1
