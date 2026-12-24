import OMAReductions.R_oeis_a006881_R1_H1_R1

open OMA.S_oeis_a006881
namespace OMA.R_oeis_a006881_R1_H1_R1_H1_R1

/-- Even case of `oeis-a006881.R1.H1.R1.H1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 100000 < n → n ≤ 100000000 → n % 4 = 0 →
    (¬ ∃ p r s : ℕ, p.Prime ∧ r.Prime ∧ s.Prime ∧ p ≠ r ∧ p ≠ s ∧ n = p * (r + s)) →
    IsSumOfTwo n

/-- Odd case of `oeis-a006881.R1.H1.R1.H1`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 100000 < n → n ≤ 100000000 → n % 4 = 0 →
    (¬ ∃ p r s : ℕ, p.Prime ∧ r.Prime ∧ s.Prime ∧ p ≠ r ∧ p ≠ s ∧ n = p * (r + s)) →
    IsSumOfTwo n

theorem main : H1 → H2 → OMA.R_oeis_a006881_R1_H1_R1.H1 := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_oeis_a006881_R1_H1_R1_H1_R1
