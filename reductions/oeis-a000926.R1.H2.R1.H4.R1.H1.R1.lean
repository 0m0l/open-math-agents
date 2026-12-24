import OMAReductions.R_oeis_a000926_R1_H2_R1_H4_R1

open OMA.S_oeis_a000926
namespace OMA.R_oeis_a000926_R1_H2_R1_H4_R1_H1_R1

/-- Even case of `oeis-a000926.R1.H2.R1.H4.R1.H1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 10000 < n → (n+1).Prime →
    n % 3 ≠ 2 → n % 4 ≠ 3 → n % 5 ≠ 4 → n % 5 ≠ 1 → ¬ IsIdoneal n

/-- Odd case of `oeis-a000926.R1.H2.R1.H4.R1.H1`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 10000 < n → (n+1).Prime →
    n % 3 ≠ 2 → n % 4 ≠ 3 → n % 5 ≠ 4 → n % 5 ≠ 1 → ¬ IsIdoneal n

theorem main : H1 → H2 → OMA.R_oeis_a000926_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_oeis_a000926_R1_H2_R1_H4_R1_H1_R1
