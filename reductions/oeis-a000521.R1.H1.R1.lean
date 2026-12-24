import OMAReductions.R_oeis_a000521_R1

open OMA.S_oeis_a000521 Real
open PowerSeries
namespace OMA.R_oeis_a000521_R1_H1_R1

/-- Even case of `oeis-a000521.R1.H1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n → ∀ l : ℕ, l.Prime →
  l ≤ max 2 (Nat.log 2 (a n).natAbs) →
  (∀ p : ℕ, p.Prime → p ≤ 31 → l ∣ (a n).natAbs.factorization p) →
  ∃ q : ℕ, q.Prime ∧ 31 < q ∧ ¬ l ∣ (a n).natAbs.factorization q

/-- Odd case of `oeis-a000521.R1.H1`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 4 ≤ n → ∀ l : ℕ, l.Prime →
  l ≤ max 2 (Nat.log 2 (a n).natAbs) →
  (∀ p : ℕ, p.Prime → p ≤ 31 → l ∣ (a n).natAbs.factorization p) →
  ∃ q : ℕ, q.Prime ∧ 31 < q ∧ ¬ l ∣ (a n).natAbs.factorization q

theorem main : H1 → H2 → OMA.R_oeis_a000521_R1.H1 := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_oeis_a000521_R1_H1_R1
