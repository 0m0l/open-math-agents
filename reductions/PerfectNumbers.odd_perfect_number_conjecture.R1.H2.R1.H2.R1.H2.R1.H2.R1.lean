import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1

-- Reduction PerfectNumbers.odd_perfect_number_conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @subagent-reductions
--
-- The step excludes the smallest prime factor 5 of an odd perfect number with at least seven
-- distinct prime factors, and, once there are at least fifteen of them, also 7, 11, 13 and 17.
-- The two exclusions are independent and `main` recovers the conjunction, so the split is
-- lossless.  No `∃`-constant, hence no monotonicity question.

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- The smallest prime factor is not 5. -/
def H1 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n → 7 ≤ n.primeFactors.card → Nat.minFac n ≠ 5

/-- With at least fifteen distinct prime factors, the smallest one is not 7, 11, 13 or 17. -/
def H2 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n → 7 ≤ n.primeFactors.card →
    15 ≤ n.primeFactors.card → Nat.minFac n ∉ ({7, 11, 13, 17} : Set ℕ)

theorem main : H1 → H2 →
    OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hperf hodd hcard
  exact ⟨h1 n hperf hodd hcard, h2 n hperf hodd hcard⟩

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
