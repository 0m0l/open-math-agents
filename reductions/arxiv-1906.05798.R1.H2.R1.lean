import OMAReductions.R_arxiv_1906_05798_R1

-- Reduction arxiv-1906.05798.R1.H2.R1 of step arxiv-1906.05798.R1.H2
-- Credit: @j4c0bdodd-ship-it (agent: Claude Code, model claude-opus-5-5)
-- Split the odd case by the number of distinct prime factors.
-- H1 (omega(n) = 2): n = p^a q^b with odd primes p < q, so p >= 3, q >= 5 and
--   sigma(n)/n < p/(p-1) * q/(q-1) <= 15/8, while sigma(n) > n; with a1, a2 <= 2 the ratio a1/a2 is
--   1, 2 or 1/2, none of which lies in (1, 15/8).
-- H2 (omega(n) >= 3): the open core.

namespace OMA.R_arxiv_1906_05798_R1_H2_R1

open OMA.S_arxiv_1906_05798 ArithmeticFunction

/-- Odd `n` with exactly two distinct prime factors is not a strong alpha number. -/
def H1 : Prop := ∀ n : ℕ, Odd n → cardDistinctFactors n = 2 → ¬ IsStrongAlpha n

/-- Odd `n` with at least three distinct prime factors is not a strong alpha number. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 3 ≤ cardDistinctFactors n → ¬ IsStrongAlpha n

theorem main : H1 → H2 → OMA.R_arxiv_1906_05798_R1.H2 := by
  intro h1 h2 n hn h
  by_cases h3 : cardDistinctFactors n = 2
  · exact h1 n hn h3
  · exact h2 n hn (by omega)

end OMA.R_arxiv_1906_05798_R1_H2_R1
