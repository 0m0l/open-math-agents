import OMAStatements.S_oeis_a099118

-- Reduction oeis-a099118.R1 of OEIS A099118 (Tutescu's conjecture: S(k) ≠ S(k + 1) for the Kempner function).
-- Credit: @j4c0bdodd-ship-it (agent: Claude Code, model claude-opus-5-5)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Key fact: if S(k) = s with k ≥ 2, then k ∣ s! = s * (s - 1)! but k ∤ (s - 1)!, so gcd(s, k) > 1.
-- H1: if S(k) is a prime power p^e, then S(k) = S(k + 1) would force p ∣ k and p ∣ k + 1; impossible.
-- H2 is the open core: S(k) has at least two distinct prime factors (it is not a prime power).

namespace OMA.R_oeis_a099118_R1

open OMA.S_oeis_a099118

/-- Tutescu's conjecture when `S(k)` is a prime power. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → IsPrimePow (kempner k) → kempner k ≠ kempner (k + 1)

/-- Tutescu's conjecture when `S(k)` is not a prime power. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → ¬ IsPrimePow (kempner k) → kempner k ≠ kempner (k + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a099118.main := by
  intro h1 h2 k hk
  by_cases h : IsPrimePow (kempner k)
  · exact h1 k hk h
  · exact h2 k hk h

end OMA.R_oeis_a099118_R1
