import OMAStatements.S_oeis_a062549

-- Reduction oeis-a062549.R1 of OEIS A062549 (Irvine: a(n) = largest prime factor of S(n) = 0! + ... + n!).
-- Credit: @j4c0bdodd-ship-it (agent: Claude Code, model claude-opus-5-5)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Let P be the largest prime factor of S(n). If S(n) ∣ m! then P ∣ m!, so P ≤ m; hence a(n) ≥ P always,
-- and a(n) = P holds exactly when S(n) ∣ P!.
-- H1: S(n) ∣ P! implies a(n) = P (the Kempner-function argument above).
-- H2 is the open core: S(n) ∣ P! for all n > 2, i.e. every prime power exactly dividing S(n) already
--   divides P!.

namespace OMA.R_oeis_a062549_R1

open OMA.S_oeis_a062549

/-- If `S n` divides `P!` for its largest prime factor `P`, then `a n = P`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → S n ∣ (largestPrimeFactor (S n)).factorial → a n = largestPrimeFactor (S n)

/-- `S n` divides the factorial of its largest prime factor. -/
def H2 : Prop := ∀ n : ℕ, 2 < n → S n ∣ (largestPrimeFactor (S n)).factorial

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a062549.main := by
  intro h1 h2 n hn
  exact h1 n hn (h2 n hn)

end OMA.R_oeis_a062549_R1
