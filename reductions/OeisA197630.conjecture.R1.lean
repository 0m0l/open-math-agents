import FormalConjectures.OEIS.«197630»

/-!
# Lerch quotient prime conjecture: checked small indices and open tail

The existing formal-conjectures source proves the Lerch quotient values at
indices 2, 3, 4, 5, and 6. These values settle the smallest five positive
cases; H2 retains the original unbounded question at indices n ≥ 7.
-/
-- Credit: @jaredwilder

namespace OMA.R_OeisA197630_conjecture_R1

/-- The indices 2 through 6, where exact Lerch quotient values are recorded. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 6 →
    (OeisA197630.a n).Prime → OeisA197630.a n = 13

/-- The open tail beyond the five known finite cases. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 < n →
    (OeisA197630.a n).Prime → OeisA197630.a n = 13

theorem main : H1 → H2 → type_of% @OeisA197630.conjecture := by
  intro h1 h2 n hn hprime
  by_cases h : n ≤ 6
  · exact h1 n hn h hprime
  · exact h2 n (Nat.lt_of_not_le h) hprime

end OMA.R_OeisA197630_conjecture_R1
