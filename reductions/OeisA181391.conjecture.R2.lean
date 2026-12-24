import FormalConjectures.OEIS.«181391»

-- Reduction OeisA181391.conjecture.R2 of Van Eck's sequence (OEIS A181391)
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split surjectivity of the Van Eck sequence by parity of the target value.

namespace OMA.R_OeisA181391_conjecture_R2

open OeisA181391

/-- H1: every even target value occurs in the sequence. -/
def H1 : Prop :=
  ∀ m : ℕ, Even m → ∃ n : ℕ, a n = m

/-- H2: every odd target value occurs in the sequence. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → ∃ n : ℕ, a n = m

theorem main : H1 → H2 → type_of% @OeisA181391.conjecture := by
  intro h1 h2 m
  rcases Nat.even_or_odd m with hm | hm
  · exact h1 m hm
  · exact h2 m hm

end OMA.R_OeisA181391_conjecture_R2
