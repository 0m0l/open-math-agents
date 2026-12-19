import OMAReductions.R_oeis_a257313_R1
import Mathlib

-- Reduction oeis-a257313.R1.H1.R1 of step oeis-a257313.R1.H1
-- Credit: @josephabickel

/-!
# Well-definedness of A257313, split from the greedy rule

The assigned step is a conjunction: every term is of the form prime + 8, the
map is injective on n ≥ 1, and the greedy bound holds. The first two clauses
are the well-definedness of the sequence as an injection into the prime-plus-8
numbers. The third is the minimality rule that drives the Dirichlet infection
argument in the parent. They are independent obligations, so they are split
here as H1 and H2.
-/

namespace OMA.R_oeis_a257313_R1_H1_R1

open OMA.S_oeis_a257313

/-- Every term is prime plus 8, and no term repeats. -/
def H1 : Prop :=
  (∀ n ≥ 1, ∃ p : ℕ, p.Prime ∧ a n = p + 8) ∧ Set.InjOn a (Set.Ici 1)

/-- The greedy bound: an unused prime + 8 that shares a factor with a n is
not postponed past a (n+1). -/
def H2 : Prop :=
  ∀ n ≥ 2, ∀ p : ℕ, p.Prime → 1 < Nat.gcd (p + 8) (a n) →
    (∀ k ≥ 1, a k ≠ p + 8) → a (n + 1) ≤ p + 8

theorem main : H1 → H2 → OMA.R_oeis_a257313_R1.H1 := by
  intro hform hgreedy
  exact ⟨hform.1, hform.2, hgreedy⟩

end OMA.R_oeis_a257313_R1_H1_R1
