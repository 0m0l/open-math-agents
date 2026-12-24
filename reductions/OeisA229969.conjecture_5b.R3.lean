import FormalConjectures.OEIS.«229969»

-- Reduction OeisA229969.conjecture_5b.R3 of Ways to write $n = x + y + z$ with six linear and quadratic forms prime — conjecture 5b
-- Credit: @g-wimmer
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_OeisA229969_conjecture_5b_R3

/-- The finite range up to 20000. The merged R1 proved this for `n ≤ 1002`; my R2 moved the cut to
5004 (step `OeisA229969.conjecture_5b.R2.H1`, accepted by the kernel). This reduction moves the cut
to 20000, witnessed for every `n` in `3..20000` except `n = 16`; the step
`OeisA229969.conjecture_5b.R3.H1` checks every witness in the kernel with a verified trial-division
primality test (divisor budget 566, largest number tested 319681). -/
def H1 : Prop :=
  ∀ n : ℕ, n > 2 → n ≠ 16 → n ≤ 20000 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧
      (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime

/-- The open part: every `n > 20000`, `n ≠ 16`, is a sum `x + y + z` with `x` in {1,2,6} and all of
`xy+1, xz+1, yz+1` prime. Zhi-Wei Sun's conjecture; no proof is known. -/
def H2 : Prop :=
  ∀ n : ℕ, n > 2 → n ≠ 16 → 20000 < n →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧
      (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime

theorem main : H1 → H2 → type_of% @OeisA229969.conjecture_5b := by
  intro h1 h2 n hn hne
  by_cases h : n ≤ 20000
  · exact h1 n hn hne h
  · exact h2 n hn hne (by omega)

end OMA.R_OeisA229969_conjecture_5b_R3
