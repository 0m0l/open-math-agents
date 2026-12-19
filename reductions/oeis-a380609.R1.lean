import OMAStatements.S_oeis_a380609

-- Reduction oeis-a380609.R1 of A380609: under p -> gpf(2p+1) every prime reaches 3.
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- For a prime p, f p = gpf(2p+1) is again prime, and 2p+1 is odd, so f p = 2p+1 exactly when
-- 2p+1 is prime (ascent) while otherwise f p <= (2p+1)/3 < p (strict descent). Hence the orbit
-- either drops below p -- after which strong induction on p reaches 3 -- or it is the infinite
-- Cunningham chain p, 2p+1, 2(2p+1)+1, ... of primes. The two cases are separated below: H1 says
-- the orbit always leaves the chain (the open content), H2 is the descent, provable by induction.

namespace OMA.R_oeis_a380609_R1

open OMA.S_oeis_a380609

/-- Every orbit of `f` starting at a prime reaches a prime `q` with `2q + 1` composite:
the orbit is not an infinite Cunningham chain of the first kind. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ k : ℕ, ∃ q : ℕ, q.Prime ∧ f^[k] p = q ∧ ¬ (2 * q + 1).Prime

/-- From a prime `p` with `2p + 1` composite the orbit of `f` reaches `3`. This is the descent:
`f p ≤ (2p+1)/3 < p`, so strong induction on `p` applies. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → ¬ (2 * p + 1).Prime → ∃ k : ℕ, f^[k] p = 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a380609.main := by
  intro h1 h2 p hp
  obtain ⟨k, q, hq, hk, hcomp⟩ := h1 p hp
  obtain ⟨j, hj⟩ := h2 q hq hcomp
  exact ⟨j + k, by rw [Function.iterate_add_apply, hk, hj]⟩

end OMA.R_oeis_a380609_R1
