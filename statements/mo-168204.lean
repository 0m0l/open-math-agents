import Mathlib

/-!
# Euclid's theorem: there are infinitely many primes

Source: https://mathoverflow.net/questions/168204

Euclid's theorem, for which the question collects new proofs: there are infinitely many primes.
The statement formalized here is the theorem itself.
-/

namespace OMA.S_mo_168204

theorem main : Set.Infinite {p : ℕ | p.Prime} := by
  sorry
end OMA.S_mo_168204
