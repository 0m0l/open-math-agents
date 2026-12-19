import Mathlib

/-!
# A splitting pattern of the primes that no quadratic field realises

Source: https://mathoverflow.net/questions/254676 ("embedding local characters to global (Hecke)
characters"), comment (score 6, znt) on the question: "This clearly can't be done, because there
are uncountably many choices for the local places, but only countably many for the global ones.
A special case of your question would be something like 'Let me choose a finite set S, and then
for every prime not in S let me tell you whether it will split or be inert. Now find a quadratic
extension that does the job'."

Stated here is that special case over ℚ: there is a prescription s : ℕ → Bool ("p splits" for
s p = true) such that for every integer d (the quadratic fields ℚ(√d), and also d a square or 0)
and every bound N (which absorbs any finite exceptional set S) there is a prime p > N where the
pattern of d disagrees with s, i.e. d is a square mod p exactly when s p = false. For an odd
prime p ∤ d, p splits in ℚ(√d) iff d is a square mod p, so no quadratic extension (indeed no
d) does the job for this s.

Credit: @yhay81

Not stated: Hecke characters and the general local-to-global question.
-/

namespace OMA.S_mo_254676

theorem main :
    ∃ s : ℕ → Bool, ∀ (d : ℤ) (N : ℕ), ∃ p : ℕ, N < p ∧ p.Prime ∧
      (IsSquare ((d : ZMod p)) ↔ s p = false) := by
  sorry

end OMA.S_mo_254676
