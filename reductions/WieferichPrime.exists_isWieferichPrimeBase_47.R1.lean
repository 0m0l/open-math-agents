import FormalConjectures.Wikipedia.WieferichPrime

/-!
# Reduction of the base-47 Wieferich question to infinitude for every base
Credit: @

`infinite_isWieferichPrimeBase` is the stronger conjecture that for *every* natural base `a`
there are infinitely many primes `p` with `a^(p-1) ≡ 1 (mod p^2)`.  The case `a = 47` only
asks for one such prime, so the all-bases infinitude statement implies it.

`H1` is the all-bases statement, `H2` the deduction of the base-47 existence from it.
-/

open WieferichPrime

namespace OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1

/-- The stronger statement: every natural base has infinitely many Wieferich primes. -/
def H1 : Prop :=
  ∀ a : ℕ, {p : ℕ | IsWieferichPrimeBase a p}.Infinite

/-- Infinitude for base `47` in particular gives a base-`47` Wieferich prime. -/
def H2 : Prop :=
  (∀ a : ℕ, {p : ℕ | IsWieferichPrimeBase a p}.Infinite) →
    ∃ p, IsWieferichPrimeBase 47 p

theorem main : H1 → H2 → type_of% @WieferichPrime.exists_isWieferichPrimeBase_47 := by
  intro h1 h2
  exact h2 h1

end OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1
