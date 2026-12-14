import Mathlib

/-!
# A054272: Number of primes in the interval [prime(n), prime(n)^2].

Source: https://oeis.org/A054272
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a054272

/-- The prime test for the entry in row `r` and column `c` of the
calendar-like `p` by `p` array containing `1, ..., p^2` in row-major order. -/
def IsPrimeCell (p : ℕ) (r c : Fin p) : Prop :=
  (r.val * p + c.val + 1).Prime

/-- Aguilar's conjecture: every row and every column contains a prime. -/
def aguilarConjecture : Prop :=
  ∀ p : ℕ, p.Prime →
    (∀ r : Fin p, ∃ c : Fin p, IsPrimeCell p r c) ∧
      (∀ c : Fin p, ∃ r : Fin p, IsPrimeCell p r c)

/-- Haga's conjecture: the whole array contains `p` primes, no two in the same
row or column.  Equivalently, their columns form a permutation of the rows. -/
def hagaConjecture : Prop :=
  ∀ p : ℕ, p.Prime →
    ∃ σ : Equiv.Perm (Fin p), ∀ r : Fin p, IsPrimeCell p r (σ r)

theorem main : aguilarConjecture ∧ hagaConjecture := by
  sorry

end OMA.S_oeis_a054272

