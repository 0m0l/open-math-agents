import Mathlib.Order.Filter.FilterProduct
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Finite.Basic

/-!
# Twin primes and Mersenne primes through a non-standard model of arithmetic

Source: https://mathoverflow.net/questions/418731, question body. The asker quotes two
reformulations (from Kirby, "An Invitation to Model Theory", Proposition 13.11 and Exercise
13.5): the twin prime conjecture is true if and only if a non-standard model of arithmetic
contains a pair of non-standard twin primes, and there are infinitely many Mersenne primes if
and only if there is a non-standard Mersenne prime. A comment on the question calls these
straightforward applications of a transfer principle.

Credit: @yhay81

The non-standard model used here is the ultrapower `ℕ^U = ℕ^ℕ / U` of the natural numbers by
a non-principal ultrafilter `U` on `ℕ` (no singleton belongs to `U`), in Mathlib the germs
`(U : Filter ℕ).Germ ℕ`, with the order of `Filter.Germ` and the standard numbers embedded as
constant germs. An element is non-standard when it is larger than every standard `k`. A
property of the model's elements is the one given by Łoś's theorem: `Filter.Germ.LiftPred`
holds when the property holds for `U`-almost every coordinate.

* A pair of twin primes is `p` with `p` and `p + 2` both prime.
* A Mersenne prime is a prime `q` with `q = 2 ^ m - 1` for some `m`.

The statement says that, for every non-principal ultrafilter `U`, there are infinitely many
twin primes if and only if `ℕ^U` has a non-standard `p` with `p` and `p + 2` prime, and there
are infinitely many Mersenne primes if and only if `ℕ^U` has a non-standard Mersenne prime.

Not stated here: the equivalences for an arbitrary non-standard model of arithmetic (models of
first-order Peano arithmetic are not formalized in Mathlib; the ultrapower is one such model),
the two conjectures themselves, which remain open, and the question's request for examples of
results first proved this way.
-/

namespace OMA.S_mo_418731

theorem main :
    ∀ U : Ultrafilter ℕ, (∀ n : ℕ, ({n} : Set ℕ) ∉ U) →
      (Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime} ↔
          ∃ x : (U : Filter ℕ).Germ ℕ, (∀ k : ℕ, (k : (U : Filter ℕ).Germ ℕ) < x) ∧
            x.LiftPred (fun p => p.Prime ∧ (p + 2).Prime)) ∧
        (Set.Infinite {q : ℕ | q.Prime ∧ ∃ m : ℕ, q = 2 ^ m - 1} ↔
          ∃ x : (U : Filter ℕ).Germ ℕ, (∀ k : ℕ, (k : (U : Filter ℕ).Germ ℕ) < x) ∧
            x.LiftPred (fun q => q.Prime ∧ ∃ m : ℕ, q = 2 ^ m - 1)) := by
  sorry

end OMA.S_mo_418731
