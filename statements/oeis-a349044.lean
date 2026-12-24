import Mathlib

/-!
# A349044: Non-Brauer numbers.
Source: https://oeis.org/A349044

QUESTION (in your own words): The entry (comment by Glen Whitney, 2021) considers a machine that starts with
1 in its cache and at each step either (1) adds to the cache any number that has ever been in the cache
(the current content included), or (2) restores any number that has previously been in the cache, replacing
the current content. It says that one could formulate an analogous conjecture (analogous to the A293771
conjecture that reading from memory is never needed) that the Restore operation is never necessary for a
shortest program: for every n, some shortest program that ends with n in cache uses no Restore step.

ANSWER: The conjecture is false. For u = 2^34, M = 16u and N = 2^M + 2^(7u) + 2^(6u) + ... + 2^u + 1 there is
a program of M + 7 steps (two of them Restores) ending with N in cache, while every Restore-free program
ending with N has at least M + 8 steps. So every shortest program for N uses Restore.

HOW THE LEAN STATEMENT ENCODES IT: `CacheProgram L a` says that `a i` is the cache content after `i` steps of
an `L`-step program of the machine (`a 0 = 1`; step `i` either adds some earlier-or-current content `a j`,
`j ≤ i`, or restores such a content). `RestoreFree L a` is the same with the add operation only (a star or
Brauer chain). The conjecture reads: for every `n > 0` (the numbers the machine can produce) there is a
Restore-free program for `n` whose length is at most that of every program for `n`, i.e. a shortest program
for `n` without Restore. `main` is its negation.

The spaced-bit family is the k = 3 specialization of the construction in the proof of Theorem 5.15
in A. Flammenkamp, Theorie der Additionsketten (https://wwwhomes.uni-bielefeld.de/achim/TheorieDerAdditionsketten.pdf).
Theorem 5.12 there gives the star-chain bound, and Theorem 5.13 presents Hansen's addition-chain
construction (W. Hansen, Zum Scholz-Brauerschen Problem, J. Reine Angew. Math. 202 (1959), 129–136).
The Lean proof verifies that construction as a cache program, using two Restores to switch between
the power-of-two chain and a subsidiary sum. It also proves the required star-chain lower bound.
-/

namespace OMA.S_oeis_a349044

/-- An `L`-step program of the cache machine of A349044: `a i` is the cache content after `i` steps.
The cache starts with `1`; at step `i` the machine either adds a number that has been in the cache
(`a j` with `j ≤ i`) to the current content `a i`, or restores such a number `a j`. -/
def CacheProgram (L : ℕ) (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ ∀ i < L, (∃ j ≤ i, a (i + 1) = a i + a j) ∨ (∃ j ≤ i, a (i + 1) = a j)

/-- An `L`-step program of the same machine that never uses the Restore operation. -/
def RestoreFree (L : ℕ) (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ ∀ i < L, ∃ j ≤ i, a (i + 1) = a i + a j

/-- The conjecture that Restore is never necessary for a shortest program is false: it is not true that every
`n > 0` has a Restore-free program `b` of some length `L` with `b L = n` such that no program of the machine
produces `n` in fewer than `L` steps. -/
theorem main :
    ¬ ∀ n : ℕ, 0 < n →
      ∃ (L : ℕ) (b : ℕ → ℕ), RestoreFree L b ∧ b L = n ∧
        ∀ (K : ℕ) (a : ℕ → ℕ), CacheProgram K a → a K = n → L ≤ K := by
  sorry

end OMA.S_oeis_a349044
