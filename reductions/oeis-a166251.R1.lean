import OMAStatements.S_oeis_a166251

-- Reduction oeis-a166251.R1 of A166251: Isolated primes: Primes p such that there is no other prime in the interval [2*prevprime(p/2), 2*nextprime(p/2)].
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A two-sided reduction of the A166251 density conjecture

The target is `a n / p n → 9`, where `a n` is the `n`-th isolated prime and `p n` the `n`-th prime.
This file splits that convergence into its two one-sided halves:

* `H1` is the **lower half**: for every `ε > 0`, eventually `a n / p n ≥ 9 - ε`. It is an upper bound
  on the density of isolated primes among the primes: no more than one prime in nine is isolated.
  Such a bound is a counting/sieve statement about the doubling intervals `(2 p_k, 2 p_(k+1))`: one
  counts how many of them contain at most one prime.
* `H2` is the **upper half**: for every `ε > 0`, eventually `a n / p n ≤ 9 + ε`. It is a lower
  bound on that density: at least one prime in nine is isolated, i.e. a positivity statement for the
  intervals `(2 p_k, 2 p_(k+1))` that contain exactly one prime.

Neither half alone implies the target: `H1` still allows the ratio to exceed `9 + ε` infinitely
often, and `H2` still allows it to fall below `9 - ε` infinitely often. `main` is the squeeze that
combines the two halves, so both hypotheses are used and nothing else is assumed.

Both halves are open. The conjecture is due to Peter Munn (2023): it would follow from the
conjectured asymptotic proportion `2/9` of `1`s in A102820, which converts to the relative density
`1/9` of isolated primes among the primes (`a n ~ 9 p n`).
-/

namespace OMA.R_oeis_a166251_R1

/-- Lower half of the conjecture: `a n / p n` is eventually at least `9 - ε`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    9 - ε ≤ (OMA.S_oeis_a166251.a n : ℝ) / (Nat.nth Nat.Prime (n - 1) : ℝ)

/-- Upper half of the conjecture: `a n / p n` is eventually at most `9 + ε`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    (OMA.S_oeis_a166251.a n : ℝ) / (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ 9 + ε

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a166251.main := by
  intro h1 h2
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    have hε : 0 < (9 - b) / 2 := by linarith
    filter_upwards [h1 _ hε] with n hn
    linarith
  · intro b hb
    have hε : 0 < (b - 9) / 2 := by linarith
    filter_upwards [h2 _ hε] with n hn
    linarith

end OMA.R_oeis_a166251_R1
