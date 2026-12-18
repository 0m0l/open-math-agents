import OMAStatements.S_oeis_a078109

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a078109.R1: Cloitre's existence bound and the 2-cycle of A078109

For the sequence `u(1) = u(2) = 1`, `u(3) = 2n`, `u(k) = |u(k-1) - u(k-2) - u(k-3)|` with maximum
`M`, Benoit Cloitre conjectured that the first index from which `M(k) = floor(sqrt(k + c))` is
bounded by a constant times `n^2`, and that the variant with `u(3) = 2n + 1` eventually has period
two.  The entry states:

* `H1`: there is `C` such that for every `n >= 1` some shift `c` and some `K <= C * n^2` give
  `M(k) = floor(sqrt(k + c))` for all `k >= K`.
* `H2`: for every `n >= 1` the sequence with `u(3) = 2n + 1` satisfies `u(k+2) = u(k)` from some
  index on.

These are the two conjuncts of `main`: existence with a quadratic bound, and the eventual period.
-/

namespace OMA.R_oeis_a078109_R1

open OMA.S_oeis_a078109

/-- Step H1: the eventual square-root law with a quadratic bound -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ c : ℤ, ∃ K : ℕ, K ≤ C * n ^ 2 ∧ ∀ k : ℕ, K ≤ k → M (2 * n) k = Nat.sqrt ((k : ℤ) + c).toNat)

/-- Step H2: the eventual 2-cycle for the odd initial condition -/
def H2 : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, ∀ k : ℕ, m ≤ k → u (2 * n + 1) (k + 2) = u (2 * n + 1) k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a078109.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a078109_R1
