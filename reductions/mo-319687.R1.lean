import OMAStatements.S_mo_319687

/-!
# Prime partition numbers: the two sides of `P(N) = Theta(sqrt N)`

Let `p(n)` be the partition function and `P(N)` the number of `n <= N` with `p(n)` prime. The
target predicts the order of growth `P(N) = Theta(sqrt N)`. Its two sides are independent
problems:

* `H1` (lower bound): `P(N) >= c sqrt N` eventually, for some `c > 0`. In particular `p(n)` is
  prime for infinitely many `n`, a well-known open conjecture.
* `H2` (upper bound): `P(N) <= C sqrt N` eventually, for some `C > 0`: `p(n)` is composite for
  all but `O(sqrt N)` of the inputs up to `N`.

Exhibiting prime values and exhibiting composite values need different information, so neither
side implies the other. `main` intersects the two eventual statements.
-/

namespace OMA.R_mo_319687_R1

open OMA.S_mo_319687 Filter

/-- The lower bound: some positive `c` has `c sqrt N <= P(N)` for all large `N`. -/
def H1 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
  c * Real.sqrt N ≤ (primePartitionCount N : ℝ)

/-- The upper bound: some positive `C` has `P(N) <= C sqrt N` for all large `N`. -/
def H2 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
  (primePartitionCount N : ℝ) ≤ C * Real.sqrt N

theorem main : H1 → H2 → type_of% @OMA.S_mo_319687.main := by
  intro ⟨c, hc, h1⟩ ⟨C, hC, h2⟩
  exact ⟨c, C, hc, hC, h1.and h2⟩

end OMA.R_mo_319687_R1
