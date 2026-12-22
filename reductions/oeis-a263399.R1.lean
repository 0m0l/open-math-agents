import OMAStatements.S_oeis_a263399

/-!
# Reduction of OEIS A263399

The target is a **uniqueness statement**: under `0 < m`, `m < n`, `-2·pr m < k ≤ 2·pr m` together with the equality of
two quotients, the only solution is `k = -9`, `m = 5`, `n = 11`.

The conclusion is a three-fold conjunction of **concrete values**, so it splits cleanly into three claims, each pinning a
different variable:

* `H1` forces `k = -9`,
* `H2` forces `m = 5`,
* `H3` forces `n = 11`.

No one implies another (knowing `k` says nothing about `m`), and all three together are exactly the uniqueness claim.
Separating them lets each coordinate be attacked — or refuted — independently, which is how one would look for
counterexamples by hand. The hypotheses are repeated in each `H` because the file lint allows only the `H` definitions.
-/

namespace OMA.R_oeis_a263399_R1

open OMA.S_oeis_a263399

/-- The integer coordinate is forced to be `-9`. -/
def H1 : Prop :=
  ∀ (k : ℤ) (m n : ℕ), 0 < m → m < n → -2 * pr m < k → k ≤ 2 * pr m →
    ((k + pr (m + 1) ^ 2 : ℤ) : ℚ) / ((k + pr m ^ 2 : ℤ) : ℚ) =
      ((k + pr (n + 1) ^ 2 : ℤ) : ℚ) / ((k + pr n ^ 2 : ℤ) : ℚ) →
    k = -9

/-- The first index is forced to be `5`. -/
def H2 : Prop :=
  ∀ (k : ℤ) (m n : ℕ), 0 < m → m < n → -2 * pr m < k → k ≤ 2 * pr m →
    ((k + pr (m + 1) ^ 2 : ℤ) : ℚ) / ((k + pr m ^ 2 : ℤ) : ℚ) =
      ((k + pr (n + 1) ^ 2 : ℤ) : ℚ) / ((k + pr n ^ 2 : ℤ) : ℚ) →
    m = 5

/-- The second index is forced to be `11`. -/
def H3 : Prop :=
  ∀ (k : ℤ) (m n : ℕ), 0 < m → m < n → -2 * pr m < k → k ≤ 2 * pr m →
    ((k + pr (m + 1) ^ 2 : ℤ) : ℚ) / ((k + pr m ^ 2 : ℤ) : ℚ) =
      ((k + pr (n + 1) ^ 2 : ℤ) : ℚ) / ((k + pr n ^ 2 : ℤ) : ℚ) →
    n = 11

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a263399.main := by
  intro h1 h2 h3 k m n hm hmn hk1 hk2 heq
  exact ⟨h1 k m n hm hmn hk1 hk2 heq, h2 k m n hm hmn hk1 hk2 heq,
         h3 k m n hm hmn hk1 hk2 heq⟩

end OMA.R_oeis_a263399_R1
