import OMAStatements.S_oeis_a234514

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a234514.R1: positivity after 12 and the prime-witness claim of A234514

A234514 counts the `k` with `0 < k < n` for which `p = k + phi(n-k)/2` is prime and `q(p) + 1` is
prime, where `q` is the strict partition function.  The entry states two claims, and `main` is
their conjunction:

* `H1`: the count is positive for every `n > 12`.
* `H2`: for every `n > 4` there is a prime `p < n - 2` with `q(p + phi(n-p)/2) + 1` prime.

`H2` is a witness claim with a different variable (`p` instead of `k`), not a consequence of `H1`.
-/

namespace OMA.R_oeis_a234514_R1

open OMA.S_oeis_a234514

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 12 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 4 < n → ∃ p : ℕ, p.Prime ∧ p < n - 2 ∧
        (q (p + Nat.totient (n - p) / 2) + 1).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234514.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a234514_R1
