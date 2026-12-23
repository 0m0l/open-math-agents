import OMAStatements.S_oeis_a360278

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a360278.R1: the four determinant identities of A360278

A360278 is the determinant of `[L(j+k) + d(j,k)]` for the Lucas numbers.  The entry states four
conjectures, the four conjuncts of `main`:

* `H1`: for any integer `A` and `n > 0`,
  `A^2 * det[v(j+k) + d(j,k)] = v(n+1)^2 - (A^2 + 4) (n mod 2)` for the recurrence
  `v(n+1) = A v(n) + v(n-1)`.
* `H2`: its special case `A = 1`, the Lucas numbers, where the determinant is
  `L(n+1)^2 - 5 (n mod 2)`.
* `H3`: the same shape for the recurrence `u(n+1) = A u(n) - u(n-1)`, where the determinant is
  `u(n+1)^2 - n^2`.
* `H4`: the Fibonacci case, where the determinant is `F(n+1)^2 + (n mod 2)`.

Each identity is a separate family of matrices; the four are independent.
-/

namespace OMA.R_oeis_a360278_R1

open OMA.S_oeis_a360278

/-- Step H1: the general plus-recurrence identity -/
def H1 : Prop :=
  (∀ (A : ℤ) (n : ℕ), 0 < n → A ^ 2 * D (vP A) n = vP A (n + 1) ^ 2 - (A ^ 2 + 4) * ((n % 2 : ℕ) : ℤ))

/-- Step H2: the Lucas case A = 1 -/
def H2 : Prop :=
  (∀ n : ℕ, 0 < n → D (vP 1) n = vP 1 (n + 1) ^ 2 - 5 * ((n % 2 : ℕ) : ℤ))

/-- Step H3: the minus-recurrence identity -/
def H3 : Prop :=
  (∀ (A : ℤ) (n : ℕ), 0 < n → D (vM A) n = uM A (n + 1) ^ 2 - (n : ℤ) ^ 2)

/-- Step H4: the Fibonacci identity -/
def H4 : Prop :=
  (∀ n : ℕ, 0 < n → D (fun m => (Nat.fib m : ℤ)) n = (Nat.fib (n + 1) : ℤ) ^ 2 + ((n % 2 : ℕ) : ℤ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a360278.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a360278_R1
