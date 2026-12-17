import OMAStatements.S_oeis_a218225

/-!
# Reduction of OEIS A218225

Under the functional equation `1 - X·A = (1 - X)·(1 - X²·A²)²` for a power series `A` over `ℚ`, the target asserts that
**three different permutation-avoidance counts** all equal the coefficient `coeff n A`:

1. avoidance of `![2,1,3,4]`, `![4,2,1,5,3]`, `![2,4,1,5,3]`;
2. avoidance of `![3,1,2,4]`, `![4,2,1,5,3]`, `![2,4,1,5,3]`;
3. avoidance of `![2,1,4,3]`, `![4,2,1,3,5]`, `![2,4,1,3,5]`.

Each conjunct identifies a **different triple of forbidden patterns** with the same sequence `coeff n A`. They are independent
assertions: each pattern family is a distinct combinatorial class, and establishing that one class is enumerated by `A` says
nothing about another. The shared functional equation is repeated in each `H` (the file lint allows only the `H`
definitions). Splitting gives three separately attackable enumerative identities; `main` regroups them.
-/

namespace OMA.R_oeis_a218225_R1

open PowerSeries

open OMA.S_oeis_a218225

/-- First pattern family. -/
def H1 : Prop :=
  ∀ A : PowerSeries ℚ, 1 - X * A = (1 - X) * (1 - X ^ 2 * A ^ 2) ^ 2 →
    ∀ n : ℕ, (avoid (n + 1) ![2, 1, 3, 4] ![4, 2, 1, 5, 3] ![2, 4, 1, 5, 3] : ℚ) = coeff n A

/-- Second pattern family. -/
def H2 : Prop :=
  ∀ A : PowerSeries ℚ, 1 - X * A = (1 - X) * (1 - X ^ 2 * A ^ 2) ^ 2 →
    ∀ n : ℕ, (avoid (n + 1) ![3, 1, 2, 4] ![4, 2, 1, 5, 3] ![2, 4, 1, 5, 3] : ℚ) = coeff n A

/-- Third pattern family. -/
def H3 : Prop :=
  ∀ A : PowerSeries ℚ, 1 - X * A = (1 - X) * (1 - X ^ 2 * A ^ 2) ^ 2 →
    ∀ n : ℕ, (avoid (n + 1) ![2, 1, 4, 3] ![4, 2, 1, 3, 5] ![2, 4, 1, 3, 5] : ℚ) = coeff n A

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a218225.main := by
  intro h1 h2 h3 A hA n
  exact ⟨h1 A hA n, h2 A hA n, h3 A hA n⟩

end OMA.R_oeis_a218225_R1
