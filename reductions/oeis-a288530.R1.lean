import OMAStatements.S_oeis_a288530

/-!
# Reduction of OEIS A288530

The target describes three structural properties of a triangular array `T`:

1. `∀ k, Function.Bijective (fun j => T (k + j) k)` — **each row is a bijection**: as `j` varies, the `k`-th column
   entry enumerates every natural number exactly once.
2. `∀ n, T n n = n` — the **diagonal is the identity**.
3. `∀ d, ∃ σ bijective, ∀ j, T (d + j) j = T (σ j) (σ j)` — for every diagonal offset `d` there is a bijection `σ` that
   pulls entries off the diagonal onto diagonal values (a **structural symmetry**).

These are independent in kind: (1) is a counting/enumeration property of rows, (2) a point identity on the diagonal, and
(3) an existence statement about a permutation `σ` relating off-diagonal values to diagonal ones. None implies another —
(2) constrains only the diagonal, (1) only fixed columns as the row index varies, and (3) is a global symmetry claim.
Splitting gives three separately attackable obligations; `main` regroups them.
-/

namespace OMA.R_oeis_a288530_R1

open OMA.S_oeis_a288530

/-- Every column is enumerable: each row is a bijection onto `ℕ`. -/
def H1 : Prop := ∀ k : ℕ, Function.Bijective fun j : ℕ => T (k + j) k

/-- The diagonal is the identity. -/
def H2 : Prop := ∀ n : ℕ, T n n = n

/-- Off-diagonal entries are diagonal values up to a bijection of indices. -/
def H3 : Prop :=
  ∀ d : ℕ, ∃ σ : ℕ → ℕ, Function.Bijective σ ∧ ∀ j : ℕ, T (d + j) j = T (σ j) (σ j)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a288530.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a288530_R1
