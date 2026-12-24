import Mathlib

/-!
# Is the integer-programming proximity bound exactly `Δ - 1`?

Source: W. Cook, A. M. H. Gerards, A. Schrijver and É. Tardos, Sensitivity theorems in integer
linear programming, Math. Programming 34 (1986); J. Lee, J. Paat, I. Stallknecht and L. Xu,
Polynomial upper bounds on the number of differing columns of `Δ`-modular integer programs,
Math. Oper. Res. (2022); S. Kuhlmann and L. Xu (2026), `Δ - 1` for `m = 2` and for `Δ ≤ 2`.
Problem: https://lefttosolve.com/cs/p/g-ip-proximity-delta-minus-1
Credit: @nlhoahiep

Let `A` be an integer `m × n` matrix of full row rank whose maximal minors have gcd `1` and
largest absolute value `Δ`. Take any `b`, `c` such that `max {c·x : Ax = b, x ≥ 0}` has an optimal
vertex `x*` and an integer optimum. Prove (or refute) that for every `m ≥ 3` and every `Δ ≥ 2`
some integer optimum `z*` satisfies `‖x* - z*‖∞ ≤ Δ - 1`.

Conventions:
* `b ∈ ℤᵐ`, `c ∈ ℝⁿ`. The polyhedron is `P = {x ∈ ℝⁿ : Ax = b, x ≥ 0}`; a vertex is an extreme
  point of `P`; `x*` is an optimal vertex when it is a vertex maximizing `c·x` over `P`. An integer
  optimum is an integer point of `P` maximizing `c·z` over the integer points of `P`.
* The maximal minors are the determinants of the `m × m` submatrices formed by `m` of the columns,
  taken here over all maps `Fin m → Fin n` (repeated columns give `0`, reordering changes only the
  sign, so the gcd and the largest absolute value are those of the maximal minors).
* For every optimal vertex `x*` the statement asks for an integer optimum within `Δ - 1` of it in
  every coordinate. `main` states this for all `m ≥ 3` and `Δ ≥ 2`; its negation answers the
  question too.
-/

namespace OMA.S_g_ip_proximity_delta_minus_1

/-- The maximal minor of `A` on the columns `e`. -/
def minor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (e : Fin m → Fin n) : ℤ :=
  (A.submatrix id e).det

/-- The feasible region `{x : Ax = b, x ≥ 0}`. -/
def feasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : Set (Fin n → ℝ) :=
  {x | (∀ i, ∑ j, (A i j : ℝ) * x j = b i) ∧ ∀ j, 0 ≤ x j}

/-- The objective `c · x`. -/
def obj {n : ℕ} (c x : Fin n → ℝ) : ℝ :=
  ∑ j, c j * x j

/-- For `m ≥ 3` and `Δ ≥ 2`, every optimal vertex of the linear relaxation has an integer optimum
within `Δ - 1` in every coordinate. (A proof of the negation answers the question too.) -/
theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (Δ : ℕ), 3 ≤ m → 2 ≤ Δ →
    (A.map (Int.cast : ℤ → ℚ)).rank = m →
    Finset.univ.gcd (minor A) = 1 →
    (∀ e, |minor A e| ≤ Δ) → (∃ e, |minor A e| = Δ) →
    ∀ (b : Fin m → ℤ) (c : Fin n → ℝ) (xs : Fin n → ℝ),
      xs ∈ Set.extremePoints ℝ (feasible A b) → (∀ x ∈ feasible A b, obj c x ≤ obj c xs) →
      (∃ z : Fin n → ℤ, (fun j => (z j : ℝ)) ∈ feasible A b ∧
        ∀ z' : Fin n → ℤ, (fun j => (z' j : ℝ)) ∈ feasible A b →
          obj c (fun j => (z' j : ℝ)) ≤ obj c (fun j => (z j : ℝ))) →
      ∃ z : Fin n → ℤ, (fun j => (z j : ℝ)) ∈ feasible A b ∧
        (∀ z' : Fin n → ℤ, (fun j => (z' j : ℝ)) ∈ feasible A b →
          obj c (fun j => (z' j : ℝ)) ≤ obj c (fun j => (z j : ℝ))) ∧
        ∀ j, |xs j - z j| ≤ (Δ : ℝ) - 1 := by
  sorry

end OMA.S_g_ip_proximity_delta_minus_1
