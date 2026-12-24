import Mathlib

/-!
# A determinant test for Frobenius-twisted linear systems

Source: https://mathoverflow.net/questions/370969
Credit: @pankajarm

Question (paraphrased). Fix a field `K` of prime characteristic `p` and coefficients
`a i j, b i ∈ K`. In the `k`-th equation of the system (rows counted from the top) every unknown
is raised to the `p ^ k`-th power:

  `a k 1 * x 1 ^ (p ^ k) + ⋯ + a k n * x n ^ (p ^ k) = b k`.

Is there a determinant-like quantity deciding whether the system has exactly one solution
`(x 1, …, x n)` in an algebraic closure of `K`?

Reading choices.
* Rows and unknowns are indexed by `Fin n`, so the top row is row `0` and carries the exponent
  `p ^ 0 = 1`, matching the first displayed equation of the source. The source's second row
  repeats the coefficients `a₁ⱼ`; we read this as the obvious typo for `a₂ⱼ` (general coefficients
  in every row).
* The algebraic closure is any `L` with `IsAlgClosure K L`, and the coefficients are pushed to `L`
  along `algebraMap K L`.
* Positive characteristic is encoded as `CharP K p` with `p` prime.
* The answer we formalize: uniqueness holds exactly when the `n × n` matrix over `K` whose entry in
  row `i`, column `j` is `a i j ^ (p ^ (Fin.rev i))` has nonzero determinant. Here `Fin.rev i` is
  `n - 1 - i`, so the bottom row keeps its coefficients and the top row is raised the most. The
  criterion lives in `K` and does not involve the right-hand sides `b`.
-/

universe u v

namespace OMA.S_mo_370969

/-- The vector `x` over `L` solves the Frobenius-twisted system with coefficient matrix `a` and
right-hand side `b`: row `i` raises every unknown to the power `p ^ i`. -/
def SolvesTwisted (p : ℕ) {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (a : Matrix (Fin n) (Fin n) K) (b : Fin n → K) (x : Fin n → L) : Prop :=
  ∀ i : Fin n, ∑ j : Fin n, algebraMap K L (a i j) * x j ^ (p ^ (i : ℕ)) = algebraMap K L (b i)

/-- The test matrix over `K`: row `i` of `a` with every entry raised to the power
`p ^ (Fin.rev i)`, i.e. `p ^ (n - 1 - i)`. -/
def testMatrix (p : ℕ) {K : Type u} [Field K] {n : ℕ} (a : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => a i j ^ (p ^ (Fin.rev i : ℕ))

theorem main : ∀ (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p]
    (L : Type v) [Field L] [Algebra K L] [IsAlgClosure K L]
    (n : ℕ) (a : Matrix (Fin n) (Fin n) K) (b : Fin n → K),
    (∃! x : Fin n → L, SolvesTwisted p a b x) ↔ (testMatrix p a).det ≠ 0 := by sorry

end OMA.S_mo_370969
