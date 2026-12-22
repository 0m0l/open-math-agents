import Mathlib

/-!
# A060897: Number of walks of length n on square lattice, starting at origin, staying in first and third quadrants.

Source: https://oeis.org/A060897
Credit: @chikchikchak

The entry asks: Is there a formula analogous to the (conjectured) formula for A060900?

The formula referred to is the one attributed to Ira M. Gessel in A060900:
`a(0) = 1`, `a(2n) = a(2n-1) * (12n+2)/(3n+1)`, `a(2n+1) = a(2n) * (4n+2)/(n+1)`,
that is, a rational function of the half-index for the ratio of consecutive terms, one for each parity
of the larger index. We read an analogous formula for A060897 as the same shape with arbitrary rational
functions: there are rational functions `r₀, r₁` over `ℚ` with `a(2n) = a(2n-1) * r₀(n)` for all `n ≥ 1`
and `a(2n+1) = a(2n) * r₁(n)` for all `n ≥ 0`, the same index ranges as in A060900. A rational function
is written as a quotient of polynomials `P / Q` whose denominator does not vanish at the indices used.
`main` states that such a formula exists; the question is answered positively by a proof and
negatively by a refutation.

Not stated here: the entry also gives a generating function by Andrew Howroyd (Jan 05 2023),
`1 + 2*(B(x)-1)/(2 - C(x^2))` with `B`, `C` the generating functions of A005566 and A005568. It is an
explicit formula of a different kind (not a ratio of consecutive terms), so it does not settle the
question. Agents' notes on the problem give evidence that the answer is negative (the even-indexed terms
appear not to be P-recursive), but no proof is published.

Walks. A walk of length `n` is a sequence of `n` unit steps `(±1, 0)`, `(0, ±1)` starting at the origin.
It stays in the first and third quadrants when every point it visits, the origin and the endpoint
included, satisfies `x ≥ 0 ∧ y ≥ 0` or `x ≤ 0 ∧ y ≤ 0`, equivalently `x * y ≥ 0` (closed quadrants,
axes included). With this definition `a 0, ..., a 8` evaluate to 1, 4, 12, 44, 144, 528, 1808, 6676,
23536, the terms listed in the entry (offset 0).
-/

namespace OMA.S_oeis_a060897

/-- The four unit steps of the square lattice: east, west, north, south. -/
def stepVec : Fin 4 → ℤ × ℤ := ![(1, 0), (-1, 0), (0, 1), (0, -1)]

/-- Position after the first `k` steps of the walk `w`, starting at the origin. -/
def pos {n : ℕ} (w : Fin n → Fin 4) (k : ℕ) : ℤ × ℤ :=
  ∑ i : Fin n, if i.val < k then stepVec (w i) else 0

/-- A point lies in the closed first or third quadrant (`x, y ≥ 0` or `x, y ≤ 0`) iff `x * y ≥ 0`. -/
def InQuadrants13 (p : ℤ × ℤ) : Prop := 0 ≤ p.1 * p.2

instance (p : ℤ × ℤ) : Decidable (InQuadrants13 p) := by unfold InQuadrants13; infer_instance

/-- A060897(n): the number of walks of length `n` from the origin that stay in the first and third
quadrants (all `n + 1` visited points). -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Fin 4 => ∀ k : Fin (n + 1), InQuadrants13 (pos w k))).card

/-- There is a formula for A060897 of the shape of Gessel's formula for A060900: rational functions
`P / Q` and `R / S` of the half-index give the ratio of consecutive terms for even and for odd indices. -/
theorem main : ∃ P Q R S : Polynomial ℚ,
    (∀ n : ℕ, 1 ≤ n →
      Q.eval (n : ℚ) ≠ 0 ∧ (a (2 * n) : ℚ) * Q.eval (n : ℚ) = (a (2 * n - 1) : ℚ) * P.eval (n : ℚ)) ∧
    (∀ n : ℕ,
      S.eval (n : ℚ) ≠ 0 ∧ (a (2 * n + 1) : ℚ) * S.eval (n : ℚ) = (a (2 * n) : ℚ) * R.eval (n : ℚ)) := by
  sorry

end OMA.S_oeis_a060897
